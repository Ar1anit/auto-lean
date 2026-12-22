"""Runs a function of a Python file on given inputs and reports what it returns.

Usage: python -I -B harness.py SOURCE CASES START

Each line of CASES is a call: a function name and its arguments as JSON, separated
by spaces. For every call from line START on, one line is printed and flushed:

    @auto-lean INDEX MICROSECONDS OUTCOME TEXT

where OUTCOME is `value`, `fail` (an exception), `limit` (out of stack or memory),
`skip` (the result cannot be compared), `stop` (the code tried to do something that
is blocked) or `missing` (the function is not defined). The last two end the run.
"""

import __future__
import ast
import json
import os
import sys
import time

MAX_TEXT = 1000

# Everything Python reports to an audit hook is blocked unless it is listed here.
# The list covers loading modules, introspection and looking at files.
HARMLESS = (
    "array.", "builtins.", "code.", "compile", "exec", "function.", "gc.", "glob.",
    "import", "marshal.", "object.", "os.listdir", "os.scandir", "os.walk", "sys.",
    "time.sleep",
)
WRITING = os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC | os.O_APPEND

blocked = []


class Blocked(BaseException):
    """Not an `Exception`, so that ordinary handlers in the code let it through."""


def guard(event, args):
    if event == "open":
        if not (isinstance(args[2], int) and args[2] & WRITING):
            return
        event = "open {!r} for writing".format(args[0])
    elif event.startswith(HARMLESS):
        return
    blocked.append(event)
    raise Blocked(event)


class Unsupported(Exception):
    pass


def text(value):
    """The same text the Lean side prints for the corresponding value."""
    if value is None:
        return "none"
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        if value.bit_length() > 3 * MAX_TEXT:
            raise Unsupported("a very long result")
        return format(int(value), "d")
    if isinstance(value, list):
        return "[" + ", ".join(map(text, short(value))) + "]"
    if isinstance(value, tuple) and value:
        return text(value[0]) if len(value) == 1 else "(" + ", ".join(components(value)) + ")"
    raise Unsupported("a result of type `{}`".format(type(value).__name__))


def components(value):
    """Lean reads `(a, (b, c))` and `(a, b, c)` as the same value."""
    *first, last = short(value)
    nested = isinstance(last, tuple) and len(last) > 1
    return [*map(text, first), *(components(last) if nested else [text(last)])]


def short(values):
    if len(values) > MAX_TEXT:
        raise Unsupported("a very long result")
    return values


def describe(error):
    message = " ".join(str(error).split())
    name = type(error).__name__
    return "{}: {}".format(name, message) if message else name


def load(path):
    """Executes the definitions of the file, but not a script's top-level calls and loops."""
    module = type(sys)("source")
    sys.modules["source"] = module
    problems = []
    try:
        with open(path, encoding="utf-8-sig") as file:
            tree = ast.parse(file.read(), "source.py")
    except (SyntaxError, ValueError) as error:
        return module.__dict__, [describe(error)]
    flags = __future__.annotations.compiler_flag
    for statement in tree.body:
        if isinstance(statement, (ast.Expr, ast.For, ast.While, ast.With)):
            continue
        try:
            code = compile(ast.Module([statement], []), "source.py", "exec", flags, True)
            exec(code, module.__dict__)
        except BaseException as error:
            problems.append("line {}: {}".format(statement.lineno, describe(error)))
    return module.__dict__, problems


def call(function, arguments):
    try:
        result = text(function(*arguments))
        if len(result) > MAX_TEXT:
            raise Unsupported("a very long result")
        return "value", result
    except Unsupported as error:
        return "skip", str(error)
    except (RecursionError, MemoryError) as error:
        return "limit", describe(error)
    except BaseException as error:
        return "fail", describe(error)


def main():
    source, cases, start = sys.argv[1], sys.argv[2], int(sys.argv[3])
    with open(cases, encoding="utf-8") as file:
        calls = file.read().splitlines()

    # The code may print; only this copy of stdout reaches auto-lean.
    report = os.fdopen(os.dup(1), "w", encoding="utf-8", errors="replace", newline="\n")
    silence = os.open(os.devnull, os.O_WRONLY)
    os.dup2(silence, 1)
    os.dup2(silence, 2)

    sys.addaudithook(guard)
    names, problems = load(source)
    blocked.clear()
    print("@auto-lean ready", file=report, flush=True)

    for index in range(start, len(calls)):
        name, *arguments = calls[index].split(" ")
        arguments = [json.loads(argument) for argument in arguments]
        started = time.perf_counter()
        if callable(names.get(name)):
            outcome, detail = call(names[name], arguments)
        else:
            outcome, detail = "missing", ""
        micros = int((time.perf_counter() - started) * 1e6)
        if blocked:
            outcome, detail = "stop", blocked[0]
        elif problems and (outcome == "missing" or detail.startswith("NameError")):
            # Usually the reason: an import that failed, for example.
            detail = "{} ({})".format(detail, problems[0]) if detail else problems[0]
        if outcome != "value":
            detail = detail[:MAX_TEXT]
        print("@auto-lean", index, micros, outcome, detail, file=report, flush=True)
        if outcome in ("stop", "missing"):
            break
    report.flush()
    os._exit(0)


main()
