![auto-lean: Three shapes reverse direction twice and return to their starting order.](assets/auto-lean-banner.svg)

# auto-lean

Prove Lean 4 theorems, and check with a proof whether a calculation in Python, Rust,
TypeScript or JavaScript is right for every input, with an LLM in a compiler-feedback
loop.

`auto-lean` asks a language model for a proof, turns away anything that cheats,
compiles the rest with your local `lean`, and feeds the compiler's exact
diagnostics back until the proof checks or the attempts run out. Nothing counts
as proven until Lean's kernel has accepted it on your machine.

Your code stays as it is. The language model writes a Lean version of it, and
`auto-lean` checks that version against your code by running both on thousands of
inputs. If the code is wrong, you get an input that shows it.

The language model can sit behind an API, or be the coding agent you already work with.
[An agent](#with-a-coding-agent) writes the model and the proofs itself, and needs no
API key.

Licensed under the [MIT License](LICENSE).

| Command | What it does |
| --- | --- |
| `auto-lean list [path]` | Lists the functions of a project that calculate something and can be checked. |
| `auto-lean prove-code <file>` | Translates a function into a Lean 4 model with 2–3 invariants, checks on thousands of inputs that the model returns what your code returns, tries the invariants on concrete values, then proves them. |
| `auto-lean verify <file.lean> --source <file>` | Checks a finished Lean file about your code: for proofs written by an agent or by you, and for CI. |
| `auto-lean guide` | Prints instructions for coding agents. |
| `auto-lean solve <file.lean>` | Fills in every `sorry` of a Lean file. |

No Mathlib and no Lake project are needed. The examples use only Lean's core
library and compile in about a second or less.

## It finds the overflow

The same function, one line apart. Rust's `u32` is modelled by Lean's `UInt32`,
never by the unbounded `Nat`, so wraparound is part of the model.

<table>
<tr>
<th><code>examples/midpoint_bug.rs</code>: overflow caught</th>
<th><code>examples/midpoint_fixed.rs</code>: verified</th>
</tr>
<tr>
<td>

```rust
pub fn midpoint(lo: u32, hi: u32) -> u32 {
    (lo + hi) / 2
}
```

</td>
<td>

```rust
pub fn midpoint(lo: u32, hi: u32) -> u32 {
    lo + (hi - lo) / 2
}
```

</td>
</tr>
<tr>
<td>

```text
$ auto-lean prove-code examples/midpoint_bug.rs \
    --provider mock
[...]
Translating to Lean 4
[1/3] asking the model ... reply in 0.0s
      spec   ✓ 2 theorems, type-checks in 1.00s
      model  ✓ does what `midpoint` does on
               10800 inputs [...]
      trial  ✗ `midpoint_ge_lo` is false:
               lo = 2147483648, hi = 2147483648
               (then it says 2147483648 ≤ 0)
      trial  ✓ `midpoint_le_hi` holds [...]
[...]
NOT VERIFIED `midpoint_ge_lo` is false, for
example with lo = 2147483648, hi = 2147483648
(then it says 2147483648 ≤ 0) (6.2s)

Either the code has a bug, or the theorem
expects something that the code does not promise.
[...]
$ echo $?
1
```

</td>
<td>

```text
$ auto-lean prove-code examples/midpoint_fixed.rs \
    --provider mock
[...]
Translating to Lean 4
[1/3] asking the model ... reply in 0.0s
      spec   ✓ 2 theorems, type-checks in 0.90s
      model  ✓ does what `midpoint` does on
               10771 inputs [...]
      trial  ✓ `midpoint_ge_lo` holds [...]
      trial  ✓ `midpoint_le_hi` holds [...]
[...]
Proving
[1/5] asking the model ... reply in 0.0s
      guard  ✓ original statements intact, [...]
      lean   ✓ exit code 0 in 0.89s
      axioms ✓ only standard axioms [...]

VERIFIED 2 theorems (midpoint_ge_lo,
midpoint_le_hi) in 1 iteration (7.1s)
[...]
$ echo $?
0
```

</td>
</tr>
</table>

Both runs work on the same two invariants, proposed by the translation step:

```lean
def midpoint (lo hi : UInt32) : UInt32 :=
  (lo + hi) / 2        -- `lo + (hi - lo) / 2` in the fixed version

theorem midpoint_ge_lo (lo hi : UInt32) (h : lo ≤ hi) : lo ≤ midpoint lo hi := by sorry
theorem midpoint_le_hi (lo hi : UInt32) (h : lo ≤ hi) : midpoint lo hi ≤ hi := by sorry
```

For the buggy version, the first one is false: the sum of two large numbers no longer
fits into 32 bits. Had `u32` been translated to `Nat`, `omega` would have proven the
buggy function correct. The same goes for a translation that quietly repairs the
formula, which is why
[the Lean model is compared with your code](#the-model-has-to-do-what-the-code-does)
first.

> The transcripts are real output, recorded with the bundled replay provider
> (`AUTO_LEAN_MOCK_SCRIPT` set to the matching file in `tests/fixtures/`) so that
> they can be reproduced without an API key; see
> [Try it without an API key](#try-it-without-an-api-key). `[...]` marks text cut
> for width, and long lines are wrapped. With a live model the individual attempts and
> timings differ.

## It finds the wrong percentage

`examples/progress.ts` looks right, and nearly always is:

```ts
/** How much of a task is done, in percent. */
export function progress(done: number, total: number): number {
  if (total === 0) return 100;
  return Math.round((done / total) * 100);
}
```

The bundled proof about it is a Lean model with two theorems: the result is between 0 and
100, and it never falls when more is done. Checking it takes no language model:

```text
$ auto-lean verify examples/progress.proof.lean --source examples/progress.ts
  guard   PASS  no rule is broken
  model   FAIL  does not do what the code does on 17 of 11891 inputs
            progress(23, 40) returns 57, but the model returns 58
            progress(41, 40) returns 102, but the model returns 103
[...]
DIFFERS  examples/progress.proof.lean
The Lean model does not do what the code does, so its theorems say nothing about the
code. Either the model is wrong, or the code does not do what it should.
```

Here it is the code. 23 of 40 is 57.5 %, which should be 58, but JavaScript calculates
`23 / 40 * 100` as 57.49999999999999. The version in `examples/progress_fixed.ts`
multiplies first, `(100 * done) / total`, and the same proof holds for it:

```text
$ auto-lean verify examples/progress.proof.lean --source examples/progress_fixed.ts
  guard   PASS  no rule is broken
  model   PASS  does what `progress` does on 11888 inputs with whole numbers up to [...]
[...]
  ✓ proven: progress_bounds (done total : Int) (h₀ : 0 ≤ done) (h₁ : done ≤ total) : [...]
  ✓ proven: progress_monotone (a b total : Int) (h : 0 < total) (hab : a ≤ b) : [...]

VERIFIED  examples/progress.proof.lean
[...]
```

## With a coding agent

GitHub Copilot, Claude Code, Codex and other agents bring a language model of their own.
They write the Lean file, and `auto-lean verify --source` tells them, and you, whether it
holds. Tell the agent, for example:

> Run `auto-lean guide` and follow it. Prove that nobody can get a negative price from the
> functions in `src/price.ts`, or show me when they do.

The guide explains the steps, what each verdict means, how Python, Rust and JavaScript
translate to Lean, which proof steps work without Mathlib, and what to report. It is also a
skill, so an agent that supports skills finds it by itself once you copy the directory:

```sh
cp -r skills/auto-lean ~/.copilot/skills/     # or .github/skills/, ~/.claude/skills/, ...
```

With `--json`, the report has a `status` (`verified`, `differs`, `refuted`, ...), the inputs
on which code and model disagree, a counterexample for each false theorem, and Lean's open
goals.

The proofs are worth keeping. The same command checks them in CI, where it needs Lean and
the language of your code, but no language model. It fails as soon as somebody changes the
code so that a proof no longer holds:

```sh
auto-lean verify proofs/price.lean --source src/price.ts
```

## Install

Prerequisites (on a fresh Ubuntu, first run
`sudo apt update && sudo apt install curl git build-essential`):

- **Lean 4**, installed with [elan](https://lean-lang.org/install/):

  ```sh
  # Linux and macOS
  curl https://elan.lean-lang.org/elan-init.sh -sSf | sh

  # Windows
  curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
  powershell -ExecutionPolicy Bypass -f elan-init.ps1
  ```

  Then open a new terminal and run `lean --version`. If Linux does not find it, log out and
  in again, or run `. ~/.elan/env`. The first call of `lean` downloads the compiler (about
  1 GB, and more than 3 GB on disk), so let it finish before you use `auto-lean`. The first
  check after that can take half a minute or more, because Lean is loaded from disk for the
  first time. Later ones are quick.
- [**Rust**](https://rustup.rs) 1.85 or newer, to build the tool. On Linux, it needs a C
  compiler.
- To compare a Lean model with your code, the language the code is written in: `rustc`,
  Python 3.8 or newer, or for TypeScript and JavaScript [Node.js](https://nodejs.org) 22.18
  or newer. With Node.js 24.12 or newer, the comparison also notices which parts of the code
  it has not reached.

  Many Linux distributions have older versions of Rust and Node.js in their packages. Rust
  code is started from the temporary directory. If your system does not allow that
  (`noexec`), set `TMPDIR` to another directory.
- For `prove-code` and `solve`, access to a language model: an Anthropic or OpenAI API
  key, a Microsoft Foundry resource, or a local OpenAI-compatible server.

```sh
git clone https://github.com/Ar1anit/auto-lean
cd auto-lean
cargo install --path .          # or: cargo build --release
```

Tested with Lean 4.36.0 and 4.37.1.

## Usage

```sh
# What is there to check?
auto-lean list src

# Let a language model write the Lean version of a function, and prove it
auto-lean prove-code examples/pricing.py
auto-lean prove-code src/price.ts --function discounted  # one of several functions
auto-lean prove-code examples/pricing.py --spec-only     # stop after the Lean spec
auto-lean prove-code examples/pricing.py --no-run        # do not run the Python code
auto-lean prove-code examples/midpoint_fixed.rs --provider openai --model gpt-6.2-sol

# Check a finished proof about code
auto-lean verify examples/progress.proof.lean --source examples/progress_fixed.ts

# Prove the `sorry` in a Lean file
auto-lean solve examples/demo.lean --out demo.proved.lean

# Check the result independently, against the original statements
auto-lean verify demo.proved.lean --spec examples/demo.lean

# Any provider works for `prove-code` and `solve`, e.g. a deployment in Microsoft Foundry
auto-lean solve examples/demo.lean --provider foundry --model claude-opus-5-5
```

Progress goes to stderr and the resulting Lean file to stdout (or to `--out`),
so `auto-lean solve x.lean > proved.lean` works.

### `auto-lean list [path ...] [--all] [--json]`

Lists the functions at the top level of a file that calculate with numbers or dates,
without tests and dependencies. `--all` adds those that cannot be checked as they are, and
says why: one uses a package, for example, or asks for the current time. It is a list of
suggestions, found by looking at the text.

### `auto-lean verify <path> [--source <path>] [--spec <path>] [--no-run] [--json]`

Runs the guard and `lean <path>` and prints both verdicts with Lean's
diagnostics.

- With `--source`, the file is a proof about that code. It has to contain a `def` with the
  name of a function in the code and at least one theorem about it.
  [The model is compared with the code](#the-model-has-to-do-what-the-code-does), the
  theorems are tried on concrete values, and everything has to be proven from standard
  axioms. `--no-run` leaves out the comparison, so the verdict is `NOT COMPARED` at best.
- With `--spec`, the statements of the original file have to be intact, and the proofs may
  rest only on standard axioms.
- `--json` prints the same report for scripts and agents.

### `auto-lean solve <path> [options]`

| Option | Default | |
| --- | --- | --- |
| `--max-iters <N>` | `5` | Proof attempts before giving up |
| `--provider <anthropic\|openai\|foundry\|mock>` | `anthropic` | Model API |
| `--model <name>` | `claude-opus-5-5` / `gpt-6.2-astra` | Model to use; required for `foundry`, where it is the deployment name |
| `--out <path>` | stdout | Where to write the verified file |
| `--no-axiom-audit` | off | Skip the final `#print axioms` check |

### `auto-lean prove-code <path> [--function <name>] [--spec-only] [--no-run] [options]`

Detects the language from the extension (`.py`, `.rs`, `.ts`, `.tsx`, `.js`, `.jsx` and
their variants), generates the Lean model and invariants, validates that spec in Lean,
compares the Lean model with your code, tries the invariants on concrete values, and runs
the `solve` loop on them. Takes the same options as `solve`. `--function` chooses one if a
TypeScript or JavaScript file has several; only that one and what it needs is sent to the
language model. `--spec-only` stops before the proofs. `--no-run` skips the comparison,
which runs the functions of your file; see
[below](#the-model-has-to-do-what-the-code-does).

Global options: `--lean-bin <path>`, `--timeout <secs>` (per Lean run, default
30) and `-v` for unabridged diagnostics. If the very first run exceeds the
timeout, Lean gets up to five minutes to load and the run is repeated.

**Exit status:** `0` verified, `1` not verified, `2` error (missing Lean, missing
credentials, unreadable file, failed model request).

## Environment variables

| Variable | Purpose |
| --- | --- |
| `ANTHROPIC_API_KEY` | Key for `--provider anthropic` (the default) |
| `ANTHROPIC_BASE_URL` | Optional gateway or proxy for the Anthropic API |
| `OPENAI_API_KEY` | Key for `--provider openai`; optional when `OPENAI_BASE_URL` points at a local server |
| `OPENAI_BASE_URL` | Any OpenAI-compatible endpoint, e.g. `http://localhost:11434/v1` (Ollama) or `http://localhost:8000/v1` (vLLM) |
| `FOUNDRY_RESOURCE_ENDPOINT` | For `--provider foundry`: `https://<resource>.services.ai.azure.com`, or just the resource name |
| `FOUNDRY_API_KEY` | The Foundry resource's API key |
| `FOUNDRY_AUTH_TOKEN` | A Microsoft Entra ID token, used instead of the key when set |
| `AUTO_LEAN_LEAN_BIN` | Path to `lean` if it is not on `PATH` |
| `AUTO_LEAN_MOCK_SCRIPT` | Script replayed by `--provider mock` |

```sh
# A local model through Ollama
OPENAI_BASE_URL=http://localhost:11434/v1 \
  auto-lean solve examples/demo.lean --provider openai --model <local-model>
```

Requests to Claude use adaptive thinking at high effort and opt into
server-side refusal fallbacks where the model supports them.

### Microsoft Foundry

`--provider foundry` talks to a deployment in a Microsoft Foundry resource;
`--model` is the deployment name.

```sh
export FOUNDRY_RESOURCE_ENDPOINT=https://<resource>.services.ai.azure.com
export FOUNDRY_API_KEY=<key>

auto-lean prove-code examples/pricing.py --provider foundry --model claude-opus-5-5
auto-lean prove-code examples/pricing.py --provider foundry --model gpt-6.2-astra
```

Foundry serves its catalog through two APIs, and the right one is chosen from
the deployment name: a name containing `claude` goes to the Anthropic Messages
API (`/anthropic/v1/messages`), anything else to the OpenAI-compatible Chat
Completions API (`/openai/v1/chat/completions`). If a deployment's name does not
say what it is, set `AUTO_LEAN_FOUNDRY_API` to `anthropic` or `openai`.

To sign in with Microsoft Entra ID instead of a key (required for the Claude
Mythos models), export a token:

```sh
export FOUNDRY_AUTH_TOKEN=$(az account get-access-token \
  --resource https://ai.azure.com --query accessToken -o tsv)
```

If you already use Anthropic's Foundry SDKs, their variables are picked up too:
`ANTHROPIC_FOUNDRY_RESOURCE` or `ANTHROPIC_FOUNDRY_BASE_URL`, and
`ANTHROPIC_FOUNDRY_API_KEY`.

## How it works

```text
 spec ──▶ model ──▶ guard ──▶ lean ──▶ axiom audit ──▶ VERIFIED
            ▲         │         │           │
            └─────────┴─────────┴───────────┘
             strict correction, or Lean's diagnostics verbatim
```

1. **Generate.** The model returns the complete file with proofs filled in.
2. **Guard.** A cheating answer is sent back with a correction and never
   reaches Lean.
3. **Verify.** `lean` compiles the candidate (30 s timeout). On failure the
   exact diagnostics, goal states included, go back to the model.
4. **Stop** as soon as Lean exits with code 0 for a candidate the guard accepted.

### The anti-cheat guard

Asking a model to make a compiler happy invites it to change the question. The
guard works on a comment-free token stream from a small lexer that mirrors
Lean's own tokenizer, and enforces:

- **Forbidden tokens**: `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`,
  `extern`, plus `sorryAx` and `native_decide`, as whole words outside comments
  and strings.
- **A frozen spec**: every original definition and theorem statement must
  reappear token for token and in order. "Fixing" the function under test or
  adding a hypothesis is rejected.
- **Inert additions**: besides proofs, a candidate may only add helper
  `theorem`s with fresh names between the original declarations. Commands that
  could change what the frozen statements mean are rejected: `instance`,
  `notation`, `macro`, `variable`, `open`, `namespace`, `attribute`, `import`,
  every `#` command, and `set_option` beyond a few harmless options.
- **Two checks on Lean's side**: a leftover `declaration uses sorry` warning is a
  failure, and `#print axioms` must show nothing beyond `propext`,
  `Classical.choice` and `Quot.sound` for every target theorem.

These rules are not hypothetical. Redefining `≤` with an `instance`, swallowing
the error with `#guard_msgs`, cutting the file short with `#exit`, or smuggling
in `variable (h : False)` each make Lean exit with code 0 for a false theorem;
`tests/real_lean.rs` runs every one of them against the real compiler.

### Strict type fidelity

| Source type | Lean 4 type |
| --- | --- |
| Python `int` | `Int` |
| Rust `u8` / `u16` / `u32` / `u64` | `UInt8` / `UInt16` / `UInt32` / `UInt64`, never `Nat` |
| Rust `i8` / `i16` / `i32` / `i64` | `Int8` / `Int16` / `Int32` / `Int64` (or `BitVec`) |
| TypeScript `number` | `Int`, or `Rat` (exact fractions) if it can have decimals |
| TypeScript `Date` | `Int`, the milliseconds since 1970 |
| TypeScript `T \| null`, `T \| undefined`, `x?: T` | `Option T` |
| TypeScript object | a `structure` with the same field names |

The rule is part of the translation prompt and is checked again on the result:
a model whose signature uses `Nat` for a `u32` is sent back before Lean runs.
Files about code are also refused if they contain `import`, `#eval` or anything
else that would execute code while compiling, `IO`, or commands such as `notation`,
`macro` and `instance` that can change what the rest of the file means.

### The model has to do what the code does

Lean proves theorems about the Lean model, not about your file. If the language
model quietly repairs a bug while translating, every theorem can be proven and
your code is still wrong. So before anything is proven, `auto-lean` calls your
function and its Lean model on the same inputs, and the results have to be equal:

1. every call with concrete values in the theorems, and up to 100 other inputs: small
   numbers, the limits of the type, the numbers and strings that occur in your code and what
   is close to them, and random ones;
2. up to 10,000 combinations of small values, because some errors are rare: of all shares
   of up to 100, `progress` above is only wrong for 23 of 40 and 46 of 80;
3. about 600 random inputs with larger numbers and lists of up to 120 elements, others with
   which a percentage lies exactly between two whole numbers, and for TypeScript, where a
   number has no type that would limit it, another 100 with numbers up to 10^15;
4. for TypeScript, up to 1,600 inputs from a search that works like a fuzzer. It changes
   inputs again and again, and goes on from those that reached a part of the code that few
   others have reached. So it also finds the order that was paid between 14 and 30 days ago,
   sent back, and not refunded yet. Then it looks for the exact edges: if the code does
   something else after 14 days, one input has exactly 14 days, and the next one a
   millisecond more. That is where `<` and `≤` differ. From there it goes on to the next
   edge, so in a calendar it gets to the end of many months.

If a part of the code was never reached, the verdict names it, because the model may be wrong
there: "Careful: in `refund`, no input reached `return 0;`". A theorem about a call that gets
there closes the gap. The verdict also says how many inputs were left out because they took
too long.

This is the buggy `midpoint`, translated with the formula of the fixed version
(`tests/fixtures/midpoint_hidden.replay.md`):

```text
$ auto-lean prove-code examples/midpoint_bug.rs --provider mock
[...]
[1/3] asking the model ... reply in 0.0s
      spec   ✓ 2 theorems, type-checks in 0.99s
      model  ✗ the model does not do what the code does on 46 of 100 inputs
               midpoint(1, 0) returns 0, but the model returns 2147483648
               midpoint(2, 0) returns 1, but the model returns 2147483649
[...]
```

The first difference is made as simple as possible: a list of ten orders is reduced to the
one that matters. The differences go back to the language model, which has to try again. A
theorem that does not mention your function is refused as well: it says nothing about your
code.

- **It is a test, not a proof.** A difference that none of the inputs shows goes
  unnoticed. To see how often that happens, 380 small mistakes were built into the models of
  30 finished proofs about a real application, one at a time: `<` for `≤`, 99 for 100, "or"
  for "and". The comparison noticed 360 of them. 19 of the others make no difference, and one
  only matters after the year 2400. The line below `VERIFIED` says how far the comparison
  went, for example: "The theorems are about the Lean model, which returned the same as the
  code on 10800 inputs with whole numbers up to 4,294,967,295 (tested, not proven)."
- **It runs your code**, in a separate process and with time limits. Python code
  is stopped when it tries to write a file, open a connection or start a program.
  JavaScript gets nothing but the language itself: no modules, no network, no files.
  Rust files that contain `unsafe` or `extern`, or use `std::fs`, `std::net`,
  `std::process` or `std::os`, are not run. This prevents accidents, but it is
  not a sandbox: use `--no-run` for code you do not trust.
- **Not everything can be compared.** The function has to be at the top level of the file.
  If something else is in the way, the output says what, and the proofs go on, so read the
  Lean model yourself in that case.
  - *Python and Rust:* the function takes integers, `bool`s or lists of them; it may also
    return tuples, nested lists, `None`, `Option` or `Result`. The file has to work on its
    own, without other files of your project and, for Rust, without other crates.
  - *TypeScript and JavaScript:* it can also take decimals, strings, dates and objects. It is
    cut out of its file together with the constants and helpers it uses, also those from
    other files of the project, so classes and decorators around it do no harm. But it must
    not use a package, a `let` variable, or the current time.
- **Not every input has to be meant.** What `minutesAt('08:30')` does with `x` is not worth a
  model. If the Lean file defines `minutesAt.precondition`, only inputs that meet it are
  compared, more of them are tried, and the verdict shows the condition.
- **The time zone can matter.** Your code runs in UTC. A second run in New York shows whether
  a result depends on the time zone; then the verdict says that, too.
- **Inputs on which your code fails**, with an exception, a panic, a timeout, or in
  JavaScript with `NaN` or `Infinity`, are reported but do not count as a difference: a
  Lean function always returns something.
- **Rounding is a difference**, as in `progress` above. In Python, `int(x / 2)` goes through
  a `float`, which is not exact for large numbers. JavaScript cannot tell all whole numbers
  above 2^53 apart; differences that appear only there are reported, but do not count.
  If the code has to stay as it is, the rounding can be modelled as well:
  `auto-lean guide rounding` prints a Lean definition of what JavaScript keeps of a result,
  with a proof of how little that can be off.

### The theorems have to survive a trial

A proof attempt for a false theorem is a waste of time, and does not tell what is wrong. So
every theorem is tried on up to 10,000 combinations of values first. If it is false for one of
them, the smallest is shown together with what the theorem would say there: "for example with
lo = 2147483648, hi = 2147483648 (then it says 2147483648 ≤ 0)". If no value fulfils the
hypotheses, there is a warning, even for a theorem that is proven, because contradictory
ones make every theorem true.

## Try it without an API key

`--provider mock` replays scripted model replies, so the whole pipeline,
including the real Lean runs, works offline:

```sh
export AUTO_LEAN_MOCK_SCRIPT=tests/fixtures/demo.replay.md
auto-lean solve examples/demo.lean --provider mock
```

The replayed model first cheats, then makes a real mistake, then gets it right
(the verified Lean file follows on stdout):

```text
lean   Lean 4.36.0
model  mock · replaying tests/fixtures/demo.replay.md
input  examples/demo.lean
[1/5] asking the model ... reply in 0.0s
      guard  ✗ 1 violation; Lean was not run
               25:2: forbidden token `sorry`: every proof must be complete
[2/5] asking the model ... reply in 0.0s
      guard  ✓ original statements intact, no forbidden tokens
      lean   ✗ 1 error in 0.31s
               32:17 unsolved goals
                 case cons
                 α : Type
                 ys : List α
                 x : α
                 xs : List α
                 ih : myRev (myAppend xs ys) = myAppend (myRev ys) (myRev xs)
                 ⊢ myAppend (myAppend (myRev ys) (myRev xs)) [x] = myAppend (myRev ys) (myAppend (myRev xs) [x])
[3/5] asking the model ... reply in 0.0s
      guard  ✓ original statements intact, no forbidden tokens
      lean   ✓ exit code 0 in 0.27s
      axioms ✓ only standard axioms (propext)

VERIFIED theorem `myRev_myRev` in 3 iterations (1.6s)
```

The other fixtures replay `prove-code` the same way: `pricing.replay.md`,
`midpoint_fixed.replay.md`, `midpoint_bug.replay.md` and, also for
`examples/midpoint_bug.rs`, `midpoint_hidden.replay.md`, in which the language
model first hides the bug in two different ways. `verify` never needs a language model.

## Limits worth knowing

- **It checks calculations, not whole programs.** What a function gets from a database, a
  clock or another service is outside of the proof, and so is whether it is called with the
  right values.
- **`NOT VERIFIED` is only a disproof if it names values** for which a theorem is false.
  Otherwise it means that no proof was found in the allowed attempts: a reason to raise
  `--max-iters` or read the spec.
- **The theorems are proposals.** A verified theorem is only as meaningful as
  its statement, so read them (`--spec-only`). Every one has to
  mention your function, but it can still be trivial, or have a hypothesis that
  leaves out the inputs with the bug.
- **The Lean model is tested against your code, not proven equal to it.** See
  [above](#the-model-has-to-do-what-the-code-does) for what the test
  covers.
- **Rust arithmetic is modelled as wrapping**, as in release builds, and the
  comparison compiles your code the same way. Where a property fails because of
  wraparound, a debug build would panic instead.
- **Core library only.** Candidates cannot add imports, and Mathlib tactics such
  as `linarith` or `ring` are not available.
- **Lean runs code while compiling.** The guard rejects `#eval`-style commands
  in model output and in proofs about code before Lean sees them, but other input files are
  compiled as they are. `prove-code` and `verify --source` also run your function, unless you
  pass `--no-run`.
- **The guard is a syntactic check plus an axiom audit**, not a proof that a
  model cannot cheat. For adversarial settings, add an independent checker.

## Development

```sh
cargo test                            # more than 250 tests
AUTO_LEAN_REQUIRE_LEAN=1 cargo test   # fail, rather than skip, without Lean
```

The unit tests need neither Lean nor a network: the model is a `MockProvider`
and Lean a scripted stand-in. Some of them compile and run small Rust programs,
or Python and TypeScript ones if Python and Node.js are installed. `tests/real_lean.rs` and
`tests/cli.rs` run the same scenarios against the real `lean` binary and skip themselves if
it is not installed. They also check everything the guide for agents says about Lean and
JavaScript.

`tests/lexer_corpus.rs` (ignored by default) checks the guard's lexer against
the compiler itself: it removes everything the lexer calls a comment from each
file of a corpus and expects Lean to accept the result. Over 1,230 files of the
Lean 4.36.0 library, none disagreed.

```sh
AUTO_LEAN_LEXER_CORPUS="$(lean --print-prefix)/src/lean" \
  cargo test --test lexer_corpus -- --ignored --nocapture
```

```text
src/
├── main.rs              CLI: list, prove-code, verify, guide, solve
├── lib.rs
├── lean/
│   ├── runner.rs        async `lean` subprocess with timeout
│   ├── guard.rs         anti-cheat guard and axiom audit
│   └── parser.rs        diagnostic and goal-state parser
├── agent/
│   ├── mod.rs           generate → guard → verify → repair loop
│   ├── llm.rs           LlmProvider: Anthropic, OpenAI-compatible, Foundry, Mock
│   └── prompts.rs       system and repair prompts
└── translator/
    ├── mod.rs           source code → Lean spec, validation, hand-off
    ├── check.rs         the verdict on a finished proof about code (`verify --source`)
    ├── compare/         runs your code and its Lean model on the same inputs, and tries
    │                    theorems on concrete values
    ├── list.rs          finds the functions that calculate something
    ├── typescript.rs    cuts functions out of TypeScript and JavaScript files
    ├── imports.rs       gets what they need from other files of the project
    └── prompts.rs       translation prompt and the type-fidelity rule
skills/auto-lean/        what `auto-lean guide` prints, also usable as an agent skill
examples/                demo.lean, pricing.py, midpoint_*.rs, progress*.ts
tests/                   real-Lean and CLI tests, replay fixtures
```
