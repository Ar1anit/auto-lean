// Runs functions of a TypeScript or JavaScript file on given inputs and reports what
// they return.
//
// Usage: node harness.cjs SOURCE CASES START [paths | unreached]
//
// Each line of CASES is a call: a JSON array with a function name and its arguments. For
// every call from line START on, one line is printed:
//
//     @auto-lean INDEX MICROSECONDS OUTCOME TEXT
//
// where OUTCOME is `value`, `odd` (a result such as NaN), `fail` (an exception), `limit`
// (out of stack), `skip` (the result cannot be compared), `lacks` (the function reads a
// field that the object it was given does not have) or `needs` (it uses something that is
// not defined, such as an import).
//
// With `paths`, MICROSECONDS is followed by `/PATH` for calls that execute something that none
// of those before them did, and for some others. PATH is the same number for calls that
// execute the same parts of the code, in every run. With `unreached`, the results are not
// printed, but each part of the code that none of the calls has executed:
//
//     @auto-lean unreached TEXT
'use strict';

const { readFileSync, writeSync } = require('node:fs');
const { stripTypeScriptTypes } = require('node:module');
const { createContext, runInContext } = require('node:vm');

const FILE = 'source.ts';

// The code runs in a context that has nothing but the language itself: no files, no
// network, no `process`. What depends on more than the inputs is blocked, too.
function prepare() {
  const MAX_TEXT = 10_000;
  const MAX_ITEMS = 1000;
  const { parse } = JSON;
  const RealDate = Date;
  const refuse = (what) => {
    throw new Error(`it depends on ${what}`);
  };
  globalThis.Date = class Date extends RealDate {
    constructor(...parts) {
      if (parts.length === 0) refuse('the current time');
      super(...parts);
    }
    static now() {
      return refuse('the current time');
    }
  };
  Math.random = () => refuse('random numbers');
  globalThis.console = new Proxy({}, { get: () => () => undefined });

  class Odd {
    constructor(what) {
      this.what = what;
    }
  }
  class Unsupported {
    constructor(what) {
      this.what = what;
    }
  }
  class Lacks {
    constructor(what) {
      this.what = what;
    }
  }

  // The code can catch the exception for something that is not defined, and return a result
  // that it never has where it belongs. So this is noted.
  let missing;
  const watch = (names) => {
    for (const name of names.filter((name) => !(name in globalThis))) {
      Object.defineProperty(globalThis, name, {
        configurable: true,
        get() {
          missing ??= name;
          throw new ReferenceError(`${name} is not defined`);
        },
        set(value) {
          Object.defineProperty(globalThis, name, { value, writable: true, configurable: true });
        },
      });
    }
  };

  // The same text the Lean side prints for the corresponding value.
  const text = (value) => {
    if (value === null || value === undefined) return 'none';
    switch (typeof value) {
      case 'boolean':
      case 'bigint':
        return String(value);
      case 'number':
        if (!Number.isFinite(value)) throw new Odd(String(value));
        return Number.isInteger(value) ? String(BigInt(value)) : String(value);
      case 'string':
        return `"${value.replace(/["\\]/g, '\\$&').replace(/\n/g, '\\n')}"`;
    }
    if (value instanceof RealDate) {
      const time = value.getTime();
      if (Number.isNaN(time)) throw new Odd('Invalid Date');
      return String(time);
    }
    if (Array.isArray(value)) {
      if (value.length > MAX_ITEMS) throw new Unsupported('a very long result');
      return `[${Array.from(value, text).join(', ')}]`;
    }
    if (typeof value === 'object' && [null, Object.prototype].includes(Object.getPrototypeOf(value))) {
      const fields = Object.keys(value).sort().map((key) => [key, text(value[key])]);
      const present = fields.filter(([, content]) => content !== 'none');
      return `{${present.map(([key, content]) => `${key}: ${content}`).join(', ')}}`;
    }
    const kind = typeof value === 'object' ? value.constructor?.name : typeof value;
    throw new Unsupported(`a result of type \`${kind}\``);
  };

  const describe = (error) => {
    if (error === null || typeof error !== 'object') return `${typeof error}: ${String(error)}`;
    return `${error.name}: ${error.message}`;
  };

  const known = {
    get(target, key, receiver) {
      if (typeof key === 'string' && !(key in target)) throw new Lacks(key);
      return Reflect.get(target, key, receiver);
    },
  };
  const revive = (value) => {
    if (value === null || typeof value !== 'object') return value;
    if (Array.isArray(value)) return value.map(revive);
    if ('$date' in value) return new Date(value.$date);
    if ('$undefined' in value) return undefined;
    for (const key of Object.keys(value)) value[key] = revive(value[key]);
    return new Proxy(value, known);
  };
  const read = (line) => parse(line).map(revive);

  const call = (target, parameters) => {
    missing = undefined;
    const answer = attempt(target, parameters);
    return missing === undefined ? answer : ['needs', missing];
  };
  const attempt = (target, parameters) => {
    try {
      const result = text(target(...parameters));
      return result.length > MAX_TEXT ? ['skip', 'a very long result'] : ['value', result];
    } catch (error) {
      if (error instanceof Odd) return ['odd', error.what];
      if (error instanceof Unsupported) return ['skip', error.what];
      if (error instanceof Lacks) return ['lacks', error.what];
      const message = describe(error);
      return [message.includes('call stack size exceeded') ? 'limit' : 'fail', message];
    }
  };
  /** A number, a date, or something with a length, changed by this much. */
  const moved = (value, kind, by) => {
    if (kind === 'int') return value + by;
    if (kind === 'decimal') return (Math.round(value * 1e9) + by) / 1e9;
    if (kind === 'date') return new Date(value.getTime() + by);
    const items = [...value];
    const last = items.at(-1) ?? 'a';
    items.length = Math.min(items.length, Math.max(0, items.length + by));
    while (by-- > 0) items.push(last);
    return kind === 'text' ? items.join('') : items;
  };
  return { call, describe, moved, read, watch };
}

/** Which parts of the code are executed. It has to begin before the code is loaded. */
function coverage() {
  const { Session } = require('node:inspector');
  const session = new Session();
  session.connect();
  const ask = (method, parameters) => {
    let answer;
    session.post(method, parameters, (error, result) => {
      if (error) throw new Error(error.message);
      answer = result;
    });
    return answer;
  };
  ask('Profiler.enable');
  ask('Profiler.startPreciseCoverage', { callCount: true, detailed: true });
  // The parts of functions in the file that were executed since the last time, and those that
  // were not, the outer ones first.
  const parts = () => {
    const { result } = ask('Profiler.takePreciseCoverage');
    const found = result.filter(({ url }) => url === FILE).flatMap((script) => script.functions);
    const functions = found.filter((one) => one.functionName !== '' || one.ranges[0].startOffset > 0);
    const ranges = functions.flatMap((one) => one.ranges);
    return ranges.sort((a, b) => a.startOffset - b.startOffset || b.endOffset - a.endOffset);
  };
  const reached = new Set();

  return {
    /** Whether something was executed that never was before. */
    isNew() {
      const executed = new Map();
      for (const { startOffset, endOffset, count } of parts()) {
        for (let at = startOffset; at < endOffset; at += 1) executed.set(at, count > 0);
      }
      const before = reached.size;
      for (const [at, was] of executed) if (was) reached.add(at);
      return reached.size > before;
    },
    path() {
      let hash = 0x811c9dc5;
      const add = (number) => {
        hash = Math.imul(hash ^ number, 0x01000193) >>> 0;
      };
      for (const { startOffset, endOffset, count } of parts()) {
        [startOffset, endOffset, Number(count > 0)].forEach(add);
      }
      return hash;
    },
    unreached(code) {
      const found = [];
      let end = 0;
      for (const { startOffset, endOffset, count } of parts()) {
        // What is within a part that was not reached was not reached either.
        if (count > 0 || startOffset < end) continue;
        end = endOffset;
        found.push(code.slice(startOffset, endOffset));
      }
      return found;
    },
  };
}

function main([source, cases, start, mode]) {
  const context = createContext({}, { codeGeneration: { strings: false, wasm: false } });
  const inside = runInContext(`(${prepare})()`, context);
  let covered;
  try {
    covered = mode && coverage();
  } catch (error) {
    // Edges are found without it, too.
    if (mode !== 'edges') throw error;
  }
  let code;
  try {
    code = readFileSync(source, 'utf8');
    let script;
    try {
      script = stripTypeScriptTypes(code);
    } catch (error) {
      // Some versions can also convert what is more than a type, such as a `namespace`.
      if (!String(error.message).includes('strip-only')) throw error;
      try {
        script = stripTypeScriptTypes(code, { mode: 'transform' });
      } catch {
        throw error;
      }
      code = script;
    }
    inside.watch([...new Set(script.match(/[\p{ID_Start}$_][\p{ID_Continue}$]*/gu))]);
    runInContext(script, context, { filename: FILE });
  } catch (error) {
    writeSync(2, `${inside.describe(error)}\n`);
    process.exit(1);
  }
  writeSync(1, '@auto-lean ready\n');

  const functions = new Map();
  const calls = readFileSync(cases, 'utf8').split('\n');
  const run = (index) => {
    const [name, ...parameters] = inside.read(calls[index]);
    if (!functions.has(name)) functions.set(name, runInContext(name, context));
    const started = performance.now();
    const [outcome, detail] = inside.call(functions.get(name), parameters);
    const micros = Math.round((performance.now() - started) * 1000);
    const line = detail.replace(/[\r\n]+/g, ' ');
    const text = outcome === 'value' ? line : line.slice(0, 1000);
    return (path) => `@auto-lean ${index} ${micros}${path} ${outcome} ${text}\n`;
  };
  const all = Array.from(calls.keys()).slice(Number(start));
  if (mode === undefined) {
    for (const index of all) writeSync(1, run(index)(''));
  } else if (mode === 'paths') {
    // To look at what was executed takes much longer than a call, so many calls are looked at
    // together at first.
    const TOGETHER = 64;
    for (let first = 0; first < all.length; first += TOGETHER) {
      const group = all.slice(first, first + TOGETHER);
      const lines = group.map(run);
      const paths = group.map(() => '');
      if (covered.isNew()) {
        group.forEach((index, at) => {
          run(index);
          paths[at] = `/${covered.path()}`;
        });
      }
      writeSync(1, lines.map((line, at) => line(paths[at])).join(''));
    }
  } else if (mode === 'edges') {
    // Each line has a call and one of the numbers in it. If the function does something else
    // once this number is large or small enough, the exact place is found by halving. The
    // search goes on from there: a calendar has two such places in every year.
    const LONGEST_CALL = 10;
    const LONGEST_SEARCH = 2_000_000;
    const MOST_FOUND = 20;
    const began = process.cpuUsage();
    const next = (search) => {
      const { index, line, place, kind, sign, most, path } = search;
      const at = (distance) => {
        const [name, ...parameters] = inside.read(line);
        if (!functions.has(name)) functions.set(name, runInContext(name, context));
        const last = place.at(-1);
        const holder = place.slice(0, -1).reduce((value, key) => value[key], parameters);
        holder[last] = inside.moved(holder[last], kind, sign * distance);
        const started = performance.now();
        const outcome = inside.call(functions.get(name), parameters).join(' ');
        search.isTooSlow ||= performance.now() - started > LONGEST_CALL;
        return path ? covered.path() : outcome;
      };
      const { from } = search;
      at(from);
      const base = at(from);
      let same = from;
      let step = 1;
      while (from + step <= most && !search.isTooSlow && at(from + step) === base) {
        same = from + step;
        step *= 4;
      }
      let other = from + step;
      if (other > most || search.isTooSlow) return false;
      while (other - same > 1) {
        const middle = Math.floor((same + other) / 2);
        if (at(middle) === base) same = middle;
        else other = middle;
      }
      writeSync(1, `@auto-lean ${index} ${same} ${other}\n`);
      search.from = other;
      // If every number has its own result, there is nothing to look for.
      return other - from > 1;
    };
    let searches = all.map((index) => {
      const [line, search] = calls[index].split('\t');
      return { ...JSON.parse(search), index, line, from: 0, isTooSlow: false };
    });
    // Its own time, so that it finds as much on a busy computer.
    const hasTime = () => process.cpuUsage(began).user < LONGEST_SEARCH;
    for (let found = 0; found < MOST_FOUND && hasTime(); found += 1) {
      searches = searches.filter((search) => hasTime() && next(search));
    }
    writeSync(1, '@auto-lean done\n');
  } else {
    all.forEach(run);
    for (const part of covered.unreached(code)) {
      writeSync(1, `@auto-lean unreached ${part.replace(/\s+/g, ' ').trim()}\n`);
    }
    writeSync(1, '@auto-lean done\n');
  }
}

main(process.argv.slice(2));
