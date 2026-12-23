---
name: auto-lean
description: Prove that a calculation in Python, Rust, TypeScript or JavaScript is right for every input, or find an input for which it is not. Use it when asked to prove, verify or formally check code, or to look for edge cases in functions about money, quotas, percentages, rounding, limits, scores or deadlines.
---

# Proving code with auto-lean

You write a Lean 4 file: a model of the function, theorems about it, and their proofs.
`auto-lean verify` is the judge. It runs the real code and your model on thousands of
inputs, also right at the edges where the code begins to do something else, tries your
theorems on concrete values, and has Lean check the proofs. It needs no API key. Only its
verdict counts, never your own impression.

## Steps

1. **Pick a function** that calculates its result from its parameters alone and stands at
   the top level of its file; `auto-lean list src` shows the ones it finds. It does not
   have to be exported. From TypeScript files it is cut out together with everything it
   uses, also from other files of the project, so decorators and classes around it do no
   harm. Only packages, variables that change and the current time cannot come along. If the
   calculation sits inside a method, suggest to move it into a function of its own; do not
   change the user's code without asking. You can also prove a copy of the lines in a file
   of your own, but then tell the user that nobody notices when the original changes.
   Look at the callers, too: what do they pass, and what do they expect?
2. **Write the model and the theorems**, each with `sorry` as its proof, for example in
   `proofs/discounted.lean`. The model has the name and the parameters of the function.
3. **Run** `auto-lean verify proofs/discounted.lean --source src/price.ts --json`. That
   takes about five seconds for one function, and longer for several.
4. **Act on `status`** and run it again, until it is `verified` or you have found a bug.
5. **Report** to the user; see below.

| `status` | What to do |
|---|---|
| `rejected` | The file breaks a rule. `problems` says which. |
| `differs` | `model.different` has inputs on which the code and your model disagree, the simplest one first. If you misread the code, correct the model. If the code is what is wrong, you have found a bug: report it. Typical are a few differences in thousands of inputs, because the code rounds too early; see "When the code rounds". |
| `refuted` | A theorem is false; its `counterexample` has values that show it. Either the code has a bug, which you report, or you expected something the code does not promise. Then correct the theorem and tell the user. |
| `failed` | Lean does not accept a proof. `lean.diagnostics` has the open goals. |
| `incomplete` | The model and the theorems hold up so far. Now replace each `sorry`. |
| `not_compared` | The proofs are fine, but the code was not run, so nothing shows that the model does what it does. `model.not_compared` says why. |
| `verified` | Everything is proven, and no difference was found. Read `summary` before you rely on it: whatever is left open there starts with "Careful". |

Never make a problem disappear by weakening a theorem, adding a hypothesis or adjusting the
model to what the code should do. That hides the bug you are looking for. Once a bug is
reported, prove what the code really does (`f 2 1 = 3`), or prove a corrected version of the
function in a file of your own.

Also in the report:

- `model.compared`: on how many inputs, and up to which number. Its `notes` tell where the
  code throws, returns `NaN` or is no longer exact. Can a caller get there?
- `no input reached ...` in these notes names a part of the code that never ran, so your model
  may be wrong there. Add a theorem about a call that gets there, such as `fee 0 (-1) = 5`: the
  code is run with the values in it, too. If nothing can get there, say so.
- `inputs left out because they took too long`: Lean calculates exactly, so `2 ^ n` or a
  recursion over `n` never ends for a large `n`. Let the model settle such cases first, as in
  `if 10 ≤ n then 60000 else 100 * 2 ^ n.toNat` for `Math.min(100 * 2 ** n, 60000)`.
- If the result depends on the time zone, the model was only compared in UTC. Find out where
  the code runs.
- `model.not_in_source`: definitions that were compared with nothing. That is fine for a
  helper. If your model is among them, its name is not the one in the code.
- `about` lists the functions a theorem is about. If it is empty, the theorem says nothing
  about the code.
- `tried` tells on how many values a theorem was tried. If it is missing for one without a
  proof, its form cannot be tried.
- `warning`: the hypotheses of a theorem may never hold. Contradictory ones make every theorem
  true. If no value fulfilled them, correct them. If they could not be tried, give every
  variable a type, in front of the colon or as in `∀ x : Int, 0 < x → ...`. If that does not
  help, show with an `example` that they can hold.

## An example

```ts
export function discounted(cents: number, percent: number): number {
  return cents - Math.round((cents * percent) / 100);
}
```

```lean
/-- `discounted` in `src/price.ts`. -/
def discounted (cents percent : Int) : Int :=
  cents - (2 * (cents * percent) + 100) / 200

/-- A discount never makes a price negative, and never raises it. -/
theorem discounted_bounds (cents percent : Int)
    (h₀ : 0 ≤ cents) (h₁ : 0 ≤ percent) (h₂ : percent ≤ 100) :
    0 ≤ discounted cents percent ∧ discounted cents percent ≤ cents := by
  have low : 0 ≤ cents * percent := Int.mul_nonneg h₀ h₁
  have high : cents * percent ≤ cents * 100 := Int.mul_le_mul_of_nonneg_left h₂ h₀
  unfold discounted
  omega
```

## Theorems worth proving

- Ask what would upset a user or an accountant: a negative balance, more given back than was
  paid, parts that do not add up to the whole, a limit that lets one too many through, 101 %.
- Say what the documentation, the name or a comment promises, including the exact boundary.
- Think of several calls in a row, such as three partial refunds of one payment.
- A theorem that repeats the definition is worth nothing. Ask yourself which mistake in the
  code would break it.
- State it for all values. Add a hypothesis only for what every caller guarantees.
- Put every variable and hypothesis in front of the colon, `(x : Int) (h : 0 ≤ x) : ...`, and
  avoid `∃` where an equation will do. Only then can the theorem be tried on values.
- If the result can be missing, `(r : Int) (h : f x = some r) : 0 ≤ r` speaks about every
  result there is, whereas `0 ≤ (f x).getD 0` is also true if there is none.

## Types

| Code | Model |
|---|---|
| Python `int` | `Int` |
| Rust `u8` ... `u64`, `usize`, `i8` ... `i64`, `isize` | `UInt8` ... `UInt64`, `USize`, `Int8` ... `Int64`, `ISize` |
| TypeScript `number`, always whole | `Int` |
| TypeScript `number` with decimals | `Rat` |
| `bool`, `boolean` | `Bool` |
| TypeScript `string`, or a union of strings such as `'day' \| 'week'` | `String` |
| TypeScript `Date` | `Int`, in milliseconds since 1970 |
| TypeScript `T \| null`, `T \| undefined`, `x?: T` | `Option T` |
| lists and arrays | `List T` |
| TypeScript object | a `structure` with the same field names, one field on each line |
| a result that can be an exception | `Option T`, with `none` for the exception |

Results can also be tuples. Do not use `Nat` for a number in the code: it cannot be negative.
Lean's own lengths and positions in lists are of type `Nat`; `(xs.length : Int)` turns them
into an `Int`. If a name is also a word of Lean, such as `end` or `from`, write `«end»`.

## From JavaScript to Lean

Each of these functions does what its Lean version below does:

```ts
const floor = (a: number, b: number) => (b > 0 ? Math.floor(a / b) : 0);
const ceil = (a: number, b: number) => (b > 0 ? Math.ceil(a / b) : 0);
const round = (a: number, b: number) => (b > 0 ? Math.round(a / b) : 0);
const trunc = (a: number, b: number) => (b > 0 ? Math.trunc(a / b) : 0);
const remainder = (a: number, b: number) => (b > 0 ? a % b : 0);
const distance = (a: number, b: number) => Math.abs(a - b);
const orElse = (a: number, b: number) => a || b;
const orDefault = (a: number | null, b: number) => a ?? b;
const roundDecimal = (x: number) => Math.round(x);
const total = (xs: number[]) => xs.reduce((sum, x) => sum + x, 0);
const at = (xs: number[], i: number) => (i >= 0 ? (xs[i] ?? 0) : 0);
const above = (xs: number[], limit: number) => xs.filter((x) => x > limit).length;
const ascending = (xs: number[]) => [...xs].sort((a, b) => a - b);
const highest = (xs: number[], n: number) => (n > 0 ? xs.slice(-n) : []);
const lengthOf = (text: string) => text.length; // an emoji counts twice
const strict = (a: number) => {
  if (a < 0) throw new Error('negative');
  return 2 * a;
};
```

```lean
def floor (a b : Int) : Int := if b > 0 then a / b else 0
def ceil (a b : Int) : Int := if b > 0 then (a + b - 1) / b else 0
def round (a b : Int) : Int := if b > 0 then (2 * a + b) / (2 * b) else 0
def trunc (a b : Int) : Int := if b > 0 then a.tdiv b else 0
def remainder (a b : Int) : Int := if b > 0 then a.tmod b else 0
def distance (a b : Int) : Int := max (a - b) (b - a)
def orElse (a b : Int) : Int := if a = 0 then b else a
def orDefault (a : Option Int) (b : Int) : Int := a.getD b
def roundDecimal (x : Rat) : Int := (x + 1 / 2).floor
def total (xs : List Int) : Int := xs.sum
def «at» (xs : List Int) (i : Int) : Int := if i ≥ 0 then (xs[i.toNat]?).getD 0 else 0
def above (xs : List Int) (limit : Int) : Int := (xs.filter (· > limit)).length
def ascending (xs : List Int) : List Int := xs.mergeSort
def highest (xs : List Int) (n : Int) : List Int :=
  if n > 0 then xs.drop (xs.length - n.toNat) else []
def lengthOf (text : String) : Int :=
  (text.toList.map fun c => if c.toNat < 65536 then 1 else 2).sum
def strict (a : Int) : Option Int := if a < 0 then none else some (2 * a)
```

- Prefer whole numbers to `Rat` where you can: their proofs are much easier.
- For a divisor that can be negative, use `Int.fdiv a b` instead of `a / b`.
- `0 / 0` is `NaN` and `1 / 0` is `Infinity`. The report mentions such inputs in `notes`, but
  they are not differences. Tell the user if a caller can get there.
- Python: `a // b` is `Int.fdiv a b` and `a % b` is `Int.fmod a b`. Rust: `+`, `-` and `*` wrap
  around, as they do in Lean's fixed-width types.

## When the code is only meant for some inputs

```ts
/** The minutes since midnight at a time such as `08:30`. */
export const minutesAt = (time: string) => {
  const [hours, minutes] = time.split(':').map(Number);
  return hours * 60 + minutes;
};
```

What this does with `" 8:+30"` or `x` is not worth a model. So let `f.precondition` say what
`f` is meant for. It has the parameters of the model and returns `Bool`:

```lean
/-- The digits of a time such as `08:30`. -/
def digits (time : String) : Option (List Nat) :=
  match time.toList with
  | [a, b, ':', c, d] =>
    if [a, b, c, d].all Char.isDigit then some ([a, b, c, d].map fun c => c.toNat - 48) else none
  | _ => none

def minutesAt (time : String) : Int :=
  match digits time with
  | some [a, b, c, d] => (10 * a + b) * 60 + (10 * c + d)
  | _ => 0

def minutesAt.precondition (time : String) : Bool := (digits time).isSome
```

Then only such inputs are compared. Look for the place that makes sure of it, a validation for
example, and name both in your report. This is not a way to get rid of a difference: if a
caller can pass such an input, the difference is what you are looking for.

## When the code rounds

JavaScript is exact for whole numbers up to 2^53, about 9 quadrillion, and for
`Math.round(a / b)` up to 2^52. Decimals are rounded after every step:
`Math.round((23 / 40) * 100)` is 57, although 57.5 rounds to 58. An exact model shows this as
`differs`. Then report it, with the fix if there is one; `Math.round((100 * 23) / 40)` is right.

If the code has to stay as it is, or you want to know how wrong it can get, model the rounding
as well: `auto-lean guide rounding` prints a definition of what JavaScript keeps of a result,
the fact that one rounding changes a number by less than one part in 2^52, and an example.
Such a model does exactly what the code does, so its theorems hold in spite of all rounding.

## Proofs without Mathlib

There are no imports, only Lean's core library.

```lean
-- Sums, differences, constant factors, max, min and `if` on whole numbers: `omega`
example (limit used : Int) : 0 ≤ (if limit = -1 then 0 else max 0 (limit - used)) := by omega

-- Products of variables: state what matters about them first, then `omega`
example (a b c : Int) (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b :=
  Int.mul_le_mul_of_nonneg_left h hc
-- Equations between products: `grind`
example (a b c : Int) : 2 * (a * b) + a * c = a * (2 * b + c) := by grind

-- Division by a variable
example (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := Int.ediv_nonneg ha (by omega)
example (a b c : Int) (hb : 0 < b) (h : a < c * b) : a / b < c := Int.ediv_lt_of_lt_mul hb h
example (a b c : Int) (hc : 0 < c) (h : a ≤ b) : a / c ≤ b / c := Int.ediv_le_ediv hc h
example (a b : Int) (hb : 0 ≤ b) : a.fdiv b = a / b := Int.fdiv_eq_ediv_of_nonneg a hb
-- These three say everything about it; products such as `b * (a / b)` count as one variable
example (a b : Int) : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
example (a b : Int) (hb : 0 < b) : 0 ≤ a % b := Int.emod_nonneg a (by omega)
example (a b : Int) (hb : 0 < b) : a % b < b := Int.emod_lt_of_pos a hb

-- Fractions: `grind` for sums, one of these two facts for each division
example (a b c : Rat) (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  have := Rat.lt_div_iff (a := c) (b := a) hb
  grind
example (a b c : Rat) (hb : 0 < b) (h : c * b ≤ a) : c ≤ a / b := by
  have := Rat.div_lt_iff (a := a) (c := c) hb
  grind
example (a b : Int) (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by exact_mod_cast h
-- With numbers such as 200, that fails
example (a : Int) (h : a < 200) : (a : Rat) < 200 := Rat.intCast_lt_intCast.mpr h
example : (0 : Rat) ≤ 1 / 3 := by decide +kernel

-- Rounding
example (x : Rat) (n : Int) : n ≤ x.floor ↔ (n : Rat) ≤ x := Rat.le_floor_iff
example (x : Rat) (n : Int) : x.floor < n ↔ x < (n : Rat) := Rat.floor_lt_iff
example (x y : Rat) (h : x ≤ y) : x.floor ≤ y.floor := Rat.floor_monotone h
example (x : Rat) (n : Int) : x.ceil ≤ n ↔ x ≤ (n : Rat) := Rat.ceil_le_iff

-- Lists: `induction`; "in ascending order" is `xs.Pairwise (· ≤ ·)`
example (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := h x (by simp)
    have rest := ih fun y hy => h y (by simp [hy])
    simp only [List.sum_cons]
    omega
```

- Unfold the model with `unfold f` or `simp only [f]`, and take an `if` or a `match` apart with
  `split`. `simp_all` and `grind` are good first attempts for everything else.
- `omega` can run out of time on several nested `max`, `min` and `if`. Then prove a fact about
  each part in a helper theorem, and give it only those facts.
- To look for a lemma, write a scratch file with `example ... := by exact?` or
  `open Int in #check mul_ediv_add_emod`, and run `lean scratch.lean` on it.

## Not allowed

`sorry` in a finished proof, `axiom`, `native_decide`, `unsafe`, `partial`, `import`,
`instance`, `attribute`, `variable`, `notation`, `macro`, `#eval` and other `#` commands, `IO`,
`s!"..."`, and `set_option` except for `maxHeartbeats` and `maxRecDepth`. Helper definitions
and helper theorems are fine.

## What to report

- What is proven, in the user's language and without Lean: "Nobody ever gets back more tax
  than was paid, for every amount."
- The hypotheses, because outside of them nothing is proven.
- That the proof is about the model, and that the model was *tested* against the code on so
  many inputs with numbers up to so much. That is strong evidence, but not a proof.
- Every bug with real numbers: what goes in, what comes out, what should come out, and how
  likely it is in practice. Run the real code on them before you report it.
- Everything in `summary` that starts with "Careful".
- What you could not check, and why.

The Lean file is worth keeping. The same command shows in CI, without a language model,
whether the code still does what was proven.
