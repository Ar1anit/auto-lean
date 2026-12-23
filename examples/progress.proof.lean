/-!
# A proof about `progress` in `progress_fixed.ts`

    auto-lean verify examples/progress.proof.lean --source examples/progress_fixed.ts

checks this file and compares the model with the code. No language model is needed for
that, so it can also run in CI: if somebody changes the code, it fails.
-/

/-- `Math.round(x)` is `(x + 1 / 2).floor`, because JavaScript rounds halves up. -/
def progress (done total : Int) : Int :=
  if total = 0 then 100
  else ((100 * done : Int) / (total : Rat) + 1 / 2).floor

/-- Whoever has done something between nothing and everything sees 0 to 100 percent. -/
theorem progress_bounds (done total : Int) (h₀ : 0 ≤ done) (h₁ : done ≤ total) :
    0 ≤ progress done total ∧ progress done total ≤ 100 := by
  unfold progress
  split
  · decide
  · have pos : (0 : Rat) < total := by exact_mod_cast (by omega : 0 < total)
    have low : (0 : Rat) ≤ (100 * done : Int) := by exact_mod_cast (by omega : 0 ≤ 100 * done)
    have high : ((100 * done : Int) : Rat) ≤ 100 * total := by
      exact_mod_cast (by omega : 100 * done ≤ 100 * total)
    have not_low := Rat.div_lt_iff (a := (100 * done : Int)) (c := 0) pos
    have not_high := Rat.lt_div_iff (a := 100) (b := (100 * done : Int)) pos
    constructor
    · rw [Rat.le_floor_iff]
      grind
    · have : ((100 * done : Int) / (total : Rat) + 1 / 2).floor < 101 := by
        rw [Rat.floor_lt_iff]
        grind
      omega

/-- Doing more never lowers the percentage. -/
theorem progress_monotone (a b total : Int) (h : 0 < total) (hab : a ≤ b) :
    progress a total ≤ progress b total := by
  have pos : (0 : Rat) < total := by exact_mod_cast h
  have less : ((100 * a : Int) : Rat) ≤ (100 * b : Int) := by
    exact_mod_cast (by omega : 100 * a ≤ 100 * b)
  have not_more := Rat.lt_div_iff (a := (100 * b : Int) / (total : Rat)) (b := (100 * a : Int)) pos
  have ne : total ≠ 0 := by omega
  simp only [progress, ne, ↓reduceIte]
  apply Rat.floor_monotone
  have := Rat.div_mul_cancel (a := (100 * b : Int)) (b := (total : Rat)) (by grind)
  grind
