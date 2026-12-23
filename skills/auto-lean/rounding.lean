/-!
# JavaScript's rounding, for code that needs it

JavaScript calculates with 53 binary digits and rounds after every step, so a model with
exact numbers can differ from the code: `Math.round((23 / 40) * 100)` is 57, not 58. To prove
something about such code as it is, copy this file to the top of your proof and put `double`
around the result of every `+`, `-`, `*` and `/`, and around every decimal that comes from
outside or stands in the code:

    def percent (part whole : Int) : Int :=
      if whole > 0 then (double (double (part / whole) * 100) + 1 / 2).floor else 0

`Math.round`, `floor`, `ceil`, `trunc`, `abs`, `min` and `max` add no error of their own. The
same goes for whole numbers up to 2^53. Then prove what you need from `double_close`, which
says how little a rounding changes, and `double_exact`, which says when it changes nothing; an
example is at the end. Numbers above 10^308 and below 10^-307 are not covered.
-/

/-- What JavaScript keeps of an exact result: 53 binary digits, rounded to the nearest, and
to an even last digit in case of doubt. -/
def double (x : Rat) : Rat :=
  let digits : Int := 52 + x.den.log2 - x.num.natAbs.log2
  let digits := if x.num.natAbs * 2 ^ digits < (2 ^ 52 * x.den : Rat) then digits + 1 else digits
  let scaled := x * 2 ^ digits
  let rest := scaled - scaled.floor
  let up := 1 / 2 < rest ∨ rest = 1 / 2 ∧ scaled.floor % 2 = 1
  (scaled.floor + if up then 1 else 0) / 2 ^ digits

theorem double_nearest (y : Rat) (up : Prop) [Decidable up]
    (h₁ : up → 1 / 2 ≤ y - y.floor) (h₂ : ¬up → y - y.floor ≤ 1 / 2) :
    y - 1 / 2 ≤ y.floor + (if up then 1 else 0) ∧ y.floor + (if up then 1 else 0) ≤ y + 1 / 2 := by
  have a := Rat.floor_le y
  have b := Rat.lt_floor_add_one y
  have c : ((y.floor + 1 : Int) : Rat) = y.floor + 1 := by simp [Rat.intCast_add]
  rw [c] at b
  split
  · have := h₁ ‹_›
    constructor <;> grind
  · have := h₂ ‹_›
    constructor <;> grind

theorem double_digits (n d : Nat) (hn : n ≠ 0) :
    (2 ^ 51 : Rat) * d ≤ n * 2 ^ (52 + d.log2 - n.log2 : Int) := by
  have a : 2 ^ n.log2 ≤ n := Nat.log2_self_le hn
  have b : d < 2 ^ (d.log2 + 1) := Nat.lt_log2_self
  have a' : (2 ^ n.log2 : Rat) ≤ n := by exact_mod_cast a
  have b' : (d : Rat) ≤ 2 ^ (d.log2 + 1) := by exact_mod_cast Nat.le_of_lt b
  have two : (2 : Rat) ≠ 0 := by decide +kernel
  have pos : (0 : Rat) ≤ 2 ^ (52 + d.log2 - n.log2 : Int) := Rat.zpow_nonneg (by decide +kernel)
  have e : (2 : Rat) ^ n.log2 * 2 ^ (52 + d.log2 - n.log2 : Int) = 2 ^ 51 * 2 ^ (d.log2 + 1) := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_natCast, ← Rat.zpow_natCast, ← Rat.zpow_add two,
      ← Rat.zpow_add two]
    congr 1
    omega
  have c := Rat.mul_le_mul_of_nonneg_right a' pos
  have f := Rat.mul_le_mul_of_nonneg_left b' (show (0 : Rat) ≤ 2 ^ 51 by decide +kernel)
  grind

theorem double_size (x : Rat) : (x.num.natAbs : Rat) = max x (-x) * x.den := by
  have d : (0 : Rat) < x.den := by exact_mod_cast x.den_pos
  have e : x * x.den = x.num := by
    have q : (x.num : Rat) / x.den = x := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
    have := Rat.div_mul_cancel (a := (x.num : Rat)) (b := (x.den : Rat)) (by grind)
    grind
  by_cases h : 0 ≤ x
  · have n : (x.num.natAbs : Int) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h)
    have n : (x.num.natAbs : Rat) = x.num := by exact_mod_cast n
    have m : max x (-x) = x := by grind
    rw [m, n, e]
  · have n : ¬ 0 ≤ x.num := fun c => h (Rat.num_nonneg.mp c)
    have n : (x.num.natAbs : Int) = -x.num := by omega
    have n : (x.num.natAbs : Rat) = -x.num := by exact_mod_cast n
    have m : max x (-x) = -x := by grind
    rw [m, n, ← e]
    grind

/-- One rounding changes a number by less than one part in four quadrillion. -/
theorem double_close (x : Rat) :
    x - max x (-x) / 2 ^ 52 ≤ double x ∧ double x ≤ x + max x (-x) / 2 ^ 52 := by
  by_cases zero : x = 0
  · subst zero
    decide +kernel
  have n : x.num.natAbs ≠ 0 := by simpa using zero
  have d : (0 : Rat) < x.den := by exact_mod_cast x.den_pos
  have enough := double_digits x.num.natAbs x.den n
  rw [double_size x] at enough
  have two : (2 : Rat) ≠ 0 := by decide +kernel
  unfold double
  simp only []
  generalize hk : (52 + x.den.log2 - x.num.natAbs.log2 : Int) = k at enough
  have big : ∃ e : Int, (if x.num.natAbs * 2 ^ k < (2 ^ 52 * x.den : Rat) then k + 1 else k) = e ∧
      (2 : Rat) ^ 51 ≤ max x (-x) * 2 ^ e := by
    have p : (0 : Rat) < 2 ^ k := Rat.zpow_pos (by decide +kernel)
    have s : (2 : Rat) ^ 51 ≤ max x (-x) * 2 ^ k := by
      apply Rat.le_of_mul_le_mul_right (c := x.den) _ d
      grind
    split
    · refine ⟨_, rfl, ?_⟩
      rw [Rat.zpow_add_one two]
      grind
    · exact ⟨_, rfl, s⟩
  obtain ⟨e, he, large⟩ := big
  rw [he]
  have p : (0 : Rat) < 2 ^ e := Rat.zpow_pos (by decide +kernel)
  generalize hy : x * 2 ^ e = y
  have near := double_nearest y (1 / 2 < y - y.floor ∨ y - y.floor = 1 / 2 ∧ y.floor % 2 = 1)
    (fun h => h.elim Rat.le_of_lt fun h => by rw [h.1]; exact Rat.le_refl)
    (fun h => Rat.not_lt.mp fun c => h (Or.inl c))
  generalize (y.floor : Rat) +
    (if 1 / 2 < y - y.floor ∨ y - y.floor = 1 / 2 ∧ y.floor % 2 = 1 then 1 else 0) = m at near ⊢
  generalize max x (-x) = size at large ⊢
  generalize (2 : Rat) ^ e = unit at p hy large ⊢
  have cancel : m / unit * unit = m := Rat.div_mul_cancel (Rat.ne_of_gt p)
  have half : 1 / 2 ≤ size / 2 ^ 52 * unit := by
    have : size / 2 ^ 52 * unit = size * unit / 2 ^ 52 := by
      rw [Rat.div_def, Rat.div_def]
      grind
    rw [this]
    have := Rat.div_lt_iff (a := size * unit) (b := 2 ^ 52) (c := 1 / 2) (by decide +kernel)
    grind
  constructor
  · apply Rat.le_of_mul_le_mul_right (c := unit) _ p
    rw [cancel, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, hy]
    grind
  · apply Rat.le_of_mul_le_mul_right (c := unit) _ p
    rw [cancel, Rat.add_mul, hy]
    grind

/-- The same for a number that is not negative, which stays that way. -/
theorem double_close_of_nonneg (x : Rat) (h : 0 ≤ x) :
    x - x / 2 ^ 52 ≤ double x ∧ double x ≤ x + x / 2 ^ 52 ∧ 0 ≤ double x := by
  have close := double_close x
  have size : max x (-x) = x := by grind
  rw [size] at close
  exact ⟨close.1, close.2, by grind⟩

/-- A number that fits into 51 binary digits is not changed, for example every whole number
up to 2 ^ 51 (`j = 0`) and every half up to 2 ^ 50 (`j = 1`). -/
theorem double_exact (x : Rat) (j : Nat) (n : Int) (h : x * 2 ^ j = n)
    (size : max x (-x) * 2 ^ j ≤ 2 ^ 51) : double x = x := by
  by_cases zero : x = 0
  · subst zero
    decide +kernel
  have nz : x.num.natAbs ≠ 0 := by simpa using zero
  have d : (0 : Rat) < x.den := by exact_mod_cast x.den_pos
  have enough := double_digits x.num.natAbs x.den nz
  rw [double_size x] at enough
  have two : (2 : Rat) ≠ 0 := by decide +kernel
  unfold double
  simp only []
  generalize hk : (52 + x.den.log2 - x.num.natAbs.log2 : Int) = k at enough
  have big : ∃ e : Int, (if x.num.natAbs * 2 ^ k < (2 ^ 52 * x.den : Rat) then k + 1 else k) = e ∧
      (2 : Rat) ^ 51 ≤ max x (-x) * 2 ^ e := by
    have p : (0 : Rat) < 2 ^ k := Rat.zpow_pos (by decide +kernel)
    have s : (2 : Rat) ^ 51 ≤ max x (-x) * 2 ^ k := by
      apply Rat.le_of_mul_le_mul_right (c := x.den) _ d
      grind
    split
    · refine ⟨_, rfl, ?_⟩
      rw [Rat.zpow_add_one two]
      grind
    · exact ⟨_, rfl, s⟩
  obtain ⟨e, he, large⟩ := big
  rw [he]
  have pos : 0 < max x (-x) := by grind
  have order : (2 : Rat) ^ j ≤ 2 ^ e := by
    apply Rat.le_of_mul_le_mul_left (c := max x (-x)) _ pos
    grind
  have enough : (j : Int) ≤ e := by
    apply Int.not_lt.mp
    intro less
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (j : Int) - e - 1 by omega)
    have split : (2 : Rat) ^ j = 2 ^ e * (2 ^ i * 2) := by
      rw [← Rat.zpow_natCast, show (j : Int) = e + (i + 1) by omega, Rat.zpow_add two,
        Rat.zpow_add_one two, Rat.zpow_natCast]
    have one : (1 : Rat) ≤ 2 ^ i := by
      have : (1 : Nat) ≤ 2 ^ i := Nat.one_le_two_pow
      exact_mod_cast this
    have p : (0 : Rat) < 2 ^ e := Rat.zpow_pos (by decide +kernel)
    have := Rat.mul_le_mul_of_nonneg_left one (Rat.le_of_lt p)
    grind
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e - j by omega)
  have whole : x * 2 ^ e = ((n * 2 ^ i : Int) : Rat) := by
    rw [show e = (j : Int) + i by omega, Rat.zpow_add two, Rat.zpow_natCast, Rat.zpow_natCast,
      ← Rat.mul_assoc, h, Rat.intCast_mul, Rat.intCast_pow]
    rfl
  have p : (0 : Rat) < 2 ^ e := Rat.zpow_pos (by decide +kernel)
  rw [whole, Rat.floor_intCast]
  have none : ¬ (1 / 2 < ((n * 2 ^ i : Int) : Rat) - ((n * 2 ^ i : Int) : Rat) ∨
      ((n * 2 ^ i : Int) : Rat) - ((n * 2 ^ i : Int) : Rat) = 1 / 2 ∧ (n * 2 ^ i) % 2 = 1) := by
    rw [Rat.sub_self]
    intro c
    rcases c with c | c
    · exact absurd c (by decide +kernel)
    · exact absurd c.1 (by decide +kernel)
  rw [ite_eq_right none, ← whole, Rat.add_zero]
  exact Rat.mul_div_cancel (Rat.ne_of_gt p)

/-- So the sum of whole numbers is exact, for example. -/
theorem double_whole (n : Int) (h₀ : -(2 ^ 51) ≤ n) (h₁ : n ≤ 2 ^ 51) : double n = n := by
  apply double_exact n 0 n (by simp)
  have a := Rat.intCast_le_intCast.mpr h₀
  have b := Rat.intCast_le_intCast.mpr h₁
  rw [Rat.intCast_neg, Rat.intCast_pow] at a
  rw [Rat.intCast_pow] at b
  grind

/-! An example. Everything up to here belongs into your file, this only if you want it. -/

/-- `whole > 0 ? Math.round((part / whole) * 100) : 0` -/
def percent (part whole : Int) : Int :=
  if whole > 0 then (double (double (part / whole) * 100) + 1 / 2).floor else 0

/-- A part of a whole is 0 to 100 percent, in spite of all rounding. -/
theorem percent_range (part whole : Int) (h₀ : 0 ≤ part) (h₁ : part ≤ whole) :
    0 ≤ percent part whole ∧ percent part whole ≤ 100 := by
  unfold percent
  split
  · rename_i pos
    have pos : (0 : Rat) < whole := by exact_mod_cast pos
    have p₀ : (0 : Rat) ≤ part := by exact_mod_cast h₀
    have p₁ : (part : Rat) ≤ whole := by exact_mod_cast h₁
    generalize hq : (part : Rat) / whole = q
    have q₀ : 0 ≤ q := by
      have := Rat.div_lt_iff (a := (part : Rat)) (c := 0) pos
      grind
    have q₁ : q ≤ 1 := by
      have := Rat.lt_div_iff (a := 1) (b := (part : Rat)) pos
      grind
    have quotient := double_close_of_nonneg q q₀
    generalize double q = d at quotient ⊢
    have product := double_close_of_nonneg (d * 100) (by grind)
    generalize double (d * 100) = r at product ⊢
    constructor
    · rw [Rat.le_floor_iff]
      grind
    · have : (r + 1 / 2).floor < 101 := by
        rw [Rat.floor_lt_iff]
        grind
      omega
  · omega
