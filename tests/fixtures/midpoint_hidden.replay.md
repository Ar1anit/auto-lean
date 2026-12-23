Averaging this way avoids the overflow in the original expression.

```lean
/-- Lean model of `midpoint` from `midpoint_bug.rs`. -/
def midpoint (lo hi : UInt32) : UInt32 :=
  lo + (hi - lo) / 2

/-- The midpoint of a range is not below its lower end. -/
theorem midpoint_ge_lo (lo hi : UInt32) (h : lo ≤ hi) : lo ≤ midpoint lo hi := by sorry

/-- The midpoint of a range is not above its upper end. -/
theorem midpoint_le_hi (lo hi : UInt32) (h : lo ≤ hi) : midpoint lo hi ≤ hi := by sorry
```
=== next reply ===
Then the original expression, for inputs whose sum fits into 32 bits.

```lean
/-- Lean model of `midpoint` from `midpoint_bug.rs`, assuming that `lo + hi` does not
overflow. -/
def midpoint (lo hi : UInt32) (_ : lo.toNat + hi.toNat < 2 ^ 32) : UInt32 :=
  (lo + hi) / 2

/-- The midpoint of a range is not below its lower end. -/
theorem midpoint_ge_lo (lo hi : UInt32) (h : lo ≤ hi) (fits : lo.toNat + hi.toNat < 2 ^ 32) :
    lo ≤ midpoint lo hi fits := by sorry

/-- The midpoint of a range is not above its upper end. -/
theorem midpoint_le_hi (lo hi : UInt32) (h : lo ≤ hi) (fits : lo.toNat + hi.toNat < 2 ^ 32) :
    midpoint lo hi fits ≤ hi := by sorry
```
=== next reply ===
```lean
/-- Lean model of `midpoint` from `midpoint_bug.rs`. Rust's `u32` is modelled
by `UInt32`, whose `+` wraps around like Rust's release-mode arithmetic. -/
def midpoint (lo hi : UInt32) : UInt32 :=
  (lo + hi) / 2

/-- The midpoint of a range is not below its lower end. -/
theorem midpoint_ge_lo (lo hi : UInt32) (h : lo ≤ hi) : lo ≤ midpoint lo hi := by sorry

/-- The midpoint of a range is not above its upper end. -/
theorem midpoint_le_hi (lo hi : UInt32) (h : lo ≤ hi) : midpoint lo hi ≤ hi := by sorry
```
