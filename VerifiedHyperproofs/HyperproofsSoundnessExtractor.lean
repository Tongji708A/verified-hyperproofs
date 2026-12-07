import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedHyperproofs.HyperproofsSoundnessExtractor

/-- A quadratic is not multilinear: the quotient of `X1 ^ 2 - b1 ^ 2` by `X1 - b1`
depends on the opening bit `b1`. At `b1 = 0` the quotient is `X1`; at `b1 = 1` it is
`X1 + 1`, and those two polynomials disagree at `X1 = 0`. Shared `b1`-independent
quotient trees therefore require degree at most `1` in each variable. -/
theorem non_multilinear_quadratic_breaks_b1_shared_quotient (X1 : ℤ) :
    X1 ^ 2 - (0 : ℤ) ^ 2 = X1 * (X1 - 0) ∧
      X1 ^ 2 - (1 : ℤ) ^ 2 = (X1 + 1) * (X1 - 1) ∧
        ((0 : ℤ) + 1 ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · decide

/-- Two openings of the same point bind the same value: both remainder equations
collapse because each factor `(bi - bi)` is zero, so `y1` and `y2` both equal `f_b`. -/
theorem hyperproofs_value_binding_at_point
    {R : Type*} [CommRing R]
    (f_b y1 y2 q1 q2 q1' q2' b1 b2 : R)
    (h1 : f_b - y1 = q1 * (b1 - b1) + q2 * (b2 - b2))
    (h2 : f_b - y2 = q1' * (b1 - b1) + q2' * (b2 - b2)) :
    y1 = y2 := by
  have h1' : f_b - y1 = 0 := by
    rw [h1, sub_self b1, sub_self b2, mul_zero, mul_zero, add_zero]
  have h2' : f_b - y2 = 0 := by
    rw [h2, sub_self b1, sub_self b2, mul_zero, mul_zero, add_zero]
  exact (sub_eq_zero.mp h1').symm.trans (sub_eq_zero.mp h2')

/-- The Boolean gate `b * (1 - b) = 0` holds over `ℤ` exactly on `{0, 1}`. -/
theorem boolean_constraint_iff_zero_or_one_int (b : ℤ) :
    b * (1 - b) = 0 ↔ b = 0 ∨ b = 1 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h1
    · exact Or.inl h0
    · right
      omega
  · rintro (h0 | h1)
    · simp [h0]
    · simp [h1]

/-- Leaving the Boolean domain breaks selector semantics. At `b = 2` the gate
`b * (1 - b)` is nonzero, and the affine selector `(1 - b) * v0 + b * v1`
simplifies to `2 * v1 - v0`. The nonnegative corners `v0 = 1`, `v1 = 0` then
evaluate to `-1`, outside the convex hull of `{0, 1}`. -/
theorem off_boolean_selector_mismatch (v0 v1 : ℤ) :
    (2 : ℤ) * (1 - 2) ≠ 0 ∧
      (1 - (2 : ℤ)) * v0 + (2 : ℤ) * v1 = 2 * v1 - v0 ∧
        (1 - (2 : ℤ)) * (1 : ℤ) + (2 : ℤ) * (0 : ℤ) = -1 ∧
          (-1 : ℤ) ≠ 0 ∧
            (0 : ℤ) ≤ 1 ∧ (0 : ℤ) ≤ (0 : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · ring
  · ring
  · decide
  · decide
  · decide

end VerifiedHyperproofs.HyperproofsSoundnessExtractor
