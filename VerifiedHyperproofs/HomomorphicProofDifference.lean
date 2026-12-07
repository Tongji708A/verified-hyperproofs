import Mathlib.Tactic.Ring

namespace VerifiedHyperproofs.HomomorphicProofDifference

variable {R : Type*} [CommRing R]

/-- Level-1 internal quotient. Linear in the four corner vectors. -/
def q1 (v00 v01 v10 v11 X2 : R) : R :=
  ((1 - X2) * v10 + X2 * v11) - ((1 - X2) * v00 + X2 * v01)

/-- Level-2 internal quotient along the branch fixed by `b1`. -/
def q2 (v00 v01 v10 v11 b1 : R) : R :=
  (1 - b1) * (v01 - v00) + b1 * (v11 - v10)

theorem q1_additive_in_vectors
    (a00 a01 a10 a11 b00 b01 b10 b11 X2 : R) :
    q1 (a00 + b00) (a01 + b01) (a10 + b10) (a11 + b11) X2 =
      q1 a00 a01 a10 a11 X2 + q1 b00 b01 b10 b11 X2 := by
  unfold q1
  ring

theorem q2_additive_in_vectors
    (a00 a01 a10 a11 b00 b01 b10 b11 b1 : R) :
    q2 (a00 + b00) (a01 + b01) (a10 + b10) (a11 + b11) b1 =
      q2 a00 a01 a10 a11 b1 + q2 b00 b01 b10 b11 b1 := by
  unfold q2
  ring

/-- Updating only the `11` leaf adds `X2 * dv` to `q1` and `dv` to the `b1 = 1` quotient.
The `b1 = 0` quotient reads a disjoint subtree and stays fixed. -/
theorem single_leaf_delta_11_updates_q1_q2
    (v00 v01 v10 v11 dv X2 : R) :
    q1 v00 v01 v10 (v11 + dv) X2 = q1 v00 v01 v10 v11 X2 + X2 * dv ∧
      q2 v00 v01 v10 (v11 + dv) 1 = q2 v00 v01 v10 v11 1 + dv ∧
        q2 v00 v01 v10 (v11 + dv) 0 = q2 v00 v01 v10 v11 0 := by
  unfold q1 q2
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · ring

/-- Two openings that share the bit `b1` aggregate into one quotient factor `(q1_A + r * q1_B) * (X1 - b1)`. -/
theorem same_bit_bucket_quotient_agg (q1A q1B r X1 b1 : R) :
    q1A * (X1 - b1) + r * (q1B * (X1 - b1)) = (q1A + r * q1B) * (X1 - b1) := by
  ring

/-- A level-`k` sum splits into the `b_k = 0` bucket (factor `X_k`) and the `b_k = 1` bucket (factor `X_k - 1`). -/
theorem two_bucket_split_sum (acc0 acc1 Xk : R) :
    acc0 * Xk + acc1 * (Xk - 1) = (acc0 + acc1) * Xk - acc1 := by
  ring

end VerifiedHyperproofs.HomomorphicProofDifference
