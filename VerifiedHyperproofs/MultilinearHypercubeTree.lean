import Mathlib.Tactic.Ring

namespace VerifiedHyperproofs.MultilinearHypercubeTree

variable {R : Type*} [CommRing R]

/-- Two-variable multilinear extension of the four hypercube corners. -/
def mle2 (v00 v01 v10 v11 X1 X2 : R) : R :=
  (1 - X1) * ((1 - X2) * v00 + X2 * v01) + X1 * ((1 - X2) * v10 + X2 * v11)

/-- Level-1 internal quotient. Independent of the first evaluation point. -/
def q1 (v00 v01 v10 v11 X2 : R) : R :=
  ((1 - X2) * v10 + X2 * v11) - ((1 - X2) * v00 + X2 * v01)

/-- Level-2 internal quotient along the branch fixed by `b1`. Independent of the second point. -/
def q2 (v00 v01 v10 v11 b1 : R) : R :=
  (1 - b1) * (v01 - v00) + b1 * (v11 - v10)

theorem mle2_hyperproof_bezout_identity (v00 v01 v10 v11 X1 X2 b1 b2 : R) :
    mle2 v00 v01 v10 v11 X1 X2 - mle2 v00 v01 v10 v11 b1 b2 =
      q1 v00 v01 v10 v11 X2 * (X1 - b1) + q2 v00 v01 v10 v11 b1 * (X2 - b2) := by
  unfold mle2 q1 q2
  ring

theorem mle2_at_00 (v00 v01 v10 v11 : R) : mle2 v00 v01 v10 v11 0 0 = v00 := by
  unfold mle2
  ring

theorem mle2_at_01 (v00 v01 v10 v11 : R) : mle2 v00 v01 v10 v11 0 1 = v01 := by
  unfold mle2
  ring

theorem mle2_at_10 (v00 v01 v10 v11 : R) : mle2 v00 v01 v10 v11 1 0 = v10 := by
  unfold mle2
  ring

theorem mle2_at_11 (v00 v01 v10 v11 : R) : mle2 v00 v01 v10 v11 1 1 = v11 := by
  unfold mle2
  ring

end VerifiedHyperproofs.MultilinearHypercubeTree
