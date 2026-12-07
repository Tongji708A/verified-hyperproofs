import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith

namespace VerifiedHyperproofs.AllProofsTreeUpdateCost

/-- A single-path update touches one node per level, so its cost is the depth `ell`.
With `N = 2 ^ ell` leaves and `ell ≥ 1`, that path is strictly shorter than the leaf set. -/
theorem path_update_logarithmic (ell : Nat) (h : 1 ≤ ell) : ell < 2 ^ ell := by
  induction ell with
  | zero =>
    omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn
      decide
    · have h1n : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have ihn : n < 2 ^ n := ih h1n
      have hone : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have hdouble : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      calc
        n + 1 < 2 ^ n + 1 := Nat.add_lt_add_right ihn 1
        _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add_left hone (2 ^ n)
        _ = 2 ^ (n + 1) := hdouble

/-- Building every proof by walking the tree once per level costs `ell * 2 ^ ell` group operations.
Recomputing each of the `2 ^ ell` proofs from scratch costs `(2 ^ ell) * (2 ^ ell)`.
For depth at least 2 the all-proofs pass is strictly cheaper. -/
theorem all_proofs_quasilinear_beats_quadratic (ell : Nat) (h : 2 ≤ ell) :
    ell * 2 ^ ell < 2 ^ ell * 2 ^ ell := by
  have hlt : ell < 2 ^ ell := path_update_logarithmic ell (Nat.le_trans (by decide) h)
  exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos ell)

/-- A perfect binary tree of depth `ell` has one root plus `2 ^ i` nodes at each level `i < ell`,
and that count equals the number of leaves `2 ^ ell`. Equivalently, internal nodes are one less
than the leaf count once the root is separated on the left. -/
theorem internal_tree_nodes_eq_leaves_minus_one (ell : Nat) :
    (Finset.range ell).sum (fun i => 2 ^ i) + 1 = 2 ^ ell := by
  induction ell with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_right_comm, ih, ← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]

/-- At one million leaves (`ell = 20`, `N = 2 ^ 20`) a path update is still only 20 group operations. -/
theorem concrete_2pow20_update_saving : 20 < 2 ^ 20 := by
  decide

/-- A batch stores two group elements on the updated path (one per side of each level).
Opening `k ≥ 3` independent proofs repeats a full path of length `ell`, so the two-element
batch is strictly smaller. -/
theorem batch_k_proofs_two_group_elements_per_level (k ell : Nat) (hk : 3 ≤ k) (he : 1 ≤ ell) :
    2 * ell < k * ell := by
  nlinarith

end VerifiedHyperproofs.AllProofsTreeUpdateCost
