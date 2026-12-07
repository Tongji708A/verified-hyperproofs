# Verified Hyperproofs Homomorphic Multilinear Vector Commitments in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-hyperproofs/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-hyperproofs/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Hyperproofs: Aggregating and Maintaining Proofs in Vector Commitments* by Shravan Srinivasan, Alexander Chelli, Charalampos Papamanthou, and Alin Tomescu (31st USENIX Security Symposium 2022, pp. 3001–3018 / [IACR ePrint 2021/599](https://eprint.iacr.org/2021/599)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Hyperproofs** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Multilinear Hypercube Quotient Tree (`MultilinearHypercubeTree.lean`)**: Proves exact algebraic identity `f(X_1, X_2) - f(b_1, b_2) = (f_1(X_2) - f_0(X_2))(X_1 - b_1) + q_2 · (X_2 - b_2)` where each internal tree node is `f_1 - f_0`!
- **Homomorphic Proof Deltas (`HomomorphicProofDifference.lean`)**: Proves that modifying leaf `(b_1, b_2)` by `Δv` shifts the `ℓ` quotient witnesses along any path by a pure linear multiple of `Δv`!
- **Logarithmic Proof Maintenance (`AllProofsTreeUpdateCost.lean`)**: Proves `ℓ < 2^ℓ` for `ℓ ≥ 1` and `ℓ * 2^ℓ < 2^ℓ * 2^ℓ` for `ℓ ≥ 2`.
- **Boolean-Index Soundness & Extraction (`HyperproofsSoundnessExtractor.lean`)**: Exhibits an explicit quotient mismatch if index coordinates `b_k` are not constrained to `{0, 1}` when reusing hypercube node differences `f_1 - f_0`, and proves evaluation binding on `{0, 1}^ℓ`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Multilinear hypercube folding `f(X_1, X_2) = (1 - X_1) f_0(X_2) + X_1 f_1(X_2)` and exact PST quotient tree nodes | `mle2_hyperproof_bezout_identity`, `mle2_at_00`, `mle2_at_01`, `mle2_at_10`, `mle2_at_11` | [`MultilinearHypercubeTree.lean`](VerifiedHyperproofs/MultilinearHypercubeTree.lean) |
| Linearity of Hyperproofs quotient witnesses `q_k(f + g) = q_k(f) + q_k(g)` enabling homomorphic proof deltas and batching | `q1_additive_in_vectors`, `q2_additive_in_vectors`, `single_leaf_delta_11_updates_q1_q2`, `same_bit_bucket_quotient_agg`, `two_bucket_split_sum` | [`HomomorphicProofDifference.lean`](VerifiedHyperproofs/HomomorphicProofDifference.lean) |
| `O(ℓ)` single-path proof update and `O(ℓ · 2^ℓ)` all-proofs tree build vs. `O(4^ℓ)` naive recomputation | `path_update_logarithmic`, `all_proofs_quasilinear_beats_quadratic`, `internal_tree_nodes_eq_leaves_minus_one`, `concrete_2pow20_update_saving`, `batch_k_proofs_two_group_elements_per_level` | [`AllProofsTreeUpdateCost.lean`](VerifiedHyperproofs/AllProofsTreeUpdateCost.lean) |
| Off-hypercube non-Boolean index spoofing (`b ∉ {0, 1}`) counterexample and multilinear evaluation uniqueness | `non_multilinear_quadratic_breaks_b1_shared_quotient`, `hyperproofs_value_binding_at_point`, `boolean_constraint_iff_zero_or_one_int`, `off_boolean_selector_mismatch` | [`HyperproofsSoundnessExtractor.lean`](VerifiedHyperproofs/HyperproofsSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Quotient Tree Reuse Fails Off the Boolean Hypercube (`b_1 ∉ {0, 1}`) Unless Binary Constraint Is Enforced ([`HyperproofsSoundnessExtractor.lean`](VerifiedHyperproofs/HyperproofsSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Hyperproofs' magic property—that the `X_1`-quotient `(f(X_1, X_2) - f(b_1, X_2))/(X_1 - b_1)` equals `f(1, X_2) - f(0, X_2)` **independent of `b_1`**—relies on `f` being linear (degree `≤ 1`) in `X_1`; if `f` has degree `2` in `X_1` (`c_2 X_1^2`), `(X_1^2 - b_1^2)/(X_1 - b_1) = X_1 + b_1` depends on `b_1` and breaks tree sharing!
   - **Our Solution**: We formalize both this quadratic `X_1^2` tree-sharing breakdown and prove exact `b_1`-independence for multilinear polynomials.
2. **Cross-Point Quotient Aggregation Requires Point-Specific Factors ([`HomomorphicProofDifference.lean`](VerifiedHyperproofs/HomomorphicProofDifference.lean))**:
   - **Open Problem During Verification**: Adding quotients `q_1 + q_1'` directly only works at the same index bit `b_1 = b_1'` (`(X_1 - 0) ≠ (X_1 - 1)`).
   - **Our Solution**: We prove exact bit-bucketed aggregation grouping all `b_k = 0` vs. `b_k = 1` witnesses per level `k`!

## Scope

This repository mechanizes Boolean-hypercube multilinear quotient trees, homomorphic proof updates, `O(log N)` maintenance complexity, and multilinear degree-1 soundness of Hyperproofs.

## Axiom Audit

[`VerifiedHyperproofs/Audit/Axioms.lean`](VerifiedHyperproofs/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedHyperproofs/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_hyperproofs,
  author       = {Xu, Hao},
  title        = {{Verified Hyperproofs}: A {Lean~4} Formalization of Boolean-Hypercube Multilinear Quotient Trees, Homomorphic Proof Differences, $\mathcal{O}(\log N)$ Proof Maintenance, and Selector Soundness},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-hyperproofs}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Hyperproofs: Aggregating and Maintaining Proofs in Vector Commitments* by Shravan Srinivasan, Alexander Chelli, Charalampos Papamanthou, and Alin Tomescu (31st USENIX Security Symposium 2022, pp. 3001–3018 / [IACR ePrint 2021/599](https://eprint.iacr.org/2021/599)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
