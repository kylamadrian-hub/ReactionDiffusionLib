/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import ReactionDiffusionLib.LamLou.AppB.IsSolidCone
import ReactionDiffusionLib.Proof.LamLou_1_3_4

/-!
# Krein–Rutman theorem, strong form (Lam–Lou, Theorem 1.3.4, p. 14)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Theorem 1.3.4 (Krein and Rutman, strong form). In the book: let `X` be a real ordered Banach
space whose order is induced by a solid cone `K`, and let `T : X → X` be a compact linear
operator that is strongly monotone, i.e. `T(K \ {0}) ⊂ Int K`. Then:
1. the spectral radius `r(T)` is positive and is a simple eigenvalue, with an eigenvector
   `v ∈ Int K`; no other eigenvalue has an eigenvector in `K \ {0}`;
2. for some `ε > 0`, `|λ| < r(T) − ε` for every eigenvalue `λ ∈ ℂ \ {r(T)}`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_1_3_4`
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 1.3.4** (Krein and Rutman, strong form; p. 14). In the book: let `X` be a
real ordered Banach space whose order is induced by a solid cone `K`, and let `T : X → X` be a
compact linear operator that is strongly monotone, i.e. `T(K \ {0}) ⊂ Int K`. Then:
1. the spectral radius `r(T)` is positive and is a simple eigenvalue, with an eigenvector
   `v ∈ Int K`; no other eigenvalue has an eigenvector in `K \ {0}`;
2. for some `ε > 0`, `|λ| < r(T) − ε` for every eigenvalue `λ ∈ ℂ \ {r(T)}`.

Encoding.
* `X` is a real Banach space. Assertion 1 is stated for `X ≠ {0}` (`Nontrivial X →`), as in
  Theorem B.3.2: for `X = {0}`, `r(T) = 0`. Assertion 2 holds for every `X`.
* `T : X →L[ℝ] X` with `IsCompactOperator T`; `r(T)` is `gelfandRadius T`, the limit
  `lim ‖Tⁿ‖^{1/n}` of (B.1) (`tendsto_gelfandRadius`).
* "Simple eigenvalue" is read as algebraically simple (Remark B.3.3): the eigenspace and the
  generalized eigenspace `⋃ₖ ker(r(T)I − T)ᵏ` both have dimension one.
* "No other eigenvalue with an eigenvector in `K \ {0}`": a real eigenvector has a real
  eigenvalue, so the eigenvalues are real here.
* Complex eigenvalues as in Theorem B.3.2 (complexification, B.2.4(2)). -/
theorem lamlou_thm_1_3_4 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {K : Set X} (hK : IsSolidCone K) {T : X →L[ℝ] X}
    (hT : IsCompactOperator T) (hTK : T '' (K \ {0}) ⊆ interior K) :
    (Nontrivial X → 0 < gelfandRadius T ∧
      Module.finrank ℝ (Module.End.eigenspace (T : X →ₗ[ℝ] X) (gelfandRadius T)) = 1 ∧
      Module.finrank ℝ (Module.End.maxGenEigenspace (T : X →ₗ[ℝ] X) (gelfandRadius T)) = 1 ∧
      (∃ v ∈ interior K, T v = gelfandRadius T • v) ∧
      ∀ lam : ℝ, (∃ w ∈ K \ {0}, T w = lam • w) → lam = gelfandRadius T) ∧
    (∃ ε > 0, ∀ z : ℂ,
      (∃ x y : X, (x ≠ 0 ∨ y ≠ 0) ∧
        T x = z.re • x - z.im • y ∧ T y = z.im • x + z.re • y) →
      z ≠ (gelfandRadius T : ℂ) → ‖z‖ < gelfandRadius T - ε) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_1_3_4 hK hT hTK
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
