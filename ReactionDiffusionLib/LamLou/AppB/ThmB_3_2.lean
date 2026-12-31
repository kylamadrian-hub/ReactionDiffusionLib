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
import ReactionDiffusionLib.Proof.LamLou_B_3_2

/-!
# Krein–Rutman theorem, strong form (Lam–Lou, Theorem B.3.2, p. 258)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Theorem B.3.2 (Krein and Rutman, strong form). Let `X` be a real Banach space ordered by a
solid cone `K`, and let `T : X → X` be a compact linear operator that is strongly monotone
(`T(K \ {0}) ⊂ Int K`). Then:
1. `r(T)` is positive and is a geometrically simple eigenvalue of `T`;
2. some `ε > 0` satisfies `|λ| < r(T) − ε` for every eigenvalue `λ ∈ ℂ \ {r(T)}`;
3. an eigenvalue `λ > 0` having an eigenvector in `K \ {0}` equals `r(T)`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_B_3_2`
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem B.3.2** (Krein and Rutman, strong form; p. 258). In the book: for a real
Banach space `X` ordered by a solid cone `K` and a compact, strongly monotone linear operator
`T : X → X` (`T(K \ {0}) ⊂ Int K`),
1. `r(T)` is positive and is a geometrically simple eigenvalue of `T`;
2. some `ε > 0` satisfies `|λ| < r(T) − ε` for every eigenvalue `λ ∈ ℂ \ {r(T)}`;
3. an eigenvalue `λ > 0` having an eigenvector in `K \ {0}` equals `r(T)`.

Encoding.
* `X` is a real Banach space. Assertion 1 is stated for `X ≠ {0}` (`Nontrivial X →`): for
  `X = {0}`, `K = {0}` is a solid cone, `T = 0` is strongly monotone and `r(T) = 0`.
  Assertions 2 and 3 hold for every `X`.
* `T : X →L[ℝ] X` with `IsCompactOperator T`; `r(T)` is `gelfandRadius T`, the limit
  `lim ‖Tⁿ‖^{1/n}` of (B.1) (`tendsto_gelfandRadius`).
* Geometric simplicity: `dim ker(r(T)I − T) = 1`, i.e. the eigenspace has `finrank` one.
* Complex eigenvalues are those of the complexification `T̃(x + iy) = Tx + iTy` (B.2.4(2)):
  `λ = a + ib` is an eigenvalue iff `Tx = ax − by`, `Ty = bx + ay` for some `(x, y) ≠ (0, 0)`.
* In assertion 3 the eigenvalue `λ > 0` is real. -/
theorem lamlou_thm_B_3_2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {K : Set X} (hK : IsSolidCone K) {T : X →L[ℝ] X}
    (hT : IsCompactOperator T) (hTK : T '' (K \ {0}) ⊆ interior K) :
    (Nontrivial X → 0 < gelfandRadius T ∧
      Module.End.HasEigenvalue (T : X →ₗ[ℝ] X) (gelfandRadius T) ∧
      Module.finrank ℝ (Module.End.eigenspace (T : X →ₗ[ℝ] X) (gelfandRadius T)) = 1) ∧
    (∃ ε > 0, ∀ z : ℂ,
      (∃ x y : X, (x ≠ 0 ∨ y ≠ 0) ∧
        T x = z.re • x - z.im • y ∧ T y = z.im • x + z.re • y) →
      z ≠ (gelfandRadius T : ℂ) → ‖z‖ < gelfandRadius T - ε) ∧
    (∀ lam : ℝ, 0 < lam → (∃ v ∈ K \ {0}, T v = lam • v) → lam = gelfandRadius T) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_B_3_2 hK hT hTK
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
