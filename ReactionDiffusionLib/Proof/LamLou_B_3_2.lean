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
import ReactionDiffusionLib.LamLou.Internal.AppB.KreinRutmanGap

/-!
# Provider of Lam–Lou, Theorem B.3.2 (Krein–Rutman, strong form)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_B_3_2`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_B_3_2` with exactly the type of that statement.

Assertions 1 and 3 are `ReactionDiffusionLib.LamLou.kreinRutman_strong_geomSimple` and
`ReactionDiffusionLib.LamLou.kreinRutman_strong_unique_positive` (PaperLib's
`ContinuousLinearMap.kreinRutman_stronglyPositive`); assertion 2 is
`ReactionDiffusionLib.LamLou.kreinRutman_strong_gap`.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou

/-- Lam–Lou, Theorem B.3.2 (Krein–Rutman, strong form) (provider). -/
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
  ⟨fun _ => kreinRutman_strong_geomSimple hK hT hTK, kreinRutman_strong_gap hK hT hTK,
    kreinRutman_strong_unique_positive hK hT hTK⟩

end ReactionDiffusionLib.Proof

end
