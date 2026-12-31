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
# Provider of Lam–Lou, Theorem 1.3.4 (Krein–Rutman, strong form)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_1_3_4`.
Exports `ReactionDiffusionLib.Proof.lamlou_thm_1_3_4` with exactly the type of that statement.

Assertion 1 is `ReactionDiffusionLib.LamLou.kreinRutman_strong_simple` (PaperLib's
`ContinuousLinearMap.kreinRutman_stronglyPositive`); assertion 2 is
`ReactionDiffusionLib.LamLou.kreinRutman_strong_gap`.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou

/-- Lam–Lou, Theorem 1.3.4 (Krein–Rutman, strong form) (provider). -/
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
  ⟨fun _ => kreinRutman_strong_simple hK hT hTK, kreinRutman_strong_gap hK hT hTK⟩

end ReactionDiffusionLib.Proof

end
