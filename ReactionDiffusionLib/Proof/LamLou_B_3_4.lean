/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import ReactionDiffusionLib.LamLou.AppB.IsSolidCone
import ReactionDiffusionLib.LamLou.Internal.AppB.KreinRutmanInhomogeneous

/-!
# Provider of Lam–Lou, Theorem B.3.4 (the inhomogeneous equation `λx − Tx = h`)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_B_3_4`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_B_3_4` with exactly the type of that statement.

The proof is `ReactionDiffusionLib.LamLou.kreinRutman_inhomogeneous` (PaperLib's positive
resolvent and the strictly positive dual eigenvector of
`ContinuousLinearMap.kreinRutman_stronglyPositive`).
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou

/-- Lam–Lou, Theorem B.3.4 (provider). -/
theorem lamlou_thm_B_3_4 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {K : Set X} (hK : IsSolidCone K) {T : X →L[ℝ] X}
    (hT : IsCompactOperator T) (hTK : T '' (K \ {0}) ⊆ interior K) :
    (∀ lam : ℝ, gelfandRadius T < lam → ∀ h ∈ K \ {0},
      (∃! x : X, lam • x - T x = h) ∧ ∀ x : X, lam • x - T x = h → x ∈ interior K) ∧
    (∀ lam : ℝ, lam ≤ gelfandRadius T → ∀ h ∈ K \ {0}, ∀ x ∈ K, lam • x - T x ≠ h) ∧
    (∀ lam : ℝ, gelfandRadius T ≤ lam → ∀ h ∈ K \ {0}, ∀ x : X, x ∉ K → lam • x - T x ≠ h) :=
  kreinRutman_inhomogeneous hK hT hTK

end ReactionDiffusionLib.Proof

end
