/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import ReactionDiffusionLib.LamLou.AppB.IsTotalCone
import ReactionDiffusionLib.LamLou.Internal.AppB.ConeBridge

/-!
# Provider of Lam–Lou, Theorem B.3.1 (Krein–Rutman, weak form)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_B_3_1`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_B_3_1` with exactly the type of that statement.

The proof is `ReactionDiffusionLib.LamLou.exists_eigenvector_gelfandRadius_of_isTotalCone`,
i.e. PaperLib's `ContinuousLinearMap.kreinRutman_totalCone` after the bridge between the cones
of Lam–Lou, Definition B.2.1, and PaperLib's `IsTotalCone`.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou

/-- Lam–Lou, Theorem B.3.1 (Krein–Rutman, weak form) (provider). -/
theorem lamlou_thm_B_3_1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {K : Set X} {T : X →L[ℝ] X} (hT : IsCompactOperator T)
    (hTK : T '' K ⊆ K) (hr : 0 < gelfandRadius T) (hK : IsTotalCone K) :
    ∃ x₀ ∈ K \ {0}, ∃ f₀ ∈ {f : StrongDual ℝ X | ∀ x ∈ K, 0 ≤ f x} \ {0},
      T x₀ = gelfandRadius T • x₀ ∧ f₀.comp T = gelfandRadius T • f₀ :=
  exists_eigenvector_gelfandRadius_of_isTotalCone hT hTK hr hK

end ReactionDiffusionLib.Proof

end
