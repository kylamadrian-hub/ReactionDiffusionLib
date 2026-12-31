/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import ReactionDiffusionLib.LamLou.AppE.IsCompetitionSystem
import ReactionDiffusionLib.LamLou.AppE.Internal.BoundaryEigenvector

/-!
# Provider of Lam–Lou, Lemma E.1.11

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_E_1_11`. Exports
`ReactionDiffusionLib.Proof.lamlou_lem_E_1_11` with exactly the type of that statement.

The proof is `ReactionDiffusionLib.LamLou.AppE.lem_E_1_11` (Steps 1–2 of the book's proof; the
Krein–Rutman theorem enters through PaperLib's `ContinuousLinearMap.kreinRutman_totalCone`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Lemma E.1.11.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou Filter Set Topology ContinuousLinearMap
open scoped Pointwise

/-- Lam–Lou, Lemma E.1.11 (provider). -/
theorem lamlou_lem_E_1_11
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hdiff : ∃ U ∈ 𝓝 ((0 : X₁), xhat₂), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂))
    (hcpt : IsCompactOperator (fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂)))
    (h1 : (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inr ℝ X₁ X₂) ''
        (P₂ \ {0}) ⊆ interior P₂ ∧
      gelfandRadius
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inr ℝ X₁ X₂) < 1)
    (h2 : (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ''
      (C₁ \ {0}) ⊆ interior C₁)
    (h3 : ∀ v ∈ interior C₁,
      (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) v ≠ 0) :
    IsCompactOperator (fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂)) ∧
      gelfandRadius
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inr ℝ X₁ X₂) < 1 ∧
      (1 ≤ gelfandRadius (fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂)) →
        ∃ v ∈ interior C₁ ×ˢ (-interior P₂),
          fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) v - v ∈ P₁ ×ˢ (-P₂)) :=
  AppE.lem_E_1_11 hS hdiff hcpt h1 h2 h3

end ReactionDiffusionLib.Proof

end
