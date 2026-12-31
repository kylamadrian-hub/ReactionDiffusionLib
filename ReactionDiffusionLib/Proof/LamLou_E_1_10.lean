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
public import Mathlib.Dynamics.OmegaLimit
public import ReactionDiffusionLib.LamLou.AppB.IsSolidCone
public import ReactionDiffusionLib.LamLou.AppB.BonsallConeSpectralRadius
public import ReactionDiffusionLib.LamLou.AppC.IsCompactMapOn
public import ReactionDiffusionLib.LamLou.AppE.IsCompetitionSystem
public import ReactionDiffusionLib.LamLou.AppE.OrderIntervalK
import ReactionDiffusionLib.LamLou.AppE.Internal.MonotoneCompression
import ReactionDiffusionLib.LamLou.AppE.Internal.LinearInvasion

/-!
# Provider of Lam–Lou, Corollary E.1.10

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_cor_E_1_10`. Exports
`ReactionDiffusionLib.Proof.lamlou_cor_E_1_10` with exactly the type of that statement.

Proof: condition 2 implies condition 1 ((E.4)) at `E₂` and at `E₁`
(`exists_E4_of_linearInvasion_E₂/E₁`, Step 1 of the proof of Proposition E.1.9); under (E.4) at
`E₂` the orbit of `(u₁, x̂₂)` increases to a fixed point with nonzero first component, which is
not `E₁` because (E.4) at `E₁` makes `E₁` repelling, hence is positive. Monotone iteration
replaces the use of Theorem E.1.7.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Corollary E.1.10.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou Filter Set Topology ContinuousLinearMap
open scoped Pointwise

/-- Lam–Lou, Corollary E.1.10 (provider). -/
theorem lamlou_cor_E_1_10
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hE₂ : (∃ δ > 0, ∃ u₁ ∈ C₁ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ C₂,
        ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ ≤ δ → (S (t • u₁, x₂)).1 - t • u₁ ∈ P₁) ∨
      ((∃ U ∈ 𝓝 ((0 : X₁), xhat₂), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂)) ∧
        IsCompactOperator
          (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ∧
        (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ''
          (C₁ \ {0}) ⊆ interior C₁ ∧
        1 < gelfandRadius
          (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂)))
    (hE₁ : (∃ δ > 0, ∃ u₂ ∈ C₂ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ ∈ C₁,
        ‖(x₁, (0 : X₂)) - (xhat₁, (0 : X₂))‖ ≤ δ → (S (x₁, t • u₂)).2 - t • u₂ ∈ P₂) ∨
      ((∃ U ∈ 𝓝 (xhat₁, (0 : X₂)), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂)) ∧
        IsCompactOperator
          (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂) ∧
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂) ''
          (C₂ \ {0}) ⊆ interior C₂ ∧
        1 < gelfandRadius
          (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂))) :
    ∃ Es ∈ interior (C₁ ×ˢ C₂), S Es = Es :=
  AppE.cor_E_1_10_of_E4 hS (hE₂.elim id (exists_E4_of_linearInvasion_E₂ hS))
    (hE₁.elim id (exists_E4_of_linearInvasion_E₁ hS))

end ReactionDiffusionLib.Proof

end
