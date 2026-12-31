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
public import ReactionDiffusionLib.LamLou.AppE.IsLocallyAsymptoticallyStableRelativeTo
import ReactionDiffusionLib.LamLou.AppE.ThmE_1_7
import ReactionDiffusionLib.LamLou.AppE.Internal.CorE18.Bullets
import ReactionDiffusionLib.LamLou.AppE.Internal.ReductionToThmE17

/-!
# Provider of Lam–Lou, Corollary E.1.8

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_cor_E_1_8`. Exports
`ReactionDiffusionLib.Proof.lamlou_cor_E_1_8` with exactly the type of that statement.

Proof (following the book): if `S` has no positive fixed point, its only fixed points in
`I = [E₂, E₁]_K` are `E₀`, `E₁`, `E₂` (`AppE.fixed_mem_orderIntervalK_cases`), and Theorem E.1.7
(`lamlou_thm_E_1_7`) applies.

* First condition: `AppE.CorE18.false_of_first_condition` (the alternative of Theorem E.1.7
  that holds makes the other semi-trivial fixed point not locally attractive relative to `I`).
* Second condition: `AppE.CorE18.false_of_second_condition` (under alternative 1, `E₁` is
  locally asymptotically stable relative to `I`; under alternative 2, `E₂` is).
* Third condition: `AppE.cor_E_1_8_third_of_E17`, with its hypothesis discharged by
  Theorem E.1.7 (every orbit in `C \ {E₀}` converges to `E₁` or `E₂`, so `ω(x) ∩ Int C = ∅`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Theorem E.1.7 and Corollary E.1.8.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou Filter Set Topology ContinuousLinearMap
open scoped Pointwise

/-- Lam–Lou, Corollary E.1.8 (provider). -/
theorem lamlou_cor_E_1_8
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hcond : (IsLocallyAsymptoticallyStableRelativeTo S
          (orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) (xhat₁, (0 : X₂)) ∧
        IsLocallyAsymptoticallyStableRelativeTo S
          (orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) ((0 : X₁), xhat₂)) ∨
      (¬ IsLocallyAsymptoticallyStableRelativeTo S
          (orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) (xhat₁, (0 : X₂)) ∧
        ¬ IsLocallyAsymptoticallyStableRelativeTo S
          (orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) ((0 : X₁), xhat₂)) ∨
      ∃ x ∈ C₁ ×ˢ C₂,
        (omegaLimit atTop (fun n : ℕ => S^[n]) {x} ∩ interior (C₁ ×ˢ C₂)).Nonempty) :
    ∃ Es ∈ interior (C₁ ×ˢ C₂), S Es = Es := by
  rcases hcond with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨x, hx, hω⟩
  · by_contra hpos
    push Not at hpos
    refine AppE.CorE18.false_of_first_condition hS (fun p hp hfix => ?_) h₁ h₂
    rcases AppE.fixed_mem_orderIntervalK_cases hS hp.1 hfix with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd hfix (hpos p h)
  · by_contra hpos
    push Not at hpos
    refine AppE.CorE18.false_of_second_condition hS (fun p hp hfix => ?_) h₁ h₂
    rcases AppE.fixed_mem_orderIntervalK_cases hS hp.1 hfix with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd hfix (hpos p h)
  · exact AppE.cor_E_1_8_third_of_E17 hS (fun hfix => ((lamlou_thm_E_1_7 hS).2 hfix).1) hx hω

end ReactionDiffusionLib.Proof

end
