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
import ReactionDiffusionLib.LamLou.AppE.Internal.CorE118.Uniqueness

/-!
# Provider of Lam–Lou, Corollary E.1.18

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_cor_E_1_18`. Exports
`ReactionDiffusionLib.Proof.lamlou_cor_E_1_18` with exactly the type of that statement.

Proof (the book leaves it as Exercise E.3.2): Theorem E.1.17 gives fixed points
`E₂ ≪_K E_lo ≤_K E_hi ≪_K E₁` with global convergence to `E_hi` when `E_lo = E_hi`. `E_hi` is a
positive fixed point, so it is locally asymptotically stable, and the comparison argument of the
proof of Theorem E.1.16 shows that it attracts every `x ∈ [E₂, E_hi]_K` with `x₁ ≠ 0`, in
particular the fixed point `E_lo`; hence `E_lo = E_hi`. Every positive fixed point is attracted
to `E_hi` and fixed, hence equal to it (`AppE.CorE118.cor_E_1_18`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Theorems E.1.16 and E.1.17, Corollary E.1.18, Exercise E.3.2.
-/

public section

namespace ReactionDiffusionLib.Proof

open Filter Set Topology ContinuousLinearMap
open ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Corollary E.1.18** (provider): under the assumptions of Theorem E.1.17, if every
positive fixed point is locally asymptotically stable, there is exactly one positive fixed point
`E*`, and `Sⁿ(x) → E*` for every `x ∈ C` with `x_i ≠ 0`, `i = 1, 2`. -/
theorem lamlou_cor_E_1_18
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hdiff : (∃ U ∈ 𝓝 (xhat₁, (0 : X₂)), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂)) ∧
      ∃ U ∈ 𝓝 ((0 : X₁), xhat₂), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂))
    (hE₁ : IsCompactOperator
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂) ∧
      (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂) ''
        (C₂ \ {0}) ⊆ interior C₂ ∧
      1 < gelfandRadius
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂))
    (hE₂ : IsCompactOperator
        (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ∧
      (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ''
        (C₁ \ {0}) ⊆ interior C₁ ∧
      1 < gelfandRadius
        (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂))
    (hlas : ∀ E ∈ interior (C₁ ×ˢ C₂), S E = E →
      IsLocallyAsymptoticallyStableRelativeTo S (C₁ ×ˢ C₂) E) :
    ∃ Es ∈ interior (C₁ ×ˢ C₂), S Es = Es ∧
      (∀ E ∈ interior (C₁ ×ˢ C₂), S E = E → E = Es) ∧
      ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 → Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Es) :=
  AppE.CorE118.cor_E_1_18 hS hdiff hE₁ hE₂ hlas

end ReactionDiffusionLib.Proof

end
