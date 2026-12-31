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
public import ReactionDiffusionLib.LamLou.AppE.OrderIntervalK
import ReactionDiffusionLib.LamLou.AppE.Internal.TrivialFixedPoint

/-!
# Provider of Lam–Lou, Lemma E.1.5 (first half)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_E_1_5`. Exports
`ReactionDiffusionLib.Proof.lamlou_lem_E_1_5` with exactly the type of that statement.

The proof is `ReactionDiffusionLib.LamLou.AppE.exists_forall_fixed_eq_zero` (no fixed point of
`S` in `C` near `0` other than `0`, and `S(0) = 0`), together with `E₀ ∈ I`, which uses
`x̂_i ∈ C_i ⊆ X_i^+`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Lemma E.1.5.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou Filter Set Topology
open scoped Pointwise

/-- Lam–Lou, Lemma E.1.5, first half (provider). -/
theorem lamlou_lem_E_1_5
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hP₁ : IsSolidCone P₁) (hP₂ : IsSolidCone P₂) (hC₁ : IsSolidCone C₁) (hC₂ : IsSolidCone C₂)
    (hC₁P : C₁ ⊆ P₁) (hC₂P : C₂ ⊆ P₂) (hSC : MapsTo S (C₁ ×ˢ C₂) (C₁ ×ˢ C₂))
    (hScont : ContinuousOn S (C₁ ×ˢ C₂))
    (hS2 : ∃ f₁ : X₁ → X₁, ∃ f₂ : X₂ → X₂,
      (MapsTo f₁ C₁ C₁ ∧ IsCompactMapOn C₁ f₁ ∧
        (∀ x ∈ C₁, ∀ t : ℝ, 0 ≤ t → f₁ (t • x) = t • f₁ x) ∧
        (∀ x ∈ C₁, ∀ y ∈ C₁, y - x ∈ C₁ \ {0} → f₁ y - f₁ x ∈ interior C₁) ∧
        1 < bonsallConeSpectralRadius C₁ f₁) ∧
      (MapsTo f₂ C₂ C₂ ∧ IsCompactMapOn C₂ f₂ ∧
        (∀ x ∈ C₂, ∀ t : ℝ, 0 ≤ t → f₂ (t • x) = t • f₂ x) ∧
        (∀ x ∈ C₂, ∀ y ∈ C₂, y - x ∈ C₂ \ {0} → f₂ y - f₂ x ∈ interior C₂) ∧
        1 < bonsallConeSpectralRadius C₂ f₂) ∧
      Tendsto (fun x : X₁ × X₂ => ‖S x - (f₁ x.1, f₂ x.2)‖ / ‖x‖) (𝓝[C₁ ×ˢ C₂ \ {0}] 0) (𝓝 0))
    (hxhat : xhat₁ ∈ interior C₁ ∧ xhat₂ ∈ interior C₂) :
    ∃ δ > (0 : ℝ),
      ((0 : X₁ × X₂) ∈ (orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) ∧ S 0 = 0) ∧
      ∀ x ∈ (orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))),
        ‖x‖ ≤ δ → S x = x → x = 0 := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hL⟩ := hS2
  obtain ⟨hS0, δ, hδ, hfix⟩ :=
    AppE.exists_forall_fixed_eq_zero hC₁.1 hC₂.1 hSC hScont hf₁ hf₂ hL
  refine ⟨δ, hδ, ⟨⟨AppE.prod_zero_mem hC₁.1 hC₂.1, ?_, ?_⟩, hS0⟩,
    fun x hx hxδ hSx => hfix x hx.1 hxδ hSx⟩
  · refine ⟨?_, ?_⟩
    · change (0 : X₁) - 0 ∈ P₁
      rw [sub_zero]
      exact AppC.zero_mem hP₁.1
    · change (0 : X₂) - xhat₂ ∈ -P₂
      rw [Set.mem_neg, zero_sub, neg_neg]
      exact hC₂P (interior_subset hxhat.2)
  · refine ⟨?_, ?_⟩
    · change xhat₁ - 0 ∈ P₁
      rw [sub_zero]
      exact hC₁P (interior_subset hxhat.1)
    · change (0 : X₂) - 0 ∈ -P₂
      rw [Set.mem_neg, sub_zero, neg_zero]
      exact AppC.zero_mem hP₂.1

end ReactionDiffusionLib.Proof

end
