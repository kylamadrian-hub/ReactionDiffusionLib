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
import ReactionDiffusionLib.LamLou.Internal.AppC.Eigen

/-!
# Provider of Lam–Lou, Lemma E.1.4

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_E_1_4`. Exports
`ReactionDiffusionLib.Proof.lamlou_lem_E_1_4` with exactly the type of that statement.

Proof (as in the book): if `x <_K E₀` or `x >_K E₀` with `x ∈ C`, then one component of `x`
vanishes (it lies in `C_i ∩ (−X_i^+) = {0}`) and the other does not, so by (H3) the orbit
converges to `E₁` or `E₂`, which differ from `E₀` because `x̂_i ∈ Int C_i` and `0 ∉ Int C_i`
when `X_i ≠ 0`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Lemma E.1.4.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou Filter Set Topology
open scoped Pointwise

/-- Lam–Lou, Lemma E.1.4 (provider). -/
theorem lamlou_lem_E_1_4
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hP₁ : IsSolidCone P₁) (hP₂ : IsSolidCone P₂) (hC₁ : IsSolidCone C₁) (hC₂ : IsSolidCone C₂)
    (hC₁P : C₁ ⊆ P₁) (hC₂P : C₂ ⊆ P₂) (hSC : MapsTo S (C₁ ×ˢ C₂) (C₁ ×ˢ C₂))
    (hScont : ContinuousOn S (C₁ ×ˢ C₂))
    (hS3₁ : MapsTo S (C₁ ×ˢ {(0 : X₂)}) (C₁ ×ˢ {(0 : X₂)}) ∧ xhat₁ ∈ interior C₁ ∧
      S (xhat₁, 0) = (xhat₁, 0) ∧
      ∀ x₁ ∈ C₁ \ {0}, Tendsto (fun n : ℕ => S^[n] (x₁, 0)) atTop (𝓝 (xhat₁, 0)))
    (hS3₂ : MapsTo S ({(0 : X₁)} ×ˢ C₂) ({(0 : X₁)} ×ˢ C₂) ∧ xhat₂ ∈ interior C₂ ∧
      S (0, xhat₂) = (0, xhat₂) ∧
      ∀ x₂ ∈ C₂ \ {0}, Tendsto (fun n : ℕ => S^[n] (0, x₂)) atTop (𝓝 (0, xhat₂))) :
    ∀ x ∈ C₁ ×ˢ C₂, (0 - x ∈ P₁ ×ˢ (-P₂) \ {0} ∨ x - 0 ∈ P₁ ×ˢ (-P₂) \ {0}) →
      ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 0) := by
  -- The setting hypotheses `hSC`, `hScont` are not needed.
  have _hSC := hSC
  have _hScont := hScont
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ hx h0
  rcases hx with ⟨⟨h1, h2⟩, hne⟩ | ⟨⟨h1, h2⟩, hne⟩
  · -- `x <_K E₀`: `x₁ ∈ C₁ ∩ (−P₁)`, so `x₁ = 0` and `x₂ ≠ 0`.
    have hx₁0 : x₁ = 0 :=
      AppC.eq_zero_of_neg_mem hP₁.1 (hC₁P hx₁) (by simpa using h1)
    subst hx₁0
    have hx₂0 : x₂ ≠ 0 := fun h => hne (by simp [h])
    have hlim := hS3₂.2.2.2 x₂ ⟨hx₂, hx₂0⟩
    have heq : ((0 : X₁), xhat₂) = 0 := tendsto_nhds_unique hlim h0
    have hxhat : xhat₂ = 0 := congrArg Prod.snd heq
    exact AppC.zero_notMem_interior hC₂.1 hx₂0 (hxhat ▸ hS3₂.2.1)
  · -- `x >_K E₀`: `x₂ ∈ C₂ ∩ (−P₂)`, so `x₂ = 0` and `x₁ ≠ 0`.
    have hx₂0 : x₂ = 0 :=
      AppC.eq_zero_of_neg_mem hP₂.1 (hC₂P hx₂) (by simpa using h2)
    subst hx₂0
    have hx₁0 : x₁ ≠ 0 := fun h => hne (by simp [h])
    have hlim := hS3₁.2.2.2 x₁ ⟨hx₁, hx₁0⟩
    have heq : (xhat₁, (0 : X₂)) = 0 := tendsto_nhds_unique hlim h0
    have hxhat : xhat₁ = 0 := congrArg Prod.fst heq
    exact AppC.zero_notMem_interior hC₁.1 hx₁0 (hxhat ▸ hS3₁.2.1)

end ReactionDiffusionLib.Proof

end
