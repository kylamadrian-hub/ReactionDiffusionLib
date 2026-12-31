/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.ThmE_1_17
public import ReactionDiffusionLib.LamLou.AppE.IsLocallyAsymptoticallyStableRelativeTo
import ReactionDiffusionLib.LamLou.AppE.Internal.ThmE116.Attraction
import ReactionDiffusionLib.LamLou.AppE.Internal.ThmE17.Convergence
import ReactionDiffusionLib.LamLou.AppE.Internal.ThmE115.SwapH5

/-!
# Uniqueness and attractivity under compression (Lam–Lou, Corollary E.1.18)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Corollary E.1.18. In the book: if, besides the hypotheses of Theorem E.1.17, every positive
fixed point is locally asymptotically stable, then there is exactly one positive fixed point
`E^*`, and `Sⁿ(x) → E^*` for every `x = (x₁, x₂) ∈ C` with `x_i ≠ 0` for `i = 1, 2`. The book
leaves the proof as an exercise (Exercise E.3.2).

## Argument

Theorem E.1.17 gives fixed points `E₂ ≪_K E_lo ≤_K E_hi ≪_K E₁` such that `Sⁿ(x) → E_hi` for
all `x ∈ C` with `x_i ≠ 0` as soon as `E_lo = E_hi`. The point `E_hi` has nonzero components,
so (H4) and `S E_hi = E_hi` make it a positive fixed point. By the first part of the proof of
Theorem E.1.16 (connecting orbit from `E₂` to a stable positive fixed point, and comparison),
the locally asymptotically stable positive fixed point `E_hi` attracts every
`x ∈ [E₂, E_hi]_K` with `x₁ ≠ 0`; in particular it attracts the fixed point `E_lo`, so
`E_lo = E_hi`. Uniqueness: every positive fixed point is attracted to `E_hi`, hence equals it.

## Main results

* `ReactionDiffusionLib.LamLou.AppE.CorE118.cor_E_1_18`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Theorem E.1.16 (proof), Theorem E.1.17, Corollary E.1.18, Exercise E.3.2.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE.CorE118

open Filter Set Topology ContinuousLinearMap
open scoped Pointwise

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

/-- **Lam–Lou, Corollary E.1.18** (internal form). Under the assumptions of Theorem E.1.17, if
every positive fixed point is locally asymptotically stable relative to `C`, there is exactly
one positive fixed point `E*`, and `Sⁿ(x) → E*` for every `x ∈ C` with `x_i ≠ 0`. -/
theorem cor_E_1_18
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
      ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 → Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Es) := by
  obtain ⟨Elo, hloC, Ehi, hhiC, hlofix, hhifix, hlo, hlohi, hhi, -, -, -, hconv⟩ :=
    lamlou_thm_E_1_17 hS hdiff hE₁ hE₂
  have hloK : Elo - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂) := interior_subset hlo
  rw [interior_prod_eq] at hlo hhi
  -- `E_lo` has a nonzero first component
  have hlo1 : Elo.1 ∈ interior P₁ := by simpa using hlo.1
  have hlo1' : Elo.1 ≠ 0 := fun h =>
    AppC.zero_notMem_interior hS.solid_P₁.1 (ThmE17.xhat₁_ne_zero hS) (h ▸ hlo1)
  -- `E_hi` is a positive fixed point
  have hhi2 : Ehi.2 ∈ interior P₂ := by
    simpa using neg_mem_interior_of_mem_interior_neg' hhi.2
  have hhi2' : Ehi.2 ≠ 0 := fun h =>
    AppC.zero_notMem_interior hS.solid_P₂.1 (ThmE17.xhat₂_ne_zero hS) (h ▸ hhi2)
  have hhi1' : Ehi.1 ≠ 0 := by
    intro h
    have h1 : Ehi.1 - Elo.1 ∈ P₁ := hlohi.1
    rw [h, zero_sub] at h1
    exact hlo1' (AppC.eq_zero_of_neg_mem hS.solid_P₁.1 (interior_subset hlo1) h1)
  have hhiint : Ehi ∈ interior (C₁ ×ˢ C₂) := hhifix ▸ hS.h4_interior Ehi hhiC hhi1' hhi2'
  -- `E_hi` attracts `E_lo`, hence `E_lo = E_hi`
  have hatt := ThmE116.tendsto_of_mem_lower hS hhiint hhifix hlas Elo hloC hloK hlohi hlo1'
  simp only [Function.iterate_fixed hlofix] at hatt
  have heq : Elo = Ehi := tendsto_nhds_unique tendsto_const_nhds hatt
  have hglob := hconv heq
  refine ⟨Ehi, hhiint, hhifix, fun E hE hSE => ?_, hglob⟩
  have h0 := ThmE17.ne_zero_of_mem_interior hS hE
  have hlim := hglob E (interior_subset hE) h0.1 h0.2
  simp only [Function.iterate_fixed hSE] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

end ReactionDiffusionLib.LamLou.AppE.CorE118

end
