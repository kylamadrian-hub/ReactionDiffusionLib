/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.Internal.MonotoneSwap
import ReactionDiffusionLib.LamLou.Internal.AppC.Eigen

/-!
# Hess–Lazer compression under (E.4) at both semi-trivial fixed points (Lam–Lou, Thm E.1.17)

Under (H1)–(H4) of Lam–Lou, Section E.1, condition (E.4) at `E₂` and its analogue at `E₁` give
the lower fixed point `E_* = E_lo` (limit of `Sⁿ(u₁, x̂₂)`) and the upper fixed point
`E^* = E_hi` (limit of `Sⁿ(x̂₁, u₂)`) of `Monotone.lean` and `MonotoneSwap.lean`. Every
subsequential limit of an orbit `Sⁿ(x)`, `x_i ≠ 0`, lies in `[E_*, E^*]_K`; this gives
`E_* ≤_K E^*`, positivity of both, `E₂ ≪_K E_*` and `E^* ≪_K E₁` by (H4), and the convergence
assertions 1, 2 and the final assertion of Theorem E.1.17 by squeezing (orbits are precompact).

## Main results

* `ReactionDiffusionLib.LamLou.AppE.thm_E_1_17_of_E4`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Theorem E.1.17 and Problem E.3.1.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE

open Set Filter Topology
open scoped Pointwise

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

/-- **Lam–Lou, Theorem E.1.17 under condition (E.4) at `E₂` and its analogue at `E₁`.** -/
theorem thm_E_1_17_of_E4 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hE₂ : ∃ δ > 0, ∃ u₁ ∈ C₁ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ C₂,
      ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ ≤ δ → (S (t • u₁, x₂)).1 - t • u₁ ∈ P₁)
    (hE₁ : ∃ δ > 0, ∃ u₂ ∈ C₂ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ ∈ C₁,
      ‖(x₁, (0 : X₂)) - (xhat₁, (0 : X₂))‖ ≤ δ → (S (x₁, t • u₂)).2 - t • u₂ ∈ P₂) :
    ∃ Elo ∈ C₁ ×ˢ C₂, ∃ Ehi ∈ C₁ ×ˢ C₂, S Elo = Elo ∧ S Ehi = Ehi ∧
      Elo - ((0 : X₁), xhat₂) ∈ interior (P₁ ×ˢ (-P₂)) ∧ Ehi - Elo ∈ P₁ ×ˢ (-P₂) ∧
      (xhat₁, (0 : X₂)) - Ehi ∈ interior (P₁ ×ˢ (-P₂)) ∧
      (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), xhat₂) Elo, x.1 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Elo)) ∧
      (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ Ehi (xhat₁, (0 : X₂)), x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Ehi)) ∧
      (∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
        omegaLimit atTop (fun n : ℕ => S^[n]) {x} ⊆ orderIntervalK P₁ P₂ C₁ C₂ Elo Ehi) ∧
      (Elo = Ehi → ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Ehi)) := by
  have hK := isCone_K hS
  obtain ⟨-, -, u₁, ⟨-, hu₁0⟩, -⟩ := id hE₂
  obtain ⟨-, -, u₂, ⟨-, hu₂0⟩, -⟩ := id hE₁
  obtain ⟨Elo, hloC, hlofix, hlo1, hloE₂, ⟨y, hyC, hy1, hy2, hylim⟩, hlow⟩ :=
    exists_lowerFixed_of_E4 hS hE₂ (e := u₂) hu₂0
  obtain ⟨Ehi, hhiC, hhifix, hhi2, hhiE₁, -, hup⟩ :=
    exists_upperFixed_of_E4 hS hE₁ (e := u₁) hu₁0
  have hord : Ehi - Elo ∈ P₁ ×ˢ (-P₂) :=
    hup y hyC hy1 hy2 id tendsto_id Elo hylim
  have hlo2 : Elo.2 ≠ 0 := by
    intro h
    have h' := (sub_mem_K_iff.1 hord).2
    rw [h, zero_sub] at h'
    exact hhi2 (AppC.eq_zero_of_neg_mem hS.solid_P₂.1 (hS.C₂_subset hhiC.2) h')
  have hhi1 : Ehi.1 ≠ 0 := by
    intro h
    have h' := (sub_mem_K_iff.1 hord).1
    rw [h, zero_sub] at h'
    exact hlo1 (AppC.eq_zero_of_neg_mem hS.solid_P₁.1 (hS.C₁_subset hloC.1) h')
  have hloint : Elo ∈ interior (C₁ ×ˢ C₂) := hlofix ▸ hS.h4_interior Elo hloC hlo1 hlo2
  have hhiint : Ehi ∈ interior (C₁ ×ˢ C₂) := hhifix ▸ hS.h4_interior Ehi hhiC hhi1 hhi2
  have hxC₁ : xhat₁ ∈ C₁ := interior_subset hS.h3_mem₁
  have hxC₂ : xhat₂ ∈ C₂ := interior_subset hS.h3_mem₂
  have hE₂C : ((0 : X₁), xhat₂) ∈ C₁ ×ˢ C₂ := ⟨AppC.zero_mem hS.solid_C₁.1, hxC₂⟩
  have hE₁C : (xhat₁, (0 : X₂)) ∈ C₁ ×ˢ C₂ := ⟨hxC₁, AppC.zero_mem hS.solid_C₂.1⟩
  -- uniqueness of subsequential limits plus precompactness
  have hconv : ∀ x ∈ C₁ ×ˢ C₂, ∀ L : X₁ × X₂, (∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop →
      ∀ w, Tendsto (fun k => S^[ψ k] x) atTop (𝓝 w) → w = L) →
      Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 L) := fun x hx L h =>
    AppC.tendsto_of_isCompact_of_unique (isCompact_closure_range_iterate hS hx)
      (fun n => subset_closure (mem_range_self n)) L fun ψ hψ w hw => h ψ hψ w hw
  refine ⟨Elo, hloC, Ehi, hhiC, hlofix, hhifix, ?_, hord, ?_, ?_, ?_, ?_, ?_⟩
  · have := hS.h4_strong _ hE₂C Elo hloC ⟨hloE₂, fun h0 => hlo1 (by
      have h0' : Elo - ((0 : X₁), xhat₂) = 0 := h0
      simpa using congrArg Prod.fst h0')⟩ (Or.inr hloint)
    rwa [hlofix, hS.h3_fixed₂] at this
  · have := hS.h4_strong Ehi hhiC _ hE₁C ⟨hhiE₁, fun h0 => hhi2 (by
      have h0' : (xhat₁, (0 : X₂)) - Ehi = 0 := h0
      simpa using (congrArg Prod.snd h0').symm)⟩ (Or.inl hhiint)
    rwa [hhifix, hS.h3_fixed₁] at this
  · rintro x ⟨hx, -, hxlo⟩ hx1
    have hx2 : x.2 ≠ 0 := by
      intro h
      have h' := (sub_mem_K_iff.1 hxlo).2
      rw [h, zero_sub] at h'
      exact hlo2 (AppC.eq_zero_of_neg_mem hS.solid_P₂.1 (hS.C₂_subset hloC.2) h')
    refine hconv x hx Elo fun ψ hψ w hw => ?_
    have h1 := hlow x hx hx1 hx2 ψ hψ w hw
    have h2 : Elo - w ∈ P₁ ×ˢ (-P₂) := by
      refine AppC.sub_mem_of_tendsto hK hw tendsto_const_nhds fun k => ?_
      have := iterate_sub_mem_of_sub_mem hS hx hloC hxlo (ψ k)
      rwa [Function.iterate_fixed hlofix] at this
    exact AppC.eq_of_sub_mem_of_sub_mem hK h2 h1
  · rintro x ⟨hx, hxhi, -⟩ hx2
    have hx1 : x.1 ≠ 0 := by
      intro h
      have h' := (sub_mem_K_iff.1 hxhi).1
      rw [h, zero_sub] at h'
      exact hhi1 (AppC.eq_zero_of_neg_mem hS.solid_P₁.1 (hS.C₁_subset hhiC.1) h')
    refine hconv x hx Ehi fun ψ hψ w hw => ?_
    have h1 := hup x hx hx1 hx2 ψ hψ w hw
    have h2 : w - Ehi ∈ P₁ ×ˢ (-P₂) := by
      refine AppC.sub_mem_of_tendsto hK tendsto_const_nhds hw fun k => ?_
      have := iterate_sub_mem_of_sub_mem hS hhiC hx hxhi (ψ k)
      rwa [Function.iterate_fixed hhifix] at this
    exact AppC.eq_of_sub_mem_of_sub_mem hK h1 h2
  · intro x hx hx1 hx2 c hc
    rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hc
    obtain ⟨ψ, hψ, hlim⟩ := hc.tendsto_subseq
    refine ⟨(isClosed_prod_of_isCompetitionSystem hS).mem_of_tendsto hlim
      (Eventually.of_forall fun k => hS.mapsTo.iterate _ hx), ?_, ?_⟩
    · exact hlow x hx hx1 hx2 ψ hψ.tendsto_atTop c hlim
    · exact hup x hx hx1 hx2 ψ hψ.tendsto_atTop c hlim
  · intro heq x hx hx1 hx2
    refine hconv x hx Ehi fun ψ hψ w hw => ?_
    have h1 := hlow x hx hx1 hx2 ψ hψ w hw
    rw [heq] at h1
    exact AppC.eq_of_sub_mem_of_sub_mem hK (hup x hx hx1 hx2 ψ hψ w hw) h1

end ReactionDiffusionLib.LamLou.AppE

end
