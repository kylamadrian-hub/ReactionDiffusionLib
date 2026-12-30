/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCExist
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Solutions of (1.9) are positive beyond the free boundary point (case `a₃₁ ≤ a₃₂`)

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Propositions C.1–C.2 (pp. 42–45), lower half. When
`a₃₁ ≤ a₃₂` all kinks of the explicit solution `rhoE` are convex, so `rhoE` is a lower barrier
(touched from below at its positive points by `C¹` sub-solutions); comparison with any solution
`ρ` of (1.9) gives `rhoE ≤ ρ`.

* `contDiff_rightPart`, `rpDeriv_eq_min`: regularity of the pieces;
* `isSlopedLowerBarrier_rhoE`: `rhoE` is a lower barrier on `(0, ∞)`;
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}

theorem rpDeriv_eq_min {d l s : ℝ} (hd : 0 < d) : rpDeriv d l s = min (s / (2 * d)) l := by
  unfold rpDeriv
  split_ifs with h
  · rw [min_eq_left]; rw [div_le_iff₀ (by positivity)]; linarith
  · push Not at h
    rw [min_eq_right]; rw [le_div_iff₀ (by positivity)]; linarith

theorem continuous_rpDeriv {d l : ℝ} (hd : 0 < d) : Continuous (rpDeriv d l) := by
  have : rpDeriv d l = fun s => min (s / (2 * d)) l := funext fun s => rpDeriv_eq_min hd
  rw [this]; fun_prop

theorem contDiff_rightPart {d R₀ l : ℝ} (hd : 0 < d) : ContDiff ℝ 1 (rightPart d R₀ l) := by
  rw [contDiff_one_iff_deriv]
  have hderiv : deriv (rightPart d R₀ l) = rpDeriv d l :=
    funext fun s => (hasDerivAt_rightPart hd s).deriv
  exact ⟨fun s => (hasDerivAt_rightPart hd s).differentiableAt,
    hderiv ▸ continuous_rpDeriv hd⟩

theorem contDiff_P0 (hd₃ : 0 < d₃) : ContDiff ℝ 1 (P0 d₃ r₃ lam) := by
  unfold P0; split_ifs
  · exact contDiff_envelope d₃ r₃
  · exact contDiff_rightPart hd₃

theorem P0'_mono (hd₃ : 0 < d₃) {s t : ℝ} (hst : s ≤ t) : P0' d₃ lam s ≤ P0' d₃ lam t := by
  unfold P0'; split_ifs
  · exact div_le_div_of_nonneg_right hst (by positivity)
  · rw [rpDeriv_eq_min hd₃, rpDeriv_eq_min hd₃]
    exact min_le_min_right _ (div_le_div_of_nonneg_right hst (by positivity))

theorem limsup_calR_le (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) {s₀ A : ℝ}
    (h : ∀ᶠ s in 𝓝 s₀, calR r₃ a₃₁ a₃₂ c₁ c₂ s ≤ A) :
    limsup (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝 s₀) ≤ A := by
  have hb := abs_calR_le (c₁ := c₁) (c₂ := c₂) hr₃ ha₃₁ ha₃₂
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _
    (Eventually.of_forall fun s => neg_le_of_abs_le (hb s))) h

theorem calR_le_r (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (s : ℝ) :
    calR r₃ a₃₁ a₃₂ c₁ c₂ s ≤ r₃ := by
  unfold calR
  have h1 : 0 ≤ (Set.Icc c₂ c₁).indicator (fun _ => (1 : ℝ)) s := by
    by_cases hs : s ∈ Set.Icc c₂ c₁ <;> simp [hs]
  have h2 : 0 ≤ (Set.Iic c₂).indicator (fun _ => (1 : ℝ)) s := by
    by_cases hs : s ∈ Set.Iic c₂ <;> simp [hs]
  nlinarith [mul_nonneg ha₃₁.le h1, mul_nonneg ha₃₂.le h2]

theorem calR_le_R₁ (hr₃ : 0 < r₃) (ha₃₂ : 0 < a₃₂) (ha : a₃₁ ≤ a₃₂) {s : ℝ}
    (hs : s ≤ c₁) : calR r₃ a₃₁ a₃₂ c₁ c₂ s ≤ r₃ * (1 - a₃₁) := by
  unfold calR
  by_cases h1 : s ∈ Set.Icc c₂ c₁
  · by_cases h2 : s ∈ Set.Iic c₂
    · simp [h1, h2]; nlinarith
    · simp [h1, h2]
  · have h2 : s ∈ Set.Iic c₂ := by
      by_contra h2
      exact h1 ⟨le_of_lt (not_le.1 h2), hs⟩
    simp [h1, h2]; nlinarith

theorem eventually_of_left_right {p : ℝ → Prop} {x : ℝ} (hl : ∀ᶠ s in 𝓝[<] x, p s)
    (hr : ∀ᶠ s in 𝓝[≥] x, p s) : ∀ᶠ s in 𝓝 x, p s := by
  rw [← nhdsLT_sup_nhdsGE]; exact Filter.eventually_sup.2 ⟨hl, hr⟩

/-- **`rhoE` is a lower barrier** when `a₃₁ ≤ a₃₂` (all kinks convex). -/
theorem isSlopedLowerBarrier_rhoE (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂)
    (hcfg : midE d₃ r₃ a₃₁ c₁ lam c₂ ≤ envelope d₃ (r₃ * (1 - a₃₂)) c₂) (ha : a₃₁ ≤ a₃₂) :
    ∃ m > 0, IsSlopedLowerBarrier d₃ (calR r₃ a₃₁ a₃₂ c₁ c₂) (Ioi 0)
      (rhoE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam) m := by
  have ha₃₁1 : a₃₁ < 1 := by linarith
  have hR₁ : 0 < r₃ * (1 - a₃₁) := by nlinarith
  have hR₂ : 0 < r₃ * (1 - a₃₂) := by nlinarith
  obtain ⟨hζc₁, hmid, hζ0⟩ := zeta1_facts (c₁ := c₁) hd₃ hr₃ ha₃₁ ha₃₁1 hc₂ hc hlam hσ
  obtain ⟨hP0c₁, hζl, hP0nn⟩ := P0_facts (c₁ := c₁) hd₃ hr₃ ha₃₁ hc₂ hc hlam hσ
  set ζ := zeta1 d₃ r₃ a₃₁ c₁ lam with hζ
  set M := midE d₃ r₃ a₃₁ c₁ lam with hM
  set μ := muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam with hμdef
  set ρ := rhoE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam with hρ
  have hV : 0 < M c₂ := hmid c₂ le_rfl hc.le
  obtain ⟨hμline, hμc₂⟩ := muOf_spec (R₂ := r₃ * (1 - a₃₂)) hd₃ hcfg
  have hμline' : clairautLine d₃ (r₃ * (1 - a₃₂)) μ c₂ = M c₂ := hμline
  have hμc₂' : 2 * d₃ * μ ≤ c₂ := hμc₂
  have hμ0 : 0 < μ := pos_of_clairautLine hd₃ hR₂ hc₂.le (hμline'.symm ▸ hV)
  have hRP₂ : rightPart d₃ (r₃ * (1 - a₃₂)) μ c₂ = M c₂ := by
    rw [rightPart_eq_of_le hμc₂']; exact hμline'
  have hρl : ∀ s, s ≤ c₂ → ρ s = max 0 (rightPart d₃ (r₃ * (1 - a₃₂)) μ s) := fun s hs => by
    simp only [hρ, rhoE, hs, ite_true]; rfl
  have hρm : ∀ s, c₂ < s → s ≤ c₁ → ρ s = M s := fun s h1 h2 => by
    simp only [hρ, rhoE, not_le.2 h1, h2, ite_true, ite_false]; rfl
  have hρr : ∀ s, c₁ < s → ρ s = P0 d₃ r₃ lam s := fun s h1 => by
    simp only [hρ, rhoE, not_le.2 (hc.trans h1), not_le.2 h1, ite_false]
  have hρc₂ : ρ c₂ = M c₂ := by rw [hρl c₂ le_rfl, hRP₂, max_eq_right hV.le]
  have hρc₁ : ρ c₁ = M c₁ := hρm c₁ hc le_rfl
  have hcont : Continuous ρ := by
    have hin : Continuous fun s => if s ≤ c₁ then M s else P0 d₃ r₃ lam s :=
      Continuous.if_le continuous_rightPart continuous_P0 continuous_id continuous_const
        (fun x hx => by have hx' : x = c₁ := hx; rw [hx', hP0c₁])
    exact Continuous.if_le (continuous_const.max continuous_rightPart) hin continuous_id
      continuous_const (f' := fun s => max 0 (rightPart d₃ (r₃ * (1 - a₃₂)) μ s))
      (fun x hx => by
        have hx' : x = c₂ := hx
        rw [hx', ite_eq_left hc.le, hRP₂, max_eq_right hV.le])
  -- the slopes at `c₂`
  set ν := rpDeriv d₃ ζ c₂ with hνdef
  have hresν : M c₂ - c₂ * ν + d₃ * ν ^ 2 + r₃ * (1 - a₃₁) = 0 := rightPart_residual hd₃ c₂
  have hν : 2 * d₃ * ν ≤ c₂ := rpDeriv_le_half hd₃
  have hresμ : M c₂ - c₂ * μ + d₃ * μ ^ 2 + r₃ * (1 - a₃₂) = 0 := by
    rw [← hμline']; unfold clairautLine; ring
  have hR₁₂ : r₃ * (1 - a₃₂) ≤ r₃ * (1 - a₃₁) := by nlinarith
  have hμν : μ ≤ ν := by
    by_contra hlt
    push Not at hlt
    have h1 : (ν - μ) * (c₂ - d₃ * (ν + μ)) = r₃ * (1 - a₃₁) - r₃ * (1 - a₃₂) := by
      linear_combination hresμ - hresν
    have h2 : 0 < c₂ - d₃ * (ν + μ) := by nlinarith
    have h3 : (ν - μ) * (c₂ - d₃ * (ν + μ)) < 0 := mul_neg_of_neg_of_pos (by linarith) h2
    linarith
  -- `M ≤ ρ` to the left of `c₂`
  have hMleft : ∀ᶠ s in 𝓝[<] c₂, M s ≤ rightPart d₃ (r₃ * (1 - a₃₂)) μ s := by
    rcases lt_or_eq_of_le hμν with hlt | heq
    · have hdμ : HasDerivAt (rightPart d₃ (r₃ * (1 - a₃₂)) μ) μ c₂ := by
        have := hasDerivAt_rightPart (R₀ := r₃ * (1 - a₃₂)) (l := μ) hd₃ c₂
        rwa [rpDeriv_of_le hd₃ hμc₂'] at this
      have hG : HasDerivAt (fun s => M s - rightPart d₃ (r₃ * (1 - a₃₂)) μ s) (ν - μ) c₂ :=
        (hasDerivAt_rightPart (R₀ := r₃ * (1 - a₃₁)) (l := ζ) hd₃ c₂).sub hdμ
      obtain ⟨hl, -⟩ := eventually_neg_left_pos_right hG (by linarith) (by
        show M c₂ - rightPart d₃ (r₃ * (1 - a₃₂)) μ c₂ = 0
        rw [hRP₂]; ring)
      exact hl.mono fun s hs => by linarith
    · have hR : r₃ * (1 - a₃₁) = r₃ * (1 - a₃₂) := by
        rw [← heq] at hresν; linarith
      refine Filter.Eventually.mono self_mem_nhdsWithin fun s hs => le_of_eq ?_
      have hs' : s ≤ c₂ := le_of_lt hs
      simp only [hM, midE, hR]
      by_cases hζc : 2 * d₃ * ζ ≤ c₂
      · have : ν = ζ := rpDeriv_of_le hd₃ hζc
        have hζμ : ζ = μ := by rw [heq, this]
        exact congrArg (fun l => rightPart d₃ (r₃ * (1 - a₃₂)) l s) hζμ
      · push Not at hζc
        have hνc : ν = c₂ / (2 * d₃) := by
          rw [hνdef]; unfold rpDeriv; rw [ite_eq_left hζc.le]
        have h2μ : 2 * d₃ * μ = c₂ := by rw [heq, hνc]; field_simp
        unfold rightPart
        rw [ite_eq_left (hs'.trans hζc.le), ite_eq_left (hs'.trans h2μ.ge)]
  have hdM : ∀ s, HasDerivAt M (rpDeriv d₃ ζ s) s := fun s => hasDerivAt_rightPart hd₃ s
  set m := min (min μ (r₃ * (1 - a₃₂) / c₂)) (min (min (c₂ / (2 * d₃)) ζ) (P0' d₃ lam c₁))
    with hm
  have hP0'pos : 0 < P0' d₃ lam c₁ := hζ0.trans hζl
  refine ⟨m, by positivity, hcont.continuousOn, fun s₀ hs₀ hpos => ?_⟩
  have hs₀' : (0 : ℝ) < s₀ := hs₀
  have hm1 : m ≤ μ := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ r₃ * (1 - a₃₂) / c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ c₂ / (2 * d₃) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hm4 : m ≤ ζ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hm5 : m ≤ P0' d₃ lam c₁ := (min_le_right _ _).trans (min_le_right _ _)
  rcases lt_trichotomy s₀ c₂ with h | h₂ | h
  · -- left region
    have hρs := hρl s₀ h.le
    have hrp : 0 < rightPart d₃ (r₃ * (1 - a₃₂)) μ s₀ := by
      rcases le_or_gt (rightPart d₃ (r₃ * (1 - a₃₂)) μ s₀) 0 with h0 | h0
      · rw [hρs, max_eq_left h0] at hpos; exact absurd hpos (lt_irrefl _)
      · exact h0
    have hRe := calR_envelopes_of_eventually (c₁ := c₁) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
      ((eventually_lt_nhds h).mono fun s hs => calR_eq_of_lt hs)
    refine ⟨rightPart d₃ (r₃ * (1 - a₃₂)) μ, contDiff_rightPart hd₃, by
      rw [hρs, max_eq_right hrp.le], ?_, ?_, ?_⟩
    · filter_upwards [eventually_lt_nhds h] with s hs
      rw [hρl s hs.le]; exact le_max_right _ _
    · rw [(hasDerivAt_rightPart hd₃ s₀).deriv, rpDeriv_eq_min hd₃]
      refine le_min ?_ (hm1)
      have henv := rightPart_le_envelope (R₀ := r₃ * (1 - a₃₂)) (l := μ) (s := s₀) hd₃
      unfold envelope at henv
      have h4 : 4 * d₃ * (r₃ * (1 - a₃₂)) < s₀ ^ 2 := by
        have : r₃ * (1 - a₃₂) < s₀ ^ 2 / (4 * d₃) := by linarith
        rw [lt_div_iff₀ (by positivity)] at this; linarith
      refine hm2.trans ?_
      rw [div_le_div_iff₀ hc₂ (by positivity)]
      nlinarith
    · rw [(hasDerivAt_rightPart hd₃ s₀).deriv, hRe.1, hρs, max_eq_right hrp.le]
      linarith [rightPart_residual (R₀ := r₃ * (1 - a₃₂)) (l := μ) hd₃ s₀]
  · -- the junction at `c₂`
    rw [h₂] at hpos ⊢
    have hlim : limsup (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝 c₂) ≤ r₃ * (1 - a₃₁) :=
      limsup_calR_le hr₃ ha₃₁ ha₃₂ ((eventually_lt_nhds hc).mono fun s hs =>
        calR_le_R₁ hr₃ ha₃₂ ha hs.le)
    refine ⟨M, contDiff_rightPart hd₃, hρc₂.symm, ?_, ?_, ?_⟩
    · refine eventually_of_left_right ?_ ?_
      · filter_upwards [hMleft, self_mem_nhdsWithin] with s hs1 hs2
        rw [hρl s (le_of_lt hs2)]; exact hs1.trans (le_max_right _ _)
      · filter_upwards [Ico_mem_nhdsGE hc] with s hs
        rcases eq_or_lt_of_le hs.1 with hs1 | hs1
        · rw [← hs1, hρc₂]
        · rw [hρm s hs1 hs.2.le]
    · rw [(hdM c₂).deriv, rpDeriv_eq_min hd₃]
      exact le_min hm3 hm4
    · rw [(hdM c₂).deriv, hρc₂]
      change M c₂ - c₂ * ν + d₃ * ν ^ 2 + _ ≤ 0
      linarith
  rcases lt_trichotomy s₀ c₁ with h' | h₁ | h'
  · -- middle region
    have hRe := calR_envelopes_of_eventually (c₁ := c₁) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
      (Filter.Eventually.mono (Ioo_mem_nhds h h') fun s hs => calR_eq_of_mem hs.1 hs.2.le)
    refine ⟨M, contDiff_rightPart hd₃, (hρm s₀ h h'.le).symm, ?_, ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhds h h'] with s hs
      rw [hρm s hs.1 hs.2.le]
    · rw [(hdM s₀).deriv, rpDeriv_eq_min hd₃]
      refine le_min (hm3.trans (div_le_div_of_nonneg_right h.le (by positivity))) hm4
    · rw [(hdM s₀).deriv, hRe.1, hρm s₀ h h'.le]
      have hres : M s₀ - s₀ * rpDeriv d₃ ζ s₀ + d₃ * rpDeriv d₃ ζ s₀ ^ 2 + r₃ * (1 - a₃₁) = 0 :=
        rightPart_residual hd₃ s₀
      linarith
  · -- the junction at `c₁`
    rw [h₁] at hpos ⊢
    have hlim : limsup (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝 c₁) ≤ r₃ :=
      limsup_calR_le hr₃ ha₃₁ ha₃₂ (Eventually.of_forall fun s => calR_le_r hr₃ ha₃₁ ha₃₂ s)
    have hdζ : HasDerivAt M ζ c₁ := by
      have := hasDerivAt_rightPart (R₀ := r₃ * (1 - a₃₁)) (l := ζ) hd₃ c₁
      rwa [rpDeriv_of_le hd₃ hζc₁] at this
    have hG : HasDerivAt (fun s => P0 d₃ r₃ lam s - M s) (P0' d₃ lam c₁ - ζ) c₁ :=
      (hasDerivAt_P0 (r₃ := r₃) (lam := lam) hd₃ c₁).sub hdζ
    obtain ⟨hl, -⟩ := eventually_neg_left_pos_right hG (by linarith) (by
      show P0 d₃ r₃ lam c₁ - M c₁ = 0
      rw [hP0c₁]; ring)
    refine ⟨P0 d₃ r₃ lam, contDiff_P0 hd₃, by rw [hP0c₁, hρc₁], ?_, ?_, ?_⟩
    · refine eventually_of_left_right ?_ ?_
      · filter_upwards [hl, Ioo_mem_nhdsLT hc] with s hs1 hs2
        rw [hρm s hs2.1 hs2.2.le]; linarith
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rcases eq_or_lt_of_le (mem_Ici.1 hs) with hs1 | hs1
        · rw [← hs1, hρc₁, hP0c₁]
        · rw [hρr s hs1]
    · rw [(hasDerivAt_P0 hd₃ c₁).deriv]; exact hm5
    · rw [(hasDerivAt_P0 hd₃ c₁).deriv, hρc₁, ← hP0c₁]
      linarith [P0_residual (r₃ := r₃) (lam := lam) hd₃ c₁]
  · -- right region
    have hRe := calR_envelopes_of_eventually (c₁ := c₁) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
      ((eventually_gt_nhds h').mono fun s hs => calR_eq_of_gt hc hs)
    refine ⟨P0 d₃ r₃ lam, contDiff_P0 hd₃, (hρr s₀ h').symm, ?_, ?_, ?_⟩
    · filter_upwards [eventually_gt_nhds h'] with s hs
      rw [hρr s hs]
    · rw [(hasDerivAt_P0 hd₃ s₀).deriv]; exact hm5.trans (P0'_mono hd₃ h'.le)
    · rw [(hasDerivAt_P0 hd₃ s₀).deriv, hRe.1, hρr s₀ h']
      linarith [P0_residual (r₃ := r₃) (lam := lam) hd₃ s₀]

end LiuLiuLam.Internal
