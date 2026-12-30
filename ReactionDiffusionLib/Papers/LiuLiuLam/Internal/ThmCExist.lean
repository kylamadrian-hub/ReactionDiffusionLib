/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCParams
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVIPieces

/-!
# The explicit solution of (1.9)

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Definition 1.5 (p. 4) and Appendix C (pp. 42–45). The solution
of (1.9) is built from the right: `P₀` on `[c₁, ∞)` (envelope `s²/(4d₃) − r₃`, then the line of
slope `λ`), the envelope/line of slope `ζ₁` for `r₃(1 − a₃₁)` on `[c₂, c₁]`, and
`max(0, ·)` of the envelope/line of slope `μ` for `r₃(1 − a₃₂)` through `(c₂, ρ(c₂))` on
`[0, c₂]`. This file treats the configuration `ρ(c₂) ≤ c₂²/(4d₃) − r₃(1 − a₃₂)` (always the case
when `a₃₁ ≤ a₃₂`).

* `P0`, `P0'`, `muOf`, `rhoE`: the explicit functions;
* `isRhoNlp_rhoE`: `rhoE` solves (1.9) in that configuration.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

/-- The solution on `[c₁, ∞)`: the envelope for `λ = ∞`, else `rightPart`. -/
noncomputable def P0 (d r : ℝ) (lam : ℝ≥0∞) : ℝ → ℝ :=
  if lam = ⊤ then envelope d r else rightPart d r lam.toReal

/-- Its slope. -/
noncomputable def P0' (d : ℝ) (lam : ℝ≥0∞) (s : ℝ) : ℝ :=
  if lam = ⊤ then s / (2 * d) else rpDeriv d lam.toReal s

/-- The smaller slope of the line `μ s − d μ² − R₂` through `(c₂, V)`. -/
noncomputable def muOf (d R₂ c₂ V : ℝ) : ℝ :=
  (c₂ - Real.sqrt (c₂ ^ 2 - 4 * d * (V + R₂))) / (2 * d)

/-- The solution on `[c₂, c₁]`. -/
noncomputable def midE (d r a₁ c₁ : ℝ) (lam : ℝ≥0∞) : ℝ → ℝ :=
  rightPart d (r * (1 - a₁)) (zeta1 d r a₁ c₁ lam)

/-- The left slope. -/
noncomputable def muE (d r a₁ a₂ c₁ c₂ : ℝ) (lam : ℝ≥0∞) : ℝ :=
  muOf d (r * (1 - a₂)) c₂ (midE d r a₁ c₁ lam c₂)

/-- **The explicit solution** (configuration `ρ(c₂) ≤ E₂(c₂)`). -/
noncomputable def rhoE (d r a₁ a₂ c₁ c₂ : ℝ) (lam : ℝ≥0∞) (s : ℝ) : ℝ :=
  if s ≤ c₂ then max 0 (rightPart d (r * (1 - a₂)) (muE d r a₁ a₂ c₁ c₂ lam) s)
  else if s ≤ c₁ then midE d r a₁ c₁ lam s else P0 d r lam s

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}

theorem muOf_spec {d R₂ c₂ V : ℝ} (hd : 0 < d) (hV : V ≤ envelope d R₂ c₂) :
    clairautLine d R₂ (muOf d R₂ c₂ V) c₂ = V ∧ 2 * d * muOf d R₂ c₂ V ≤ c₂ := by
  have hD : 0 ≤ c₂ ^ 2 - 4 * d * (V + R₂) := by
    unfold envelope at hV
    have : V + R₂ ≤ c₂ ^ 2 / (4 * d) := by linarith
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set D := c₂ ^ 2 - 4 * d * (V + R₂) with hDdef
  have hk := Real.sq_sqrt hD
  have hk0 := Real.sqrt_nonneg D
  unfold muOf
  refine ⟨?_, ?_⟩
  · rw [clairautLine_eq_sub_sq _ _ _ _ hd.ne']
    have : (c₂ - Real.sqrt D) / (2 * d) - c₂ / (2 * d) = -(Real.sqrt D / (2 * d)) := by
      field_simp; ring
    rw [this, neg_sq, div_pow, hk, hDdef]
    field_simp
    ring
  · have : 2 * d * ((c₂ - Real.sqrt D) / (2 * d)) = c₂ - Real.sqrt D := by field_simp
    rw [this]; linarith

theorem zeta1_lt_half (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) :
    zeta1 d₃ r₃ a₃₁ c₁ lam < c₁ / (2 * d₃) := by
  unfold zeta1
  split_ifs
  · have : 0 < Real.sqrt (r₃ * a₃₁ / d₃) := Real.sqrt_pos.2 (by positivity)
    linarith
  · have : 0 < Real.sqrt ((c₁ - 2 * d₃ * lam.toReal) ^ 2 + 4 * d₃ * r₃ * a₃₁) :=
      Real.sqrt_pos.2 (by positivity)
    have : 0 < Real.sqrt ((c₁ - 2 * d₃ * lam.toReal) ^ 2 + 4 * d₃ * r₃ * a₃₁) / (2 * d₃) := by
      positivity
    linarith

theorem hasDerivAt_P0 (hd₃ : 0 < d₃) (s : ℝ) : HasDerivAt (P0 d₃ r₃ lam) (P0' d₃ lam s) s := by
  unfold P0 P0'
  split_ifs
  · exact hasDerivAt_envelope d₃ r₃ s hd₃.ne'
  · exact hasDerivAt_rightPart hd₃ s

theorem P0_residual (hd₃ : 0 < d₃) (s : ℝ) :
    P0 d₃ r₃ lam s - s * P0' d₃ lam s + d₃ * P0' d₃ lam s ^ 2 + r₃ = 0 := by
  unfold P0 P0'
  split_ifs
  · rw [envelope_residual _ _ _ _ hd₃.ne']; ring
  · exact rightPart_residual hd₃ s

theorem P0'_le_half (hd₃ : 0 < d₃) (s : ℝ) : 2 * d₃ * P0' d₃ lam s ≤ s := by
  unfold P0'
  split_ifs
  · field_simp; linarith
  · exact rpDeriv_le_half hd₃

theorem continuous_P0 : Continuous (P0 d₃ r₃ lam) := by
  unfold P0
  split_ifs
  · exact (contDiff_envelope d₃ r₃).continuous
  · exact continuous_rightPart

/-- Value, slope and positivity of `P₀` at `c₁` and beyond. -/
theorem P0_facts (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (hc₂ : 0 < c₂)
    (hc : c₂ < c₁) (hlam : 0 < lam) (hσ : sigma3 d₃ r₃ lam < c₂) :
    P0 d₃ r₃ lam c₁ = midE d₃ r₃ a₃₁ c₁ lam c₁ ∧
      zeta1 d₃ r₃ a₃₁ c₁ lam < P0' d₃ lam c₁ ∧ (∀ s, c₁ ≤ s → 0 ≤ P0 d₃ r₃ lam s) := by
  have h2 : 2 * Real.sqrt (d₃ * r₃) < c₂ := (two_sqrt_le_sigma3 hd₃ hr₃ hlam).trans_lt hσ
  have hhalf := zeta1_lt_half (c₁ := c₁) (lam := lam) hd₃ hr₃ ha₃₁
  unfold midE
  rcases eq_top_or_lt_top lam with rfl | hfin
  · obtain ⟨hv, hz⟩ := clairautLine_zeta1_top (c₁ := c₁) hd₃ hr₃ ha₃₁
    simp only [P0, P0', ite_true]
    refine ⟨by rw [rightPart_eq_of_le hz, hv], hhalf, fun s hs => ?_⟩
    unfold envelope
    have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d₃ * r₃)
    have : 4 * (d₃ * r₃) ≤ s ^ 2 := by nlinarith [Real.sqrt_nonneg (d₃ * r₃)]
    rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  · have hne : lam ≠ ⊤ := hfin.ne
    set l := lam.toReal with hl
    have hl0 : 0 < l := ENNReal.toReal_pos hlam.ne' hne
    have hlam' : lam = ENNReal.ofReal l := (ENNReal.ofReal_toReal hne).symm
    obtain ⟨hv, hz⟩ := clairautLine_zeta1_c₁ (c₁ := c₁) hd₃ hr₃ ha₃₁ hl0 hlam'
    simp only [P0, P0', hne, ite_false]
    refine ⟨by rw [rightPart_eq_of_le hz, hv], ?_, fun s hs => ?_⟩
    · unfold rpDeriv
      split_ifs with h
      · exact hhalf
      · push Not at h
        have := zeta1_lt (c₁ := c₁) hd₃ hr₃ ha₃₁ hl0 h
        rwa [← hlam'] at this
    · rw [hlam'] at hσ
      exact rightPart_nonneg hd₃ hr₃ hl0 (hσ.trans hc) s hs

/-- `ρ(s)/s → λ` for `P₀`. -/
theorem tendsto_P0 (hd₃ : 0 < d₃) (hlam : 0 < lam) :
    Tendsto (fun s => ENNReal.ofReal (P0 d₃ r₃ lam s / s)) atTop (𝓝 lam) := by
  rcases eq_top_or_lt_top lam with rfl | hfin
  · simp only [P0, ite_true]
    refine ENNReal.tendsto_ofReal_atTop.comp ?_
    have h1 : Tendsto (fun s : ℝ => s / (4 * d₃)) atTop atTop :=
      tendsto_id.atTop_div_const (by positivity)
    have h2 : Tendsto (fun s : ℝ => r₃ / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 := h1.atTop_add (h2.neg)
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    unfold envelope; field_simp; ring
  · have hne : lam ≠ ⊤ := hfin.ne
    set l := lam.toReal with hl
    simp only [P0, hne, ite_false]
    rw [show 𝓝 lam = 𝓝 (ENNReal.ofReal l) by rw [hl, ENNReal.ofReal_toReal hne]]
    refine ENNReal.tendsto_ofReal ?_
    have h2 : Tendsto (fun s : ℝ => (d₃ * l ^ 2 + r₃) / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun s : ℝ => l - (d₃ * l ^ 2 + r₃) / s) atTop (𝓝 (l - 0)) :=
      tendsto_const_nhds.sub h2
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (2 * d₃ * l))] with s hs
    have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs
    have hsl : 2 * d₃ * l ≤ s := (le_max_right _ _).trans hs.le
    rw [rightPart_eq_of_le hsl]
    unfold clairautLine; field_simp; ring

theorem calR_envelopes_of_eventually {s₀ R₀ : ℝ}
    (h : ∀ᶠ s in 𝓝 s₀, calR r₃ a₃₁ a₃₂ c₁ c₂ s = R₀) :
    limsup (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝 s₀) = R₀ ∧ liminf (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝 s₀) = R₀ :=
  ⟨by rw [limsup_congr h, limsup_const], by rw [liminf_congr h, liminf_const]⟩

theorem calR_envelopes_of_frequently (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    {s₀ R₀ : ℝ} (h : ∃ᶠ s in 𝓝 s₀, calR r₃ a₃₁ a₃₂ c₁ c₂ s = R₀) :
    R₀ ≤ limsup (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝 s₀) ∧ liminf (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝 s₀) ≤ R₀ := by
  have hb := abs_calR_le (c₁ := c₁) (c₂ := c₂) hr₃ ha₃₁ ha₃₂
  refine ⟨le_limsup_of_frequently_le (h.mono fun s hs => hs.ge)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun s => (le_abs_self _).trans (hb s))),
    liminf_le_of_frequently_le (h.mono fun s hs => hs.le)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun s => neg_le_of_abs_le (hb s)))⟩

/-- **Existence** (configuration `ρ(c₂) ≤ c₂²/(4d₃) − r₃(1 − a₃₂)`): `rhoE` solves (1.9). -/
theorem isRhoNlp_rhoE (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂)
    (hcfg : midE d₃ r₃ a₃₁ c₁ lam c₂ ≤ envelope d₃ (r₃ * (1 - a₃₂)) c₂) :
    IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam (rhoE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam) := by
  have ha₃₁1 : a₃₁ < 1 := by linarith
  have hR₁ : 0 < r₃ * (1 - a₃₁) := by nlinarith
  have hR₂ : 0 < r₃ * (1 - a₃₂) := by nlinarith
  obtain ⟨hζc₁, hmid, hζ0⟩ := zeta1_facts (c₁ := c₁) hd₃ hr₃ ha₃₁ ha₃₁1 hc₂ hc hlam hσ
  obtain ⟨hP0c₁, hζl, hP0nn⟩ := P0_facts (c₁ := c₁) hd₃ hr₃ ha₃₁ hc₂ hc hlam hσ
  set ζ := zeta1 d₃ r₃ a₃₁ c₁ lam with hζ
  set M := midE d₃ r₃ a₃₁ c₁ lam with hM
  have hMdef : M = rightPart d₃ (r₃ * (1 - a₃₁)) ζ := rfl
  set μ := muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam with hμdef
  set ρ := rhoE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam with hρ
  have hV : 0 < M c₂ := hmid c₂ le_rfl hc.le
  obtain ⟨hμline, hμc₂⟩ := muOf_spec (R₂ := r₃ * (1 - a₃₂)) hd₃ hcfg
  have hμline' : clairautLine d₃ (r₃ * (1 - a₃₂)) μ c₂ = M c₂ := hμline
  have hμ0 : 0 < μ := pos_of_clairautLine hd₃ hR₂ hc₂.le (hμline'.symm ▸ hV)
  have hμc₂' : 2 * d₃ * μ ≤ c₂ := hμc₂
  have hRP₂ : rightPart d₃ (r₃ * (1 - a₃₂)) μ c₂ = M c₂ := by
    rw [rightPart_eq_of_le hμc₂']; exact hμline'
  -- the three pieces of `ρ`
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
    have := Continuous.if_le (continuous_const.max continuous_rightPart) hin continuous_id
      continuous_const (f' := fun s => max 0 (rightPart d₃ (r₃ * (1 - a₃₂)) μ s))
      (fun x hx => by
        have hx' : x = c₂ := hx
        rw [hx', ite_eq_left hc.le, hRP₂, max_eq_right hV.le])
    exact this
  have hnn : ∀ s, 0 ≤ s → 0 ≤ ρ s := by
    intro s _
    rcases le_or_gt s c₂ with h1 | h1
    · rw [hρl s h1]; exact le_max_left _ _
    rcases le_or_gt s c₁ with h2 | h2
    · rw [hρm s h1 h2]; exact (hmid s h1.le h2).le
    · rw [hρr s h2]; exact hP0nn s h2.le
  -- the junction at `c₂`
  have hl₂ : ∀ᶠ s in 𝓝[<] c₂, ρ s = rightPart d₃ (r₃ * (1 - a₃₂)) μ s := by
    have hev : ∀ᶠ s in 𝓝 c₂, 0 < rightPart d₃ (r₃ * (1 - a₃₂)) μ s :=
      (continuous_rightPart.tendsto c₂).eventually (eventually_gt_nhds (by rw [hRP₂]; exact hV))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with s hs hp
    rw [hρl s (le_of_lt hs), max_eq_right hp.le]
  have hr₂ : ∀ᶠ s in 𝓝[>] c₂, ρ s = M s := by
    filter_upwards [Ioo_mem_nhdsGT hc] with s hs
    exact hρm s hs.1 hs.2.le
  have hdμ : HasDerivAt (rightPart d₃ (r₃ * (1 - a₃₂)) μ) μ c₂ := by
    have := hasDerivAt_rightPart (R₀ := r₃ * (1 - a₃₂)) (l := μ) hd₃ c₂
    rwa [rpDeriv_of_le hd₃ hμc₂'] at this
  set ν := rpDeriv d₃ ζ c₂ with hνdef
  have hdν : HasDerivAt M ν c₂ := hasDerivAt_rightPart hd₃ c₂
  have hresν : M c₂ - c₂ * ν + d₃ * ν ^ 2 + r₃ * (1 - a₃₁) = 0 := rightPart_residual hd₃ c₂
  have hν : 2 * d₃ * ν ≤ c₂ := rpDeriv_le_half hd₃
  have hfreq₂ : ∃ᶠ s in 𝓝 c₂, calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ * (1 - a₃₁) := by
    have : ∀ᶠ s in 𝓝[>] c₂, calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ * (1 - a₃₁) :=
      Filter.Eventually.mono (Ioo_mem_nhdsGT hc) fun s hs => calR_eq_of_mem hs.1 hs.2.le
    exact this.frequently.filter_mono nhdsWithin_le_nhds
  obtain ⟨hlimsup₂, hliminf₂⟩ := calR_envelopes_of_frequently hr₃ ha₃₁ ha₃₂ hfreq₂
  have hsupc₂ : SupData d₃ (calR r₃ a₃₁ a₃₂ c₁ c₂) ρ c₂ :=
    ⟨_, M, μ, ν, hdμ, hdν, by rw [hRP₂, hρc₂], hρc₂.symm, hl₂.mono fun s hs => hs.le,
      hr₂.mono fun s hs => hs.le, fun q _ hq2 => by
        rw [hρc₂]
        have := residual_nonneg_of_le hd₃ hresν hν hq2
        linarith⟩
  have hsubc₂ : SubData d₃ (calR r₃ a₃₁ a₃₂ c₁ c₂) ρ c₂ :=
    ⟨_, M, μ, ν, hdμ, hdν, by rw [hRP₂, hρc₂], hρc₂.symm, hl₂.mono fun s hs => hs.ge,
      hr₂.mono fun s hs => hs.ge, fun q hq1 hq2 => by
        rw [hρc₂]
        have h3 : d₃ * q ≤ d₃ * μ := mul_le_mul_of_nonneg_left hq2 hd₃.le
        have := residual_nonpos_of_ge hresν hq1 (by linarith)
        linarith⟩
  -- the junction at `c₁`
  have hl₁ : ∀ᶠ s in 𝓝[<] c₁, ρ s = M s := by
    filter_upwards [Ioo_mem_nhdsLT hc] with s hs
    exact hρm s hs.1 hs.2.le
  have hr₁ : ∀ᶠ s in 𝓝[>] c₁, ρ s = P0 d₃ r₃ lam s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hρr s hs
  have hdζ : HasDerivAt M ζ c₁ := by
    have := hasDerivAt_rightPart (R₀ := r₃ * (1 - a₃₁)) (l := ζ) hd₃ c₁
    rwa [rpDeriv_of_le hd₃ hζc₁] at this
  have hdP := hasDerivAt_P0 (r₃ := r₃) (lam := lam) hd₃ c₁
  have hresP := P0_residual (r₃ := r₃) (lam := lam) hd₃ c₁
  have hlp := P0'_le_half (lam := lam) hd₃ c₁
  have hfreq₁ : ∃ᶠ s in 𝓝 c₁, calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ := by
    have : ∀ᶠ s in 𝓝[>] c₁, calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ :=
      Filter.Eventually.mono self_mem_nhdsWithin fun s hs => calR_eq_of_gt hc hs
    exact this.frequently.filter_mono nhdsWithin_le_nhds
  obtain ⟨hlimsup₁, -⟩ := calR_envelopes_of_frequently hr₃ ha₃₁ ha₃₂ hfreq₁
  have hsupc₁ : SupData d₃ (calR r₃ a₃₁ a₃₂ c₁ c₂) ρ c₁ :=
    ⟨M, P0 d₃ r₃ lam, ζ, P0' d₃ lam c₁, hdζ, hdP, hρc₁.symm, by rw [hP0c₁, hρc₁],
      hl₁.mono fun s hs => hs.le, hr₁.mono fun s hs => hs.le, fun q _ hq2 => by
        rw [hρc₁, ← hP0c₁]
        have := residual_nonneg_of_le hd₃ hresP hlp hq2
        linarith⟩
  have hsubc₁ : SubData d₃ (calR r₃ a₃₁ a₃₂ c₁ c₂) ρ c₁ :=
    ⟨M, P0 d₃ r₃ lam, ζ, P0' d₃ lam c₁, hdζ, hdP, hρc₁.symm, by rw [hP0c₁, hρc₁],
      hl₁.mono fun s hs => hs.ge, hr₁.mono fun s hs => hs.ge,
      fun q hq1 hq2 => absurd (hq1.trans hq2) (not_le.2 hζl)⟩
  have hR := calR_locBdd (c₁ := c₁) (c₂ := c₂) hr₃ ha₃₁ ha₃₂ (Ioi (0 : ℝ))
  refine ⟨hnn, isSpeedVISolution_of_pieces isOpen_Ioi hR hcont.continuousOn
    (fun s hs => hnn s (le_of_lt hs)) ?_ ?_, ?_, ?_⟩
  · -- super data
    intro s₀ hs₀
    have hs₀' : (0 : ℝ) < s₀ := hs₀
    rcases lt_trichotomy s₀ c₂ with h | h₂ | h
    · have heq : ∀ᶠ s in 𝓝 s₀, ρ s = max 0 (rightPart d₃ (r₃ * (1 - a₃₂)) μ s) :=
        (eventually_lt_nhds h).mono fun s hs => hρl s hs.le
      have hRe := calR_envelopes_of_eventually (c₁ := c₁) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
        ((eventually_lt_nhds h).mono fun s hs => calR_eq_of_lt hs)
      exact supData_maxZero hd₃ hR₂ hμ0 hs₀' heq hRe.1.ge
    · rw [h₂]; exact hsupc₂
    rcases lt_trichotomy s₀ c₁ with h' | h₁ | h'
    · have heq : ∀ᶠ s in 𝓝 s₀, ρ s = M s :=
        Filter.Eventually.mono (Ioo_mem_nhds h h') fun s hs => hρm s hs.1 hs.2.le
      have hRe := calR_envelopes_of_eventually (c₁ := c₁) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
        (Filter.Eventually.mono (Ioo_mem_nhds h h') fun s hs => calR_eq_of_mem hs.1 hs.2.le)
      exact supData_rightPart hd₃ heq hRe.1.ge
    · rw [h₁]; exact hsupc₁
    · have heq : ∀ᶠ s in 𝓝 s₀, ρ s = P0 d₃ r₃ lam s :=
        (eventually_gt_nhds h').mono fun s hs => hρr s hs
      have hRe := calR_envelopes_of_eventually (c₁ := c₁) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
        ((eventually_gt_nhds h').mono fun s hs => calR_eq_of_gt hc hs)
      refine supData_of_eventuallyEq (hasDerivAt_P0 hd₃ s₀) heq ?_
      rw [heq.self_of_nhds, hRe.1]
      linarith [P0_residual (r₃ := r₃) (lam := lam) hd₃ s₀]
  · -- sub data
    intro s₀ hs₀ hpos
    rcases lt_trichotomy s₀ c₂ with h | h₂ | h
    · have heq : ∀ᶠ s in 𝓝 s₀, ρ s = max 0 (rightPart d₃ (r₃ * (1 - a₃₂)) μ s) :=
        (eventually_lt_nhds h).mono fun s hs => hρl s hs.le
      have hRe := calR_envelopes_of_eventually (c₁ := c₁) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
        ((eventually_lt_nhds h).mono fun s hs => calR_eq_of_lt hs)
      exact subData_maxZero hd₃ heq hRe.2.le hpos
    · rw [h₂]; exact hsubc₂
    rcases lt_trichotomy s₀ c₁ with h' | h₁ | h'
    · have heq : ∀ᶠ s in 𝓝 s₀, ρ s = M s :=
        Filter.Eventually.mono (Ioo_mem_nhds h h') fun s hs => hρm s hs.1 hs.2.le
      have hRe := calR_envelopes_of_eventually (c₁ := c₁) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
        (Filter.Eventually.mono (Ioo_mem_nhds h h') fun s hs => calR_eq_of_mem hs.1 hs.2.le)
      exact subData_rightPart hd₃ heq hRe.2.le
    · rw [h₁]; exact hsubc₁
    · have heq : ∀ᶠ s in 𝓝 s₀, ρ s = P0 d₃ r₃ lam s :=
        (eventually_gt_nhds h').mono fun s hs => hρr s hs
      have hRe := calR_envelopes_of_eventually (c₁ := c₁) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
        ((eventually_gt_nhds h').mono fun s hs => calR_eq_of_gt hc hs)
      refine subData_of_eventuallyEq (hasDerivAt_P0 hd₃ s₀) heq ?_
      rw [heq.self_of_nhds, hRe.2]
      linarith [P0_residual (r₃ := r₃) (lam := lam) hd₃ s₀]
  · -- `ρ 0 = 0`
    rw [hρl 0 hc₂.le, rightPart, ite_eq_left (by positivity : (0 : ℝ) ≤ 2 * d₃ * μ)]
    unfold envelope
    apply max_eq_left
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_sub,
      Left.neg_nonpos_iff]
    exact hR₂.le
  · -- growth
    refine (tendsto_P0 (r₃ := r₃) hd₃ hlam).congr' ?_
    filter_upwards [eventually_gt_atTop c₁] with s hs
    rw [hρr s hs]

end LiuLiuLam.Internal
