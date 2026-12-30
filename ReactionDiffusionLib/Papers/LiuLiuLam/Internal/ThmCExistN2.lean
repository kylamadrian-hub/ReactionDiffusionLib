/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCExistN

/-!
# Existence for (1.9) when `ℓ_{ζ₁}(c₂) > E₂(c₂)`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Definition 1.5 (p. 4) and Appendix C (pp. 42–45):

* `isRhoNlp_rhoN`: `rhoN` solves (1.9) when the solution on `[c₂, c₁]` built from `ζ₁` would take
  at `c₂` a value above `c₂²/(4d₃) − r₃(1 − a₃₂)`.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}

/-- **Existence** when `midE(c₂) > E₂(c₂)`. -/
theorem isRhoNlp_rhoN (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂)
    (hN : envelope d₃ (r₃ * (1 - a₃₂)) c₂ < midE d₃ r₃ a₃₁ c₁ lam c₂) :
    IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam (rhoN d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam) := by
  have ha₃₁1 : a₃₁ < 1 := by linarith
  have hR₁ : 0 < r₃ * (1 - a₃₁) := by nlinarith
  have hR₂ : 0 < r₃ * (1 - a₃₂) := by nlinarith
  have hc₂' := sqrt_lt_c₂_of_sigma3_lt hd₃ hr₃ ha₃₂ hlam hσ
  obtain ⟨hζc₁, hmid, hζ0⟩ := zeta1_facts (c₁ := c₁) hd₃ hr₃ ha₃₁ ha₃₁1 hc₂ hc hlam hσ
  obtain ⟨hP0c₁, hζl, hP0nn⟩ := P0_facts (c₁ := c₁) hd₃ hr₃ ha₃₁ hc₂ hc hlam hσ
  set ζ := zeta1 d₃ r₃ a₃₁ c₁ lam with hζ
  set M := midE d₃ r₃ a₃₁ c₁ lam with hM
  set ζ₂ := zeta2 d₃ r₃ a₃₁ a₃₂ c₂ with hζ₂
  set N := nfE d₃ r₃ a₃₁ a₃₂ c₂ with hNdef
  set ρ := rhoN d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam with hρ
  set RP := rightPart d₃ (r₃ * (1 - a₃₂)) (c₂ / (2 * d₃)) with hRPdef
  -- the configuration forces `a₃₂ < a₃₁`
  have ha : a₃₂ < a₃₁ := by
    by_contra h
    push Not at h
    have h1 : M c₂ ≤ envelope d₃ (r₃ * (1 - a₃₁)) c₂ := rightPart_le_envelope hd₃
    have h2 : envelope d₃ (r₃ * (1 - a₃₁)) c₂ ≤ envelope d₃ (r₃ * (1 - a₃₂)) c₂ := by
      unfold envelope; nlinarith
    linarith
  have hE₂ : 0 < envelope d₃ (r₃ * (1 - a₃₂)) c₂ := by
    unfold envelope
    have hsq := Real.sq_sqrt (by rw [mul_assoc]; exact mul_nonneg hd₃.le hR₂.le :
      (0 : ℝ) ≤ d₃ * r₃ * (1 - a₃₂))
    have : 4 * (d₃ * r₃ * (1 - a₃₂)) < c₂ ^ 2 := by
      nlinarith [Real.sqrt_nonneg (d₃ * r₃ * (1 - a₃₂))]
    rw [sub_pos, lt_div_iff₀ (by positivity)]; nlinarith
  have hhalf : 2 * d₃ * (c₂ / (2 * d₃)) = c₂ := by field_simp
  have hRPc₂ : RP c₂ = envelope d₃ (r₃ * (1 - a₃₂)) c₂ := by
    simp only [hRPdef, rightPart, hhalf, le_refl, ite_true]
  have hζ₂c : c₂ ≤ 2 * d₃ * ζ₂ := half_le_zeta2 hd₃
  have hζ₂0 : 0 ≤ ζ₂ := by
    have : 0 < 2 * d₃ * ζ₂ := lt_of_lt_of_le hc₂ hζ₂c
    by_contra h; push Not at h; nlinarith
  have hNc₂ : N c₂ = envelope d₃ (r₃ * (1 - a₃₂)) c₂ := by
    simp only [hNdef, nfE, leftPart]
    exact (ite_eq_left hζ₂c).trans (clairautLine_zeta2_c₂ hd₃ hr₃ ha.le)
  -- `N > M` at `c₁`
  have hζhalf := zeta1_lt_half (c₁ := c₁) (lam := lam) hd₃ hr₃ ha₃₁
  have hNc₁ : M c₁ < N c₁ := by
    have hMc₁ : M c₁ = clairautLine d₃ (r₃ * (1 - a₃₁)) ζ c₁ := rightPart_eq_of_le hζc₁
    rw [hMc₁]
    simp only [hNdef, nfE, leftPart]
    split_ifs with h2
    · have hζζ₂ : ζ < ζ₂ := by
        have : c₁ / (2 * d₃) ≤ ζ₂ := by rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      have hsum : d₃ * (ζ + ζ₂) < c₁ := by
        have h1 := zeta1_le_sub (c₁ := c₁) (lam := lam) hd₃ hr₃ ha₃₁
        have h3 : Real.sqrt (r₃ * (a₃₁ - a₃₂) / d₃) ≤ Real.sqrt (r₃ * a₃₁ / d₃) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith) hd₃.le)
        have h4 : ζ₂ = c₂ / (2 * d₃) + Real.sqrt (r₃ * (a₃₁ - a₃₂) / d₃) := rfl
        have h5 : ζ + ζ₂ < c₁ / d₃ := by
          have : c₂ / (2 * d₃) < c₁ / (2 * d₃) := div_lt_div_of_pos_right hc (by positivity)
          have : c₁ / (2 * d₃) + c₁ / (2 * d₃) = c₁ / d₃ := by field_simp; ring
          linarith
        rwa [lt_div_iff₀ hd₃, mul_comm] at h5
      unfold clairautLine
      nlinarith
    · rw [clairautLine_eq_sub_sq _ _ _ _ hd₃.ne']
      unfold envelope
      have : 0 < d₃ * (ζ - c₁ / (2 * d₃)) ^ 2 := by
        have : ζ - c₁ / (2 * d₃) ≠ 0 := by linarith
        positivity
      linarith
  have hNpos : ∀ s, c₂ ≤ s → 0 < N s := fun s hs => by
    have := leftPart_mono (R := r₃ * (1 - a₃₁)) hd₃ hζ₂0 hc₂.le hs (ν := ζ₂)
    simp only [hNdef, nfE] at hNc₂ ⊢
    linarith
  -- the pieces of `ρ`
  have hρl : ∀ s, s ≤ c₂ → ρ s = max 0 (RP s) := fun s hs => by
    simp only [hρ, rhoN, hs, ite_true]; rfl
  have hρm : ∀ s, c₂ < s → s ≤ c₁ → ρ s = min (M s) (N s) := fun s h1 h2 => by
    simp only [hρ, rhoN, not_le.2 h1, h2, ite_true, ite_false]; rfl
  have hρr : ∀ s, c₁ < s → ρ s = P0 d₃ r₃ lam s := fun s h1 => by
    simp only [hρ, rhoN, not_le.2 (hc.trans h1), not_le.2 h1, ite_false]
  have hρc₂ : ρ c₂ = envelope d₃ (r₃ * (1 - a₃₂)) c₂ := by
    rw [hρl c₂ le_rfl, hRPc₂, max_eq_right hE₂.le]
  have hρc₁ : ρ c₁ = M c₁ := by rw [hρm c₁ hc le_rfl, min_eq_left hNc₁.le]
  have hNcont : Continuous N := continuous_leftPart
  have hcont : Continuous ρ := by
    have hin : Continuous fun s => if s ≤ c₁ then min (M s) (N s) else P0 d₃ r₃ lam s :=
      Continuous.if_le (continuous_rightPart.min hNcont) continuous_P0 continuous_id
        continuous_const (fun x hx => by
          have hx' : x = c₁ := hx
          rw [hx', min_eq_left hNc₁.le, hP0c₁])
    exact Continuous.if_le (continuous_const.max continuous_rightPart) hin continuous_id
      continuous_const (f' := fun s => max 0 (RP s))
      (fun x hx => by
        have hx' : x = c₂ := hx
        rw [hx', ite_eq_left hc.le]
        change max 0 (RP c₂) = min (M c₂) (N c₂)
        rw [hRPc₂, max_eq_right hE₂.le, hNc₂, min_eq_right hN.le])
  have hnn : ∀ s, 0 ≤ s → 0 ≤ ρ s := by
    intro s _
    rcases le_or_gt s c₂ with h1 | h1
    · rw [hρl s h1]; exact le_max_left _ _
    rcases le_or_gt s c₁ with h2 | h2
    · rw [hρm s h1 h2]; exact (lt_min (hmid s h1.le h2) (hNpos s h1.le)).le
    · rw [hρr s h2]; exact hP0nn s h2.le
  have hR := calR_locBdd (c₁ := c₁) (c₂ := c₂) hr₃ ha₃₁ ha₃₂ (Ioi (0 : ℝ))
  have hμN : 0 < c₂ / (2 * d₃) := by positivity
  -- junction at `c₂`
  have hl₂ : ∀ᶠ s in 𝓝[<] c₂, ρ s = RP s := by
    have hev : ∀ᶠ s in 𝓝 c₂, 0 < RP s :=
      (continuous_rightPart.tendsto c₂).eventually (eventually_gt_nhds (by
        change 0 < RP c₂; rw [hRPc₂]; exact hE₂))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with s hs hp
    rw [hρl s (le_of_lt hs), max_eq_right hp.le]
  have hr₂ : ∀ᶠ s in 𝓝[>] c₂, ρ s = N s := by
    have hlt : N c₂ - M c₂ < 0 := by rw [hNc₂]; linarith
    have hev : ∀ᶠ s in 𝓝 c₂, N s - M s < 0 :=
      (hNcont.sub continuous_rightPart).continuousAt.eventually (eventually_lt_nhds hlt)
    filter_upwards [Ioo_mem_nhdsGT hc, nhdsWithin_le_nhds hev] with s hs hp
    rw [hρm s hs.1 hs.2.le, min_eq_right (by linarith)]
  have hdRP : HasDerivAt RP (c₂ / (2 * d₃)) c₂ := by
    have := hasDerivAt_rightPart (R₀ := r₃ * (1 - a₃₂)) (l := c₂ / (2 * d₃)) hd₃ c₂
    rwa [rpDeriv_of_le hd₃ hhalf.le] at this
  have hdN : HasDerivAt N ζ₂ c₂ := by
    have := hasDerivAt_leftPart (R₀ := r₃ * (1 - a₃₁)) (ν := ζ₂) hd₃ c₂
    unfold lpDeriv at this
    rwa [ite_eq_left hζ₂c] at this
  have hfreq₂ : ∃ᶠ s in 𝓝 c₂, calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ * (1 - a₃₂) := by
    have : ∀ᶠ s in 𝓝[<] c₂, calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ * (1 - a₃₂) :=
      Filter.Eventually.mono self_mem_nhdsWithin fun s hs => calR_eq_of_lt hs
    exact this.frequently.filter_mono nhdsWithin_le_nhds
  obtain ⟨hls₂, hli₂⟩ := calR_envelopes_of_frequently hr₃ ha₃₁ ha₃₂ hfreq₂
  have hζ₂h : c₂ / (2 * d₃) ≤ ζ₂ := by rw [div_le_iff₀ (by positivity)]; linarith
  have henv : ∀ q, envelope d₃ (r₃ * (1 - a₃₂)) c₂ - c₂ * q + d₃ * q ^ 2 + r₃ * (1 - a₃₂) =
      d₃ * (q - c₂ / (2 * d₃)) ^ 2 := fun q => envelope_residual _ _ _ _ hd₃.ne'
  have hsupc₂ : SupData d₃ (calR r₃ a₃₁ a₃₂ c₁ c₂) ρ c₂ :=
    ⟨RP, N, c₂ / (2 * d₃), ζ₂, hdRP, hdN, by rw [hRPc₂, hρc₂], by rw [hNc₂, hρc₂],
      hl₂.mono fun s hs => hs.le, hr₂.mono fun s hs => hs.le, fun q _ _ => by
        rw [hρc₂]; have := henv q; have : 0 ≤ d₃ * (q - c₂ / (2 * d₃)) ^ 2 := by positivity
        linarith⟩
  have hsubc₂ : SubData d₃ (calR r₃ a₃₁ a₃₂ c₁ c₂) ρ c₂ :=
    ⟨RP, N, c₂ / (2 * d₃), ζ₂, hdRP, hdN, by rw [hRPc₂, hρc₂], by rw [hNc₂, hρc₂],
      hl₂.mono fun s hs => hs.ge, hr₂.mono fun s hs => hs.ge, fun q hq1 hq2 => by
        have hq : q = c₂ / (2 * d₃) := le_antisymm hq2 (hζ₂h.trans hq1)
        rw [hρc₂]; have := henv q; rw [hq, sub_self] at this; rw [hq]
        nlinarith⟩
  -- junction at `c₁`
  have hl₁ : ∀ᶠ s in 𝓝[<] c₁, ρ s = M s := by
    have hlt : M c₁ - N c₁ < 0 := by linarith
    have hev : ∀ᶠ s in 𝓝 c₁, M s - N s < 0 :=
      (continuous_rightPart.sub hNcont).continuousAt.eventually (eventually_lt_nhds hlt)
    filter_upwards [Ioo_mem_nhdsLT hc, nhdsWithin_le_nhds hev] with s hs hp
    rw [hρm s hs.1 hs.2.le, min_eq_left (by linarith)]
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
  -- the middle region
  have hmidData : ∀ s₀, c₂ < s₀ → s₀ < c₁ →
      SupData d₃ (calR r₃ a₃₁ a₃₂ c₁ c₂) ρ s₀ ∧ SubData d₃ (calR r₃ a₃₁ a₃₂ c₁ c₂) ρ s₀ := by
    intro s₀ h h'
    have hRe := calR_envelopes_of_eventually (c₁ := c₁) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
      (Filter.Eventually.mono (Ioo_mem_nhds h h') fun s hs => calR_eq_of_mem hs.1 hs.2.le)
    exact minData hd₃ (hasDerivAt_rightPart hd₃ s₀) (hasDerivAt_leftPart hd₃ s₀)
      continuous_rightPart hNcont (rightPart_residual hd₃ s₀) (leftPart_residual hd₃ s₀)
      (Filter.Eventually.mono (Ioo_mem_nhds h h') fun s hs => hρm s hs.1 hs.2.le) hRe.1 hRe.2
  refine ⟨hnn, isSpeedVISolution_of_pieces isOpen_Ioi hR hcont.continuousOn
    (fun s hs => hnn s (le_of_lt hs)) ?_ ?_, ?_, ?_⟩
  · intro s₀ hs₀
    have hs₀' : (0 : ℝ) < s₀ := hs₀
    rcases lt_trichotomy s₀ c₂ with h | h₂ | h
    · have heq : ∀ᶠ s in 𝓝 s₀, ρ s = max 0 (rightPart d₃ (r₃ * (1 - a₃₂)) (c₂ / (2 * d₃)) s) :=
        (eventually_lt_nhds h).mono fun s hs => hρl s hs.le
      have hRe := calR_envelopes_of_eventually (c₁ := c₁) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
        ((eventually_lt_nhds h).mono fun s hs => calR_eq_of_lt hs)
      exact supData_maxZero hd₃ hR₂ hμN hs₀' heq hRe.1.ge
    · rw [h₂]; exact hsupc₂
    rcases lt_trichotomy s₀ c₁ with h' | h₁ | h'
    · exact (hmidData s₀ h h').1
    · rw [h₁]; exact hsupc₁
    · have heq : ∀ᶠ s in 𝓝 s₀, ρ s = P0 d₃ r₃ lam s :=
        (eventually_gt_nhds h').mono fun s hs => hρr s hs
      have hRe := calR_envelopes_of_eventually (c₁ := c₁) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
        ((eventually_gt_nhds h').mono fun s hs => calR_eq_of_gt hc hs)
      refine supData_of_eventuallyEq (hasDerivAt_P0 hd₃ s₀) heq ?_
      rw [heq.self_of_nhds, hRe.1]
      linarith [P0_residual (r₃ := r₃) (lam := lam) hd₃ s₀]
  · intro s₀ hs₀ hpos
    rcases lt_trichotomy s₀ c₂ with h | h₂ | h
    · have heq : ∀ᶠ s in 𝓝 s₀, ρ s = max 0 (rightPart d₃ (r₃ * (1 - a₃₂)) (c₂ / (2 * d₃)) s) :=
        (eventually_lt_nhds h).mono fun s hs => hρl s hs.le
      have hRe := calR_envelopes_of_eventually (c₁ := c₁) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
        ((eventually_lt_nhds h).mono fun s hs => calR_eq_of_lt hs)
      exact subData_maxZero hd₃ heq hRe.2.le hpos
    · rw [h₂]; exact hsubc₂
    rcases lt_trichotomy s₀ c₁ with h' | h₁ | h'
    · exact (hmidData s₀ h h').2
    · rw [h₁]; exact hsubc₁
    · have heq : ∀ᶠ s in 𝓝 s₀, ρ s = P0 d₃ r₃ lam s :=
        (eventually_gt_nhds h').mono fun s hs => hρr s hs
      have hRe := calR_envelopes_of_eventually (c₁ := c₁) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
        ((eventually_gt_nhds h').mono fun s hs => calR_eq_of_gt hc hs)
      refine subData_of_eventuallyEq (hasDerivAt_P0 hd₃ s₀) heq ?_
      rw [heq.self_of_nhds, hRe.2]
      linarith [P0_residual (r₃ := r₃) (lam := lam) hd₃ s₀]
  · rw [hρl 0 hc₂.le, hRPdef, rightPart, ite_eq_left (by positivity : (0 : ℝ) ≤ 2 * d₃ * _)]
    unfold envelope
    apply max_eq_left
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_sub,
      Left.neg_nonpos_iff]
    exact hR₂.le
  · refine (tendsto_P0 (r₃ := r₃) hd₃ hlam).congr' ?_
    filter_upwards [eventually_gt_atTop c₁] with s hs
    rw [hρr s hs]

end LiuLiuLam.Internal
