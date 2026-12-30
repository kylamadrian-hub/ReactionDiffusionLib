/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVIKink
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCZero

/-!
# Solutions of (1.9) to the right of `c₁`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Lemma 2.4 (p. 13) and Appendix C, (C.1), p. 42: on `(c₁, ∞)` the
coefficient is `𝓡 = r₃`, and every solution of (1.9) lies below
`ρ_R(s) = s²/(4d₃) − r₃` for `s ≤ 2d₃λ`, `λ s − d₃λ² − r₃` for `s ≥ 2d₃λ` (`λ < ∞`), resp. below
`s²/(4d₃) − r₃` (`λ = ∞`). Upper bound half of `ρ_nlp(c₁) = ζ₁c₁ − d₃ζ₁² − r₃(1 − a₃₁)`.

* `rightPart`: the function `ρ_R` for finite `λ = l`;
* `IsRhoNlp.le_rightPart`: `ρ ≤ ρ_R` on `(c₁, ∞)` (outflow comparison with the growth
  condition), and at `c₁` (`IsRhoNlp.le_rightPart_c₁`, cone bound);
* `IsRhoNlp.le_envelope`: `ρ ≤ s²/(4d₃) − r₃` on `(c₁, ∞)` for every `λ`, in particular `λ = ∞`
  (envelope bound);
* `calR_eq_of_gt`, `liminf_calR_of_gt`, `isOutflowBarrier_rightPart`: auxiliary facts.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞} {ρ : ℝ → ℝ}

theorem calR_eq_of_gt (hc : c₂ < c₁) {s : ℝ} (hs : c₁ < s) :
    calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ := by
  unfold calR
  have h1 : s ∉ Set.Icc c₂ c₁ := fun h => absurd h.2 (not_le.2 hs)
  have h2 : s ∉ Set.Iic c₂ := fun h => absurd (le_trans (mem_Iic.1 h) hc.le) (not_le.2 hs)
  simp [h1, h2]

/-- The punctured lower envelope of `𝓡` at `s₀ > c₁` is `r₃`. -/
theorem liminf_calR_of_gt (hc : c₂ < c₁) {s₀ : ℝ} (hs₀ : c₁ < s₀) :
    liminf (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝[≠] s₀) = r₃ := by
  have : ∀ᶠ s in 𝓝[≠] s₀, calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ :=
    nhdsWithin_le_nhds ((eventually_gt_nhds hs₀).mono fun s hs => calR_eq_of_gt hc hs)
  rw [liminf_congr this, liminf_const]

/-- `ρ_R` for finite `λ = l`: the envelope `s²/(4d) − R₀` up to `2dl`, then the line of slope
`l` (tangent there). -/
noncomputable def rightPart (d R₀ l : ℝ) (s : ℝ) : ℝ :=
  if s ≤ 2 * d * l then envelope d R₀ s else clairautLine d R₀ l s

theorem clairautLine_le_rightPart {d R₀ l s : ℝ} (hd : 0 < d) :
    clairautLine d R₀ l s ≤ rightPart d R₀ l s := by
  unfold rightPart
  split_ifs
  · exact clairautLine_le_envelope d R₀ l s hd
  · exact le_rfl

theorem rightPart_le_envelope {d R₀ l s : ℝ} (hd : 0 < d) :
    rightPart d R₀ l s ≤ envelope d R₀ s := by
  unfold rightPart
  split_ifs
  · exact le_rfl
  · exact clairautLine_le_envelope d R₀ l s hd

theorem continuous_rightPart {d R₀ l : ℝ} : Continuous (rightPart d R₀ l) := by
  unfold rightPart
  refine Continuous.if_le (contDiff_envelope d R₀).continuous
    (contDiff_clairautLine d R₀ l).continuous continuous_id continuous_const ?_
  intro s hs
  rw [hs]
  unfold envelope clairautLine
  field_simp
  ring

/-- `ρ_R` is an outflow barrier on any `Ω ⊆ (0, ∞)` where it is nonnegative and the punctured
envelope of `R` is at least `R₀`. -/
theorem isOutflowBarrier_rightPart {d R₀ l : ℝ} {R : ℝ → ℝ} {Ω : Set ℝ} (hd : 0 < d)
    (hl : 0 ≤ l) (hΩ : ∀ s ∈ Ω, 0 < s) (hpos : ∀ s ∈ Ω, 0 ≤ rightPart d R₀ l s)
    (hR : ∀ s ∈ Ω, R₀ ≤ liminf R (𝓝[≠] s)) :
    IsOutflowBarrier d R Ω (rightPart d R₀ l) := by
  refine ⟨continuous_rightPart.continuousOn, hpos, fun s₀ hs₀ => ?_⟩
  have hs0 : 0 < s₀ := hΩ s₀ hs₀
  have hR₀ := hR s₀ hs₀
  by_cases hle : s₀ ≤ 2 * d * l
  · refine ⟨envelope d R₀, contDiff_envelope d R₀, by simp [rightPart, hle],
      Eventually.of_forall fun s => rightPart_le_envelope hd, ?_, ?_, ?_⟩
    · rw [(hasDerivAt_envelope d R₀ s₀ hd.ne').deriv]; positivity
    · rw [(hasDerivAt_envelope d R₀ s₀ hd.ne').deriv]; field_simp; linarith
    · rw [(hasDerivAt_envelope d R₀ s₀ hd.ne').deriv]
      have h1 : rightPart d R₀ l s₀ = envelope d R₀ s₀ := by simp [rightPart, hle]
      have h2 := envelope_residual d R₀ (s₀ / (2 * d)) s₀ hd.ne'
      have : 0 ≤ d * (s₀ / (2 * d) - s₀ / (2 * d)) ^ 2 := by positivity
      rw [h1]; linarith
  · push Not at hle
    refine ⟨clairautLine d R₀ l, contDiff_clairautLine d R₀ l, by simp [rightPart, hle.not_ge],
      ?_, ?_, ?_, ?_⟩
    · filter_upwards [eventually_gt_nhds hle] with s hs
      simp [rightPart, hs.not_ge]
    · rw [(hasDerivAt_clairautLine d R₀ l s₀).deriv]; exact hl
    · rw [(hasDerivAt_clairautLine d R₀ l s₀).deriv]; linarith
    · rw [(hasDerivAt_clairautLine d R₀ l s₀).deriv]
      have h1 : rightPart d R₀ l s₀ = clairautLine d R₀ l s₀ := by simp [rightPart, hle.not_ge]
      have h2 := clairautLine_residual d R₀ l l s₀
      rw [h1]; simp only [sub_self, zero_mul] at h2; linarith

/-- **Upper bound on `(c₁, ∞)`, finite `λ = l`**: every solution of (1.9) lies below `ρ_R`. -/
theorem IsRhoNlp.le_rightPart (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) {l : ℝ} (hl : 0 < l) (hlam : lam = ENNReal.ofReal l)
    (hpos : ∀ s ∈ Ioi c₁, 0 ≤ rightPart d₃ r₃ l s) (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) :
    ∀ s ∈ Ioi c₁, ρ s ≤ rightPart d₃ r₃ l s := by
  obtain ⟨-, hsol, -, htend⟩ := h
  have hsub := (isSpeedVISolution_iff.1 hsol).2.2
  have hc₁ : 0 < c₁ := hc₂.trans hc
  have hsubset : Ioi c₁ ⊆ Ioi 0 := fun s hs => hc₁.trans hs
  refine le_of_isSpeedSub_of_isOutflowBarrier_Ioi (S := ρ c₁ + 1) hd₃
    (calR_locBdd hr₃ ha₃₁ ha₃₂ _) (hsub.mono isOpen_Ioi hsubset)
    (isOutflowBarrier_rightPart hd₃ hl.le (fun s hs => hc₁.trans hs) hpos
      (fun s hs => (liminf_calR_of_gt hc hs).ge)) hc₁.le ?_ ?_
  · have := hsub.1 c₁ hc₁ (ρ c₁ + 1) (by linarith)
    have h2 : ∀ᶠ s in 𝓝[>] c₁, ρ s < ρ c₁ + 1 := nhdsWithin_mono c₁ hsubset this
    exact h2.mono fun s hs => hs.le
  · intro ε hε
    have h1 : ∀ᶠ s in atTop, ENNReal.ofReal (ρ s / s) < ENNReal.ofReal (l + ε / 2) := by
      refine htend.eventually (gt_mem_nhds ?_)
      rw [hlam, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith
    filter_upwards [h1, eventually_gt_atTop 0,
      eventually_ge_atTop (2 * (d₃ * l ^ 2 + r₃) / ε)] with s hs hs0 hsε
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), div_lt_iff₀ hs0] at hs
    have h2 := clairautLine_le_rightPart (R₀ := r₃) (l := l) (s := s) hd₃
    unfold clairautLine at h2
    rw [div_le_iff₀ hε] at hsε
    nlinarith

/-- **At `c₁`**: `ρ(c₁) ≤ ρ_R(c₁)` (cone bound below the positive sub-solution). -/
theorem IsRhoNlp.le_rightPart_c₁ (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hc₂ : 0 < c₂) (hc : c₂ < c₁) {l : ℝ} (hl : 0 < l)
    (hlam : lam = ENNReal.ofReal l) (hpos : ∀ s ∈ Ioi c₁, 0 ≤ rightPart d₃ r₃ l s)
    (hpos₁ : 0 ≤ rightPart d₃ r₃ l c₁) (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) :
    ρ c₁ ≤ rightPart d₃ r₃ l c₁ := by
  have hle := IsRhoNlp.le_rightPart hd₃ hr₃ ha₃₁ ha₃₂ hc₂ hc hl hlam hpos h
  obtain ⟨-, hsol, -, -⟩ := h
  have hsub := (isSpeedVISolution_iff.1 hsol).2.2
  have hc₁ : (0 : ℝ) < c₁ := hc₂.trans hc
  by_contra hcon
  push Not at hcon
  obtain ⟨K, hK⟩ := hsub.eventually_ge hd₃ isOpen_Ioi (calR_locBdd hr₃ ha₃₁ ha₃₂ _)
    (mem_Ioi.2 hc₁) (by linarith)
  have ht : Tendsto (fun s => rightPart d₃ r₃ l s + K * |s - c₁|) (𝓝[>] c₁)
      (𝓝 (rightPart d₃ r₃ l c₁ + K * |c₁ - c₁|)) :=
    ((continuous_rightPart.add (by fun_prop : Continuous fun s => K * |s - c₁|)).tendsto
      c₁).mono_left nhdsWithin_le_nhds
  simp only [sub_self, abs_zero, mul_zero, add_zero] at ht
  have : ρ c₁ ≤ rightPart d₃ r₃ l c₁ := by
    refine ge_of_tendsto ht ?_
    filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with s h1 h2
    have := hle s h2
    linarith
  linarith

/-- **Upper bound on `(c₁, ∞)` for every `λ`** (in particular `λ = ∞`): the envelope
`s²/(4d₃) − r₃` (envelope bound), given `2√(d₃r₃) ≤ c₁`. -/
theorem IsRhoNlp.le_envelope (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hc₁ : 2 * Real.sqrt (d₃ * r₃) ≤ c₁)
    (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) :
    ∀ s ∈ Ioi c₁, ρ s ≤ envelope d₃ r₃ s := by
  obtain ⟨-, hsol, -, -⟩ := h
  have hsub := (isSpeedVISolution_iff.1 hsol).2.2
  intro s hs
  have hs0 : 0 < s := (hc₂.trans hc).trans hs
  have henv : 0 ≤ envelope d₃ r₃ s := by
    unfold envelope
    have h1 : 4 * (d₃ * r₃) ≤ s ^ 2 := by
      have h2 : 2 * Real.sqrt (d₃ * r₃) ≤ s := hc₁.trans hs.le
      have h3 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d₃ * r₃)
      nlinarith [Real.sqrt_nonneg (d₃ * r₃)]
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    linarith
  by_cases hpos : 0 < ρ s
  · have hm : ∀ᶠ t in 𝓝[≠] s, r₃ ≤ calR r₃ a₃₁ a₃₂ c₁ c₂ t :=
      nhdsWithin_le_nhds ((eventually_gt_nhds hs).mono fun t ht => (calR_eq_of_gt hc ht).ge)
    have := hsub.le_sq_div_sub hd₃ isOpen_Ioi (calR_locBdd hr₃ ha₃₁ ha₃₂ _) hs0 hpos hm
    unfold envelope; exact this
  · push Not at hpos; linarith

end LiuLiuLam.Internal
