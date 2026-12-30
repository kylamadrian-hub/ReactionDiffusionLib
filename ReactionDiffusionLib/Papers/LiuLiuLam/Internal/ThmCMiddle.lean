/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCRight
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.Zeta1

/-!
# Solutions of (1.9) on `(c₂, c₁)`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Appendix C, (C.1) and Propositions C.1–C.2 (pp. 42–45): on
`(c₂, c₁]` the coefficient is `𝓡 = r₃(1 − a₃₁)`, and `ρ_nlp` is the line of slope `ζ₁` through
`(c₁, ρ_nlp(c₁))`, preceded by the envelope `s²/(4d₃) − r₃(1 − a₃₁)` on `(c₂, 2d₃ζ₁]` when
`2d₃ζ₁ > c₂`, i.e. `rightPart d₃ (r₃(1 − a₃₁)) ζ₁`.

* `clairautLine_zeta1_c₁`: for finite `λ`, the line of slope `ζ₁` (`zeta1`, (1.18)) through
  `c₁` takes the value of `ρ_R` there, and `2d₃ζ₁ ≤ c₁`;
* `IsRhoNlp.le_middle`: `ρ ≤ rightPart d₃ (r₃(1 − a₃₁)) ζ` on `(c₂, c₁)` whenever
  `ρ(c₁) ≤` its value at `c₁` (outflow comparison, no condition at `c₂`);
* `IsRhoNlp.le_middle_c₂`: the same at `c₂` (cone bound).
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞} {ρ : ℝ → ℝ}

theorem calR_eq_of_mem {s : ℝ} (hs1 : c₂ < s) (hs2 : s ≤ c₁) :
    calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ * (1 - a₃₁) := by
  unfold calR
  have h1 : s ∈ Set.Icc c₂ c₁ := ⟨hs1.le, hs2⟩
  have h2 : s ∉ Set.Iic c₂ := fun h => absurd (mem_Iic.1 h) (not_le.2 hs1)
  simp [h1, h2]

theorem liminf_calR_of_mem {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo c₂ c₁) :
    liminf (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝[≠] s₀) = r₃ * (1 - a₃₁) := by
  have : ∀ᶠ s in 𝓝[≠] s₀, calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ * (1 - a₃₁) :=
    nhdsWithin_le_nhds (Filter.Eventually.mono (Ioo_mem_nhds hs₀.1 hs₀.2) fun s hs =>
      calR_eq_of_mem hs.1 hs.2.le)
  rw [liminf_congr this, liminf_const]

/-- **Upper bound on `(c₂, c₁)`.** -/
theorem IsRhoNlp.le_middle (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hc₂ : 0 < c₂) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hpos : ∀ s ∈ Ioo c₂ c₁, 0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ s)
    (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ)
    (hc₁ : ρ c₁ ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₁) :
    ∀ s ∈ Ioo c₂ c₁, ρ s ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ s := by
  obtain ⟨-, hsol, -, -⟩ := h
  have hsub := (isSpeedVISolution_iff.1 hsol).2.2
  have hsubset : Ioo c₂ c₁ ⊆ Ioi 0 := fun s hs => hc₂.trans hs.1
  intro s₁ hs₁
  have hc : c₂ < c₁ := hs₁.1.trans hs₁.2
  have hc₁0 : (0 : ℝ) < c₁ := hc₂.trans hc
  refine le_of_isSpeedSub_of_isOutflowBarrier (S := ρ c₂ + 1) hd₃
    (calR_locBdd hr₃ ha₃₁ ha₃₂ _) (hsub.mono isOpen_Ioo hsubset)
    (isOutflowBarrier_rightPart hd₃ hζ (fun s hs => hc₂.trans hs.1) hpos
      (fun s hs => (liminf_calR_of_mem hs).ge)) hc₂.le ?_ ?_ s₁ hs₁
  · have := hsub.1 c₂ hc₂ (ρ c₂ + 1) (by linarith)
    have h2 : ∀ᶠ s in 𝓝[>] c₂, ρ s < ρ c₂ + 1 :=
      nhdsWithin_mono c₂ (fun s hs => hc₂.trans hs) this
    exact h2.mono fun s hs => hs.le
  · intro ε hε
    have h1 := hsub.1 c₁ hc₁0 (ρ c₁ + ε / 2) (by linarith)
    rw [nhdsWithin_eq_nhds.2 (Ioi_mem_nhds hc₁0)] at h1
    have h2 : ∀ᶠ s in 𝓝 c₁, rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₁ - ε / 2 <
        rightPart d₃ (r₃ * (1 - a₃₁)) ζ s :=
      continuous_rightPart.continuousAt.eventually (eventually_gt_nhds (by linarith))
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with s hs1 hs2
    linarith

/-- **At `c₂`**: `ρ(c₂) ≤ rightPart d₃ (r₃(1 − a₃₁)) ζ c₂` (cone bound). -/
theorem IsRhoNlp.le_middle_c₂ (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hc₂ : 0 < c₂) (hc : c₂ < c₁) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hpos : ∀ s ∈ Ioo c₂ c₁, 0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ s)
    (hpos₂ : 0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂)
    (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ)
    (hc₁ : ρ c₁ ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₁) :
    ρ c₂ ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂ := by
  have hle := IsRhoNlp.le_middle hd₃ hr₃ ha₃₁ ha₃₂ hc₂ hζ hpos h hc₁
  obtain ⟨-, hsol, -, -⟩ := h
  have hsub := (isSpeedVISolution_iff.1 hsol).2.2
  by_contra hcon
  push Not at hcon
  obtain ⟨K, hK⟩ := hsub.eventually_ge hd₃ isOpen_Ioi (calR_locBdd hr₃ ha₃₁ ha₃₂ _)
    (mem_Ioi.2 hc₂) (by linarith)
  have ht : Tendsto (fun s => rightPart d₃ (r₃ * (1 - a₃₁)) ζ s + K * |s - c₂|) (𝓝[>] c₂)
      (𝓝 (rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂ + K * |c₂ - c₂|)) :=
    ((continuous_rightPart.add (by fun_prop : Continuous fun s => K * |s - c₂|)).tendsto
      c₂).mono_left nhdsWithin_le_nhds
  simp only [sub_self, abs_zero, mul_zero, add_zero] at ht
  have : ρ c₂ ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂ := by
    refine ge_of_tendsto ht ?_
    filter_upwards [nhdsWithin_le_nhds hK, Ioo_mem_nhdsGT hc] with s h1 h2
    have := hle s h2
    linarith
  linarith

theorem rightPart_eq_of_le {d R₀ l s : ℝ} (hs : 2 * d * l ≤ s) :
    rightPart d R₀ l s = clairautLine d R₀ l s := by
  unfold rightPart
  split_ifs with h
  · have : s = 2 * d * l := le_antisymm h hs
    subst this
    unfold envelope clairautLine
    field_simp
    ring
  · rfl

theorem clairautLine_eq_sub_sq (d R₀ p s : ℝ) (hd : d ≠ 0) :
    clairautLine d R₀ p s = s ^ 2 / (4 * d) - d * (p - s / (2 * d)) ^ 2 - R₀ := by
  unfold clairautLine; field_simp; ring

/-- **`ζ₁` matches `ρ_R` at `c₁`** ((1.18), finite `λ = l`): the line of slope `ζ₁` for
`𝓡 = r₃(1 − a₃₁)` through `c₁` takes the value `ρ_R(c₁)`, and `2d₃ζ₁ ≤ c₁`. -/
theorem clairautLine_zeta1_c₁ (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) {l : ℝ}
    (hl : 0 < l) (hlam : lam = ENNReal.ofReal l) :
    clairautLine d₃ (r₃ * (1 - a₃₁)) (zeta1 d₃ r₃ a₃₁ c₁ lam) c₁ = rightPart d₃ r₃ l c₁ ∧
      2 * d₃ * zeta1 d₃ r₃ a₃₁ c₁ lam ≤ c₁ := by
  unfold zeta1
  subst hlam
  rw [ENNReal.toReal_ofReal hl.le]
  split_ifs with h
  · rw [ENNReal.ofReal_le_ofReal_iff hl.le] at h
    have hk := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r₃ * a₃₁ / d₃)
    have hk0 := Real.sqrt_nonneg (r₃ * a₃₁ / d₃)
    have hc₁ : c₁ ≤ 2 * d₃ * l := by
      rw [div_le_iff₀ (by positivity)] at h; linarith
    refine ⟨?_, ?_⟩
    · rw [clairautLine_eq_sub_sq _ _ _ _ hd₃.ne']
      unfold rightPart envelope
      rw [ite_eq_left hc₁]
      have : c₁ / (2 * d₃) - Real.sqrt (r₃ * a₃₁ / d₃) - c₁ / (2 * d₃) =
          -Real.sqrt (r₃ * a₃₁ / d₃) := by ring
      rw [this, neg_sq, hk]
      field_simp
      ring
    · have : 2 * d₃ * (c₁ / (2 * d₃)) = c₁ := by field_simp
      nlinarith
  · rw [ENNReal.ofReal_le_ofReal_iff hl.le] at h
    push Not at h
    have hc₁ : 2 * d₃ * l < c₁ := by
      rw [lt_div_iff₀ (by positivity)] at h; linarith
    set D := (c₁ - 2 * d₃ * l) ^ 2 + 4 * d₃ * r₃ * a₃₁ with hD
    have hk := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ D)
    have hk0 := Real.sqrt_nonneg D
    refine ⟨?_, ?_⟩
    · rw [clairautLine_eq_sub_sq _ _ _ _ hd₃.ne', rightPart_eq_of_le hc₁.le]
      unfold clairautLine
      have : c₁ / (2 * d₃) - Real.sqrt D / (2 * d₃) - c₁ / (2 * d₃) =
          -(Real.sqrt D / (2 * d₃)) := by ring
      rw [this, neg_sq, div_pow, hk, hD]
      field_simp
      ring
    · have : 2 * d₃ * (c₁ / (2 * d₃) - Real.sqrt D / (2 * d₃)) = c₁ - Real.sqrt D := by
        field_simp
      rw [this]; linarith

end LiuLiuLam.Internal
