/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCLeft
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.LambdaNlp1
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.LambdaNlp2

/-!
# The free boundary point of (1.9) from above: `s_nlp ≥` the formula (1.17)

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Propositions C.1 (Step 1) and C.2, pp. 42–45, upper half: every
solution of (1.9) vanishes up to `d₃λ_nlp + r₃(1 − a₃₂)/λ_nlp`. Chain of region-wise
comparisons: `(c₁, ∞)` (`IsRhoNlp.le_rightPart_c₁`), `(c₂, c₁)` (`IsRhoNlp.le_middle_c₂` with
slope `ζ₁`), `(0, c₂)` (`IsRhoNlp.eq_zero_of_le_left` with slope `λ_nlp2`, resp. `λ_nlp1`).

* `clairautLine_lambdaNlp2_c₂`, `clairautLine_lambdaNlp1_c₂`: the lines of slope `λ_nlp2`,
  `λ_nlp1` (`𝓡 = r₃(1 − a₃₂)`) pass through `(c₂, ℓ_{ζ₁}(c₂))`, resp. `(c₂, E₁(c₂))`;
* `IsRhoNlp.eq_zero_of_le_branch2`: finite `λ`, `2d₃ζ₁ ≤ c₂` (Prop. C.1 setting), with the
  positivity side conditions of the barriers as hypotheses.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞} {ρ : ℝ → ℝ}

/-- The line of slope `λ_nlp2` for `r₃(1 − a₃₂)` passes through `(c₂, ℓ_{ζ}(c₂))`, where `ℓ_ζ` is
the line of slope `ζ` for `r₃(1 − a₃₁)` (when the radicand of (1.18) is nonnegative). -/
theorem clairautLine_lambdaNlp2_c₂ (hd₃ : 0 < d₃) {ζ : ℝ}
    (hD : 0 ≤ (c₂ - 2 * d₃ * ζ) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁)) :
    clairautLine d₃ (r₃ * (1 - a₃₂)) (lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ) c₂ =
      clairautLine d₃ (r₃ * (1 - a₃₁)) ζ c₂ := by
  rw [clairautLine_eq_sub_sq _ _ _ _ hd₃.ne', clairautLine_eq_sub_sq _ _ _ _ hd₃.ne']
  unfold lambdaNlp2
  set D := (c₂ - 2 * d₃ * ζ) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁)
  have hk := Real.sq_sqrt hD
  have : (c₂ - Real.sqrt D) / (2 * d₃) - c₂ / (2 * d₃) = -(Real.sqrt D / (2 * d₃)) := by
    field_simp; ring
  rw [this, neg_sq, div_pow, hk]
  field_simp
  ring

/-- The line of slope `λ_nlp1` for `r₃(1 − a₃₂)` passes through `(c₂, E₁(c₂))`,
`E₁(s) = s²/(4d₃) − r₃(1 − a₃₁)` (when `a₃₁ ≤ a₃₂`). -/
theorem clairautLine_lambdaNlp1_c₂ (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha : a₃₁ ≤ a₃₂) :
    clairautLine d₃ (r₃ * (1 - a₃₂)) (lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂) c₂ =
      envelope d₃ (r₃ * (1 - a₃₁)) c₂ := by
  rw [clairautLine_eq_sub_sq _ _ _ _ hd₃.ne']
  unfold lambdaNlp1 envelope
  have hk := Real.sq_sqrt (by have := mul_nonneg hr₃.le (sub_nonneg.2 ha); positivity :
    (0 : ℝ) ≤ r₃ * (a₃₂ - a₃₁) / d₃)
  have : c₂ / (2 * d₃) - Real.sqrt (r₃ * (a₃₂ - a₃₁) / d₃) - c₂ / (2 * d₃) =
      -Real.sqrt (r₃ * (a₃₂ - a₃₁) / d₃) := by ring
  rw [this, neg_sq, hk]
  field_simp
  ring

/-- **Upper half of Proposition C.1** (finite `λ = l`, `2d₃ζ₁ ≤ c₂`): every solution of (1.9)
vanishes on `[0, d₃λ_nlp2 + r₃(1 − a₃₂)/λ_nlp2]`. The side conditions `hposR`, `hposM`, `hposM₂`
(nonnegativity of the barriers), `hμ`, `hμc` are hypotheses here. -/
theorem IsRhoNlp.eq_zero_of_le_branch2 (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) {l : ℝ} (hl : 0 < l)
    (hlam : lam = ENNReal.ofReal l) (hc₂' : 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₂)) < c₂)
    (hζc : 2 * d₃ * zeta1 d₃ r₃ a₃₁ c₁ lam ≤ c₂) (hζ0 : 0 ≤ zeta1 d₃ r₃ a₃₁ c₁ lam)
    (hD : 0 ≤ (c₂ - 2 * d₃ * zeta1 d₃ r₃ a₃₁ c₁ lam) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁))
    (hμ : 0 < lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ (zeta1 d₃ r₃ a₃₁ c₁ lam))
    (hμR : lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ (zeta1 d₃ r₃ a₃₁ c₁ lam) ≤
      Real.sqrt (r₃ * (1 - a₃₂) / d₃))
    (hμc : d₃ * lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ (zeta1 d₃ r₃ a₃₁ c₁ lam) +
      r₃ * (1 - a₃₂) / lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ (zeta1 d₃ r₃ a₃₁ c₁ lam) < c₂)
    (hposR : ∀ s ∈ Ioi c₁, 0 ≤ rightPart d₃ r₃ l s)
    (hposM : ∀ s ∈ Ioo c₂ c₁, 0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) (zeta1 d₃ r₃ a₃₁ c₁ lam) s)
    (hposM₂ : 0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) (zeta1 d₃ r₃ a₃₁ c₁ lam) c₂)
    (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) :
    ∀ s, 0 ≤ s → s ≤ d₃ * lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ (zeta1 d₃ r₃ a₃₁ c₁ lam) +
      r₃ * (1 - a₃₂) / lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ (zeta1 d₃ r₃ a₃₁ c₁ lam) → ρ s = 0 := by
  set ζ := zeta1 d₃ r₃ a₃₁ c₁ lam with hζ
  set μ := lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ with hμdef
  obtain ⟨hval, hζc₁⟩ := clairautLine_zeta1_c₁ (c₁ := c₁) hd₃ hr₃ ha₃₁ hl hlam
  have hposR₁ : 0 ≤ rightPart d₃ r₃ l c₁ := by
    have ht : Tendsto (rightPart d₃ r₃ l) (𝓝[>] c₁) (𝓝 (rightPart d₃ r₃ l c₁)) :=
      (continuous_rightPart.tendsto c₁).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin fun s hs => hposR s hs)
  have h1 := IsRhoNlp.le_rightPart_c₁ hd₃ hr₃ ha₃₁ ha₃₂ hc₂ hc hl hlam hposR hposR₁ h
  have h1' : ρ c₁ ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₁ := by
    rw [rightPart_eq_of_le hζc₁, hval]; exact h1
  have h2 := IsRhoNlp.le_middle_c₂ hd₃ hr₃ ha₃₁ ha₃₂ hc₂ hc hζ0 hposM hposM₂ h h1'
  rw [rightPart_eq_of_le hζc, ← clairautLine_lambdaNlp2_c₂ hd₃ hD] at h2
  have hμR' : d₃ * μ ^ 2 ≤ r₃ * (1 - a₃₂) := by
    have h0 : 0 ≤ r₃ * (1 - a₃₂) / d₃ := by
      have : 0 < 1 - a₃₂ := by linarith
      positivity
    have := pow_le_pow_left₀ hμ.le hμR 2
    rw [Real.sq_sqrt h0, le_div_iff₀ hd₃] at this
    linarith
  exact IsRhoNlp.eq_zero_of_le_left hd₃ hr₃ ha₃₁ ha₃₂ (by linarith) hc₂ hc₂' hμ hμR' hμc h h2

/-- **From the value at `c₁` to the free boundary point** (general slope `ζ` on `(c₂, c₁)`,
`2d₃ζ ≤ c₂`, left slope `λ_nlp2`). -/
theorem IsRhoNlp.eq_zero_of_c₁_le_P2 (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁)
    (hc₂' : 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₂)) < c₂) {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hζc : 2 * d₃ * ζ ≤ c₂) (hD : 0 ≤ (c₂ - 2 * d₃ * ζ) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁))
    (hμ : 0 < lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ)
    (hμR : lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ ≤ Real.sqrt (r₃ * (1 - a₃₂) / d₃))
    (hμc : d₃ * lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ +
      r₃ * (1 - a₃₂) / lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ < c₂)
    (hposM : ∀ s ∈ Ioo c₂ c₁, 0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ s)
    (hposM₂ : 0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂)
    (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ)
    (hc₁ : ρ c₁ ≤ clairautLine d₃ (r₃ * (1 - a₃₁)) ζ c₁) :
    ∀ s, 0 ≤ s → s ≤ d₃ * lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ +
      r₃ * (1 - a₃₂) / lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ → ρ s = 0 := by
  have h1' : ρ c₁ ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₁ := by
    rw [rightPart_eq_of_le (hζc.trans hc.le)]; exact hc₁
  have h2 := IsRhoNlp.le_middle_c₂ hd₃ hr₃ ha₃₁ ha₃₂ hc₂ hc hζ0 hposM hposM₂ h h1'
  rw [rightPart_eq_of_le hζc, ← clairautLine_lambdaNlp2_c₂ hd₃ hD] at h2
  have hμR' : d₃ * lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ ^ 2 ≤ r₃ * (1 - a₃₂) := by
    have h0 : 0 ≤ r₃ * (1 - a₃₂) / d₃ := by
      have : 0 < 1 - a₃₂ := by linarith
      positivity
    have := pow_le_pow_left₀ hμ.le hμR 2
    rw [Real.sq_sqrt h0, le_div_iff₀ hd₃] at this
    linarith
  exact IsRhoNlp.eq_zero_of_le_left hd₃ hr₃ ha₃₁ ha₃₂ (by linarith) hc₂ hc₂' hμ hμR' hμc h h2

/-- **From the value at `c₁` to the free boundary point** (general slope `ζ` on `(c₂, c₁)`,
`c₂ < 2d₃ζ`, `a₃₁ ≤ a₃₂`, left slope `λ_nlp1`; Proposition C.2). -/
theorem IsRhoNlp.eq_zero_of_c₁_le_P1 (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (ha : a₃₁ ≤ a₃₂) (hc₂ : 0 < c₂) (hc : c₂ < c₁)
    (hc₂' : 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₂)) < c₂) {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hζc : c₂ < 2 * d₃ * ζ) (hζc₁ : 2 * d₃ * ζ ≤ c₁)
    (hμ : 0 < lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂)
    (hμR : lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂ ≤ Real.sqrt (r₃ * (1 - a₃₂) / d₃))
    (hμc : d₃ * lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂ + r₃ * (1 - a₃₂) / lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂ < c₂)
    (hposM : ∀ s ∈ Ioo c₂ c₁, 0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ s)
    (hposM₂ : 0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂)
    (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ)
    (hc₁ : ρ c₁ ≤ clairautLine d₃ (r₃ * (1 - a₃₁)) ζ c₁) :
    ∀ s, 0 ≤ s → s ≤ d₃ * lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂ +
      r₃ * (1 - a₃₂) / lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂ → ρ s = 0 := by
  have h1' : ρ c₁ ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₁ := by
    rw [rightPart_eq_of_le hζc₁]; exact hc₁
  have h2 := IsRhoNlp.le_middle_c₂ hd₃ hr₃ ha₃₁ ha₃₂ hc₂ hc hζ0 hposM hposM₂ h h1'
  have he : rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂ = envelope d₃ (r₃ * (1 - a₃₁)) c₂ := by
    unfold rightPart; rw [ite_eq_left hζc.le]
  rw [he, ← clairautLine_lambdaNlp1_c₂ hd₃ hr₃ ha] at h2
  have hμR' : d₃ * lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂ ^ 2 ≤ r₃ * (1 - a₃₂) := by
    have h0 : 0 ≤ r₃ * (1 - a₃₂) / d₃ := by
      have : 0 < 1 - a₃₂ := by linarith
      positivity
    have := pow_le_pow_left₀ hμ.le hμR 2
    rw [Real.sq_sqrt h0, le_div_iff₀ hd₃] at this
    linarith
  exact IsRhoNlp.eq_zero_of_le_left hd₃ hr₃ ha₃₁ ha₃₂ (by linarith) hc₂ hc₂' hμ hμR' hμc h h2

/-- **The value at `c₁`, finite `λ = l`**: `ρ(c₁) ≤ ℓ_{ζ₁}(c₁)` and `2d₃ζ₁ ≤ c₁`. -/
theorem IsRhoNlp.le_clairautLine_zeta1_c₁ (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hc₂ : 0 < c₂) (hc : c₂ < c₁) {l : ℝ} (hl : 0 < l)
    (hlam : lam = ENNReal.ofReal l) (hposR : ∀ s ∈ Ioi c₁, 0 ≤ rightPart d₃ r₃ l s)
    (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) :
    ρ c₁ ≤ clairautLine d₃ (r₃ * (1 - a₃₁)) (zeta1 d₃ r₃ a₃₁ c₁ lam) c₁ := by
  obtain ⟨hval, -⟩ := clairautLine_zeta1_c₁ (c₁ := c₁) hd₃ hr₃ ha₃₁ hl hlam
  have hposR₁ : 0 ≤ rightPart d₃ r₃ l c₁ := by
    have ht : Tendsto (rightPart d₃ r₃ l) (𝓝[>] c₁) (𝓝 (rightPart d₃ r₃ l c₁)) :=
      (continuous_rightPart.tendsto c₁).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin fun s hs => hposR s hs)
  rw [hval]
  exact IsRhoNlp.le_rightPart_c₁ hd₃ hr₃ ha₃₁ ha₃₂ hc₂ hc hl hlam hposR hposR₁ h

/-- **The value at `c₁`, `λ = ∞`**: `ρ(c₁) ≤ c₁²/(4d₃) − r₃ = ℓ_{ζ₁}(c₁)` and `2d₃ζ₁ ≤ c₁`. -/
theorem IsRhoNlp.le_clairautLine_zeta1_c₁_top (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hc₁ : 2 * Real.sqrt (d₃ * r₃) ≤ c₁)
    (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ ⊤ ρ) :
    ρ c₁ ≤ clairautLine d₃ (r₃ * (1 - a₃₁)) (zeta1 d₃ r₃ a₃₁ c₁ ⊤) c₁ ∧
      2 * d₃ * zeta1 d₃ r₃ a₃₁ c₁ ⊤ ≤ c₁ := by
  have hz : zeta1 d₃ r₃ a₃₁ c₁ ⊤ = c₁ / (2 * d₃) - Real.sqrt (r₃ * a₃₁ / d₃) := by
    unfold zeta1; rw [ite_eq_left le_top]
  have hk := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r₃ * a₃₁ / d₃)
  have hk0 := Real.sqrt_nonneg (r₃ * a₃₁ / d₃)
  have hval : clairautLine d₃ (r₃ * (1 - a₃₁)) (zeta1 d₃ r₃ a₃₁ c₁ ⊤) c₁ =
      envelope d₃ r₃ c₁ := by
    rw [hz, clairautLine_eq_sub_sq _ _ _ _ hd₃.ne']
    unfold envelope
    have : c₁ / (2 * d₃) - Real.sqrt (r₃ * a₃₁ / d₃) - c₁ / (2 * d₃) =
        -Real.sqrt (r₃ * a₃₁ / d₃) := by ring
    rw [this, neg_sq, hk]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [hval]
    have hle := IsRhoNlp.le_envelope hd₃ hr₃ ha₃₁ ha₃₂ hc₂ hc hc₁ h
    obtain ⟨-, hsol, -, -⟩ := h
    have hsub := (isSpeedVISolution_iff.1 hsol).2.2
    have hc₁0 : (0 : ℝ) < c₁ := hc₂.trans hc
    by_contra hcon
    push Not at hcon
    have henv : 0 ≤ envelope d₃ r₃ c₁ := by
      unfold envelope
      have h3 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d₃ * r₃)
      have : 4 * (d₃ * r₃) ≤ c₁ ^ 2 := by nlinarith [Real.sqrt_nonneg (d₃ * r₃)]
      rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
    obtain ⟨K, hK⟩ := hsub.eventually_ge hd₃ isOpen_Ioi (calR_locBdd hr₃ ha₃₁ ha₃₂ _)
      (mem_Ioi.2 hc₁0) (by linarith)
    have ht : Tendsto (fun s => envelope d₃ r₃ s + K * |s - c₁|) (𝓝[>] c₁)
        (𝓝 (envelope d₃ r₃ c₁ + K * |c₁ - c₁|)) :=
      (((contDiff_envelope d₃ r₃).continuous.add
        (by fun_prop : Continuous fun s => K * |s - c₁|)).tendsto c₁).mono_left
        nhdsWithin_le_nhds
    simp only [sub_self, abs_zero, mul_zero, add_zero] at ht
    have : ρ c₁ ≤ envelope d₃ r₃ c₁ := by
      refine ge_of_tendsto ht ?_
      filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with s h1 h2
      have := hle s h2
      linarith
    linarith
  · rw [hz]
    have : 2 * d₃ * (c₁ / (2 * d₃)) = c₁ := by field_simp
    nlinarith

/-- **Positivity of `ρ_R` beyond `c₁`** under `σ₃(λ) < c₁` (finite `λ = l`; the hypothesis
`σ₃(λ) < c₂ < c₁` of Theorem C). -/
theorem rightPart_nonneg (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) {l : ℝ} (hl : 0 < l)
    (hσ : sigma3 d₃ r₃ (ENNReal.ofReal l) < c₁) :
    ∀ s, c₁ ≤ s → 0 ≤ rightPart d₃ r₃ l s := by
  have h2 := two_sqrt_le_sigma3 hd₃ hr₃ (lam := ENNReal.ofReal l) (by simpa using hl)
  intro s hs
  unfold rightPart
  split_ifs with hle
  · unfold envelope
    have h3 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d₃ * r₃)
    have h4 : 2 * Real.sqrt (d₃ * r₃) ≤ s := by linarith
    have : 4 * (d₃ * r₃) ≤ s ^ 2 := by nlinarith [Real.sqrt_nonneg (d₃ * r₃)]
    rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  · push Not at hle
    unfold clairautLine
    by_cases hlr : l < Real.sqrt (r₃ / d₃)
    · have hσ' : sigma3 d₃ r₃ (ENNReal.ofReal l) = d₃ * l + r₃ / l := by
        unfold sigma3
        rw [ite_eq_left ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hl.le hlr)).2 hlr),
          ENNReal.toReal_ofReal hl.le]
      rw [hσ'] at hσ
      have : l * (s - (d₃ * l + r₃ / l)) = l * s - d₃ * l ^ 2 - r₃ := by field_simp; ring
      have : 0 ≤ l * (s - (d₃ * l + r₃ / l)) := mul_nonneg hl.le (by linarith)
      linarith
    · push Not at hlr
      have h5 : r₃ ≤ d₃ * l ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlr 2
        rw [Real.sq_sqrt (by positivity), div_le_iff₀ hd₃] at this
        linarith
      have : l * (2 * d₃ * l) ≤ l * s := mul_le_mul_of_nonneg_left hle.le hl.le
      nlinarith

/-- `ζ₁ < λ` when `2d₃λ < c₁` ((1.18), second case). -/
theorem zeta1_lt (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) {l : ℝ} (hl : 0 < l)
    (hlc : 2 * d₃ * l < c₁) : zeta1 d₃ r₃ a₃₁ c₁ (ENNReal.ofReal l) < l := by
  have hnot : ¬ ENNReal.ofReal (c₁ / (2 * d₃)) ≤ ENNReal.ofReal l := by
    rw [ENNReal.ofReal_le_ofReal_iff hl.le, div_le_iff₀ (by positivity)]
    linarith
  unfold zeta1
  rw [ite_eq_right hnot, ENNReal.toReal_ofReal hl.le]
  set D := (c₁ - 2 * d₃ * l) ^ 2 + 4 * d₃ * r₃ * a₃₁
  have h1 : c₁ - 2 * d₃ * l < Real.sqrt D := by
    rw [show c₁ - 2 * d₃ * l = Real.sqrt ((c₁ - 2 * d₃ * l) ^ 2) by
      rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by have : 0 < 4 * d₃ * r₃ * a₃₁ := by positivity
                                              linarith)
  have : c₁ / (2 * d₃) - Real.sqrt D / (2 * d₃) = (c₁ - Real.sqrt D) / (2 * d₃) := by ring
  rw [this, div_lt_iff₀ (by positivity)]
  linarith

/-- **Positivity of the middle barrier on `[c₂, c₁]`** under `σ₃(λ) < c₂ < c₁` (finite
`λ = l`): `rightPart d₃ (r₃(1 − a₃₁)) ζ₁ ≥ 0` there (in particular `V₁ ≥ 0`). -/
theorem middlePart_nonneg (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₁1 : a₃₁ < 1)
    {l : ℝ} (hl : 0 < l) (hσ : sigma3 d₃ r₃ (ENNReal.ofReal l) < c₂) (hc : c₂ < c₁) :
    ∀ s, c₂ ≤ s → s ≤ c₁ →
      0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) (zeta1 d₃ r₃ a₃₁ c₁ (ENNReal.ofReal l)) s := by
  set ζ := zeta1 d₃ r₃ a₃₁ c₁ (ENNReal.ofReal l) with hζ
  set R₁ := r₃ * (1 - a₃₁) with hR₁
  have hR₁0 : 0 < R₁ := by rw [hR₁]; nlinarith
  have hR₁r : R₁ ≤ r₃ := by rw [hR₁]; nlinarith
  obtain ⟨hval, hζc₁⟩ := clairautLine_zeta1_c₁ (c₁ := c₁) hd₃ hr₃ ha₃₁ hl rfl
  have hσ2 := two_sqrt_le_sigma3 hd₃ hr₃ (lam := ENNReal.ofReal l) (by simpa using hl)
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d₃ * r₃)
  have hsq0 := Real.sqrt_nonneg (d₃ * r₃)
  intro s hs1 hs2
  have hs4 : 4 * (d₃ * r₃) ≤ s ^ 2 := by nlinarith
  have hline : clairautLine d₃ R₁ ζ s = clairautLine d₃ R₁ ζ c₁ - ζ * (c₁ - s) := by
    unfold clairautLine; ring
  by_cases hA : Real.sqrt (R₁ / d₃) ≤ ζ
  · have hζ0 : 0 ≤ ζ := (Real.sqrt_nonneg _).trans hA
    have hdζ : R₁ ≤ d₃ * ζ ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2
      rw [Real.sq_sqrt (by positivity), div_le_iff₀ hd₃] at this
      linarith
    unfold rightPart
    split_ifs with hle
    · unfold envelope
      rw [sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith
    · push Not at hle
      unfold clairautLine
      have : ζ * (2 * d₃ * ζ) ≤ ζ * s := mul_le_mul_of_nonneg_left hle.le hζ0
      nlinarith
  · push Not at hA
    have hκ₁ : 2 * d₃ * Real.sqrt (R₁ / d₃) ≤ 2 * Real.sqrt (d₃ * r₃) := by
      have : d₃ * Real.sqrt (R₁ / d₃) = Real.sqrt (d₃ * R₁) := by
        rw [show d₃ * R₁ = d₃ ^ 2 * (R₁ / d₃) by field_simp, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hd₃.le]
      have h2 : Real.sqrt (d₃ * R₁) ≤ Real.sqrt (d₃ * r₃) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR₁r hd₃.le)
      nlinarith
    have hζs : 2 * d₃ * ζ ≤ s := by nlinarith
    rw [rightPart_eq_of_le hζs, hline, hval]
    by_cases hlκ : l < Real.sqrt (r₃ / d₃)
    · have hσ' : sigma3 d₃ r₃ (ENNReal.ofReal l) = d₃ * l + r₃ / l := by
        unfold sigma3
        rw [ite_eq_left ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hl.le hlκ)).2 hlκ),
          ENNReal.toReal_ofReal hl.le]
      rw [hσ'] at hσ
      have hl2 : d₃ * l ^ 2 < r₃ := by
        have := pow_lt_pow_left₀ hlκ hl.le (two_ne_zero)
        rw [Real.sq_sqrt (by positivity), lt_div_iff₀ hd₃] at this
        linarith
      have hlc : 2 * d₃ * l < c₁ := by
        have : d₃ * l < r₃ / l := by rw [lt_div_iff₀ hl]; nlinarith
        linarith
      have hζl := zeta1_lt hd₃ hr₃ ha₃₁ hl hlc
      rw [rightPart_eq_of_le hlc.le]
      unfold clairautLine
      have e1 : (ζ - l) * (c₁ - s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith)
      have e2 : l * (s - (d₃ * l + r₃ / l)) = l * s - d₃ * l ^ 2 - r₃ := by field_simp; ring
      have e3 : 0 ≤ l * (s - (d₃ * l + r₃ / l)) := mul_nonneg hl.le (by linarith)
      nlinarith
    · push Not at hlκ
      set κ := Real.sqrt (r₃ / d₃) with hκ
      have hκ2 : d₃ * κ ^ 2 = r₃ := by
        rw [hκ, Real.sq_sqrt (by positivity)]; field_simp
      have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
      have hζκ : ζ ≤ κ := by
        have : Real.sqrt (R₁ / d₃) ≤ κ := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hR₁r
          hd₃.le)
        linarith
      -- `ρ_R(c₁) ≥ m₀(c₁)`, `m₀` the line of slope `κ` (tangent to `E₀` at `2√(d₃r₃)`)
      have hv : clairautLine d₃ r₃ κ c₁ ≤ rightPart d₃ r₃ l c₁ := by
        unfold rightPart
        split_ifs with hle
        · exact clairautLine_le_envelope d₃ r₃ κ c₁ hd₃
        · push Not at hle
          unfold clairautLine
          have : 0 ≤ (l - κ) * (c₁ - d₃ * (l + κ)) :=
            mul_nonneg (by linarith) (by nlinarith)
          nlinarith
      have hm : 0 ≤ clairautLine d₃ r₃ κ s := by
        unfold clairautLine
        have hκs : κ * Real.sqrt (d₃ * r₃) = r₃ := by
          rw [hκ, ← Real.sqrt_mul (by positivity),
            show r₃ / d₃ * (d₃ * r₃) = r₃ ^ 2 by field_simp, Real.sqrt_sq hr₃.le]
        have : κ * (2 * Real.sqrt (d₃ * r₃)) ≤ κ * s :=
          mul_le_mul_of_nonneg_left (by linarith) hκ0
        nlinarith
      have e1 : (ζ - κ) * (c₁ - s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith)
      have e2 : clairautLine d₃ r₃ κ s = clairautLine d₃ r₃ κ c₁ - κ * (c₁ - s) := by
        unfold clairautLine; ring
      nlinarith

/-- **Upper half of Proposition C.1 under the hypotheses of Theorem C** (finite `λ = l`,
`2d₃ζ₁ ≤ c₂`): the barrier positivity conditions follow from `σ₃(λ) < c₂`. -/
theorem IsRhoNlp.eq_zero_of_le_branch2_of_sigma3 (hd₃ : 0 < d₃) (hr₃ : 0 < r₃)
    (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁)
    {l : ℝ} (hl : 0 < l) (hσ : sigma3 d₃ r₃ (ENNReal.ofReal l) < c₂)
    (hζc : 2 * d₃ * zeta1 d₃ r₃ a₃₁ c₁ (ENNReal.ofReal l) ≤ c₂)
    (hζ0 : 0 ≤ zeta1 d₃ r₃ a₃₁ c₁ (ENNReal.ofReal l))
    (hD : 0 ≤ (c₂ - 2 * d₃ * zeta1 d₃ r₃ a₃₁ c₁ (ENNReal.ofReal l)) ^ 2 +
      4 * d₃ * r₃ * (a₃₂ - a₃₁))
    (hμ : 0 < lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ (zeta1 d₃ r₃ a₃₁ c₁ (ENNReal.ofReal l)))
    (hμR : lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ (zeta1 d₃ r₃ a₃₁ c₁ (ENNReal.ofReal l)) ≤
      Real.sqrt (r₃ * (1 - a₃₂) / d₃))
    (hμc : d₃ * lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ (zeta1 d₃ r₃ a₃₁ c₁ (ENNReal.ofReal l)) +
      r₃ * (1 - a₃₂) / lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ (zeta1 d₃ r₃ a₃₁ c₁ (ENNReal.ofReal l)) < c₂)
    (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ (ENNReal.ofReal l) ρ) :
    ∀ s, 0 ≤ s → s ≤ d₃ * lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ (zeta1 d₃ r₃ a₃₁ c₁ (ENNReal.ofReal l)) +
      r₃ * (1 - a₃₂) / lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ (zeta1 d₃ r₃ a₃₁ c₁ (ENNReal.ofReal l)) →
      ρ s = 0 := by
  have hlam0 : (0 : ℝ≥0∞) < ENNReal.ofReal l := by simpa using hl
  have hc₂' := sqrt_lt_c₂_of_sigma3_lt hd₃ hr₃ ha₃₂ hlam0 hσ
  have ha₃₁1 : a₃₁ < 1 := by linarith
  exact IsRhoNlp.eq_zero_of_le_branch2 hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hl rfl hc₂' hζc hζ0 hD hμ
    hμR hμc (fun s hs => rightPart_nonneg hd₃ hr₃ hl (hσ.trans hc) s (le_of_lt hs))
    (fun s hs => middlePart_nonneg hd₃ hr₃ ha₃₁ ha₃₁1 hl hσ hc s hs.1.le hs.2.le)
    (middlePart_nonneg hd₃ hr₃ ha₃₁ ha₃₁1 hl hσ hc c₂ le_rfl hc.le) h

end LiuLiuLam.Internal
