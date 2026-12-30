/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCParams
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.SNlpFormula

/-!
# `s_nlp` is at least the right-hand side of (1.17)

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem C, (1.17), p. 7, and Propositions C.1–C.2 and 6.1,
pp. 41–45: under the hypotheses of Theorem C, every solution of (1.9) vanishes on
`[0, sNlpFormula]`, in each of the three branches of (1.17).

* `IsRhoNlp.eq_zero_of_le_sNlpFormula`: `0 ≤ sNlpFormula` and `ρ = 0` on `[0, sNlpFormula]`;
* `IsRhoNlp.sNlpFormula_le_sSup`: `sNlpFormula ≤ sSup {s | 0 ≤ s ∧ ρ s = 0}`.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞} {ρ : ℝ → ℝ}

/-- **Every solution of (1.9) vanishes on `[0, sNlpFormula]`** (hypotheses of Theorem C). -/
theorem IsRhoNlp.eq_zero_of_le_sNlpFormula (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂) (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) :
    0 ≤ sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ∧
      ∀ s, 0 ≤ s → s ≤ sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam → ρ s = 0 := by
  have ha₃₁1 : a₃₁ < 1 := by linarith
  have ha₃₂1 : a₃₂ < 1 := by linarith
  have hR₂ : 0 < r₃ * (1 - a₃₂) := by nlinarith
  have hc₂' := sqrt_lt_c₂_of_sigma3_lt hd₃ hr₃ ha₃₂ hlam hσ
  obtain ⟨hζc₁, hmid, hζ0⟩ := zeta1_facts (c₁ := c₁) hd₃ hr₃ ha₃₁ ha₃₁1 hc₂ hc hlam hσ
  have hc₁v := IsRhoNlp.le_clairautLine_zeta1 hd₃ hr₃ ha₃₁ ha₃₂ hc₂ hc hlam hσ h
  set ζ := zeta1 d₃ r₃ a₃₁ c₁ lam with hζ
  have hposM : ∀ s ∈ Ioo c₂ c₁, 0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ s :=
    fun s hs => (hmid s hs.1.le hs.2.le).le
  have hposM₂ : 0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂ := (hmid c₂ le_rfl hc.le).le
  have hV : 0 < rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂ := hmid c₂ le_rfl hc.le
  unfold sNlpFormula
  simp only [← hζ]
  split_ifs with B1 B2
  · -- branch 1: `c₂/(2d₃) < ζ₁`, `a₃₁ < a₃₂`
    obtain ⟨hlt, ha, hle⟩ := B1
    have hζc : c₂ < 2 * d₃ * ζ := by rw [div_lt_iff₀ (by positivity)] at hlt; linarith
    have he : rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂ = envelope d₃ (r₃ * (1 - a₃₁)) c₂ := by
      unfold rightPart; rw [ite_eq_left hζc.le]
    have hline : 0 < clairautLine d₃ (r₃ * (1 - a₃₂)) (lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂) c₂ := by
      rw [clairautLine_lambdaNlp1_c₂ hd₃ hr₃ ha.le, ← he]; exact hV
    have hμ := pos_of_clairautLine hd₃ hR₂ hc₂.le hline
    have hμc := lt_of_clairautLine_pos hμ hline
    refine ⟨by positivity, ?_⟩
    exact IsRhoNlp.eq_zero_of_c₁_le_P1 hd₃ hr₃ ha₃₁ ha₃₂ ha₃ ha.le hc₂ hc hc₂' hζ0.le hζc hζc₁
      hμ hle hμc hposM hposM₂ h hc₁v
  · -- branch 2: `ζ₁ ≤ c₂/(2d₃)`
    obtain ⟨hle, hμle, hor⟩ := B2
    have hζc : 2 * d₃ * ζ ≤ c₂ := by rw [le_div_iff₀ (by positivity)] at hle; linarith
    have hD : 0 ≤ (c₂ - 2 * d₃ * ζ) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁) := by
      rcases hor with ha | ⟨ha, hz⟩
      · have : 0 < 4 * d₃ * r₃ * (a₃₂ - a₃₁) := by
          have := sub_pos.2 ha; positivity
        positivity
      · unfold zeta2 at hz
        set k := Real.sqrt (r₃ * (a₃₁ - a₃₂) / d₃) with hk
        have hk2 : k ^ 2 = r₃ * (a₃₁ - a₃₂) / d₃ :=
          Real.sq_sqrt (div_nonneg (mul_nonneg hr₃.le (sub_nonneg.2 ha)) hd₃.le)
        have hk0 : 0 ≤ k := Real.sqrt_nonneg _
        have h1 : k < c₂ / (2 * d₃) - ζ := by
          have : c₂ / (2 * d₃) + c₂ / (2 * d₃) = c₂ / d₃ := by field_simp; ring
          linarith
        have h2 : c₂ - 2 * d₃ * ζ = 2 * d₃ * (c₂ / (2 * d₃) - ζ) := by field_simp
        have h3 : k ^ 2 < (c₂ / (2 * d₃) - ζ) ^ 2 := pow_lt_pow_left₀ h1 hk0 two_ne_zero
        rw [h2]
        have h4 : 4 * d₃ * r₃ * (a₃₂ - a₃₁) = -(4 * d₃ ^ 2 * k ^ 2) := by
          rw [hk2]; field_simp; ring
        rw [h4]
        nlinarith [sq_nonneg d₃]
    have he : rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂ = clairautLine d₃ (r₃ * (1 - a₃₁)) ζ c₂ :=
      rightPart_eq_of_le hζc
    have hline : 0 < clairautLine d₃ (r₃ * (1 - a₃₂)) (lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ) c₂ := by
      rw [clairautLine_lambdaNlp2_c₂ hd₃ hD, ← he]; exact hV
    have hμ := pos_of_clairautLine hd₃ hR₂ hc₂.le hline
    have hμc := lt_of_clairautLine_pos hμ hline
    refine ⟨by positivity, ?_⟩
    exact IsRhoNlp.eq_zero_of_c₁_le_P2 hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hc₂' hζ0.le hζc hD hμ hμle
      hμc hposM hposM₂ h hc₁v
  · -- branch 3
    exact ⟨by positivity, fun s hs0 hs =>
      IsRhoNlp.eq_zero_of_le hd₃ hr₃ ha₃₁ ha₃₂ hc₂' h hs0 hs⟩

/-- **`s_nlp ≥` (1.17)** for every solution of (1.9) (hypotheses of Theorem C). -/
theorem IsRhoNlp.sNlpFormula_le_sSup (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂) (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) :
    sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ≤ sSup {s | 0 ≤ s ∧ ρ s = 0} := by
  obtain ⟨h0, hz⟩ := IsRhoNlp.eq_zero_of_le_sNlpFormula hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ h
  exact le_csSup (IsRhoNlp.bddAbove_zeroSet hlam h) ⟨h0, hz _ h0 le_rfl⟩

end LiuLiuLam.Internal
