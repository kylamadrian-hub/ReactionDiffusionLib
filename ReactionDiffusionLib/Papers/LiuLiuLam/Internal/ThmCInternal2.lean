/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCInternal

/-!
# Theorem C: the case `a₃₁ > a₃₂` and assembly

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem C, (1.17)–(1.18), pp. 6–7, and Appendix C:

* `gap_sign`: `ζ₁ + ζ₂ < c₂/d₃` iff the line of slope `ζ₁` lies below `E₂` at `c₂`;
* `configA_facts`, `configB_facts`: the left slope, its comparison with the middle part, and the
  identification of the zero point with (1.17), when `a₃₂ < a₃₁`;
* `thmC_internal`: Theorem C, with exactly the type of `LiuLiuLam.III.thmC`.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞} {ρ : ℝ → ℝ}

/-- `ζ₁ + ζ₂ < c₂/d₃` iff `ℓ_{ζ₁}(c₂) < E₂(c₂)` (when `a₃₂ ≤ a₃₁`, `2d₃ζ₁ ≤ c₂`). -/
theorem gap_sign (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha : a₃₂ ≤ a₃₁) {ζ : ℝ}
    (hζ : 2 * d₃ * ζ ≤ c₂) :
    ζ + zeta2 d₃ r₃ a₃₁ a₃₂ c₂ < c₂ / d₃ ↔
      clairautLine d₃ (r₃ * (1 - a₃₁)) ζ c₂ < envelope d₃ (r₃ * (1 - a₃₂)) c₂ := by
  set k := Real.sqrt (r₃ * (a₃₁ - a₃₂) / d₃) with hk
  set u := c₂ / (2 * d₃) - ζ with hu
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hk2 : k ^ 2 = r₃ * (a₃₁ - a₃₂) / d₃ :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hr₃.le (sub_nonneg.2 ha)) hd₃.le)
  have hu0 : 0 ≤ u := by
    rw [hu, sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  have hgap : envelope d₃ (r₃ * (1 - a₃₂)) c₂ - clairautLine d₃ (r₃ * (1 - a₃₁)) ζ c₂ =
      d₃ * (u ^ 2 - k ^ 2) := by
    rw [hk2, hu]; unfold envelope clairautLine; field_simp; ring
  have hz : ζ + zeta2 d₃ r₃ a₃₁ a₃₂ c₂ = ζ + c₂ / (2 * d₃) + k := by unfold zeta2; ring
  have hc : c₂ / d₃ = c₂ / (2 * d₃) + c₂ / (2 * d₃) := by field_simp; ring
  rw [hz, hc]
  constructor
  · intro h
    have : k < u := by rw [hu]; linarith
    have : k ^ 2 < u ^ 2 := pow_lt_pow_left₀ this hk0 two_ne_zero
    have : 0 < d₃ * (u ^ 2 - k ^ 2) := mul_pos hd₃ (by linarith)
    linarith
  · intro h
    have h1 : 0 < d₃ * (u ^ 2 - k ^ 2) := by linarith
    have h2 : k ^ 2 < u ^ 2 := by
      by_contra h3; push Not at h3
      have : d₃ * (u ^ 2 - k ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd₃.le (by linarith)
      linarith
    have : k < u := by
      by_contra h3; push Not at h3
      have := pow_le_pow_left₀ hu0 h3 2
      linarith
    rw [hu] at this; linarith

theorem two_sqrt_assoc (d r a : ℝ) :
    2 * Real.sqrt (d * (r * (1 - a))) = 2 * Real.sqrt (d * r * (1 - a)) := by
  rw [mul_assoc]

/-- **Configuration A** (`a₃₂ < a₃₁`, `ρ(c₂) ≤ E₂(c₂)`). -/
theorem configA_facts (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂) (ha : a₃₂ < a₃₁)
    (hcfg : midE d₃ r₃ a₃₁ c₁ lam c₂ ≤ envelope d₃ (r₃ * (1 - a₃₂)) c₂) :
    0 < muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ∧
      (∀ s ∈ Icc 0 c₂, rightPart d₃ (r₃ * (1 - a₃₂)) (muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam) s ≤
        midE d₃ r₃ a₃₁ c₁ lam s) ∧
      zeroPt d₃ (r₃ * (1 - a₃₂)) (muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam) ≤
        sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam := by
  have hR₁ : 0 < r₃ * (1 - a₃₁) := by nlinarith
  have hR₂ : 0 < r₃ * (1 - a₃₂) := by nlinarith
  have hR₁₂ : r₃ * (1 - a₃₁) < r₃ * (1 - a₃₂) := by nlinarith
  have hc₂' := sqrt_lt_c₂_of_sigma3_lt hd₃ hr₃ ha₃₂ hlam hσ
  obtain ⟨hline, h2μ, hμ0⟩ := muE_facts hd₃ hr₃ ha₃₁ ha₃ ha₃₂ hc₂ hc hlam hσ hcfg
  set μ := muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam with hμdef
  set ζ := zeta1 d₃ r₃ a₃₁ c₁ lam with hζ
  have hmidE : midE d₃ r₃ a₃₁ c₁ lam = rightPart d₃ (r₃ * (1 - a₃₁)) ζ := rfl
  have hζc : 2 * d₃ * ζ ≤ c₂ := by
    by_contra h
    push Not at h
    have : midE d₃ r₃ a₃₁ c₁ lam c₂ = envelope d₃ (r₃ * (1 - a₃₁)) c₂ := by
      rw [hmidE]; unfold rightPart; rw [ite_eq_left h.le]
    have : envelope d₃ (r₃ * (1 - a₃₂)) c₂ < envelope d₃ (r₃ * (1 - a₃₁)) c₂ := by
      unfold envelope; linarith
    linarith
  have hmidc₂ : midE d₃ r₃ a₃₁ c₁ lam c₂ = clairautLine d₃ (r₃ * (1 - a₃₁)) ζ c₂ := by
    rw [hmidE, rightPart_eq_of_le hζc]
  have hζμ : ζ ≤ μ := by
    by_contra h
    push Not at h
    have e : (μ - ζ) * (c₂ - d₃ * (μ + ζ)) = r₃ * (1 - a₃₂) - r₃ * (1 - a₃₁) := by
      have := hline.trans hmidc₂
      unfold clairautLine at this
      linear_combination this
    have h1 : 0 ≤ c₂ - d₃ * (μ + ζ) := by nlinarith
    have h2 : (μ - ζ) * (c₂ - d₃ * (μ + ζ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) h1
    linarith
  have hRPM : ∀ s ∈ Icc 0 c₂, rightPart d₃ (r₃ * (1 - a₃₂)) μ s ≤ midE d₃ r₃ a₃₁ c₁ lam s := by
    refine rightPart_le_midE_of_deriv hd₃ (fun s _ => ?_) ?_
    · rw [rpDeriv_eq_min hd₃, rpDeriv_eq_min hd₃]
      exact min_le_min_left _ hζμ
    · rw [rightPart_eq_of_le h2μ, hline]
  refine ⟨hμ0, hRPM, ?_⟩
  -- identification
  set R₂ := r₃ * (1 - a₃₂) with hR₂def
  have hD : 0 ≤ (c₂ - 2 * d₃ * ζ) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁) := by
    have hid : envelope d₃ R₂ c₂ - clairautLine d₃ (r₃ * (1 - a₃₁)) ζ c₂ =
        ((c₂ - 2 * d₃ * ζ) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁)) / (4 * d₃) := by
      rw [hR₂def]; unfold envelope clairautLine; field_simp; ring
    have h1 : 0 ≤ envelope d₃ R₂ c₂ - clairautLine d₃ (r₃ * (1 - a₃₁)) ζ c₂ := by
      rw [← hmidc₂]; linarith
    rw [hid] at h1
    have := mul_nonneg h1 (by positivity : (0 : ℝ) ≤ 4 * d₃)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have hμl₂ : μ = lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ := by
    have h2l : 2 * d₃ * lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ ≤ c₂ := by
      unfold lambdaNlp2
      have : 0 ≤ Real.sqrt ((c₂ - 2 * d₃ * ζ) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁)) :=
        Real.sqrt_nonneg _
      have : 2 * d₃ * ((c₂ - Real.sqrt ((c₂ - 2 * d₃ * ζ) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁))) /
          (2 * d₃)) = c₂ - Real.sqrt ((c₂ - 2 * d₃ * ζ) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁)) := by
        field_simp
      linarith
    refine clairautLine_inj (R := R₂) hd₃ h2μ h2l ?_
    rw [hline, hR₂def, clairautLine_lambdaNlp2_c₂ hd₃ hD, hmidc₂]
  have hE₂ : midE d₃ r₃ a₃₁ c₁ lam c₂ = envelope d₃ R₂ c₂ → R₂ < d₃ * μ ^ 2 := by
    intro he
    have hμc : μ = c₂ / (2 * d₃) := clairautLine_inj hd₃ h2μ (by field_simp; rfl)
      (by rw [hline, he, clairautLine_half _ _ _ hd₃])
    rw [hμc]
    have hsq := Real.sq_sqrt (by rw [mul_assoc]; exact mul_nonneg hd₃.le hR₂.le :
      (0 : ℝ) ≤ d₃ * r₃ * (1 - a₃₂))
    have : 4 * (d₃ * R₂) < c₂ ^ 2 := by
      have h5 : d₃ * R₂ = d₃ * r₃ * (1 - a₃₂) := by rw [hR₂def]; ring
      rw [h5]; nlinarith [Real.sqrt_nonneg (d₃ * r₃ * (1 - a₃₂))]
    rw [div_pow, mul_div_assoc', lt_div_iff₀ (by positivity)]
    nlinarith
  have hzero_le : d₃ * μ ^ 2 ≤ R₂ → zeroPt d₃ R₂ μ = d₃ * μ + R₂ / μ := fun h => by
    unfold zeroPt; rw [ite_eq_left h]
  have hκ : ∀ x : ℝ, 0 < x → x ≤ Real.sqrt (R₂ / d₃) → d₃ * x ^ 2 ≤ R₂ := fun x hx h => by
    have := pow_le_pow_left₀ hx.le h 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ hd₃] at this
    linarith
  unfold sNlpFormula
  simp only [← hζ]
  split_ifs with B1 B2
  · exact absurd B1.2.1 (not_lt.2 ha.le)
  · obtain ⟨-, hμle, -⟩ := B2
    rw [← hμl₂] at hμle ⊢
    rw [hzero_le (hκ μ hμ0 hμle)]
  · rcases lt_trichotomy (d₃ * μ ^ 2) R₂ with hlt | heq | hgt
    · exfalso
      have hle : ζ ≤ c₂ / (2 * d₃) := by rw [le_div_iff₀ (by positivity)]; linarith
      have hμs : lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ ≤ Real.sqrt (r₃ * (1 - a₃₂) / d₃) := by
        rw [← hμl₂, Real.le_sqrt hμ0.le, le_div_iff₀ hd₃]
        all_goals first | linarith | exact div_nonneg hR₂.le hd₃.le
      have hz : ¬ ζ + zeta2 d₃ r₃ a₃₁ a₃₂ c₂ < c₂ / d₃ :=
        fun h => B2 ⟨hle, hμs, Or.inr ⟨ha.le, h⟩⟩
      rw [gap_sign hd₃ hr₃ ha.le hζc, ← hmidc₂] at hz
      push Not at hz
      linarith [hE₂ (le_antisymm hcfg hz)]
    · rw [hzero_le heq.le]
      have hsq : Real.sqrt (d₃ * r₃ * (1 - a₃₂)) = d₃ * μ := by
        rw [show d₃ * r₃ * (1 - a₃₂) = (d₃ * μ) ^ 2 by
          rw [mul_assoc, ← hR₂def, ← heq]; ring, Real.sqrt_sq (by positivity)]
      rw [hsq, ← heq]
      field_simp
      ring_nf
      exact le_refl _
    · unfold zeroPt; rw [ite_eq_right (not_le.2 hgt), hR₂def, mul_assoc]

/-- **Configuration B** (`ρ(c₂) > E₂(c₂)`; then `a₃₂ < a₃₁` and (1.17) is `2√(d₃r₃(1−a₃₂))`). -/
theorem configB_facts (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂)
    (hN : envelope d₃ (r₃ * (1 - a₃₂)) c₂ < midE d₃ r₃ a₃₁ c₁ lam c₂) :
    a₃₂ < a₃₁ ∧ (∀ s ∈ Icc 0 c₂, rightPart d₃ (r₃ * (1 - a₃₂)) (c₂ / (2 * d₃)) s ≤
        midE d₃ r₃ a₃₁ c₁ lam s) ∧
      zeroPt d₃ (r₃ * (1 - a₃₂)) (c₂ / (2 * d₃)) ≤ sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam := by
  have hR₂ : 0 < r₃ * (1 - a₃₂) := by nlinarith
  have hc₂' := sqrt_lt_c₂_of_sigma3_lt hd₃ hr₃ ha₃₂ hlam hσ
  set ζ := zeta1 d₃ r₃ a₃₁ c₁ lam with hζ
  have hmidE : midE d₃ r₃ a₃₁ c₁ lam = rightPart d₃ (r₃ * (1 - a₃₁)) ζ := rfl
  have hhalf : 2 * d₃ * (c₂ / (2 * d₃)) = c₂ := by field_simp
  have ha : a₃₂ < a₃₁ := by
    by_contra h
    push Not at h
    have h1 : midE d₃ r₃ a₃₁ c₁ lam c₂ ≤ envelope d₃ (r₃ * (1 - a₃₁)) c₂ :=
      rightPart_le_envelope hd₃
    have h2 : envelope d₃ (r₃ * (1 - a₃₁)) c₂ ≤ envelope d₃ (r₃ * (1 - a₃₂)) c₂ := by
      unfold envelope; nlinarith
    linarith
  refine ⟨ha, ?_, ?_⟩
  · refine rightPart_le_midE_of_deriv hd₃ (fun s hs => ?_) ?_
    · have h1 : rpDeriv d₃ (c₂ / (2 * d₃)) s = s / (2 * d₃) := by
        unfold rpDeriv; rw [ite_eq_left (by rw [hhalf]; exact hs.2)]
      rw [h1, rpDeriv_eq_min hd₃]; exact min_le_left _ _
    · have : rightPart d₃ (r₃ * (1 - a₃₂)) (c₂ / (2 * d₃)) c₂ =
          envelope d₃ (r₃ * (1 - a₃₂)) c₂ := by
        unfold rightPart; rw [ite_eq_left (by rw [hhalf])]
      rw [this]; exact hN.le
  · have hz : zeroPt d₃ (r₃ * (1 - a₃₂)) (c₂ / (2 * d₃)) =
        2 * Real.sqrt (d₃ * (r₃ * (1 - a₃₂))) := by
      unfold zeroPt
      rw [ite_eq_right]
      push Not
      have hsq := Real.sq_sqrt (by rw [mul_assoc]; exact mul_nonneg hd₃.le hR₂.le :
        (0 : ℝ) ≤ d₃ * r₃ * (1 - a₃₂))
      have : 4 * (d₃ * r₃ * (1 - a₃₂)) < c₂ ^ 2 := by
        nlinarith [Real.sqrt_nonneg (d₃ * r₃ * (1 - a₃₂))]
      rw [div_pow, mul_div_assoc', lt_div_iff₀ (by positivity)]
      nlinarith
    rw [hz, two_sqrt_assoc]
    unfold sNlpFormula
    simp only [← hζ]
    split_ifs with B1 B2
    · exact absurd B1.2.1 (not_lt.2 ha.le)
    · exfalso
      obtain ⟨hle, -, hor⟩ := B2
      have hζc : 2 * d₃ * ζ ≤ c₂ := by rw [le_div_iff₀ (by positivity)] at hle; linarith
      rcases hor with h | ⟨-, h⟩
      · exact absurd h (not_lt.2 ha.le)
      · rw [gap_sign hd₃ hr₃ ha.le hζc] at h
        have : midE d₃ r₃ a₃₁ c₁ lam c₂ = clairautLine d₃ (r₃ * (1 - a₃₁)) ζ c₂ := by
          rw [hmidE, rightPart_eq_of_le hζc]
        linarith
    · exact le_rfl

/-- **Theorem C** (Liu–Liu–Lam III, pp. 6–7, with `σ₃(λ) < c₂`); the type of
`LiuLiuLam.III.thmC`. -/
theorem thmC_internal {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
    (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (hdr₃ : d₃ * r₃ < 1)
    (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂) :
    (∃ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) ∧
      ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
        sSup {s | 0 ≤ s ∧ ρ s = 0} = sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam := by
  have _h := hdr₃
  by_cases ha : a₃₁ ≤ a₃₂
  · exact thmC_of_le hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ ha
  push Not at ha
  -- the common conclusion from a positivity statement beyond a point below (1.17)
  have hfinish : ∀ z : ℝ, z ≤ sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam →
      (∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ → ∀ t, z < t → 0 < ρ t) →
      ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
        sSup {s | 0 ≤ s ∧ ρ s = 0} = sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam := by
    intro z hz hpos ρ h
    refine le_antisymm ?_ (IsRhoNlp.sNlpFormula_le_sSup hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ h)
    refine csSup_le ⟨0, le_rfl, h.2.2.1⟩ fun s ⟨_, hs⟩ => ?_
    by_contra hgt
    push Not at hgt
    have := hpos ρ h s (lt_of_le_of_lt hz hgt)
    rw [hs] at this
    exact lt_irrefl _ this
  by_cases hcfg : midE d₃ r₃ a₃₁ c₁ lam c₂ ≤ envelope d₃ (r₃ * (1 - a₃₂)) c₂
  · obtain ⟨hμ, hRPM, hz⟩ := configA_facts hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ ha hcfg
    exact ⟨⟨_, isRhoNlp_rhoE hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ hcfg⟩,
      hfinish _ hz fun ρ h => IsRhoNlp.pos_of_zeroPt_lt hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ
        ha.le hμ hRPM h⟩
  · push Not at hcfg
    obtain ⟨-, hRPM, hz⟩ := configB_facts hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hlam hσ hcfg
    exact ⟨⟨_, isRhoNlp_rhoN hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ hcfg⟩,
      hfinish _ hz fun ρ h => IsRhoNlp.pos_of_zeroPt_lt hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ
        ha.le (by positivity) hRPM h⟩

end LiuLiuLam.Internal
