/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCUpper

/-!
# The parameters of (1.17)–(1.18) under `σ₃(λ) < c₂`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem C, (1.17)–(1.18), p. 7, and Appendix C, pp. 42–45. Under
the hypotheses of Theorem C (with `σ₃(λ) < c₂`):

* `middle_pos_of`, `zeta1_facts`: `0 < ζ₁`, `2d₃ζ₁ ≤ c₁`, and the function
  `rightPart d₃ (r₃(1 − a₃₁)) ζ₁` (the solution on `[c₂, c₁]`) is positive there, for finite and
  infinite `λ`;
* `pos_of_clairautLine`, `lt_of_clairautLine_pos`: a line `p s − d p² − R` that is positive at
  `c ≥ 0` has `p > 0` and vanishes at `d p + R/p < c`;
* `IsRhoNlp.le_clairautLine_zeta1`: `ρ(c₁) ≤ ζ₁c₁ − d₃ζ₁² − r₃(1 − a₃₁)` for every solution;
* `IsRhoNlp.eq_zero_of_le_sNlpFormula`, `IsRhoNlp.sNlpFormula_le_sSup`: every solution of (1.9)
  vanishes on `[0, s]` with `s` the right-hand side of (1.17), so `s_nlp` is at least (1.17).
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞} {ρ : ℝ → ℝ}

theorem clairautLine_eq_mul (d R p s : ℝ) (hp : p ≠ 0) :
    clairautLine d R p s = p * (s - (d * p + R / p)) := by
  unfold clairautLine; field_simp; ring

/-- A line positive at `c ≥ 0` has positive slope. -/
theorem pos_of_clairautLine {d R p c : ℝ} (hd : 0 < d) (hR : 0 < R) (hc : 0 ≤ c)
    (h : 0 < clairautLine d R p c) : 0 < p := by
  by_contra hp
  push Not at hp
  unfold clairautLine at h
  have : p * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp hc
  nlinarith [sq_nonneg p]

/-- A line with positive slope that is positive at `c` vanishes at `d p + R/p < c`. -/
theorem lt_of_clairautLine_pos {d R p c : ℝ} (hp : 0 < p) (h : 0 < clairautLine d R p c) :
    d * p + R / p < c := by
  rw [clairautLine_eq_mul _ _ _ _ hp.ne'] at h
  have := (pos_iff_pos_of_mul_pos h).1 hp
  linarith

/-- `d κ + r/κ = 2√(d r)` for `κ = √(r/d)`. -/
theorem sigma_sqrt (hd : 0 < d₃) (hr : 0 < r₃) :
    d₃ * Real.sqrt (r₃ / d₃) + r₃ / Real.sqrt (r₃ / d₃) = 2 * Real.sqrt (d₃ * r₃) := by
  have hκ : 0 < Real.sqrt (r₃ / d₃) := Real.sqrt_pos.2 (by positivity)
  have h1 : d₃ * Real.sqrt (r₃ / d₃) = Real.sqrt (d₃ * r₃) := by
    rw [show d₃ * r₃ = d₃ ^ 2 * (r₃ / d₃) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hd.le]
  have h2 : Real.sqrt (r₃ / d₃) * Real.sqrt (d₃ * r₃) = r₃ := by
    rw [← Real.sqrt_mul (by positivity), show r₃ / d₃ * (d₃ * r₃) = r₃ ^ 2 by field_simp,
      Real.sqrt_sq hr.le]
  have h3 : r₃ / Real.sqrt (r₃ / d₃) = Real.sqrt (d₃ * r₃) := by
    rw [div_eq_iff hκ.ne']; linarith
  rw [h1, h3]; ring

/-- **Positivity of the middle part** from a comparison line of slope `l` at `c₁`. -/
theorem middle_pos_of (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₁1 : a₃₁ < 1)
    (h2 : 2 * Real.sqrt (d₃ * r₃) < c₂) {ζ v₁ l : ℝ}
    (hv : clairautLine d₃ (r₃ * (1 - a₃₁)) ζ c₁ = v₁) (hl : 0 < l)
    (hlv : clairautLine d₃ r₃ l c₁ ≤ v₁) (hlσ : d₃ * l + r₃ / l < c₂)
    (hζl : ζ < Real.sqrt (r₃ * (1 - a₃₁) / d₃) → ζ ≤ l) :
    ∀ s, c₂ ≤ s → s ≤ c₁ → 0 < rightPart d₃ (r₃ * (1 - a₃₁)) ζ s := by
  set R₁ := r₃ * (1 - a₃₁) with hR₁
  have hR₁0 : 0 < R₁ := by rw [hR₁]; nlinarith
  have hR₁r : R₁ < r₃ := by rw [hR₁]; nlinarith
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d₃ * r₃)
  have hsq0 := Real.sqrt_nonneg (d₃ * r₃)
  intro s hs1 hs2
  have hs4 : 4 * (d₃ * r₃) < s ^ 2 := by nlinarith
  by_cases hA : Real.sqrt (R₁ / d₃) ≤ ζ
  · have hζ0 : 0 < ζ := lt_of_lt_of_le (Real.sqrt_pos.2 (by positivity)) hA
    have hdζ : R₁ ≤ d₃ * ζ ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2
      rw [Real.sq_sqrt (by positivity), div_le_iff₀ hd₃] at this
      linarith
    unfold rightPart
    split_ifs with hle
    · unfold envelope
      rw [sub_pos, lt_div_iff₀ (by positivity)]; nlinarith
    · push Not at hle
      unfold clairautLine
      have : ζ * (2 * d₃ * ζ) < ζ * s := mul_lt_mul_of_pos_left hle hζ0
      nlinarith
  · push Not at hA
    have hζl' := hζl hA
    have hκ₁ : 2 * d₃ * Real.sqrt (R₁ / d₃) ≤ 2 * Real.sqrt (d₃ * r₃) := by
      have : d₃ * Real.sqrt (R₁ / d₃) = Real.sqrt (d₃ * R₁) := by
        rw [show d₃ * R₁ = d₃ ^ 2 * (R₁ / d₃) by field_simp, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hd₃.le]
      have h2 : Real.sqrt (d₃ * R₁) ≤ Real.sqrt (d₃ * r₃) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR₁r.le hd₃.le)
      nlinarith
    have hζs : 2 * d₃ * ζ ≤ s := by nlinarith
    rw [rightPart_eq_of_le hζs]
    have hline : clairautLine d₃ R₁ ζ s = v₁ - ζ * (c₁ - s) := by
      rw [← hv]; unfold clairautLine; ring
    rw [hline]
    have e1 : ζ * (c₁ - s) ≤ l * (c₁ - s) := mul_le_mul_of_nonneg_right hζl' (by linarith)
    have e2 : 0 < l * (s - (d₃ * l + r₃ / l)) := mul_pos hl (by linarith)
    have e3 : l * (s - (d₃ * l + r₃ / l)) = l * s - d₃ * l ^ 2 - r₃ := by field_simp; ring
    unfold clairautLine at hlv
    nlinarith

/-- `ζ₁ c₁ − d₃ζ₁² − r₃(1 − a₃₁) = c₁²/(4d₃) − r₃` for `λ = ∞`. -/
theorem clairautLine_zeta1_top (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) :
    clairautLine d₃ (r₃ * (1 - a₃₁)) (zeta1 d₃ r₃ a₃₁ c₁ ⊤) c₁ = envelope d₃ r₃ c₁ ∧
      2 * d₃ * zeta1 d₃ r₃ a₃₁ c₁ ⊤ ≤ c₁ := by
  have hz : zeta1 d₃ r₃ a₃₁ c₁ ⊤ = c₁ / (2 * d₃) - Real.sqrt (r₃ * a₃₁ / d₃) := by
    unfold zeta1; rw [ite_eq_left le_top]
  have hk := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r₃ * a₃₁ / d₃)
  have hk0 := Real.sqrt_nonneg (r₃ * a₃₁ / d₃)
  refine ⟨?_, ?_⟩
  · rw [hz, clairautLine_eq_sub_sq _ _ _ _ hd₃.ne']
    unfold envelope
    have : c₁ / (2 * d₃) - Real.sqrt (r₃ * a₃₁ / d₃) - c₁ / (2 * d₃) =
        -Real.sqrt (r₃ * a₃₁ / d₃) := by ring
    rw [this, neg_sq, hk]
    field_simp
    ring
  · rw [hz]
    have : 2 * d₃ * (c₁ / (2 * d₃)) = c₁ := by field_simp
    nlinarith

theorem sigma3_top (d₃ r₃ : ℝ) : sigma3 d₃ r₃ ⊤ = 2 * Real.sqrt (d₃ * r₃) := by
  unfold sigma3; simp

/-- **The slope `ζ₁`** under `σ₃(λ) < c₂ < c₁`: `2d₃ζ₁ ≤ c₁`, the solution on `[c₂, c₁]` is
positive, and `0 < ζ₁`. -/
theorem zeta1_facts (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₁1 : a₃₁ < 1)
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam) (hσ : sigma3 d₃ r₃ lam < c₂) :
    2 * d₃ * zeta1 d₃ r₃ a₃₁ c₁ lam ≤ c₁ ∧
      (∀ s, c₂ ≤ s → s ≤ c₁ → 0 < rightPart d₃ (r₃ * (1 - a₃₁)) (zeta1 d₃ r₃ a₃₁ c₁ lam) s) ∧
      0 < zeta1 d₃ r₃ a₃₁ c₁ lam := by
  have h2 : 2 * Real.sqrt (d₃ * r₃) < c₂ := (two_sqrt_le_sigma3 hd₃ hr₃ hlam).trans_lt hσ
  set κ := Real.sqrt (r₃ / d₃) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.2 (by positivity)
  have hκσ : d₃ * κ + r₃ / κ < c₂ := by rw [hκ, sigma_sqrt hd₃ hr₃]; exact h2
  have hκR : Real.sqrt (r₃ * (1 - a₃₁) / d₃) ≤ κ :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith) hd₃.le)
  have hκ2 : d₃ * κ ^ 2 = r₃ := by rw [hκ, Real.sq_sqrt (by positivity)]; field_simp
  have key : 2 * d₃ * zeta1 d₃ r₃ a₃₁ c₁ lam ≤ c₁ ∧
      ∀ s, c₂ ≤ s → s ≤ c₁ → 0 < rightPart d₃ (r₃ * (1 - a₃₁)) (zeta1 d₃ r₃ a₃₁ c₁ lam) s := by
    rcases eq_top_or_lt_top lam with rfl | hfin
    · obtain ⟨hv, hz⟩ := clairautLine_zeta1_top (c₁ := c₁) hd₃ hr₃ ha₃₁
      exact ⟨hz, middle_pos_of hd₃ hr₃ ha₃₁ ha₃₁1 h2 hv hκ0
        (clairautLine_le_envelope _ _ _ _ hd₃) hκσ fun h => (h.trans_le hκR).le⟩
    · set l := lam.toReal with hl
      have hl0 : 0 < l := ENNReal.toReal_pos hlam.ne' hfin.ne
      have hlam' : lam = ENNReal.ofReal l := (ENNReal.ofReal_toReal hfin.ne).symm
      obtain ⟨hv, hz⟩ := clairautLine_zeta1_c₁ (c₁ := c₁) hd₃ hr₃ ha₃₁ hl0 hlam'
      refine ⟨hz, ?_⟩
      rw [hlam'] at hσ ⊢
      rw [hlam'] at hv
      by_cases hlκ : l < κ
      · have hσ' : sigma3 d₃ r₃ (ENNReal.ofReal l) = d₃ * l + r₃ / l := by
          unfold sigma3
          rw [ite_eq_left ((ENNReal.ofReal_lt_ofReal_iff hκ0).2 hlκ),
            ENNReal.toReal_ofReal hl0.le]
        rw [hσ'] at hσ
        have hl2 : d₃ * l ^ 2 < r₃ := by
          have := pow_lt_pow_left₀ hlκ hl0.le two_ne_zero
          nlinarith
        have hlc : 2 * d₃ * l < c₁ := by
          have : d₃ * l < r₃ / l := by rw [lt_div_iff₀ hl0]; nlinarith
          linarith
        have hζl := zeta1_lt hd₃ hr₃ ha₃₁ hl0 hlc
        exact middle_pos_of hd₃ hr₃ ha₃₁ ha₃₁1 h2 hv hl0
          (by rw [rightPart_eq_of_le hlc.le]) hσ fun _ => hζl.le
      · push Not at hlκ
        refine middle_pos_of hd₃ hr₃ ha₃₁ ha₃₁1 h2 hv hκ0 ?_ hκσ
          fun h => (h.trans_le hκR).le
        unfold rightPart
        split_ifs with hle
        · exact clairautLine_le_envelope d₃ r₃ κ c₁ hd₃
        · push Not at hle
          unfold clairautLine
          have : 0 ≤ (l - κ) * (c₁ - d₃ * (l + κ)) :=
            mul_nonneg (by linarith) (by nlinarith)
          nlinarith
  refine ⟨key.1, key.2, ?_⟩
  -- `0 < ζ₁`: the line of slope `ζ₁` is positive at `c₁`
  have hpos := key.2 c₁ hc.le le_rfl
  rw [rightPart_eq_of_le key.1] at hpos
  exact pos_of_clairautLine hd₃ (by nlinarith) (hc₂.trans hc).le hpos

/-- **`ρ(c₁) ≤ ℓ_{ζ₁}(c₁)`** for every solution of (1.9) and every `λ`. -/
theorem IsRhoNlp.le_clairautLine_zeta1 (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂) (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) :
    ρ c₁ ≤ clairautLine d₃ (r₃ * (1 - a₃₁)) (zeta1 d₃ r₃ a₃₁ c₁ lam) c₁ := by
  have h2 : 2 * Real.sqrt (d₃ * r₃) < c₂ := (two_sqrt_le_sigma3 hd₃ hr₃ hlam).trans_lt hσ
  rcases eq_top_or_lt_top lam with rfl | hfin
  · exact (IsRhoNlp.le_clairautLine_zeta1_c₁_top hd₃ hr₃ ha₃₁ ha₃₂ hc₂ hc
      (h2.trans hc).le h).1
  · set l := lam.toReal with hl
    have hl0 : 0 < l := ENNReal.toReal_pos hlam.ne' hfin.ne
    have hlam' : lam = ENNReal.ofReal l := (ENNReal.ofReal_toReal hfin.ne).symm
    refine IsRhoNlp.le_clairautLine_zeta1_c₁ hd₃ hr₃ ha₃₁ ha₃₂ hc₂ hc hl0 hlam' ?_ h
    intro s hs
    rw [hlam'] at hσ
    exact rightPart_nonneg hd₃ hr₃ hl0 (hσ.trans hc) s (le_of_lt hs)

end LiuLiuLam.Internal
