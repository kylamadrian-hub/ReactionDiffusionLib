/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCLower
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCFormula
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Theorem C when `a₃₁ ≤ a₃₂`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem C, p. 6, in the case `a₃₁ ≤ a₃₂`: a solution of (1.9)
exists, and for every solution `ρ`, `sSup {s ≥ 0 | ρ s = 0}` equals the right-hand side of
(1.17).

* `lamTilde`: a finite growth rate replacing `λ = ∞` in the lower barrier (same `ζ₁`, same
  `σ₃`);
* `rightPart_pos_of_gt`: `rightPart d R μ` is positive beyond its zero point `zeroPt`;
* `IsRhoNlp.rhoE_le`: every solution lies above `rhoE` (for `lamTilde`);
* `zeroPt_le_sNlpFormula`: the zero point of `rhoE` is at most (1.17);
* `thmC_of_le`: Theorem C for `a₃₁ ≤ a₃₂`.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞} {ρ : ℝ → ℝ}

/-- A finite growth rate replacing `λ = ∞`. -/
noncomputable def lamTilde (d r c₁ : ℝ) (lam : ℝ≥0∞) : ℝ≥0∞ :=
  if lam = ⊤ then ENNReal.ofReal (max (c₁ / (2 * d)) (Real.sqrt (r / d)) + 1) else lam

theorem lamTilde_facts (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (hlam : 0 < lam) :
    0 < lamTilde d₃ r₃ c₁ lam ∧ lamTilde d₃ r₃ c₁ lam ≠ ⊤ ∧
      zeta1 d₃ r₃ a₃₁ c₁ (lamTilde d₃ r₃ c₁ lam) = zeta1 d₃ r₃ a₃₁ c₁ lam ∧
      sigma3 d₃ r₃ (lamTilde d₃ r₃ c₁ lam) = sigma3 d₃ r₃ lam := by
  unfold lamTilde
  split_ifs with h
  · subst h
    set L := max (c₁ / (2 * d₃)) (Real.sqrt (r₃ / d₃)) + 1 with hL
    have hL0 : 0 < L := by have := Real.sqrt_nonneg (r₃ / d₃); positivity
    refine ⟨by simpa using hL0, ENNReal.ofReal_ne_top, ?_, ?_⟩
    · unfold zeta1
      rw [ite_eq_left le_top, ite_eq_left ((ENNReal.ofReal_le_ofReal_iff hL0.le).2
        (by rw [hL]; linarith [le_max_left (c₁ / (2 * d₃)) (Real.sqrt (r₃ / d₃))]))]
    · rw [sigma3_top]
      unfold sigma3
      rw [ite_eq_right]
      rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      · push Not; rw [hL]; linarith [le_max_right (c₁ / (2 * d₃)) (Real.sqrt (r₃ / d₃))]
  · exact ⟨hlam, h, rfl, rfl⟩

/-- The zero point of `rightPart d R μ`. -/
noncomputable def zeroPt (d R μ : ℝ) : ℝ :=
  if d * μ ^ 2 ≤ R then d * μ + R / μ else 2 * Real.sqrt (d * R)

theorem rightPart_pos_of_gt {d R μ s : ℝ} (hd : 0 < d) (hR : 0 < R) (hμ : 0 < μ)
    (hs : zeroPt d R μ < s) : 0 < rightPart d R μ s := by
  unfold zeroPt at hs
  split_ifs at hs with hμR
  · have h2 : 2 * d * μ ≤ d * μ + R / μ := by
      have : d * μ ≤ R / μ := by rw [le_div_iff₀ hμ]; nlinarith
      linarith
    rw [rightPart_eq_of_le (h2.trans hs.le), clairautLine_eq_mul _ _ _ _ hμ.ne']
    exact mul_pos hμ (by linarith)
  · push Not at hμR
    have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d * R)
    have hsq0 := Real.sqrt_nonneg (d * R)
    unfold rightPart
    split_ifs with hle
    · unfold envelope
      have : 4 * (d * R) < s ^ 2 := by nlinarith
      rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
    · push Not at hle
      unfold clairautLine
      have : μ * (2 * d * μ) < μ * s := mul_lt_mul_of_pos_left hle hμ
      nlinarith

theorem clairautLine_inj {d R p q c : ℝ} (hd : 0 < d) (hp : 2 * d * p ≤ c) (hq : 2 * d * q ≤ c)
    (h : clairautLine d R p c = clairautLine d R q c) : p = q := by
  unfold clairautLine at h
  have h1 : (p - q) * (c - d * (p + q)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · linarith
  · have : d * p ≤ c / 2 := by linarith
    have : d * q ≤ c / 2 := by linarith
    have hpq : d * p = d * q := by linarith
    exact mul_left_cancel₀ hd.ne' hpq

theorem midE_lamTilde (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (hlam : 0 < lam) :
    midE d₃ r₃ a₃₁ c₁ (lamTilde d₃ r₃ c₁ lam) = midE d₃ r₃ a₃₁ c₁ lam := by
  unfold midE; rw [(lamTilde_facts (a₃₁ := a₃₁) hd₃ hr₃ hlam).2.2.1]

theorem muE_lamTilde (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (hlam : 0 < lam) :
    muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ (lamTilde d₃ r₃ c₁ lam) = muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam := by
  unfold muE; rw [midE_lamTilde hd₃ hr₃ hlam]

/-- **Every solution lies above `rhoE`** (for `lamTilde`), when `a₃₁ ≤ a₃₂`. -/
theorem IsRhoNlp.rhoE_le (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂)
    (hcfg : midE d₃ r₃ a₃₁ c₁ lam c₂ ≤ envelope d₃ (r₃ * (1 - a₃₂)) c₂) (ha : a₃₁ ≤ a₃₂)
    (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) :
    ∀ s ∈ Ioi (0 : ℝ), rhoE d₃ r₃ a₃₁ a₃₂ c₁ c₂ (lamTilde d₃ r₃ c₁ lam) s ≤ ρ s := by
  obtain ⟨hlt0, hltop, -, hσeq⟩ := lamTilde_facts (a₃₁ := a₃₁) (c₁ := c₁) hd₃ hr₃ hlam
  set lt := lamTilde d₃ r₃ c₁ lam with hlt
  have hσ' : sigma3 d₃ r₃ lt < c₂ := hσeq ▸ hσ
  have hcfg' : midE d₃ r₃ a₃₁ c₁ lt c₂ ≤ envelope d₃ (r₃ * (1 - a₃₂)) c₂ := by
    rw [hlt, midE_lamTilde hd₃ hr₃ hlam]; exact hcfg
  have hR₂ : 0 < r₃ * (1 - a₃₂) := by nlinarith
  obtain ⟨m, hm, hlow⟩ := isSlopedLowerBarrier_rhoE hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlt0 hσ' hcfg' ha
  obtain ⟨hnn, hsol, -, htend⟩ := h
  have hsup := (isSpeedVISolution_iff.1 hsol).2.1
  set L := lt.toReal with hL
  have hL0 : 0 < L := ENNReal.toReal_pos hlt0.ne' hltop
  refine le_of_isSlopedLowerBarrier_of_isSpeedSuper_Ioi hd₃ hm hlow hsup le_rfl ?_ ?_
  · -- near `0`
    intro ε hε
    set μ := muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lt
    have h0 : max 0 (rightPart d₃ (r₃ * (1 - a₃₂)) μ 0) = 0 := by
      apply max_eq_left
      unfold rightPart envelope clairautLine
      split_ifs <;> ring_nf <;> nlinarith [mul_nonneg hd₃.le (sq_nonneg μ)]
    have hc0 : ContinuousAt (fun s => max 0 (rightPart d₃ (r₃ * (1 - a₃₂)) μ s)) 0 :=
      (continuous_const.max continuous_rightPart).continuousAt
    have hev := hc0.eventually (eventually_lt_nhds (by
      change max 0 (rightPart d₃ (r₃ * (1 - a₃₂)) μ 0) < ε
      rw [h0]; exact hε))
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds hc₂)] with s hs1 hs2 hs3
    have : rhoE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lt s = max 0 (rightPart d₃ (r₃ * (1 - a₃₂)) μ s) := by
      simp only [rhoE, hs3.le, ite_true]; rfl
    rw [this]
    have := hnn s (le_of_lt hs2)
    linarith
  · -- growth at infinity
    intro ε hε
    have hlam' : ENNReal.ofReal (L - ε / 2) < lam := by
      rcases eq_top_or_lt_top lam with htop | hfin
      · rw [htop]; exact ENNReal.ofReal_lt_top
      · have hlt' : lt = lam := by rw [hlt]; unfold lamTilde; rw [ite_eq_right hfin.ne]
        have hL' : L = lam.toReal := by rw [hL, hlt']
        calc ENNReal.ofReal (L - ε / 2) < ENNReal.ofReal L :=
              (ENNReal.ofReal_lt_ofReal_iff hL0).2 (by linarith)
          _ = lam := by rw [hL', ENNReal.ofReal_toReal hfin.ne]
    have h1 : ∀ᶠ s in atTop, ENNReal.ofReal (L - ε / 2) < ENNReal.ofReal (ρ s / s) :=
      htend.eventually (lt_mem_nhds hlam')
    filter_upwards [h1, eventually_gt_atTop (max c₁ (2 * d₃ * L)),
      eventually_gt_atTop (max 0 (2 * (d₃ * L ^ 2 + r₃) / ε))] with s hs1 hs2 hs3
    have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs3
    have hsc : c₁ < s := lt_of_le_of_lt (le_max_left _ _) hs2
    have hsL : 2 * d₃ * L ≤ s := (le_max_right _ _).trans hs2.le
    have hρs : (L - ε / 2) * s < ρ s := by
      have := ((ENNReal.ofReal_lt_ofReal_iff' ).1 hs1).1
      rwa [lt_div_iff₀ hs0] at this
    have hE : rhoE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lt s = L * s - d₃ * L ^ 2 - r₃ := by
      simp only [rhoE, not_le.2 (hc.trans hsc), not_le.2 hsc, ite_false, P0, hltop, hL]
      rw [rightPart_eq_of_le hsL]; rfl
    rw [hE]
    have h3 : 2 * (d₃ * L ^ 2 + r₃) / ε < s := lt_of_le_of_lt (le_max_right _ _) hs3
    rw [div_lt_iff₀ hε] at h3
    nlinarith

theorem rightPart_mono {d R l s t : ℝ} (hd : 0 < d) (hl : 0 ≤ l) (hs : 0 ≤ s) (hst : s ≤ t) :
    rightPart d R l s ≤ rightPart d R l t := by
  have hmono : MonotoneOn (rightPart d R l) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_rightPart.continuousOn
      (fun x _ => (hasDerivAt_rightPart hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    rw [interior_Ici] at hx
    rw [(hasDerivAt_rightPart hd x).deriv, rpDeriv_eq_min hd]
    exact le_min (by have : (0 : ℝ) < x := hx; positivity) hl
  exact hmono hs (hs.trans hst) hst

theorem muE_facts (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃ : a₃₁ + a₃₂ < 1)
    (ha₃₂ : 0 < a₃₂) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂)
    (hcfg : midE d₃ r₃ a₃₁ c₁ lam c₂ ≤ envelope d₃ (r₃ * (1 - a₃₂)) c₂) :
    clairautLine d₃ (r₃ * (1 - a₃₂)) (muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam) c₂ =
        midE d₃ r₃ a₃₁ c₁ lam c₂ ∧ 2 * d₃ * muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ≤ c₂ ∧
      0 < muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam := by
  have ha₃₁1 : a₃₁ < 1 := by linarith
  have hR₂ : 0 < r₃ * (1 - a₃₂) := by nlinarith
  obtain ⟨-, hmid, -⟩ := zeta1_facts (c₁ := c₁) hd₃ hr₃ ha₃₁ ha₃₁1 hc₂ hc hlam hσ
  obtain ⟨h1, h2⟩ := muOf_spec (R₂ := r₃ * (1 - a₃₂)) hd₃ hcfg
  exact ⟨h1, h2, pos_of_clairautLine hd₃ hR₂ hc₂.le (h1.symm ▸ hmid c₂ le_rfl hc.le)⟩

theorem clairautLine_half (d R c : ℝ) (hd : 0 < d) :
    clairautLine d R (c / (2 * d)) c = envelope d R c := by
  unfold clairautLine envelope; field_simp; ring

/-- **The zero point of `rhoE` is at most (1.17)** (case `a₃₁ ≤ a₃₂`). -/
theorem zeroPt_le_sNlpFormula (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂)
    (hcfg : midE d₃ r₃ a₃₁ c₁ lam c₂ ≤ envelope d₃ (r₃ * (1 - a₃₂)) c₂) (ha : a₃₁ ≤ a₃₂) :
    zeroPt d₃ (r₃ * (1 - a₃₂)) (muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam) ≤
      sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam := by
  have hR₂ : 0 < r₃ * (1 - a₃₂) := by nlinarith
  have hc₂' := sqrt_lt_c₂_of_sigma3_lt hd₃ hr₃ ha₃₂ hlam hσ
  obtain ⟨hline, h2μ, hμ0⟩ := muE_facts hd₃ hr₃ ha₃₁ ha₃ ha₃₂ hc₂ hc hlam hσ hcfg
  set μ := muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam with hμdef
  set ζ := zeta1 d₃ r₃ a₃₁ c₁ lam with hζ
  set R₂ := r₃ * (1 - a₃₂) with hR₂def
  have hmidE : midE d₃ r₃ a₃₁ c₁ lam = rightPart d₃ (r₃ * (1 - a₃₁)) ζ := rfl
  -- if `ρ(c₂) = E₂(c₂)` then `μ = c₂/(2d₃)` and `d₃μ² > R₂`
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
  have hκ' : ∀ x : ℝ, 0 < x → ¬ x ≤ Real.sqrt (R₂ / d₃) → R₂ < d₃ * x ^ 2 := fun x hx h => by
    push Not at h
    have := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity), div_lt_iff₀ hd₃] at this
    linarith
  -- identification of `μ` with `λ_nlp1`, `λ_nlp2`
  have hμ1 : c₂ < 2 * d₃ * ζ → μ = lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂ := fun hζc => by
    have h2l : 2 * d₃ * lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂ ≤ c₂ := by
      unfold lambdaNlp1
      have : 0 ≤ Real.sqrt (r₃ * (a₃₂ - a₃₁) / d₃) := Real.sqrt_nonneg _
      have : 2 * d₃ * (c₂ / (2 * d₃)) = c₂ := by field_simp
      nlinarith
    have hl : clairautLine d₃ R₂ μ c₂ = clairautLine d₃ R₂ (lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂) c₂ := by
      rw [hline, hR₂def, clairautLine_lambdaNlp1_c₂ hd₃ hr₃ ha, hmidE]
      unfold rightPart; rw [ite_eq_left hζc.le]
    exact clairautLine_inj hd₃ h2μ h2l hl
  have hμ2 : 2 * d₃ * ζ ≤ c₂ → 0 ≤ (c₂ - 2 * d₃ * ζ) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁) →
      μ = lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ := fun hζc hD => by
    have h2l : 2 * d₃ * lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ ≤ c₂ := by
      unfold lambdaNlp2
      have : 0 ≤ Real.sqrt ((c₂ - 2 * d₃ * ζ) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁)) :=
        Real.sqrt_nonneg _
      have : 2 * d₃ * ((c₂ - Real.sqrt ((c₂ - 2 * d₃ * ζ) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁))) /
          (2 * d₃)) = c₂ - Real.sqrt ((c₂ - 2 * d₃ * ζ) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁)) := by
        field_simp
      linarith
    have hl : clairautLine d₃ R₂ μ c₂ =
        clairautLine d₃ R₂ (lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ) c₂ := by
      rw [hline, hR₂def, clairautLine_lambdaNlp2_c₂ hd₃ hD, hmidE, rightPart_eq_of_le hζc]
    exact clairautLine_inj hd₃ h2μ h2l hl
  have hDa : ∀ ζ' : ℝ, 0 ≤ (c₂ - 2 * d₃ * ζ') ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁) := fun ζ' => by
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd₃.le) hr₃.le)
      (sub_nonneg.2 ha)
    positivity
  unfold sNlpFormula
  simp only [← hζ]
  split_ifs with B1 B2
  · obtain ⟨hlt, ha', hle⟩ := B1
    have hζc : c₂ < 2 * d₃ * ζ := by rw [div_lt_iff₀ (by positivity)] at hlt; linarith
    rw [← hμ1 hζc] at hle ⊢
    rw [hzero_le (hκ μ hμ0 hle)]
  · obtain ⟨hle, hμle, -⟩ := B2
    have hζc : 2 * d₃ * ζ ≤ c₂ := by rw [le_div_iff₀ (by positivity)] at hle; linarith
    rw [← hμ2 hζc (hDa ζ)] at hμle ⊢
    rw [hzero_le (hκ μ hμ0 hμle)]
  · -- branch 3: `zeroPt = 2√(d₃R₂)`
    rcases lt_trichotomy (d₃ * μ ^ 2) R₂ with hlt | heq | hgt
    · exfalso
      rcases lt_or_ge (c₂ / (2 * d₃)) ζ with hζc' | hζc'
      · have hζc : c₂ < 2 * d₃ * ζ := by rw [div_lt_iff₀ (by positivity)] at hζc'; linarith
        rcases lt_or_eq_of_le ha with ha' | ha'
        · have hn : ¬ lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂ ≤ Real.sqrt (r₃ * (1 - a₃₂) / d₃) :=
            fun h => B1 ⟨hζc', ha', h⟩
          rw [← hμ1 hζc] at hn
          linarith [hκ' μ hμ0 hn]
        · have he : midE d₃ r₃ a₃₁ c₁ lam c₂ = envelope d₃ R₂ c₂ := by
            rw [hmidE]; unfold rightPart; rw [ite_eq_left hζc.le, ha']
          linarith [hE₂ he]
      · have hζc : 2 * d₃ * ζ ≤ c₂ := by rw [le_div_iff₀ (by positivity)] at hζc'; linarith
        have hμeq := hμ2 hζc (hDa ζ)
        by_cases hμκ : lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ ≤ Real.sqrt (r₃ * (1 - a₃₂) / d₃)
        · have ha' : a₃₁ = a₃₂ := by
            by_contra hne
            exact B2 ⟨hζc', hμκ, Or.inl (lt_of_le_of_ne ha hne)⟩
          have hz : ¬ ζ + zeta2 d₃ r₃ a₃₁ a₃₂ c₂ < c₂ / d₃ :=
            fun h => B2 ⟨hζc', hμκ, Or.inr ⟨ha'.ge, h⟩⟩
          unfold zeta2 at hz
          rw [ha', sub_self, mul_zero, zero_div, Real.sqrt_zero, add_zero] at hz
          have hζeq : 2 * d₃ * ζ = c₂ := by
            push Not at hz
            have : c₂ / (2 * d₃) + c₂ / (2 * d₃) = c₂ / d₃ := by field_simp; ring
            have h3 : c₂ / (2 * d₃) ≤ ζ := by linarith
            rw [div_le_iff₀ (by positivity)] at h3
            linarith
          have he : midE d₃ r₃ a₃₁ c₁ lam c₂ = envelope d₃ R₂ c₂ := by
            rw [hmidE]; unfold rightPart; rw [ite_eq_left hζeq.ge, ha']
          linarith [hE₂ he]
        · rw [← hμeq] at hμκ
          linarith [hκ' μ hμ0 hμκ]
    · rw [hzero_le heq.le]
      have hsq : Real.sqrt (d₃ * r₃ * (1 - a₃₂)) = d₃ * μ := by
        rw [show d₃ * r₃ * (1 - a₃₂) = (d₃ * μ) ^ 2 by
          rw [mul_assoc, ← hR₂def, ← heq]; ring, Real.sqrt_sq (by positivity)]
      rw [hsq, ← heq]
      field_simp
      ring_nf
      exact le_refl _
    · unfold zeroPt; rw [ite_eq_right (not_le.2 hgt), hR₂def, mul_assoc]

/-- **Theorem C for `a₃₁ ≤ a₃₂`** (with `σ₃(λ) < c₂`): a solution of (1.9) exists and, for every
solution, `sSup {s ≥ 0 | ρ s = 0}` is the right-hand side of (1.17). -/
theorem thmC_of_le {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
    (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂) (ha : a₃₁ ≤ a₃₂) :
    (∃ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) ∧
      ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
        sSup {s | 0 ≤ s ∧ ρ s = 0} = sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam := by
  have ha₃₁1 : a₃₁ < 1 := by linarith
  have hR₁₂ : r₃ * (1 - a₃₂) ≤ r₃ * (1 - a₃₁) := by nlinarith
  have hR₂ : 0 < r₃ * (1 - a₃₂) := by nlinarith
  have hcfg : midE d₃ r₃ a₃₁ c₁ lam c₂ ≤ envelope d₃ (r₃ * (1 - a₃₂)) c₂ := by
    refine (rightPart_le_envelope hd₃).trans ?_
    unfold envelope; linarith
  refine ⟨⟨_, isRhoNlp_rhoE hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ hcfg⟩, fun ρ h => ?_⟩
  refine le_antisymm ?_ (IsRhoNlp.sNlpFormula_le_sSup hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ h)
  have h0 := (IsRhoNlp.eq_zero_of_le_sNlpFormula hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ h).1
  have hz := zeroPt_le_sNlpFormula hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ hcfg ha
  have hle := IsRhoNlp.rhoE_le hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ hcfg ha h
  obtain ⟨-, hmid, -⟩ := zeta1_facts (c₁ := c₁) hd₃ hr₃ ha₃₁ ha₃₁1 hc₂ hc hlam hσ
  obtain ⟨-, -, hμ0⟩ := muE_facts hd₃ hr₃ ha₃₁ ha₃ ha₃₂ hc₂ hc hlam hσ hcfg
  obtain ⟨hlt0, hltop, -, hσeq⟩ := lamTilde_facts (a₃₁ := a₃₁) (c₁ := c₁) hd₃ hr₃ hlam
  have hσ' : sigma3 d₃ r₃ (lamTilde d₃ r₃ c₁ lam) < c₂ := hσeq ▸ hσ
  obtain ⟨hP0c₁, -, -⟩ := P0_facts (a₃₁ := a₃₁) (c₁ := c₁) hd₃ hr₃ ha₃₁ hc₂ hc hlt0 hσ'
  refine csSup_le ⟨0, le_rfl, h.2.2.1⟩ fun s ⟨hs0, hs⟩ => ?_
  by_contra hgt
  push Not at hgt
  have hspos : 0 < s := lt_of_le_of_lt h0 hgt
  have hzs : zeroPt d₃ (r₃ * (1 - a₃₂)) (muE d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam) < s := lt_of_le_of_lt hz hgt
  -- `rhoE (lamTilde) > 0` at `s`
  have hpos : 0 < rhoE d₃ r₃ a₃₁ a₃₂ c₁ c₂ (lamTilde d₃ r₃ c₁ lam) s := by
    unfold rhoE
    rw [muE_lamTilde hd₃ hr₃ hlam, midE_lamTilde hd₃ hr₃ hlam]
    split_ifs with h1 h2
    · exact lt_max_of_lt_right (rightPart_pos_of_gt hd₃ hR₂ hμ0 hzs)
    · exact hmid s (not_le.1 h1).le h2
    · push Not at h2
      have hc₁pos : 0 < midE d₃ r₃ a₃₁ c₁ lam c₁ := hmid c₁ hc.le le_rfl
      rw [midE_lamTilde hd₃ hr₃ hlam] at hP0c₁
      unfold P0 at hP0c₁ ⊢
      rw [ite_eq_right hltop] at hP0c₁ ⊢
      have hL : 0 ≤ (lamTilde d₃ r₃ c₁ lam).toReal := ENNReal.toReal_nonneg
      have := rightPart_mono (R := r₃) hd₃ hL (hc₂.trans hc).le h2.le
      linarith
  have := hle s hspos
  rw [hs] at this
  linarith

end LiuLiuLam.Internal
