/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.LvUStar
public import ReactionDiffusionLib.LVTravelingWaves.LvVStar
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.IsRhoNlp
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.LlwSpeeds3
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.SNlpFormula
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.Sigma3
import Mathlib.Analysis.Calculus.Deriv.Mul
import ReactionDiffusionLib.Competition.CLLWLtTwo
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ISwap
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCInternal2

/-!
# Theorem A: `max{s_nlp, c_LLW} < c₂`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem A, p. 5: "`max{s_nlp(c₁,c₂,λ), c_LLW} < c₂`".

* `sNlpFormula_lt_c₂`, `sSup_zeroSet_lt_c₂`: the right-hand side of (1.17), hence `s_nlp`, is
  below `c₂` when `σ₃(λ) < c₂`;
* `waveConnecting_scale_fst`: multiplying the first component of a wave by a constant;
* `auxStar_eq`: `(u*, v*)` in terms of the coexistence state of the standard system;
* `exists_mem_llwSpeeds3_lt`: a nonnegative wave of (1.11) with speed below `2√(d₃r₃)`, obtained
  from a standard Lotka–Volterra wave of speed below `2` by exchanging the species and rescaling;
* `sSup_zeroSet_lt_and_exists_llwSpeeds3_lt`: the conjunction used in Theorem A.
-/

public section

namespace LiuLiuLam.Internal.ThmAB

open Filter Topology Set LiuLiuLam.III ReactionDiffusionLib ReactionDiffusionLib.Competition
open scoped ENNReal

/-! ### `s_nlp < c₂` -/

/-- If `d l² + R < c l` whenever `l > 0`, then `d l + R/l < c` (with `R/0 = 0`). -/
theorem add_div_lt_of_quad {d R c l : ℝ} (hd : 0 < d) (hR : 0 ≤ R) (hc : 0 < c)
    (h : 0 < l → d * l ^ 2 + R < c * l) : d * l + R / l < c := by
  rcases le_or_gt l 0 with hl | hl
  · have : R / l ≤ 0 := div_nonpos_of_nonneg_of_nonpos hR hl
    nlinarith
  · have h1 := h hl
    have : R / l < c - d * l := by
      rw [div_lt_iff₀ hl]; nlinarith
    linarith

/-- **The right-hand side of (1.17) is below `c₂`** when `σ₃(λ) < c₂`. -/
theorem sNlpFormula_lt_c₂ {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞} (hd₃ : 0 < d₃) (hr₃ : 0 < r₃)
    (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁)
    (hlam : 0 < lam) (hσ : sigma3 d₃ r₃ lam < c₂) :
    sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam < c₂ := by
  have ha₃₁1 : a₃₁ < 1 := by linarith
  have hR₂ : 0 < r₃ * (1 - a₃₂) := by nlinarith
  have h2 : 2 * Real.sqrt (d₃ * r₃) < c₂ := (two_sqrt_le_sigma3 hd₃ hr₃ hlam).trans_lt hσ
  have h4 : 4 * (d₃ * r₃) < c₂ ^ 2 := by
    have hs := Real.sq_sqrt (mul_pos hd₃ hr₃).le
    nlinarith [Real.sqrt_nonneg (d₃ * r₃)]
  obtain ⟨-, hmid, -⟩ := zeta1_facts (c₁ := c₁) hd₃ hr₃ ha₃₁ ha₃₁1 hc₂ hc hlam hσ
  unfold sNlpFormula
  simp only
  split_ifs with h₁ h₂
  · -- `l = c₂/(2d₃) − q`, `d₃q² = r₃(a₃₂ − a₃₁)`
    refine add_div_lt_of_quad hd₃ hR₂.le hc₂ fun _ => ?_
    set q := Real.sqrt (r₃ * (a₃₂ - a₃₁) / d₃) with hq
    have hq2 : q ^ 2 = r₃ * (a₃₂ - a₃₁) / d₃ :=
      Real.sq_sqrt (div_nonneg (mul_nonneg hr₃.le (by linarith [h₁.2.1])) hd₃.le)
    have hq2' : d₃ * q ^ 2 = r₃ * (a₃₂ - a₃₁) := by rw [hq2]; field_simp
    have hl : 2 * d₃ * lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂ = c₂ - 2 * d₃ * q := by
      unfold lambdaNlp1; rw [← hq]; field_simp
    set l := lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂
    have key : 4 * d₃ * (d₃ * l ^ 2 + r₃ * (1 - a₃₂) - c₂ * l) =
        (2 * d₃ * l - c₂) ^ 2 - c₂ ^ 2 + 4 * d₃ * (r₃ * (1 - a₃₂)) := by ring
    rw [hl] at key
    have : 4 * d₃ * (d₃ * l ^ 2 + r₃ * (1 - a₃₂) - c₂ * l) < 0 := by
      rw [key]; nlinarith
    have := (mul_neg_iff.1 this).resolve_right (by intro h; linarith [h.1])
    linarith [this.2]
  · -- `l = (c₂ − S)/(2d₃)`, `S = √((c₂ − 2d₃ζ₁)² + 4d₃r₃(a₃₂ − a₃₁))`
    refine add_div_lt_of_quad hd₃ hR₂.le hc₂ fun _ => ?_
    set ζ := zeta1 d₃ r₃ a₃₁ c₁ lam with hζ
    have hζc : 2 * d₃ * ζ ≤ c₂ := by
      have := h₂.1; rw [le_div_iff₀ (by positivity)] at this; linarith
    have hcl : 0 < clairautLine d₃ (r₃ * (1 - a₃₁)) ζ c₂ := by
      rw [← rightPart_eq_of_le hζc]; exact hmid c₂ le_rfl hc.le
    unfold clairautLine at hcl
    set D := (c₂ - 2 * d₃ * ζ) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁) with hD
    set S := Real.sqrt D with hS
    have hS2 : S ^ 2 < c₂ ^ 2 - 4 * d₃ * (r₃ * (1 - a₃₂)) := by
      rcases le_or_gt 0 D with hD0 | hD0
      · rw [hS, Real.sq_sqrt hD0, hD]; nlinarith
      · rw [hS, Real.sqrt_eq_zero'.2 hD0.le]; nlinarith
    have hl : 2 * d₃ * lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ = c₂ - S := by
      unfold lambdaNlp2; rw [← hD, ← hS]; field_simp
    set l := lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ
    have key : 4 * d₃ * (d₃ * l ^ 2 + r₃ * (1 - a₃₂) - c₂ * l) =
        (2 * d₃ * l - c₂) ^ 2 - c₂ ^ 2 + 4 * d₃ * (r₃ * (1 - a₃₂)) := by ring
    rw [hl] at key
    have : 4 * d₃ * (d₃ * l ^ 2 + r₃ * (1 - a₃₂) - c₂ * l) < 0 := by
      rw [key]; nlinarith
    have := (mul_neg_iff.1 this).resolve_right (by intro h; linarith [h.1])
    linarith [this.2]
  · exact sqrt_lt_c₂_of_sigma3_lt hd₃ hr₃ ha₃₂ hlam hσ

/-- **`s_nlp < c₂`** for every solution `ρ` of (1.9), when `σ₃(λ) < c₂` (Theorem C). -/
theorem sSup_zeroSet_lt_c₂ {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞} {ρ : ℝ → ℝ}
    (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (hdr₃ : d₃ * r₃ < 1)
    (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂) (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) :
    sSup {s | 0 ≤ s ∧ ρ s = 0} < c₂ := by
  rw [(thmC_internal hd₃ hr₃ ha₃₁ ha₃₂ hdr₃ ha₃ hc₂ hc hlam hσ).2 ρ h]
  exact sNlpFormula_lt_c₂ hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlam hσ

/-! ### A wave of (1.11) with speed below `2√(d₃r₃)` -/

/-- Multiplying the first component of a wave by a constant `k`. -/
theorem waveConnecting_scale_fst {d₁ d₂ r₁ r₂ κ₁ κ₂ a₁ a₂ c : ℝ} {Em Ep : ℝ × ℝ}
    {U V : ℝ → ℝ} (h : IsLVWaveConnecting d₁ d₂ r₁ r₂ κ₁ κ₂ a₁ a₂ c Em Ep U V) {k : ℝ}
    {R₁ K₁ A₁ A₂ : ℝ} {Fm Fp : ℝ × ℝ} (hR : R₁ * k = r₁) (hK : K₁ = k * κ₁)
    (hA₁ : A₁ = k * a₁) (hA₂ : A₂ * k = a₂) (hFm : Fm = (k * Em.1, Em.2))
    (hFp : Fp = (k * Ep.1, Ep.2)) :
    IsLVWaveConnecting d₁ d₂ R₁ r₂ K₁ κ₂ A₁ A₂ c Fm Fp (fun ξ => k * U ξ) V := by
  obtain ⟨hU, hV, hUe, hVe, h1, h2, h3, h4⟩ := h
  subst hK hA₁ hFm hFp
  have hd : (deriv fun ξ => k * U ξ) = fun ξ => k * deriv U ξ := deriv_const_mul_field' k
  refine ⟨contDiff_const.mul hU, hV, fun ξ => ?_, fun ξ => ?_, h1.const_mul k, h2,
    h3.const_mul k, h4⟩
  · rw [hd, deriv_const_mul_field']
    linear_combination k * hUe ξ + k * U ξ * (κ₁ - U ξ - a₁ * V ξ) * hR
  · rw [← hA₂] at hVe
    linear_combination hVe ξ

/-- **`(u*, v*)` through the standard system** with parameters `a = a₃₂(1 − a₂₁)`,
`b = a₂₃/(1 − a₂₁)`: `(u*, v*) = ((1 − a₂₁) v⋆(a, b), u⋆(a, b))`. -/
theorem auxStar_eq {a₂₁ a₂₃ a₃₂ : ℝ} (hκ : 0 < 1 - a₂₁) :
    auxStar a₂₁ a₂₃ a₃₂ = ((1 - a₂₁) * lvVStar (a₃₂ * (1 - a₂₁)) (a₂₃ / (1 - a₂₁)),
      lvUStar (a₃₂ * (1 - a₂₁)) (a₂₃ / (1 - a₂₁))) := by
  have e : 1 ≤ a₂₃ / (1 - a₂₁) ↔ 1 - a₂₁ ≤ a₂₃ := one_le_div hκ
  unfold auxStar lvUStar lvVStar
  by_cases h : 1 - a₂₁ ≤ a₂₃
  · simp [h, e.2 h]
  · have h' : ¬ 1 ≤ a₂₃ / (1 - a₂₁) := fun h'' => h (e.1 h'')
    have hab : a₃₂ * (1 - a₂₁) * (a₂₃ / (1 - a₂₁)) = a₂₃ * a₃₂ := by
      field_simp
    have hk : (1 - a₂₁) * (1 - a₂₃ / (1 - a₂₁)) = 1 - a₂₁ - a₂₃ := by
      field_simp
    simp only [h, h', ite_false]
    rw [hab, ← mul_div_assoc, hk]

/-- **A nonnegative wave of (1.11) with speed in `(0, 2√(d₃r₃))`**: the image of a standard
Lotka–Volterra wave of speed below `2` (parameters `(1/d₃, (1 − a₂₁)/r₃, a₃₂(1 − a₂₁),
a₂₃/(1 − a₂₁))`) under the exchange of the species, `u₂ = (1 − a₂₁) ũ₂` and
`x ↦ √(r₃/d₃) x`. -/
theorem exists_mem_llwSpeeds3_lt {d₃ r₃ a₂₁ a₂₃ a₃₂ : ℝ} (hd₃ : 0 < d₃) (hr₃ : 0 < r₃)
    (ha₂₁ : 0 ≤ a₂₁) (ha₂₁₁ : a₂₁ < 1) (ha₂₃ : 0 < a₂₃) (ha₃₂ : 0 < a₃₂) (ha₃₂1 : a₃₂ < 1) :
    ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, 0 < c' ∧ c' < 2 * Real.sqrt (d₃ * r₃) := by
  have hκ : 0 < 1 - a₂₁ := by linarith
  have ha : a₃₂ * (1 - a₂₁) < 1 := by nlinarith
  obtain ⟨c, hc0, hc2, U, V, hw, hn, -⟩ := cLLW_lt_two (d := 1 / d₃) (r := (1 - a₂₁) / r₃)
    (a := a₃₂ * (1 - a₂₁)) (b := a₂₃ / (1 - a₂₁)) (by positivity) (by positivity)
    (by positivity) ha (by positivity)
  have h2 := PartI.waveConnecting_swap (PartI.isLVTravelingWave_iff.1 hw)
  have h3 := waveConnecting_scale_fst h2 (k := 1 - a₂₁) (R₁ := 1 / r₃) (K₁ := 1 - a₂₁)
    (A₁ := a₂₃) (A₂ := a₃₂) (Fm := auxStar a₂₁ a₂₃ a₃₂) (Fp := (1 - a₂₁, 0)) (by field_simp)
    (by ring) (by field_simp) (by ring) (by rw [auxStar_eq hκ]; rfl) (by simp)
  have hl : 0 < Real.sqrt (r₃ / d₃) := Real.sqrt_pos.2 (div_pos hr₃ hd₃)
  have hsq : Real.sqrt (r₃ / d₃) ^ 2 = r₃ / d₃ := Real.sq_sqrt (div_pos hr₃ hd₃).le
  have h4 := PartI.waveConnecting_rescale h3 hl (m := r₃) (D₁ := 1) (D₂ := d₃) (R₁ := 1)
    (R₂ := r₃) (C := Real.sqrt (d₃ * r₃) * c) (by rw [hsq]; ring) (by rw [hsq]; field_simp)
    (by field_simp) (by ring) (by rw [mul_right_comm, PartI.sqrt_mul_mul_sqrt_div hd₃ hr₃])
  have hq : 0 < Real.sqrt (d₃ * r₃) := Real.sqrt_pos.2 (mul_pos hd₃ hr₃)
  exact ⟨_, ⟨_, _, h4, fun ξ => ⟨mul_nonneg hκ.le (hn _).2, (hn _).1⟩⟩, by positivity,
    by nlinarith⟩

/-- **`max{s_nlp, c_LLW} < c₂`** (Theorem A, p. 5), in the form of the statement:
`s_nlp < c₂` and some speed of a nonnegative wave of (1.11) is below `c₂`. -/
theorem sSup_zeroSet_lt_and_exists_llwSpeeds3_lt {d₃ r₃ a₂₁ a₂₃ a₃₁ a₃₂ c₁ c₂ : ℝ}
    {lam : ℝ≥0∞} {ρ : ℝ → ℝ} (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₂₁ : 0 < a₂₁)
    (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (hdr₃ : d₃ * r₃ < 1)
    (ha₂₁₁ : a₂₁ < 1) (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂) (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) :
    sSup {s | 0 ≤ s ∧ ρ s = 0} < c₂ ∧ ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c₂ := by
  refine ⟨sSup_zeroSet_lt_c₂ hd₃ hr₃ ha₃₁ ha₃₂ hdr₃ ha₃ hc₂ hc hlam hσ h, ?_⟩
  obtain ⟨c', hc', -, hlt⟩ :=
    exists_mem_llwSpeeds3_lt hd₃ hr₃ ha₂₁.le ha₂₁₁ ha₂₃ ha₃₂ (by linarith)
  exact ⟨c', hc', hlt.trans ((two_sqrt_le_sigma3 hd₃ hr₃ hlam).trans_lt hσ)⟩

end LiuLiuLam.Internal.ThmAB

end
