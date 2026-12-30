/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.II.CHatNlp
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The exponent condition behind `ĉ_nlp`

Tool for Q. Liu, S. Liu, K.-Y. Lam II, Theorem 1.3 (the zone where `(u, v) → (0, 1)`). Let
`c > ĉ_nlp = cHatNlp a σ₁ λ_u` and let `λ = λ₋(c)` be the smaller root of
`λ² − cλ + 1 − a = 0`. Then some `Λ ∈ [λ, λ_u]` satisfies `(Λ − λ)(σ₁ − Λ − λ) > a`:
* if `σ₁ ≤ 2λ_u`, take `Λ = σ₁/2`; the condition is `2λ + 2√a < σ₁`;
* if `σ₁ > 2λ_u`, take `Λ = λ_u`; the condition is `λ < λ̃_nlp`, the smaller root of
  `λ² − σ₁λ + λ_u(σ₁ − λ_u) − a = 0`.
In both cases this follows from `λ < λ_ĉ`, where `λ_ĉ` is the smaller root at the speed `ĉ_nlp`
(and `λ < √(1 − a)` when `ĉ_nlp = 2√(1 − a)`), since `x ↦ x + (1 − a)/x` decreases on
`(0, √(1 − a)]`.

## Main statements

* `LiuLiuLam.Internal.PartII.exists_midRate`
-/

public section

namespace LiuLiuLam.Internal.PartII

open Real LiuLiuLam.II

/-- `x + (1 − a)/x` decreases on `(0, √(1 − a)]`: if `λ² − cλ + 1 − a = 0`, `λ² ≤ 1 − a` and
`μ + (1 − a)/μ < c`, then `λ < μ`. -/
theorem lt_of_phi_lt {a lm μ c : ℝ} (hlm : 0 < lm) (hμ : 0 < μ) (hlm2 : lm ^ 2 ≤ 1 - a)
    (hchar : lm ^ 2 - c * lm + (1 - a) = 0) (hc : μ + (1 - a) / μ < c) : lm < μ := by
  by_contra h
  push Not at h
  obtain ⟨w, hw⟩ : ∃ w, w = (1 - a) / μ := ⟨_, rfl⟩
  have hwμ : w * μ = 1 - a := by rw [hw]; field_simp
  rw [← hw] at hc
  have h1 : (μ + w) * (μ * lm) < c * (μ * lm) := mul_lt_mul_of_pos_right hc (by positivity)
  have h2 : lm * μ ≤ 1 - a := by nlinarith
  have h3 : 0 ≤ (lm - μ) * (1 - a - lm * μ) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- `σ₂ ≥ 2`. -/
theorem two_le_sigma2 {lu : ℝ} (hlu : 0 < lu) : 2 ≤ sigma2 lu := by
  have hm0 : 0 < min lu 1 := lt_min hlu one_pos
  have hm1 : min lu 1 ≤ 1 := min_le_right _ _
  rw [sigma2]
  have : 1 / min lu 1 = (min lu 1)⁻¹ := one_div _
  rw [this]
  have h := mul_inv_cancel₀ hm0.ne'
  nlinarith [sq_nonneg (min lu 1 - 1), inv_pos.2 hm0]

/-- `λ_u(σ₁ − λ_u) > 1` when `σ₁ > σ₂` and `2λ_u ≤ σ₁`. -/
theorem one_lt_lu_mul {lu S : ℝ} (hlu : 0 < lu) (hS : sigma2 lu < S) (h2 : 2 * lu ≤ S) :
    1 < lu * (S - lu) := by
  rcases le_or_gt lu 1 with h | h
  · have e : sigma2 lu = lu + 1 / lu := by rw [sigma2, min_eq_left h]
    rw [e] at hS
    have : lu * (1 / lu) = 1 := by field_simp
    nlinarith
  · nlinarith

/-- **The exponent condition.** For `c > ĉ_nlp` with `λ² − cλ + 1 − a = 0`, `0 < 2λ < c`,
some `Λ ∈ [λ, λ_u]` has `(Λ − λ)(σ₁ − Λ − λ) > a`. -/
theorem exists_midRate {a S lu c lm : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hlu : 0 < lu)
    (hS : sigma2 lu < S) (hlm : 0 < lm) (hlmc : 2 * lm < c)
    (hchar : lm ^ 2 - c * lm + (1 - a) = 0) (hc : cHatNlp a S lu < c) :
    ∃ Λ : ℝ, 0 < Λ ∧ lm ≤ Λ ∧ Λ ≤ lu ∧ a < (Λ - lm) * (S - Λ - lm) := by
  have hS2 : 2 < S := lt_of_le_of_lt (two_le_sigma2 hlu) hS
  obtain ⟨sA, hsAd⟩ : ∃ sA, sA = Real.sqrt a := ⟨_, rfl⟩
  have hsA : sA ^ 2 = a := by rw [hsAd]; exact Real.sq_sqrt ha₀.le
  have hsA0 : 0 < sA := by rw [hsAd]; exact Real.sqrt_pos.2 ha₀
  have hsA1 : sA < 1 := by nlinarith
  obtain ⟨sB, hsBd⟩ : ∃ sB, sB = Real.sqrt (1 - a) := ⟨_, rfl⟩
  have hsB : sB ^ 2 = 1 - a := by rw [hsBd]; exact Real.sq_sqrt (by linarith)
  have hsB0 : 0 < sB := by rw [hsBd]; exact Real.sqrt_pos.2 (by linarith)
  have hlm2 : lm ^ 2 < 1 - a := by nlinarith
  have hlmB : lm < sB := by nlinarith
  obtain ⟨q, hqd⟩ : ∃ q, q = Real.sqrt ((S - 2 * lu) ^ 2 + 4 * a) := ⟨_, rfl⟩
  have hq : q ^ 2 = (S - 2 * lu) ^ 2 + 4 * a := by rw [hqd]; exact Real.sq_sqrt (by positivity)
  have hq0 : 0 ≤ q := by rw [hqd]; exact Real.sqrt_nonneg _
  have hlt : lambdaTildeNlp a S lu = (S - q) / 2 := by rw [lambdaTildeNlp, hqd]
  unfold cHatNlp at hc
  rw [← hsAd, ← hsBd, hlt] at hc
  rcases le_or_gt S (2 * lu) with hSl | hSl
  · -- `Λ = σ₁/2`
    suffices key : 2 * lm + 2 * sA < S by
      refine ⟨S / 2, by linarith, by linarith, by linarith, ?_⟩
      have h : sA < S / 2 - lm := by linarith
      have : sA ^ 2 < (S / 2 - lm) ^ 2 := by nlinarith
      nlinarith
    split_ifs at hc with h1 h2
    · have := lt_of_phi_lt hlm (show 0 < S / 2 - sA by linarith) hlm2.le hchar hc
      linarith
    · have hSe : S = 2 * lu := le_antisymm hSl h2.1
      have hqa : q = 2 * sA := by
        have e : q ^ 2 = (2 * sA) ^ 2 := by rw [hq, hSe, ← hsA]; ring
        exact (sq_eq_sq₀ hq0 (by positivity)).1 e
      rw [hqa] at hc
      have := lt_of_phi_lt hlm (show 0 < (S - 2 * sA) / 2 by linarith) hlm2.le hchar hc
      linarith
    · rcases lt_or_ge S (2 * lu) with h3 | h3
      · have : 2 * (sA + sB) < S := by
          by_contra h4; push Not at h4; exact h1 ⟨h3, h4⟩
        linarith
      · have hSe : S = 2 * lu := le_antisymm hSl h3
        have hqa : q = 2 * sA := by
          have e : q ^ 2 = (2 * sA) ^ 2 := by rw [hq, hSe, ← hsA]; ring
          exact (sq_eq_sq₀ hq0 (by positivity)).1 e
        have : sB < (S - q) / 2 := by
          by_contra h4; push Not at h4; exact h2 ⟨h3, h4⟩
        rw [hqa] at this
        linarith
  · -- `Λ = λ_u`
    have hqS : S - 2 * lu ≤ q := by
      by_contra h
      push Not at h
      have := mul_self_lt_mul_self hq0 h
      nlinarith
    suffices key : lm < (S - q) / 2 by
      refine ⟨lu, hlu, by linarith, le_rfl, ?_⟩
      have e : (lu - lm) * (S - lu - lm) - a = (lm - (S - q) / 2) * (lm - (S + q) / 2) := by
        linear_combination (1 / 4 : ℝ) * hq
      have : 0 < (lm - (S - q) / 2) * (lm - (S + q) / 2) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
    split_ifs at hc with h1 h2
    · linarith [h1.1]
    · have h1l := one_lt_lu_mul hlu hS hSl.le
      have hqlt : q < S := by
        by_contra h
        push Not at h
        have := mul_self_le_mul_self (by linarith) h
        nlinarith
      exact lt_of_phi_lt hlm (by linarith) hlm2.le hchar hc
    · have : sB < (S - q) / 2 := by
        by_contra h4; push Not at h4; exact h2 ⟨hSl.le, h4⟩
      linarith

/-- `x + (1 − a)/x ≥ 2√(1 − a)` for `x > 0`. -/
theorem two_sqrt_le_phi {a μ : ℝ} (ha₁ : a < 1) (hμ : 0 < μ) :
    2 * Real.sqrt (1 - a) ≤ μ + (1 - a) / μ := by
  have hsB : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  obtain ⟨sB, hsBd⟩ : ∃ sB, sB = Real.sqrt (1 - a) := ⟨_, rfl⟩
  rw [← hsBd] at hsB ⊢
  rw [← sub_nonneg]
  have e : μ + (1 - a) / μ - 2 * sB = (μ - sB) ^ 2 / μ := by rw [← hsB]; field_simp; ring
  rw [e]; positivity

/-- **`ĉ_nlp ≥ 2√(1 − a)`** when `σ₁ > σ₂`. -/
theorem two_sqrt_le_cHatNlp {a S lu : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hlu : 0 < lu)
    (hS : sigma2 lu < S) : 2 * Real.sqrt (1 - a) ≤ cHatNlp a S lu := by
  have hS2 : 2 < S := lt_of_le_of_lt (two_le_sigma2 hlu) hS
  have hsA1 : Real.sqrt a < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using ha₁
  unfold cHatNlp
  split_ifs with h1 h2
  · exact two_sqrt_le_phi ha₁ (by linarith)
  · apply two_sqrt_le_phi ha₁
    obtain ⟨q, hqd⟩ : ∃ q, q = Real.sqrt ((S - 2 * lu) ^ 2 + 4 * a) := ⟨_, rfl⟩
    have hq : q ^ 2 = (S - 2 * lu) ^ 2 + 4 * a := by
      rw [hqd]; exact Real.sq_sqrt (by positivity)
    have hlt : lambdaTildeNlp a S lu = (S - q) / 2 := by rw [lambdaTildeNlp, hqd]
    rw [hlt]
    have h1l := one_lt_lu_mul hlu hS h2.1
    have hqlt : q < S := by
      by_contra h
      push Not at h
      have := mul_self_le_mul_self (by linarith) h
      nlinarith
    linarith
  · exact le_rfl

end LiuLiuLam.Internal.PartII

end
