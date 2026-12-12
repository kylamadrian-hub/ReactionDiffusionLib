/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.BerestyckiFangForcedWaves.ProfileCalculusBounds

/-!
# Forced profiles of a continuous environment: ordering, ratios, limits

For solutions of `U'' + 2U' + U(g − U) = 0` with `g` continuous:
* `IsForcedProfile.le_or_le`: two profiles are ordered. Proof by identity (C) (`V = e^x U` satisfies
  `V'' = e^x (U'' + 2U' + U)`): for
  `P = e^y (U₁ − U₂)`, `P'' = (1 − g + U₁ + U₂) P`, so `(P P')' = P'² + (1 − g + U₁ + U₂) P² ≥ 0`
  and `P P' → 0` at `−∞`; hence `P²` is nondecreasing and `P` cannot change sign.
* `bf_wr_hasDerivAt` (identity (W)), `bf_ratio_antitone`, `bf_ratio_strictAnti`: the ratio of two
  ordered solutions is nonincreasing.
* `limit_atTop_eq_zero_or_one`, `limit_atBot_eq_zero_or_one_sub`: a limit of a bounded solution at
  `±∞` is a zero of `u (g(±∞) − u)`.
* `IsForcedProfile.le_of_tendsto_one`, `IsForcedProfile.tendsto_zero_of_ne`: every profile is below
  a profile that tends to `1` at `+∞`, and every other profile tends to `0`.
* `tendsto_atBot_of_le_forcedProfile`: a nonnegative solution below a profile, positive at one
  point, tends to `1 − a` at `−∞`.
-/

public section
namespace ReactionDiffusionLib.ForcedWave

open Set Filter Topology MeasureTheory

variable {a : ℝ} {g : ℝ → ℝ}

/-! ## Ordering (the last clause of `forcedProfile_orderedContinuum`) -/

/-- `e^{2y} f(y) → 0` at `−∞` for bounded `f`. -/
private theorem bf_tendsto_exp_two_mul_atBot {f : ℝ → ℝ} {K : ℝ} (hf : ∀ y, |f y| ≤ K) :
    Tendsto (fun y => Real.exp (2 * y) * f y) atBot (𝓝 0) := by
  have h0 : Tendsto (fun y : ℝ => Real.exp (2 * y)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 2))
  have h1 : Tendsto (fun y => Real.exp (2 * y) * K) atBot (𝓝 0) := by
    simpa using h0.mul_const K
  refine squeeze_zero_norm (fun y => ?_) h1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hf y) (Real.exp_pos _).le

/-- For two profiles, `(e^y (U₁ − U₂))²` is nondecreasing. -/
private theorem bf_sq_diff_monotone (hg : IsEnvironment a g) (hgc : Continuous g)
    {U₁ U₁' U₂ U₂' : ℝ → ℝ} (h₁ : IsForcedProfile a g U₁ U₁')
    (h₂ : IsForcedProfile a g U₂ U₂') :
    Monotone (fun y => (Real.exp y * (U₁ y - U₂ y)) ^ 2) := by
  have s₁ := IsForcedProfile.isForcedSol h₁
  have s₂ := IsForcedProfile.isForcedSol h₂
  have hPd : ∀ y, HasDerivAt (fun z => Real.exp z * U₁ z - Real.exp z * U₂ z)
      (Real.exp y * (U₁ y + U₁' y) - Real.exp y * (U₂ y + U₂' y)) y := fun y =>
    (hasDerivAt_exp_mul s₁ y).sub (hasDerivAt_exp_mul s₂ y)
  have hQd : ∀ y, HasDerivAt
      (fun z => Real.exp z * (U₁ z + U₁' z) - Real.exp z * (U₂ z + U₂' z))
      (Real.exp y * U₁ y * (1 - g y + U₁ y) - Real.exp y * U₂ y * (1 - g y + U₂ y)) y :=
    fun y => (hasDerivAt_exp_mul_add_deriv hgc s₁ y).sub (hasDerivAt_exp_mul_add_deriv hgc s₂ y)
  have hEd : ∀ y, HasDerivAt
      (fun z => (Real.exp z * U₁ z - Real.exp z * U₂ z) *
        (Real.exp z * (U₁ z + U₁' z) - Real.exp z * (U₂ z + U₂' z)))
      ((Real.exp y * (U₁ y + U₁' y) - Real.exp y * (U₂ y + U₂' y)) *
        (Real.exp y * (U₁ y + U₁' y) - Real.exp y * (U₂ y + U₂' y)) +
        (Real.exp y * U₁ y - Real.exp y * U₂ y) *
        (Real.exp y * U₁ y * (1 - g y + U₁ y) - Real.exp y * U₂ y * (1 - g y + U₂ y))) y :=
    fun y => (hPd y).mul (hQd y)
  have hEmono : Monotone (fun z => (Real.exp z * U₁ z - Real.exp z * U₂ z) *
        (Real.exp z * (U₁ z + U₁' z) - Real.exp z * (U₂ z + U₂' z))) := by
    refine monotone_of_deriv_nonneg (fun y => (hEd y).differentiableAt) (fun y => ?_)
    rw [(hEd y).deriv]
    have e : (Real.exp y * U₁ y - Real.exp y * U₂ y) *
        (Real.exp y * U₁ y * (1 - g y + U₁ y) - Real.exp y * U₂ y * (1 - g y + U₂ y)) =
        (Real.exp y * (U₁ y - U₂ y)) ^ 2 * (1 - g y + U₁ y + U₂ y) := by ring
    rw [e]
    have := h₁.pos y
    have := h₂.pos y
    have := IsEnvironment.le_one hg y
    exact add_nonneg (mul_self_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))
  obtain ⟨C₁, K₁, -, -, hC₁, -⟩ := IsForcedProfile.bounds hg h₁
  obtain ⟨C₂, K₂, -, -, hC₂, -⟩ := IsForcedProfile.bounds hg h₂
  have hPl : Tendsto (fun z => Real.exp z * U₁ z - Real.exp z * U₂ z) atBot (𝓝 0) := by
    have t1 := tendsto_exp_mul_atBot (f := U₁) (K := C₁)
      (fun y => by rw [abs_of_pos (hC₁ y).1]; exact (hC₁ y).2)
    have t2 := tendsto_exp_mul_atBot (f := U₂) (K := C₂)
      (fun y => by rw [abs_of_pos (hC₂ y).1]; exact (hC₂ y).2)
    simpa using t1.sub t2
  have hQl : Tendsto (fun z => Real.exp z * (U₁ z + U₁' z) - Real.exp z * (U₂ z + U₂' z))
      atBot (𝓝 0) := by
    simpa using (tendsto_exp_mul_add_deriv_atBot hg h₁).sub (tendsto_exp_mul_add_deriv_atBot hg h₂)
  have hEl : Tendsto (fun z => (Real.exp z * U₁ z - Real.exp z * U₂ z) *
        (Real.exp z * (U₁ z + U₁' z) - Real.exp z * (U₂ z + U₂' z))) atBot (𝓝 0) := by
    simpa using hPl.mul hQl
  have hE0 := fun y => hEmono.le_of_tendsto hEl y
  have hN : Monotone (fun z => (Real.exp z * U₁ z - Real.exp z * U₂ z) *
      (Real.exp z * U₁ z - Real.exp z * U₂ z)) := by
    have hNd : ∀ y, HasDerivAt (fun z => (Real.exp z * U₁ z - Real.exp z * U₂ z) *
        (Real.exp z * U₁ z - Real.exp z * U₂ z))
        ((Real.exp y * (U₁ y + U₁' y) - Real.exp y * (U₂ y + U₂' y)) *
          (Real.exp y * U₁ y - Real.exp y * U₂ y) +
          (Real.exp y * U₁ y - Real.exp y * U₂ y) *
          (Real.exp y * (U₁ y + U₁' y) - Real.exp y * (U₂ y + U₂' y))) y :=
      fun y => (hPd y).mul (hPd y)
    refine monotone_of_deriv_nonneg (fun y => (hNd y).differentiableAt) (fun y => ?_)
    rw [(hNd y).deriv]
    have := hE0 y
    linarith
  have e : (fun y => (Real.exp y * (U₁ y - U₂ y)) ^ 2) = fun z =>
      (Real.exp z * U₁ z - Real.exp z * U₂ z) * (Real.exp z * U₁ z - Real.exp z * U₂ z) := by
    funext y; ring
  rw [e]; exact hN

/-- **Any two profiles are ordered** (Berestycki–Fang, Theorem 1.1; last clause of
`forcedProfile_orderedContinuum`). -/
theorem IsForcedProfile.le_or_le (hg : IsEnvironment a g) (hgc : Continuous g)
    {U₁ U₁' U₂ U₂' : ℝ → ℝ} (h₁ : IsForcedProfile a g U₁ U₁')
    (h₂ : IsForcedProfile a g U₂ U₂') :
    (∀ y, U₁ y ≤ U₂ y) ∨ (∀ y, U₂ y ≤ U₁ y) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hcon
  have hN := bf_sq_diff_monotone hg hgc h₁ h₂
  have hdc : Continuous (fun y => U₁ y - U₂ y) :=
    (IsForcedProfile.isForcedSol h₁).continuous.sub (IsForcedProfile.isForcedSol h₂).continuous
  have hne : ∀ {s : ℝ}, U₁ s ≠ U₂ s → ∀ y, s ≤ y → U₁ y - U₂ y ≠ 0 := by
    intro s hs y hsy h0
    have h1 : (Real.exp s * (U₁ s - U₂ s)) ^ 2 ≤ (Real.exp y * (U₁ y - U₂ y)) ^ 2 := hN hsy
    rw [h0, mul_zero, zero_pow two_ne_zero] at h1
    have h3 : Real.exp s * (U₁ s - U₂ s) ≠ 0 :=
      mul_ne_zero (Real.exp_pos s).ne' (sub_ne_zero.2 hs)
    have hpos : 0 < (Real.exp s * (U₁ s - U₂ s)) ^ 2 := by positivity
    linarith
  rcases le_total p q with hpq | hqp
  · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hpq hdc.continuousOn
      (show (0 : ℝ) ∈ Icc (U₁ q - U₂ q) (U₁ p - U₂ p) from ⟨by linarith, by linarith⟩)
    exact hne (ne_of_gt hp) y hy.1 hy0
  · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hqp hdc.continuousOn
      (show (0 : ℝ) ∈ Icc (U₁ q - U₂ q) (U₁ p - U₂ p) from ⟨by linarith, by linarith⟩)
    exact hne (ne_of_lt hq) y hy.1 hy0

/-! ## The Wronskian identity (W) and the ratio of ordered solutions -/

/-- Identity (W): `(e^{2y}(U'V − UV'))' = e^{2y} U V (U − V)`. -/
private theorem bf_wr_hasDerivAt (hgc : Continuous g) {U U' V V' : ℝ → ℝ} (h₁ : IsForcedSol g U U')
    (h₂ : IsForcedSol g V V') (y : ℝ) :
    HasDerivAt (fun z => Real.exp (2 * z) * (U' z * V z - U z * V' z))
      (Real.exp (2 * y) * (U y * V y * (U y - V y))) y := by
  have he : HasDerivAt (fun z : ℝ => Real.exp (2 * z)) (Real.exp (2 * y) * 2) y := by
    have := ((hasDerivAt_id y).const_mul (2 : ℝ)).exp
    simpa using this
  have h : HasDerivAt (fun z => Real.exp (2 * z) * (U' z * V z - U z * V' z))
      (Real.exp (2 * y) * 2 * (U' y * V y - U y * V' y) + Real.exp (2 * y) *
        (((-(2 * U' y) - U y * (g y - U y)) * V y + U' y * V' y) -
          (U' y * V' y + U y * (-(2 * V' y) - V y * (g y - V y))))) y :=
    he.mul (((h₁.hasDerivAt_deriv hgc y).mul (h₂.hasDerivAt y)).sub
      ((h₁.hasDerivAt y).mul (h₂.hasDerivAt_deriv hgc y)))
  convert h using 1
  ring

section Ratio

variable {U U' V V' : ℝ → ℝ} {C : ℝ}

/-- For ordered solutions `0 ≤ U ≤ V ≤ C`, the Wronskian `U'V − UV'` is nonpositive. -/
private theorem bf_wr_nonpos (hg : IsEnvironment a g) (hgc : Continuous g) (h₁ : IsForcedSol g U U')
    (h₂ : IsForcedSol g V V') (hU0 : ∀ y, 0 ≤ U y) (hUV : ∀ y, U y ≤ V y) (hVC : ∀ y, V y ≤ C)
    (y : ℝ) : U' y * V y - U y * V' y ≤ 0 := by
  have hV0 : ∀ y, 0 ≤ V y := fun y => (hU0 y).trans (hUV y)
  have hUC : ∀ y, U y ≤ C := fun y => (hUV y).trans (hVC y)
  have hC0 : 0 ≤ C := (hV0 0).trans (hVC 0)
  have hK₁ := h₁.deriv_bound hg hU0 hUC
  have hK₂ := h₂.deriv_bound hg hV0 hVC
  set K := 3 * C + C * (1 + C) with hK
  have hK0 : 0 ≤ K := by positivity
  have hb : ∀ y, |U' y * V y - U y * V' y| ≤ 2 * (K * C) := by
    intro y
    have e1 : |U' y * V y| ≤ K * C := by
      rw [abs_mul, abs_of_nonneg (hV0 y)]
      exact mul_le_mul (hK₁ y) (hVC y) (hV0 y) hK0
    have e2 : |U y * V' y| ≤ K * C := by
      rw [abs_mul, abs_of_nonneg (hU0 y), mul_comm]
      exact mul_le_mul (hK₂ y) (hUC y) (hU0 y) hK0
    calc |U' y * V y - U y * V' y| ≤ |U' y * V y| + |U y * V' y| := abs_sub _ _
      _ ≤ 2 * (K * C) := by linarith
  have hl := bf_tendsto_exp_two_mul_atBot hb
  have hanti : Antitone (fun z => Real.exp (2 * z) * (U' z * V z - U z * V' z)) := by
    refine antitone_of_deriv_nonpos (fun y => (bf_wr_hasDerivAt hgc h₁ h₂ y).differentiableAt)
      (fun y => ?_)
    rw [(bf_wr_hasDerivAt hgc h₁ h₂ y).deriv]
    have h1 : U y * V y * (U y - V y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hU0 y) (hV0 y)) (by linarith [hUV y])
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h1
  have h0 : Real.exp (2 * y) * (U' y * V y - U y * V' y) ≤ 0 := hanti.ge_of_tendsto hl y
  by_contra hc
  push Not at hc
  have := mul_pos (Real.exp_pos (2 * y)) hc
  linarith

/-- For strictly ordered solutions `0 < U < V ≤ C`, the Wronskian `U'V − UV'` is negative. -/
private theorem bf_wr_neg (hg : IsEnvironment a g) (hgc : Continuous g) (h₁ : IsForcedSol g U U')
    (h₂ : IsForcedSol g V V') (hU0 : ∀ y, 0 < U y) (hUV : ∀ y, U y < V y) (hVC : ∀ y, V y ≤ C)
    (y : ℝ) : U' y * V y - U y * V' y < 0 := by
  have hsa : StrictAnti (fun z => Real.exp (2 * z) * (U' z * V z - U z * V' z)) := by
    refine strictAnti_of_deriv_neg (fun y => ?_)
    rw [(bf_wr_hasDerivAt hgc h₁ h₂ y).deriv]
    have h1 : U y * V y * (U y - V y) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (hU0 y) ((hU0 y).trans (hUV y))) (by linarith [hUV y])
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) h1
  have h1 := hsa (show y - 1 < y by linarith)
  have h2 := bf_wr_nonpos hg hgc h₁ h₂ (fun y => (hU0 y).le) (fun y => (hUV y).le) hVC (y - 1)
  have h3 : Real.exp (2 * (y - 1)) * (U' (y - 1) * V (y - 1) - U (y - 1) * V' (y - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h2
  have h4 : Real.exp (2 * y) * (U' y * V y - U y * V' y) < 0 := lt_of_lt_of_le h1 h3
  by_contra hc
  push Not at hc
  have := mul_nonneg (Real.exp_pos (2 * y)).le hc
  linarith

/-- **The ratio of ordered solutions is nonincreasing**. -/
private theorem bf_ratio_antitone (hg : IsEnvironment a g) (hgc : Continuous g)
    (h₁ : IsForcedSol g U U')
    (h₂ : IsForcedSol g V V') (hU0 : ∀ y, 0 ≤ U y) (hV0 : ∀ y, 0 < V y) (hUV : ∀ y, U y ≤ V y)
    (hVC : ∀ y, V y ≤ C) : Antitone (fun y => U y / V y) := by
  have hd : ∀ y, HasDerivAt (fun z => U z / V z) ((U' y * V y - U y * V' y) / V y ^ 2) y :=
    fun y => (h₁.hasDerivAt y).div (h₂.hasDerivAt y) (hV0 y).ne'
  refine antitone_of_deriv_nonpos (fun y => (hd y).differentiableAt) (fun y => ?_)
  rw [(hd y).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (bf_wr_nonpos hg hgc h₁ h₂ hU0 hUV hVC y) (sq_nonneg _)

/-- The ratio of strictly ordered positive solutions is strictly decreasing. -/
private theorem bf_ratio_strictAnti (hg : IsEnvironment a g) (hgc : Continuous g)
    (h₁ : IsForcedSol g U U') (h₂ : IsForcedSol g V V') (hU0 : ∀ y, 0 < U y) (hUV : ∀ y, U y < V y)
    (hVC : ∀ y, V y ≤ C) : StrictAnti (fun y => U y / V y) := by
  have hV0 : ∀ y, 0 < V y := fun y => (hU0 y).trans (hUV y)
  have hd : ∀ y, HasDerivAt (fun z => U z / V z) ((U' y * V y - U y * V' y) / V y ^ 2) y :=
    fun y => (h₁.hasDerivAt y).div (h₂.hasDerivAt y) (hV0 y).ne'
  refine strictAnti_of_deriv_neg (fun y => ?_)
  rw [(hd y).deriv]
  exact div_neg_of_neg_of_pos (bf_wr_neg hg hgc h₁ h₂ hU0 hUV hVC y) (pow_pos (hV0 y) 2)

end Ratio

/-! ## Limits at `±∞` of bounded solutions -/

/-- If the integrals of `φ` over all intervals are bounded and `φ → κ` at `+∞`, then `κ = 0`. -/
private theorem bf_eq_zero_of_integral_bdd {φ : ℝ → ℝ} {κ B : ℝ}
    (hφ : ∀ y₁ y₂, IntervalIntegrable φ volume y₁ y₂)
    (hB : ∀ y₁ y₂, |∫ y in y₁..y₂, φ y| ≤ B) (hl : Tendsto φ atTop (𝓝 κ)) : κ = 0 := by
  by_contra hκ
  have hκ' : 0 < |κ| := abs_pos.2 hκ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  obtain ⟨Y, hY⟩ := Metric.tendsto_atTop.1 hl (|κ| / 2) (by positivity)
  have hpos : 0 ≤ 2 * B / |κ| := by positivity
  have hY2 : Y ≤ Y + (2 * B / |κ| + 1) := by linarith
  have h1 : |∫ y in Y..(Y + (2 * B / |κ| + 1)), (φ y - κ)| ≤
      |κ| / 2 * |Y + (2 * B / |κ| + 1) - Y| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := Y)
      (b := Y + (2 * B / |κ| + 1)) (C := |κ| / 2) (f := fun y => φ y - κ) (fun y hy => by
        rw [uIoc_of_le hY2] at hy
        have := hY y hy.1.le
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs]; exact this.le)
    simpa [Real.norm_eq_abs] using this
  have h2 : ∫ y in Y..(Y + (2 * B / |κ| + 1)), (φ y - κ) =
      (∫ y in Y..(Y + (2 * B / |κ| + 1)), φ y) - κ * (2 * B / |κ| + 1) := by
    rw [intervalIntegral.integral_sub (hφ _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h3 := hB Y (Y + (2 * B / |κ| + 1))
  have h4 : |Y + (2 * B / |κ| + 1) - Y| = 2 * B / |κ| + 1 := by
    rw [abs_of_nonneg (by linarith)]; ring
  rw [h4] at h1
  have h5 : |κ| * (2 * B / |κ| + 1) ≤ B + |κ| / 2 * (2 * B / |κ| + 1) := by
    have e : κ * (2 * B / |κ| + 1) = (∫ y in Y..(Y + (2 * B / |κ| + 1)), φ y) -
        ∫ y in Y..(Y + (2 * B / |κ| + 1)), (φ y - κ) := by rw [h2]; ring
    have h6 : |κ * (2 * B / |κ| + 1)| ≤ |∫ y in Y..(Y + (2 * B / |κ| + 1)), φ y| +
        |∫ y in Y..(Y + (2 * B / |κ| + 1)), (φ y - κ)| := by
      rw [e]; exact abs_sub _ _
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * B / |κ| + 1)] at h6
    linarith
  have h8 : |κ| * (2 * B / |κ| + 1) = 2 * B + |κ| := by field_simp
  have h9 : |κ| / 2 * (2 * B / |κ| + 1) = B + |κ| / 2 := by field_simp
  linarith

/-- The integrals of the reaction term of a bounded solution are bounded. -/
private theorem bf_reaction_integral_bdd (hg : IsEnvironment a g) {U U' : ℝ → ℝ}
    (h : IsForcedSol g U U')
    {C : ℝ} (h0 : ∀ y, 0 ≤ U y) (hC : ∀ y, U y ≤ C) (y₁ y₂ : ℝ) :
    |∫ y in y₁..y₂, U y * (g y - U y)| ≤ 2 * (3 * C + C * (1 + C)) + 2 * C := by
  have hP := h.P_eq hg y₁ y₂
  have d1 := h.deriv_bound hg h0 hC y₁
  have d2 := h.deriv_bound hg h0 hC y₂
  rw [abs_le] at d1 d2 ⊢
  have := h0 y₁; have := h0 y₂; have := hC y₁; have := hC y₂
  constructor <;> linarith

/-- **A limit at `+∞` of a bounded nonnegative solution is `0` or `1`**. -/
theorem limit_atTop_eq_zero_or_one (hg : IsEnvironment a g) {U U' : ℝ → ℝ} (h : IsForcedSol g U U')
    {C ℓ : ℝ} (h0 : ∀ y, 0 ≤ U y) (hC : ∀ y, U y ≤ C) (hl : Tendsto U atTop (𝓝 ℓ)) :
    ℓ * (1 - ℓ) = 0 :=
  bf_eq_zero_of_integral_bdd (fun y₁ y₂ => intervalIntegrable_reaction hg h.continuous y₁ y₂)
    (bf_reaction_integral_bdd hg h h0 hC) (hl.mul (hg.tendsto_atTop.sub hl))

/-- **A limit at `−∞` of a bounded nonnegative solution is `0` or `1 − a`.** -/
theorem limit_atBot_eq_zero_or_one_sub (hg : IsEnvironment a g) {U U' : ℝ → ℝ}
    (h : IsForcedSol g U U')
    {C ℓ : ℝ} (h0 : ∀ y, 0 ≤ U y) (hC : ∀ y, U y ≤ C) (hl : Tendsto U atBot (𝓝 ℓ)) :
    ℓ * (1 - a - ℓ) = 0 := by
  have hl' : Tendsto (fun y => U (-y)) atTop (𝓝 ℓ) := hl.comp tendsto_neg_atTop_atBot
  have hgl' : Tendsto (fun y => g (-y)) atTop (𝓝 (1 - a)) :=
    hg.tendsto_atBot.comp tendsto_neg_atTop_atBot
  refine bf_eq_zero_of_integral_bdd (φ := fun y => U (-y) * (g (-y) - U (-y)))
    (B := 2 * (3 * C + C * (1 + C)) + 2 * C) (fun y₁ y₂ => ?_) (fun y₁ y₂ => ?_)
    (hl'.mul (hgl'.sub hl'))
  · have hanti : Antitone (fun y => g (-y)) := fun x y hxy => hg.mono (neg_le_neg hxy)
    have hUc : Continuous (fun y => U (-y)) := h.continuous.comp continuous_neg
    have h1 : IntervalIntegrable (fun y => g (-y) - U (-y)) volume y₁ y₂ :=
      hanti.intervalIntegrable.sub (hUc.intervalIntegrable _ _)
    exact h1.continuousOn_mul hUc.continuousOn
  · rw [intervalIntegral.integral_comp_neg (fun y => U y * (g y - U y))]
    exact bf_reaction_integral_bdd hg h h0 hC _ _

/-! ## Consequences for profiles, given a profile that tends to `1` -/

/-- For profiles `U ≤ V`, `U ≠ V`, the ratio `U/V` has a limit `r ∈ [0, 1)` at `+∞`. -/
private theorem bf_ratio_limit (hg : IsEnvironment a g) (hgc : Continuous g) {U U' V V' : ℝ → ℝ}
    (h₁ : IsForcedProfile a g U U') (h₂ : IsForcedProfile a g V V') (hUV : ∀ y, U y ≤ V y)
    (hne : U ≠ V) : ∃ r, 0 ≤ r ∧ r < 1 ∧ Tendsto (fun y => U y / V y) atTop (𝓝 r) := by
  obtain ⟨C, hC⟩ := h₂.bddAbove
  have s₁ := IsForcedProfile.isForcedSol h₁
  have s₂ := IsForcedProfile.isForcedSol h₂
  have hb₁ : ∀ y, |U y| ≤ C := fun y => by
    rw [abs_of_pos (h₁.pos y)]; exact (hUV y).trans (hC y)
  have hb₂ : ∀ y, |V y| ≤ C := fun y => by rw [abs_of_pos (h₂.pos y)]; exact hC y
  have hlt : ∀ y, U y < V y := fun y =>
    lt_of_le_of_ne (hUV y) fun e =>
      hne (funext fun z => (IsForcedSol.eq_of_le hg s₁ s₂ hb₁ hb₂ hUV e z).1)
  have hsa := bf_ratio_strictAnti hg hgc s₁ s₂ h₁.pos hlt hC
  have hpos : ∀ y, 0 < U y / V y := fun y => div_pos (h₁.pos y) (h₂.pos y)
  have hbdd : BddBelow (range fun y => U y / V y) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact (hpos y).le⟩
  refine ⟨⨅ y, U y / V y, le_ciInf fun y => (hpos y).le, ?_, tendsto_atTop_ciInf hsa.antitone hbdd⟩
  have h1 : (⨅ y, U y / V y) ≤ U 1 / V 1 := ciInf_le hbdd 1
  have h2 : U 1 / V 1 < U 0 / V 0 := hsa (by norm_num)
  have h3 : U 0 / V 0 ≤ 1 := (div_le_one (h₂.pos 0)).2 (hUV 0)
  linarith

variable {Umax Umax' : ℝ → ℝ}

/-- **Every profile is below a profile that tends to `1` at `+∞`** (third clause of
`forcedProfile_orderedContinuum`). -/
theorem IsForcedProfile.le_of_tendsto_one (hg : IsEnvironment a g) (hgc : Continuous g)
    (hmax : IsForcedProfile a g Umax Umax') (hlim : Tendsto Umax atTop (𝓝 1))
    {U U' : ℝ → ℝ} (h : IsForcedProfile a g U U') : ∀ y, U y ≤ Umax y := by
  rcases IsForcedProfile.le_or_le hg hgc h hmax with h1 | h1
  · exact h1
  by_cases hne : Umax = U
  · intro y; rw [hne]
  exfalso
  obtain ⟨r, hr0, hr1, hr⟩ := bf_ratio_limit hg hgc hmax h h1 hne
  obtain ⟨C, hC⟩ := h.bddAbove
  have h2 : 1 ≤ r * C := by
    refine le_of_tendsto_of_tendsto' hlim (hr.mul_const C) (fun y => ?_)
    have e : Umax y = Umax y / U y * U y := by
      have := (h.pos y).ne'
      field_simp
    calc Umax y = Umax y / U y * U y := e
      _ ≤ Umax y / U y * C :=
        mul_le_mul_of_nonneg_left (hC y) (div_pos (hmax.pos y) (h.pos y)).le
  have hr0' : 0 < r := by
    rcases hr0.lt_or_eq with h3 | h3
    · exact h3
    · rw [← h3, zero_mul] at h2; linarith
  have hU : Tendsto U atTop (𝓝 (1 / r)) := by
    refine (hlim.div hr hr0'.ne').congr (fun y => ?_)
    have := (h.pos y).ne'
    have := (hmax.pos y).ne'
    change Umax y / (Umax y / U y) = U y
    field_simp
  have h4 := limit_atTop_eq_zero_or_one hg (IsForcedProfile.isForcedSol h)
      (fun y => (h.pos y).le) hC hU
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact one_div_ne_zero hr0'.ne' h5
  · have h6 : 1 / r = 1 := by linarith
    rw [div_eq_iff hr0'.ne'] at h6
    linarith

/-- **Every profile other than the one tending to `1` tends to `0` at `+∞`** (fourth clause of
`forcedProfile_orderedContinuum`). -/
theorem IsForcedProfile.tendsto_zero_of_ne (hg : IsEnvironment a g) (hgc : Continuous g)
    (hmax : IsForcedProfile a g Umax Umax') (hlim : Tendsto Umax atTop (𝓝 1))
    {U U' : ℝ → ℝ} (h : IsForcedProfile a g U U') (hne : U ≠ Umax) :
    Tendsto U atTop (𝓝 0) := by
  obtain ⟨r, hr0, hr1, hr⟩ :=
      bf_ratio_limit hg hgc h hmax (IsForcedProfile.le_of_tendsto_one hg hgc hmax hlim h) hne
  obtain ⟨C, hC⟩ := h.bddAbove
  have hU : Tendsto U atTop (𝓝 (r * 1)) := by
    refine (hr.mul hlim).congr (fun y => ?_)
    have := (hmax.pos y).ne'
    field_simp
  have h4 := limit_atTop_eq_zero_or_one hg (IsForcedProfile.isForcedSol h)
      (fun y => (h.pos y).le) hC hU
  rw [mul_one] at h4 hU
  rcases mul_eq_zero.1 h4 with h5 | h5
  · rwa [h5] at hU
  · exfalso; linarith

/-- A nonnegative solution below a profile, positive at one point, tends to `1 − a` at `−∞`. -/
theorem tendsto_atBot_of_le_forcedProfile (hg : IsEnvironment a g) (hgc : Continuous g)
    (hmax : IsForcedProfile a g Umax Umax') {U U' : ℝ → ℝ} (h : IsForcedSol g U U')
    (h0 : ∀ y, 0 ≤ U y) (hle : ∀ y, U y ≤ Umax y) {y₀ : ℝ} (hy₀ : 0 < U y₀) :
    Tendsto U atBot (𝓝 (1 - a)) := by
  obtain ⟨C, hC⟩ := hmax.bddAbove
  have hanti := bf_ratio_antitone hg hgc h (IsForcedProfile.isForcedSol hmax) h0 hmax.pos hle hC
  have hbdd : BddAbove (range fun y => U y / Umax y) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; exact (div_le_one (hmax.pos y)).2 (hle y)⟩
  have hr := tendsto_atBot_ciSup hanti hbdd
  set r := ⨆ y, U y / Umax y with hrdef
  have hr0 : 0 < r := lt_of_lt_of_le (div_pos hy₀ (hmax.pos y₀)) (le_ciSup hbdd y₀)
  have hU : Tendsto U atBot (𝓝 (r * (1 - a))) := by
    refine (hr.mul hmax.tendsto_atBot).congr (fun y => ?_)
    have := (hmax.pos y).ne'
    field_simp
  have h4 := limit_atBot_eq_zero_or_one_sub hg h h0 (fun y => (hle y).trans (hC y)) hU
  have ha : 0 < 1 - a := by linarith [hg.lt_one]
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exfalso
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact hr0.ne' h6
    · exact ha.ne' h6
  · have h6 : r * (1 - a) = 1 - a := by linarith
    rwa [h6] at hU

end ReactionDiffusionLib.ForcedWave
