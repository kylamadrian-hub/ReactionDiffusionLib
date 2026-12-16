/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors: `eq_zero_of_eq_zero_of_norm_gt'`,
`norm_fderiv3_pnsRadCut_le'` and the first-derivative and second-derivative bounds of
`cutoff_mul_holder_bounds` follow the private helpers of
`PaperLib.Analysis.PDE.SemilinearNeumannProof.DefiningCharts`.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.ParabolicEllipticSchauder.DetiltIsometry
public import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryStraightening
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Cutting off a `C^{2,δ}` function that vanishes to second order

Let `f : ℝᵈ → ℝ` be `C²` with `f(0) = 0`, `‖Df(y)‖ ≤ M ‖y‖`, `‖D²f‖ ≤ M` and `D²f` `δ`-Hölder
(constant `M`) on a ball `B(0, r₀)`, and let `χ = pnsRadCut d ρ` be PaperLib's radial cutoff
(`χ = 1` on `B(0, ρ/2)`, `χ = 0` off `B(0, ρ)`), with `ρ ≤ r₀ / 4` small. Then `h = χ f` is a
global `C²` function with `‖Dh‖ ≤ 1/2`, `‖D²h‖ ≤ (6B + 1) M` and globally `δ`-Hölder second
derivative with constant `(26 B + 2) M ρ⁻¹`, where `B = radialBumpConst d`
(`cutoff_mul_holder_bounds`).

This is the `C^{2,δ}` analogue of the `C³` cutoff bounds used in PaperLib's
`PaperLib.Analysis.PDE.SemilinearNeumannProof.DefiningCharts`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Filter Topology Metric TauCeti.PDE
open scoped ContDiff

/-- A continuous function vanishing off the closed ball of radius `ρ` vanishes on its boundary
sphere too. -/
theorem eq_zero_of_eq_zero_of_norm_gt' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {g : E → F} (hg : Continuous g) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : ∀ y, ρ < ‖y‖ → g y = 0) {y : E} (hy : ρ ≤ ‖y‖) : g y = 0 := by
  rcases eq_or_lt_of_le hy with heq | hlt
  · have hlim : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + 1 / ((n : ℝ) + 1)) • y) atTop (𝓝 y) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.smul (tendsto_const_nhds (x := y))
    have hval : Tendsto (fun n : ℕ ↦ g (((1 : ℝ) + 1 / ((n : ℝ) + 1)) • y)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)
      symm; refine h0 _ ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← heq]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    exact tendsto_nhds_unique (hg.continuousAt.tendsto.comp hlim) hval
  · exact h0 y hlt

/-- Third-derivative bound for the radial cutoff. -/
theorem norm_fderiv3_pnsRadCut_le' {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (pnsRadCut m ρ))) y‖ ≤ radialBumpConst m * ρ⁻¹ ^ 3 := by
  have hcd0 : ContDiff ℝ ∞ (stdRadialBump m) := (stdRadialBump m).contDiff
  have hcd1 : ContDiff ℝ ∞ (fderiv ℝ (stdRadialBump m)) := hcd0.fderiv_right (by simp)
  have hcd2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (stdRadialBump m))) := hcd1.fderiv_right (by simp)
  have hfeq : fderiv ℝ (fderiv ℝ (pnsRadCut m ρ)) =
      fun x ↦ (ρ⁻¹ ^ 2) • fderiv ℝ (fderiv ℝ (stdRadialBump m)) (ρ⁻¹ • x) :=
    funext fun x ↦ fderiv_fderiv_radialCutoff_eq ρ x
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ ρ⁻¹ • x)
      (ρ⁻¹ • ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).const_smul ρ⁻¹
  have h2 : HasFDerivAt (fderiv ℝ (fderiv ℝ (stdRadialBump m)))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ (stdRadialBump m))) (ρ⁻¹ • y)) (ρ⁻¹ • y) :=
    (hcd2.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt
      (fun x ↦ (ρ⁻¹ ^ 2) • fderiv ℝ (fderiv ℝ (stdRadialBump m)) (ρ⁻¹ • x))
      ((ρ⁻¹ ^ 2) • ((fderiv ℝ (fderiv ℝ (fderiv ℝ (stdRadialBump m))) (ρ⁻¹ • y)).comp
        (ρ⁻¹ • ContinuousLinearMap.id ℝ _))) y := (h2.comp y h1).const_smul (ρ⁻¹ ^ 2)
  have hfd3 : fderiv ℝ (fderiv ℝ (fderiv ℝ (pnsRadCut m ρ))) y =
      (ρ⁻¹ ^ 3) • fderiv ℝ (fderiv ℝ (fderiv ℝ (stdRadialBump m))) (ρ⁻¹ • y) := by
    rw [hfeq, hcomp.fderiv]
    ext u v w
    simp [pow_succ, mul_assoc]
  rw [hfd3, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_fderiv3_stdRadialBump_le m _) (by positivity)

/-- Difference of two rank-one bilinear maps `L.smulRight N`. -/
theorem norm_smulRight_sub_smulRight_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L L' N N' : E →L[ℝ] ℝ) :
    ‖L.smulRight N - L'.smulRight N'‖ ≤ ‖L - L'‖ * ‖N‖ + ‖L'‖ * ‖N - N'‖ := by
  have h : L.smulRight N - L'.smulRight N' = (L - L').smulRight N + L'.smulRight (N - N') := by
    ext u v; simp; ring
  rw [h]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]

/-- `‖x‖ ≤ ‖x‖ ^ δ` when `‖x‖ ≤ 1` and `0 < δ ≤ 1`. -/
theorem norm_le_norm_rpow_of_le_one {E : Type*} [NormedAddCommGroup E] {x : E} {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hx : ‖x‖ ≤ 1) : ‖x‖ ≤ ‖x‖ ^ δ := by
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
  · rw [← h0, Real.zero_rpow hδ₀.ne']
  · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hx hδ₁

/-- **Cutoff bounds.** For `f` as in the module docstring, `h = χ f` with `χ = pnsRadCut d ρ`
is `C²`, `‖Dh‖ ≤ 1/2`, `‖D²h‖ ≤ (6 B + 1) M` and `D²h` is globally `δ`-Hölder with constant
`(26 B + 2) M ρ⁻¹`, where `B = radialBumpConst d`. -/
theorem cutoff_mul_holder_bounds {d : ℕ} {r₀ M ρ δ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le1 : ρ ≤ 1) (hρ_ler₀ : ρ ≤ r₀ / 4) (hM : 0 < M)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hρ_small : 8 * (radialBumpConst d + 1) * (M + 1) ^ 2 * ρ ≤ 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ 2 f)
    (hf_val_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (2 * ρ), |f y| ≤ 4 * M * ρ ^ 2)
    (hf_d1_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀, ‖fderiv ℝ f y‖ ≤ M * ‖y‖)
    (hf_d2_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M)
    (hf_hold : ∀ a ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      ∀ b ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      ‖fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) b‖ ≤ M * ‖a - b‖ ^ δ) :
    ContDiff ℝ 2 (fun y ↦ pnsRadCut d ρ y * f y) ∧
    (∀ y, ‖fderiv ℝ (fun y ↦ pnsRadCut d ρ y * f y) y‖ ≤ 1 / 2) ∧
    (∀ y, ‖fderiv ℝ (fderiv ℝ (fun y ↦ pnsRadCut d ρ y * f y)) y‖ ≤
      (6 * radialBumpConst d + 1) * M) ∧
    (∀ a b, ‖fderiv ℝ (fderiv ℝ (fun y ↦ pnsRadCut d ρ y * f y)) a -
        fderiv ℝ (fderiv ℝ (fun y ↦ pnsRadCut d ρ y * f y)) b‖ ≤
      (26 * radialBumpConst d + 2) * M * ρ⁻¹ * ‖a - b‖ ^ δ) := by
  set B := radialBumpConst d
  have hB1 : 1 ≤ B := one_le_radialBumpConst d
  set χ : EuclideanSpace ℝ (Fin d) → ℝ := pnsRadCut d ρ
  set h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ y * f y with hh_def
  have hχ_inf : ContDiff ℝ ∞ χ := pns_cd_radCut d ρ
  have hχ_cd : ContDiff ℝ 2 χ := hχ_inf.of_le (by simp)
  have hh_cd : ContDiff ℝ 2 h := hχ_cd.mul hf_cd
  have hχ_d1 : ∀ y, ‖fderiv ℝ χ y‖ ≤ B * ρ⁻¹ := norm_fderiv_radialCutoff_le hρ_pos
  have hχ_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ χ) y‖ ≤ B * ρ⁻¹ ^ 2 :=
    norm_fderiv_fderiv_radialCutoff_le ρ
  have hχ_d3 : ∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ χ)) y‖ ≤ B * ρ⁻¹ ^ 3 :=
    norm_fderiv3_pnsRadCut_le' hρ_pos
  have hχ_abs : ∀ y, |χ y| ≤ 1 := abs_radialCutoff_le_one d ρ
  have hri : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ_pos).mpr hρ_le1
  have hρri : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ_pos.ne'
  have hball2 : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ < 2 * ρ → y ∈ ball 0 r₀ := fun y hy ↦
    mem_ball_zero_iff.mpr (by linarith)
  -- Vanishing of `h` and its derivatives off `B(0, ρ)`.
  have hh_zero_gt : ∀ y, ρ < ‖y‖ → h =ᶠ[𝓝 y] 0 := fun y hy ↦ by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with w hw
    simp [h, χ, pnsRadCut_eq_zero_le_norm hρ_pos hw.le]
  have hh_d1_zero : ∀ y, ρ ≤ ‖y‖ → fderiv ℝ h y = 0 := fun y hy ↦
    eq_zero_of_eq_zero_of_norm_gt' (hh_cd.continuous_fderiv (by norm_num)) hρ_pos
      (fun w hw ↦ by rw [(hh_zero_gt w hw).fderiv_eq]; simp) hy
  have hh_d2_zero : ∀ y, ρ ≤ ‖y‖ → fderiv ℝ (fderiv ℝ h) y = 0 := fun y hy ↦
    eq_zero_of_eq_zero_of_norm_gt'
      ((hh_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv
        one_ne_zero) hρ_pos
      (fun w hw ↦ by
        have hev : fderiv ℝ h =ᶠ[𝓝 w] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with u hu
          exact hh_d1_zero u hu.le
        rw [hev.fderiv_eq]; simp) hy
  have hD2 : ∀ y, fderiv ℝ (fderiv ℝ h) y =
      (χ y • fderiv ℝ (fderiv ℝ f) y + (fderiv ℝ χ y).smulRight (fderiv ℝ f y)) +
      (f y • fderiv ℝ (fderiv ℝ χ) y + (fderiv ℝ f y).smulRight (fderiv ℝ χ y)) :=
    fun y ↦ fderiv_fderiv_mul_real_eq hχ_cd hf_cd y
  -- The pointwise bound on `D²h`.
  have hK₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ h) y‖ ≤ (6 * B + 1) * M := fun y ↦ by
    by_cases hy : ‖y‖ < ρ
    · have hyR : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀ := hball2 y (by linarith)
      have hy2 : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (2 * ρ) :=
        mem_ball_zero_iff.mpr (by linarith)
      rw [hD2 y]
      have hdf : ‖fderiv ℝ f y‖ ≤ M * ρ :=
        (hf_d1_bd y hyR).trans (mul_le_mul_of_nonneg_left hy.le hM.le)
      have h1 : ‖χ y • fderiv ℝ (fderiv ℝ f) y‖ ≤ M := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hχ_abs y) (hf_d2_bd y hyR) (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul])
      have h2 : ‖(fderiv ℝ χ y).smulRight (fderiv ℝ f y)‖ ≤ B * M := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        calc ‖fderiv ℝ χ y‖ * ‖fderiv ℝ f y‖ ≤ (B * ρ⁻¹) * (M * ρ) :=
              mul_le_mul (hχ_d1 y) hdf (norm_nonneg _) (by positivity)
          _ = B * M := by field_simp
      have h3 : ‖f y • fderiv ℝ (fderiv ℝ χ) y‖ ≤ 4 * B * M := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |f y| * ‖fderiv ℝ (fderiv ℝ χ) y‖ ≤ (4 * M * ρ ^ 2) * (B * ρ⁻¹ ^ 2) :=
              mul_le_mul (hf_val_bd y hy2) (hχ_d2 y) (norm_nonneg _) (by positivity)
          _ = 4 * B * M := by field_simp
      have h4 : ‖(fderiv ℝ f y).smulRight (fderiv ℝ χ y)‖ ≤ B * M := by
        rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
        simpa [ContinuousLinearMap.norm_smulRight_apply] using h2
      exact ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans (by linarith)
    · push Not at hy
      rw [hh_d2_zero y hy, norm_zero]; positivity
  refine ⟨hh_cd, fun y ↦ ?_, hK₂, fun a b ↦ ?_⟩
  · -- The first-derivative bound.
    by_cases hy : ‖y‖ < ρ
    · have hyR : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀ := hball2 y (by linarith)
      have hy2 : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (2 * ρ) :=
        mem_ball_zero_iff.mpr (by linarith)
      change ‖fderiv ℝ (fun z ↦ χ z * f z) y‖ ≤ 1 / 2
      rw [fderiv_mul_real_eq hχ_cd hf_cd y]
      have h1 : ‖χ y • fderiv ℝ f y‖ ≤ M * ρ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |χ y| * ‖fderiv ℝ f y‖ ≤ 1 * (M * ‖y‖) :=
              mul_le_mul (hχ_abs y) (hf_d1_bd y hyR) (norm_nonneg _) zero_le_one
          _ ≤ M * ρ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hy.le hM.le
      have h2 : ‖f y • fderiv ℝ χ y‖ ≤ 4 * B * M * ρ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |f y| * ‖fderiv ℝ χ y‖ ≤ (4 * M * ρ ^ 2) * (B * ρ⁻¹) :=
              mul_le_mul (hf_val_bd y hy2) (hχ_d1 y) (norm_nonneg _) (by positivity)
          _ = 4 * B * M * ρ := by field_simp
      have hMle : M ≤ (M + 1) ^ 2 := by nlinarith
      have hBM : (4 * B + 1) * M ≤ 4 * ((B + 1) * (M + 1) ^ 2) := by nlinarith
      calc ‖χ y • fderiv ℝ f y + f y • fderiv ℝ χ y‖
          ≤ ‖χ y • fderiv ℝ f y‖ + ‖f y • fderiv ℝ χ y‖ := norm_add_le _ _
        _ ≤ M * ρ + 4 * B * M * ρ := add_le_add h1 h2
        _ = (4 * B + 1) * M * ρ := by ring
        _ ≤ 4 * ((B + 1) * (M + 1) ^ 2) * ρ := mul_le_mul_of_nonneg_right hBM hρ_pos.le
        _ ≤ 1 / 2 := by linarith [hρ_small]
    · push Not at hy
      rw [hh_d1_zero y hy, norm_zero]; norm_num
  · -- The Hölder bound.
    set X := ‖a - b‖ with hX
    have hXd : 0 ≤ X ^ δ := Real.rpow_nonneg (norm_nonneg _) _
    by_cases hab : ρ ≤ X
    · have hρδ : ρ ≤ X ^ δ := by
        calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
          _ ≤ ρ ^ δ := Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le1 hδ₁
          _ ≤ X ^ δ := Real.rpow_le_rpow hρ_pos.le hab hδ₀.le
      have h1 : 1 ≤ ρ⁻¹ * X ^ δ := by
        calc (1 : ℝ) = ρ⁻¹ * ρ := (inv_mul_cancel₀ hρ_pos.ne').symm
          _ ≤ ρ⁻¹ * X ^ δ := mul_le_mul_of_nonneg_left hρδ (by positivity)
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ h) a‖ + ‖fderiv ℝ (fderiv ℝ h) b‖ := norm_sub_le _ _
        _ ≤ 2 * ((6 * B + 1) * M) * 1 := by linarith [hK₂ a, hK₂ b]
        _ ≤ 2 * ((6 * B + 1) * M) * (ρ⁻¹ * X ^ δ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (26 * B + 2) * M * ρ⁻¹ * X ^ δ := by
            have : 0 ≤ M * (ρ⁻¹ * X ^ δ) := by positivity
            nlinarith
    push Not at hab
    have hK : 0 ≤ (26 * B + 2) * M * ρ⁻¹ * X ^ δ := by positivity
    by_cases hfar : ρ ≤ ‖a‖ ∧ ρ ≤ ‖b‖
    · rw [hh_d2_zero a hfar.1, hh_d2_zero b hfar.2, sub_zero, norm_zero]; exact hK
    have hnear : ‖a‖ < 2 * ρ ∧ ‖b‖ < 2 * ρ := by
      have h1 : ‖a‖ ≤ ‖b‖ + X := by
        have := norm_sub_norm_le a b; rw [hX]; linarith
      have h2 : ‖b‖ ≤ ‖a‖ + X := by
        have := norm_sub_norm_le b a; rw [hX, norm_sub_rev]; linarith
      rcases not_and_or.1 hfar with h | h <;> push Not at h <;> constructor <;> linarith
    have ha2 : a ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (2 * ρ) := mem_ball_zero_iff.mpr hnear.1
    have hb2 : b ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (2 * ρ) := mem_ball_zero_iff.mpr hnear.2
    have haR := hball2 a hnear.1
    have hbR := hball2 b hnear.2
    -- Lipschitz bounds.
    have hχ_lip : ‖χ a - χ b‖ ≤ B * ρ⁻¹ * X :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ hχ_cd.differentiable (by norm_num) x) (fun x _ ↦ hχ_d1 x)
        (mem_univ b) (mem_univ a)
    have hχ1 : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ_inf.fderiv_right (by simp)
    have hχ2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ χ)) := hχ1.fderiv_right (by simp)
    have hDχ_lip : ‖fderiv ℝ χ a - fderiv ℝ χ b‖ ≤ B * ρ⁻¹ ^ 2 * X :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ hχ1.differentiable (by simp) x) (fun x _ ↦ hχ_d2 x) (mem_univ b) (mem_univ a)
    have hD2χ_lip : ‖fderiv ℝ (fderiv ℝ χ) a - fderiv ℝ (fderiv ℝ χ) b‖ ≤ B * ρ⁻¹ ^ 3 * X :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ hχ2.differentiable (by simp) x) (fun x _ ↦ hχ_d3 x) (mem_univ b) (mem_univ a)
    have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf_cd.fderiv_right (by norm_num)
    have hDf_lip : ‖fderiv ℝ f a - fderiv ℝ f b‖ ≤ M * X :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin d)) r₀).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ hf1.differentiable one_ne_zero x) hf_d2_bd hbR haR
    have hDf2 : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (2 * ρ),
        ‖fderiv ℝ f y‖ ≤ M * (2 * ρ) := fun y hy ↦
      (hf_d1_bd y (hball2 y (mem_ball_zero_iff.mp hy))).trans
        (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le hM.le)
    have hf_lip : ‖f a - f b‖ ≤ M * (2 * ρ) * X :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin d)) (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ hf_cd.differentiable (by norm_num) x) hDf2 hb2 ha2
    have hfb : ‖f b‖ ≤ 4 * M * ρ ^ 2 := by rw [Real.norm_eq_abs]; exact hf_val_bd b hb2
    have hDfa := hDf2 a ha2
    have hDfb := hDf2 b hb2
    have hXle : X ≤ X ^ δ := norm_le_norm_rpow_of_le_one hδ₀ hδ₁ (by linarith)
    -- The four terms.
    rw [hD2 a, hD2 b]
    have hsplit :
        (χ a • fderiv ℝ (fderiv ℝ f) a + (fderiv ℝ χ a).smulRight (fderiv ℝ f a)) +
          (f a • fderiv ℝ (fderiv ℝ χ) a + (fderiv ℝ f a).smulRight (fderiv ℝ χ a)) -
        ((χ b • fderiv ℝ (fderiv ℝ f) b + (fderiv ℝ χ b).smulRight (fderiv ℝ f b)) +
          (f b • fderiv ℝ (fderiv ℝ χ) b + (fderiv ℝ f b).smulRight (fderiv ℝ χ b))) =
        ((χ a • (fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) b) +
            (χ a - χ b) • fderiv ℝ (fderiv ℝ f) b) +
          ((fderiv ℝ χ a).smulRight (fderiv ℝ f a) - (fderiv ℝ χ b).smulRight (fderiv ℝ f b))) +
        (((f a - f b) • fderiv ℝ (fderiv ℝ χ) a +
            f b • (fderiv ℝ (fderiv ℝ χ) a - fderiv ℝ (fderiv ℝ χ) b)) +
          ((fderiv ℝ f a).smulRight (fderiv ℝ χ a) -
            (fderiv ℝ f b).smulRight (fderiv ℝ χ b))) := by
      simp only [smul_sub, sub_smul]; abel
    rw [hsplit]
    have T1a : ‖χ a • (fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) b)‖ ≤ M * X ^ δ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hχ_abs a) (hf_hold a haR b hbR) (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul])
    have T1b : ‖(χ a - χ b) • fderiv ℝ (fderiv ℝ f) b‖ ≤ B * M * ρ⁻¹ * X := by
      rw [norm_smul]
      calc ‖χ a - χ b‖ * ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ (B * ρ⁻¹ * X) * M :=
            mul_le_mul hχ_lip (hf_d2_bd b hbR) (norm_nonneg _) (by positivity)
        _ = B * M * ρ⁻¹ * X := by ring
    have T2 : ‖(fderiv ℝ χ a).smulRight (fderiv ℝ f a) -
        (fderiv ℝ χ b).smulRight (fderiv ℝ f b)‖ ≤ 3 * B * M * ρ⁻¹ * X := by
      refine (norm_smulRight_sub_smulRight_le _ _ _ _).trans ?_
      calc _ ≤ (B * ρ⁻¹ ^ 2 * X) * (M * (2 * ρ)) + (B * ρ⁻¹) * (M * X) :=
            add_le_add (mul_le_mul hDχ_lip hDfa (norm_nonneg _) (by positivity))
              (mul_le_mul (hχ_d1 b) hDf_lip (norm_nonneg _) (by positivity))
        _ = 3 * B * M * ρ⁻¹ * X := by field_simp; ring
    have T3a : ‖(f a - f b) • fderiv ℝ (fderiv ℝ χ) a‖ ≤ 2 * B * M * ρ⁻¹ * X := by
      rw [norm_smul]
      calc ‖f a - f b‖ * ‖fderiv ℝ (fderiv ℝ χ) a‖ ≤ (M * (2 * ρ) * X) * (B * ρ⁻¹ ^ 2) :=
            mul_le_mul hf_lip (hχ_d2 a) (norm_nonneg _) (by positivity)
        _ = 2 * B * M * ρ⁻¹ * X := by field_simp
    have T3b : ‖f b • (fderiv ℝ (fderiv ℝ χ) a - fderiv ℝ (fderiv ℝ χ) b)‖ ≤
        4 * B * M * ρ⁻¹ * X := by
      rw [norm_smul]
      calc ‖f b‖ * ‖fderiv ℝ (fderiv ℝ χ) a - fderiv ℝ (fderiv ℝ χ) b‖ ≤
            (4 * M * ρ ^ 2) * (B * ρ⁻¹ ^ 3 * X) :=
            mul_le_mul hfb hD2χ_lip (norm_nonneg _) (by positivity)
        _ = 4 * B * M * ρ⁻¹ * X := by field_simp
    have T4 : ‖(fderiv ℝ f a).smulRight (fderiv ℝ χ a) -
        (fderiv ℝ f b).smulRight (fderiv ℝ χ b)‖ ≤ 3 * B * M * ρ⁻¹ * X := by
      refine (norm_smulRight_sub_smulRight_le _ _ _ _).trans ?_
      calc _ ≤ (M * X) * (B * ρ⁻¹) + (M * (2 * ρ)) * (B * ρ⁻¹ ^ 2 * X) :=
            add_le_add (mul_le_mul hDf_lip (hχ_d1 a) (norm_nonneg _) (by positivity))
              (mul_le_mul hDfb hDχ_lip (norm_nonneg _) (by positivity))
        _ = 3 * B * M * ρ⁻¹ * X := by field_simp; ring
    have hsum := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add T1a T1b)) T2))
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add T3a T3b)) T4)))
    refine hsum.trans ?_
    have hBMr : M ≤ B * M * ρ⁻¹ := by
      have : 1 ≤ B * ρ⁻¹ := one_le_mul_of_one_le_of_one_le hB1 hri
      nlinarith
    have hXX : B * M * ρ⁻¹ * X ≤ B * M * ρ⁻¹ * X ^ δ :=
      mul_le_mul_of_nonneg_left hXle (by positivity)
    have hMX : M * X ^ δ ≤ B * M * ρ⁻¹ * X ^ δ := mul_le_mul_of_nonneg_right hBMr hXd
    have h0 : 0 ≤ M * ρ⁻¹ * X ^ δ := by positivity
    have hB0 : 0 ≤ B * M * ρ⁻¹ * X ^ δ := by positivity
    linarith

end ReactionDiffusionLib.ObliqueProblem
