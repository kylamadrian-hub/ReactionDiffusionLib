/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.HeatKernelGradientPotential

/-!
# Kernel estimates for the time regularity of mild solutions

The time-Lipschitz estimates are used to derive the field `strong` of `IsCauchySol`
(`W^{2,1}_{p,loc}` regularity and the equation almost everywhere) from the Duhamel formula alone,
by showing that a bounded mild solution is Lipschitz in time in the moving frame.

This file contains the two kernel facts used there, for a bounded measurable `φ`, `|φ| ≤ M`:
* `heatConv_shift_lipschitz`: `|G(s) ⋆ φ (y + b) − G(s) ⋆ φ (y)| ≤ (2M/√s) |b|`;
* `heatConv_time_le`: `|G(T + h) ⋆ φ (x) − G(T) ⋆ φ (x)| ≤ 96 M h / T`
  (the smoothing estimate `‖∂_t G(T) ⋆ φ‖_∞ ≤ C M / T`, in difference form).
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory

/-- A heat convolution of a bounded function is Lipschitz in space, with constant `2M/√s`. -/
lemma heatConv_shift_lipschitz {s M : ℝ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hM : ∀ x, |f x| ≤ M) (y b : ℝ) :
    |(∫ x, heatKernel s (y + b - x) * f x) - ∫ x, heatKernel s (y - x) * f x| ≤
      2 * M / Real.sqrt s * |b| := by
  have hd : ∀ z ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun y => ∫ x, heatKernel s (y - x - 0) * f x)
        (∫ x, eqK s (z - x - 0) * f x) univ z := fun z _ =>
    (hasDerivAt_heatConv_drift (c := 0) hs hf hM z).hasDerivWithinAt
  have hb : ∀ z ∈ (univ : Set ℝ), ‖∫ x, eqK s (z - x - 0) * f x‖ ≤ 2 * M / Real.sqrt s :=
    fun z _ => by rw [Real.norm_eq_abs]; exact abs_conv_heatKernelDeriv_le hs hM
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (mem_univ y)
    (mem_univ (y + b))
  simpa [Real.norm_eq_abs] using h

/-- `G(s, w) w² ≤ 12 s G(2s, w)`. -/
private lemma tl_hk_sq_le {s : ℝ} (hs : 0 < s) (w : ℝ) :
    heatKernel s w * w ^ 2 ≤ 12 * s * heatKernel (2 * s) w := by
  set x : ℝ := w ^ 2 / (8 * s) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxe : x * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
    linarith [Real.add_one_le_exp x]
  set R : ℝ := Real.sqrt (4 * Real.pi * s) with hR
  have hRpos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have h2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hR2 : Real.sqrt (4 * Real.pi * (2 * s)) = Real.sqrt 2 * R := by
    rw [hR, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have hE1 : Real.exp (-(w ^ 2) / (4 * s)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; rw [hx]; field_simp; ring
  have hE2 : Real.exp (-(w ^ 2) / (4 * (2 * s))) = Real.exp (-x) := by
    congr 1; rw [hx]; field_simp; ring
  have hw : w ^ 2 = 8 * s * x := by rw [hx]; field_simp
  unfold heatKernel
  rw [hE1, hE2, hR2, ← hR, hw]
  have hE0 : 0 < Real.exp (-x) := Real.exp_pos _
  have key : Real.exp (-x) * Real.exp (-x) / R * (8 * s * x) =
      8 * s * (x * Real.exp (-x)) * (Real.exp (-x) / R) := by ring
  rw [key]
  have hq : 0 ≤ Real.exp (-x) / R := by positivity
  have hstep : 8 * s * (x * Real.exp (-x)) * (Real.exp (-x) / R) ≤ 8 * s * (Real.exp (-x) / R) := by
    have : 8 * s * (x * Real.exp (-x)) ≤ 8 * s * 1 :=
      mul_le_mul_of_nonneg_left hxe (by positivity)
    nlinarith
  refine hstep.trans ?_
  have hdiv : Real.exp (-x) / (Real.sqrt 2 * R) = Real.exp (-x) / R / Real.sqrt 2 := by
    field_simp
  rw [hdiv]
  have h3 : Real.exp (-x) / R * (2 / 3) ≤ Real.exp (-x) / R / Real.sqrt 2 := by
    rw [le_div_iff₀ h2pos]; nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 12 * s by positivity)
  linarith

/-- Second moment of the heat kernel: `∫ G(h, x − y)(y − x)² dy ≤ 12 h`. -/
lemma tl_hk_sq_moment {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Integrable (fun y => heatKernel h (x - y) * (y - x) ^ 2) ∧
      ∫ y, heatKernel h (x - y) * (y - x) ^ 2 ≤ 12 * h := by
  have hdom : Integrable (fun y => 12 * h * heatKernel (2 * h) (x - y)) :=
    (Heat.integrable_heatKernel_sub (by positivity) x).const_mul _
  have hle : ∀ y, heatKernel h (x - y) * (y - x) ^ 2 ≤ 12 * h * heatKernel (2 * h) (x - y) := by
    intro y
    have := tl_hk_sq_le hh (x - y)
    rwa [show (x - y) ^ 2 = (y - x) ^ 2 by ring] at this
  have hm : AEStronglyMeasurable (fun y => heatKernel h (x - y) * (y - x) ^ 2) volume :=
    (by unfold heatKernel; fun_prop : Continuous fun y =>
      heatKernel h (x - y) * (y - x) ^ 2).aestronglyMeasurable
  have hi : Integrable (fun y => heatKernel h (x - y) * (y - x) ^ 2) := by
    refine hdom.mono' hm (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Heat.heatKernel_nonneg _ _) (sq_nonneg _))]
    exact hle y
  refine ⟨hi, ?_⟩
  calc ∫ y, heatKernel h (x - y) * (y - x) ^ 2
      ≤ ∫ y, 12 * h * heatKernel (2 * h) (x - y) := integral_mono hi hdom hle
    _ = 12 * h := by rw [integral_const_mul, Heat.integral_heatKernel_sub (by positivity), mul_one]

/-- First moment of the heat kernel: `∫ G(h, x − y)(y − x) dy = 0`. -/
private lemma tl_hk_first_moment {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Integrable (fun y => heatKernel h (x - y) * (y - x)) ∧
      ∫ y, heatKernel h (x - y) * (y - x) = 0 := by
  have hm : AEStronglyMeasurable (fun y => heatKernel h (x - y) * (y - x)) volume :=
    (by unfold heatKernel; fun_prop : Continuous fun y =>
      heatKernel h (x - y) * (y - x)).aestronglyMeasurable
  have hi : Integrable (fun y => heatKernel h (x - y) * (y - x)) := by
    refine ((Heat.integrable_heatKernel_sub hh x).add (tl_hk_sq_moment hh x).1).mono' hm
      (Eventually.of_forall fun y => ?_)
    have hG := Heat.heatKernel_nonneg h (x - y)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG]
    have : |y - x| ≤ 1 + (y - x) ^ 2 := by
      rcases abs_cases (y - x) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;>
        nlinarith [sq_nonneg (y - x - 1), sq_nonneg (y - x + 1)]
    calc heatKernel h (x - y) * |y - x| ≤ heatKernel h (x - y) * (1 + (y - x) ^ 2) :=
          mul_le_mul_of_nonneg_left this hG
      _ = heatKernel h (x - y) + heatKernel h (x - y) * (y - x) ^ 2 := by ring
  refine ⟨hi, ?_⟩
  set f : ℝ → ℝ := fun w => heatKernel h w * w with hf
  have h1 : ∫ y, heatKernel h (x - y) * (y - x) = -∫ w, f w := by
    rw [← integral_sub_left_eq_self f volume x, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hf]; ring
  have h2 : ∫ w, f (-w) = ∫ w, f w := integral_neg_eq_self f volume
  have h3 : ∫ w, f (-w) = -∫ w, f w := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hf, Heat.heatKernel_neg]; ring
  rw [h1]; linarith

/-- **Smoothing in time** of the heat semigroup on bounded functions:
`|G(T + h) ⋆ φ (x) − G(T) ⋆ φ (x)| ≤ 96 M h / T`. -/
theorem heatConv_time_le {T h M : ℝ} (hT : 0 < T) (hh : 0 < h) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hM : ∀ z, |φ z| ≤ M) (x : ℝ) :
    |heatConv (T + h) φ x - heatConv T φ x| ≤ 96 * M * h / T := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set a : ℝ := T / 2 with ha_def
  have ha : 0 < a := by positivity
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  set χ : ℝ → ℝ := heatConv a φ with hχ
  have hχm : AEStronglyMeasurable χ volume :=
      (stronglyMeasurable_heatConv a hφ).aestronglyMeasurable
  have hχM : ∀ y, |χ y| ≤ M := fun y => dh_conv_abs_le a y hM
  set ψ : ℝ → ℝ := heatConv T φ with hψ
  have hψm : AEStronglyMeasurable ψ volume :=
      (stronglyMeasurable_heatConv T hφ).aestronglyMeasurable
  have hψM : ∀ y, |ψ y| ≤ M := fun y => dh_conv_abs_le T y hM
  have hψeq : ∀ y, ψ y = ∫ z, heatKernel a (y - z - 0) * χ z := by
    intro y
    have := heatConv_heatConv ha ha y hφ hM
    rw [show a + a = T by rw [ha_def]; ring] at this
    rw [hψ, ← this]
    simp only [sub_zero, hχ]
  set D : ℝ → ℝ := fun y => ∫ z, eqK a (y - z - 0) * χ z with hD
  have hψd : ∀ y, HasDerivAt ψ (D y) y := by
    intro y
    have h := hasDerivAt_heatConv_drift (c := 0) ha hχm hχM y
    have hfun : ψ = fun y => ∫ z, heatKernel a (y - z - 0) * χ z := funext hψeq
    rw [hfun]; exact h
  -- `χ` is Lipschitz
  have hχlip : ∀ y b, |χ (y + b) - χ y| ≤ 2 * M / Real.sqrt a * |b| := fun y b =>
    heatConv_shift_lipschitz ha hφ.aestronglyMeasurable hM y b
  -- `D` is Lipschitz
  set Λ : ℝ := 2 / Real.sqrt a * (2 * M / Real.sqrt a) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hKi : ∀ y, Integrable (fun z => eqK a (y - z - 0)) := fun y => by
    simpa using (heatKernelDeriv_L1 ha y).1
  have hKint : ∀ y, ∫ z, |eqK a (y - z - 0)| ≤ 2 / Real.sqrt a := fun y => by
    simpa using (heatKernelDeriv_L1 ha y).2
  have hDlip : ∀ y y', |D y' - D y| ≤ Λ * |y' - y| := by
    intro y y'
    set b : ℝ := y' - y with hb
    have hshift : D y' = ∫ z, eqK a (y - z - 0) * χ (z + b) := by
      rw [hD]
      simp only
      rw [← integral_add_right_eq_self (fun z => eqK a (y' - z - 0) * χ z) b]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hb]
      congr 2; ring
    have hχbm : AEStronglyMeasurable (fun z => χ (z + b)) volume :=
      ((stronglyMeasurable_heatConv a hφ).measurable.comp
          (measurable_id.add_const b)).aestronglyMeasurable
    have hi1 : Integrable (fun z => eqK a (y - z - 0) * χ (z + b)) :=
      (hKi y).mul_bdd hχbm (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact hχM _) |>.congr (Eventually.of_forall fun z => by simp)
    have hi2 : Integrable (fun z => eqK a (y - z - 0) * χ z) :=
      (hKi y).mul_bdd hχm (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact hχM _) |>.congr (Eventually.of_forall fun z => by simp)
    have hsub : D y' - D y = ∫ z, eqK a (y - z - 0) * (χ (z + b) - χ z) := by
      rw [hshift, hD]
      simp only
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only; ring
    rw [hsub]
    have hbound : Integrable (fun z => |eqK a (y - z - 0)| * (2 * M / Real.sqrt a * |b|)) :=
      (hKi y).abs.mul_const _
    have := norm_integral_le_of_norm_le hbound
      (f := fun z => eqK a (y - z - 0) * (χ (z + b) - χ z)) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hχlip z b) (abs_nonneg _))
    rw [Real.norm_eq_abs, integral_mul_const] at this
    refine this.trans ?_
    rw [hΛ, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hKint y) (by positivity)
  -- Taylor remainder
  have htay : ∀ y, |ψ y - ψ x - D x * (y - x)| ≤ Λ * (y - x) ^ 2 := by
    intro y
    have hd : ∀ z ∈ uIcc x y, HasDerivWithinAt (fun z => ψ z - ψ x - D x * (z - x))
        (D z - D x) (uIcc x y) z := by
      intro z _
      have h0 := ((hψd z).sub_const (ψ x)).sub (((hasDerivAt_id z).sub_const x).const_mul (D x))
      have h1 : HasDerivAt (fun z => ψ z - ψ x - D x * (z - x)) (D z - D x) z :=
        h0.congr_deriv (by simp)
      exact h1.hasDerivWithinAt
    have hb : ∀ z ∈ uIcc x y, ‖D z - D x‖ ≤ Λ * |y - x| := by
      intro z hz
      rw [Real.norm_eq_abs]
      refine (hDlip x z).trans (mul_le_mul_of_nonneg_left ?_ hΛ0)
      rcases mem_uIcc.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      left_mem_uIcc right_mem_uIcc
    simp only [sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at h
    calc |ψ y - ψ x - D x * (y - x)| ≤ Λ * |y - x| * |y - x| := h
      _ = Λ * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  -- semigroup step
  have hconv : heatConv (T + h) φ x = ∫ y, heatKernel h (x - y) * ψ y := by
    rw [show T + h = h + T by ring]
    exact (heatConv_heatConv hh hT x hφ hM).symm
  have hGi : Integrable (fun y => heatKernel h (x - y)) := Heat.integrable_heatKernel_sub hh x
  have hG1 : ∫ y, heatKernel h (x - y) = 1 := Heat.integral_heatKernel_sub hh x
  have hGψ : Integrable (fun y => heatKernel h (x - y) * ψ y) :=
      integrable_heatKernel_mul h x hψm hψM
  obtain ⟨hF1, hF0⟩ := tl_hk_first_moment hh x
  obtain ⟨hS1, hS2⟩ := tl_hk_sq_moment hh x
  have hdecomp : heatConv (T + h) φ x - ψ x =
      ∫ y, heatKernel h (x - y) * (ψ y - ψ x - D x * (y - x)) := by
    have e : (fun y => heatKernel h (x - y) * (ψ y - ψ x - D x * (y - x))) =
        fun y => heatKernel h (x - y) * ψ y - ψ x * heatKernel h (x - y) -
          D x * (heatKernel h (x - y) * (y - x)) := by
      funext y; ring
    have hi12 : Integrable
        (fun y => heatKernel h (x - y) * ψ y - ψ x * heatKernel h (x - y)) :=
      hGψ.sub (hGi.const_mul _)
    rw [e, integral_sub hi12 (hF1.const_mul _),
      integral_sub hGψ (hGi.const_mul _), integral_const_mul, integral_const_mul, hG1, hF0,
      hconv]
    ring
  have hrem : Integrable (fun y => heatKernel h (x - y) * (ψ y - ψ x - D x * (y - x))) := by
    have e : (fun y => heatKernel h (x - y) * (ψ y - ψ x - D x * (y - x))) =
        fun y => heatKernel h (x - y) * ψ y - ψ x * heatKernel h (x - y) -
          D x * (heatKernel h (x - y) * (y - x)) := by
      funext y; ring
    rw [e]
    exact (hGψ.sub (hGi.const_mul _)).sub (hF1.const_mul _)
  have hfin : |heatConv (T + h) φ x - ψ x| ≤ Λ * (12 * h) := by
    rw [hdecomp]
    have := norm_integral_le_of_norm_le (hS1.const_mul Λ)
      (f := fun y => heatKernel h (x - y) * (ψ y - ψ x - D x * (y - x)))
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Heat.heatKernel_nonneg _ _)]
        calc heatKernel h (x - y) * |ψ y - ψ x - D x * (y - x)|
            ≤ heatKernel h (x - y) * (Λ * (y - x) ^ 2) :=
              mul_le_mul_of_nonneg_left (htay y) (Heat.heatKernel_nonneg _ _)
          _ = Λ * (heatKernel h (x - y) * (y - x) ^ 2) := by ring)
    rw [Real.norm_eq_abs, integral_const_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_left hS2 hΛ0)
  have hΛeq : Λ * (12 * h) = 96 * M * h / T := by
    rw [hΛ]
    have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
    have : 2 / Real.sqrt a * (2 * M / Real.sqrt a) = 4 * M / a := by
      field_simp
      nlinarith [hsq]
    rw [this, ha_def]; field_simp; ring
  rw [← hΛeq]
  exact hfin

end ReactionDiffusionLib.Cauchy
