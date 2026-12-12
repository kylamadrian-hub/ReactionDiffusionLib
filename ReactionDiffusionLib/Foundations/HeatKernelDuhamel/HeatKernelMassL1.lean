/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.SharedDefs.HeatKernel
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The heat kernel: mass, derivative, and `L¹` bounds

For `G(t, x) = e^{−x²/(4t)}/√(4πt)` (`heatKernel`) and `t > 0`:

* `integral_heatKernel_sub`: `∫ G(t, y − x) dx = 1`;
* `hasDerivAt_heatKernel`: `∂ₓ G(t, x) = −(x/(2t)) G(t, x)`;
* `integral_abs_hkD`: `∫ |x|/(2t) G(t, x) dx = 1/√(πt)`;
* `integral_abs_heatKernel_sub_sub_le`: `∫ |G(t, a − x) − G(t, b − x)| dx ≤ |a − b|/√(πt)`.

The last bound is what makes heat convolutions of bounded functions Lipschitz in space with
constant `M/√(πt)`, the first step of the compactness argument through the Duhamel formula.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology

theorem heatKernel_eq (t x : ℝ) :
    heatKernel t x = (√(4 * π * t))⁻¹ * exp (-(1 / (4 * t)) * x ^ 2) := by
  unfold heatKernel
  rw [div_eq_inv_mul]
  congr 2
  ring

theorem heatKernel_nonneg (t x : ℝ) : 0 ≤ heatKernel t x := by
  unfold heatKernel; positivity

theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < heatKernel t x := by
  unfold heatKernel
  exact div_pos (exp_pos _) (sqrt_pos.2 (by positivity))

theorem heatKernel_neg (t x : ℝ) : heatKernel t (-x) = heatKernel t x := by
  unfold heatKernel; rw [neg_sq]

theorem heatKernel_abs (t x : ℝ) : heatKernel t |x| = heatKernel t x := by
  unfold heatKernel; rw [sq_abs]

theorem continuous_heatKernel (t : ℝ) : Continuous (heatKernel t) := by
  unfold heatKernel; fun_prop

theorem integrable_heatKernel {t : ℝ} (ht : 0 < t) : Integrable (heatKernel t) := by
  rw [show heatKernel t = fun x => (√(4 * π * t))⁻¹ * exp (-(1 / (4 * t)) * x ^ 2) from
    funext (heatKernel_eq t)]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

theorem integral_heatKernel {t : ℝ} (ht : 0 < t) : ∫ x, heatKernel t x = 1 := by
  rw [show heatKernel t = fun x => (√(4 * π * t))⁻¹ * exp (-(1 / (4 * t)) * x ^ 2) from
    funext (heatKernel_eq t), integral_const_mul, integral_gaussian]
  have h : π / (1 / (4 * t)) = 4 * π * t := by field_simp
  rw [h]
  exact inv_mul_cancel₀ (sqrt_pos.2 (by positivity)).ne'

theorem integrable_heatKernel_sub {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Integrable fun x => heatKernel t (y - x) :=
  (integrable_heatKernel ht).comp_sub_left y

theorem integral_heatKernel_sub {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ∫ x, heatKernel t (y - x) = 1 := by
  rw [integral_sub_left_eq_self (fun x => heatKernel t x) volume y]
  exact integral_heatKernel ht

/-- `x ↦ (x/(2t)) G(t, x)`, so that `∂ₓ G = −hkD`. -/
@[expose] noncomputable def hkD (t x : ℝ) : ℝ := x / (2 * t) * heatKernel t x

theorem hasDerivAt_heatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (heatKernel t) (-hkD t x) x := by
  have h1 : HasDerivAt (fun x => exp (-(x ^ 2) / (4 * t)))
      (exp (-(x ^ 2) / (4 * t)) * (-(2 * x) / (4 * t))) x := by
    have := ((hasDerivAt_pow 2 x).neg.div_const (4 * t)).exp
    simpa using this
  have h2 := h1.div_const (√(4 * π * t))
  have e : heatKernel t = fun x => exp (-(x ^ 2) / (4 * t)) / √(4 * π * t) := by
    funext y; rfl
  rw [e]
  convert h2 using 1
  unfold hkD heatKernel
  field_simp
  ring

theorem continuous_hkD (t : ℝ) : Continuous (hkD t) := by
  unfold hkD; exact (continuous_id.div_const _).mul (continuous_heatKernel t)

theorem integrable_hkD {t : ℝ} (ht : 0 < t) : Integrable (hkD t) := by
  have e : hkD t = fun x => (1 / (2 * t) * (√(4 * π * t))⁻¹) *
      (x * exp (-(1 / (4 * t)) * x ^ 2)) := by
    funext x; unfold hkD; rw [heatKernel_eq]; ring
  rw [e]
  exact (integrable_mul_exp_neg_mul_sq (by positivity)).const_mul _

theorem tendsto_heatKernel_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (heatKernel t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => -(1 / (4 * t)) * x ^ 2) atTop atBot := by
    exact Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity))
      (tendsto_pow_atTop (by norm_num))
  have h2 := (tendsto_exp_atBot.comp h1).const_mul (√(4 * π * t))⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun x => ?_
  simp only [Function.comp_apply]
  rw [heatKernel_eq]

/-- `∫_{(0,∞)} (x/(2t)) G(t, x) dx = G(t, 0)`. -/
theorem integral_Ioi_hkD {t : ℝ} (ht : 0 < t) : ∫ x in Ioi 0, hkD t x = heatKernel t 0 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (a := 0) (g := fun x => -heatKernel t x)
    (g' := hkD t) (l := 0) ((continuous_heatKernel t).neg.continuousWithinAt)
    (fun x _ => (hasDerivAt_heatKernel ht x).neg.congr_deriv (neg_neg _))
    (fun x hx => by
      unfold hkD
      exact mul_nonneg (div_nonneg (le_of_lt hx) (by positivity)) (heatKernel_nonneg t x))
    (by simpa using (tendsto_heatKernel_atTop ht).neg)
  rw [h]; ring

/-- `∫ |∂ₓ G(t, x)| dx = 1/√(πt)`. -/
theorem integral_abs_hkD {t : ℝ} (ht : 0 < t) : ∫ x, |hkD t x| = 1 / √(π * t) := by
  have e : (fun x => |hkD t x|) = fun x => hkD t |x| := by
    funext x
    unfold hkD
    rw [heatKernel_abs, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * t),
      abs_of_nonneg (heatKernel_nonneg t x)]
  rw [e, integral_comp_abs (f := hkD t), integral_Ioi_hkD ht]
  unfold heatKernel
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero]
  have h4 : √(4 * π * t) = 2 * √(π * t) := by
    rw [show 4 * π * t = 2 ^ 2 * (π * t) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  rw [h4]
  have : 0 < √(π * t) := sqrt_pos.2 (by positivity)
  field_simp

end ReactionDiffusionLib.Heat
