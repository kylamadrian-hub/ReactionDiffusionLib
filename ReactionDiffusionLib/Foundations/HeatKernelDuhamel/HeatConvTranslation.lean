/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.HeatKernelMassL1

/-!
# Translation in `L¹` and Lipschitz bounds for heat convolutions

* `integral_abs_heatKernel_sub_sub_le`: `∫ |G(t, a − x) − G(t, b − x)| dx ≤ |a − b|/√(πt)`;
* `abs_heatConv_le`: `|∫ G(t, y − x) φ(x) dx| ≤ M` for `|φ| ≤ M`;
* `abs_conv_sub_conv_le`: the heat convolution of a bounded function is Lipschitz,
  `|(G(t) ∗ φ)(a) − (G(t) ∗ φ)(b)| ≤ M |a − b|/√(πt)`;
* `integral_abs_mul_heatKernel`: `∫ |x| G(t, x) dx = 2t/√(πt)` (for the time modulus).
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

/-- Fundamental theorem of calculus for `η ↦ G(t, η − x)`. -/
theorem heatKernel_sub_eq {t : ℝ} (ht : 0 < t) (a b x : ℝ) :
    heatKernel t (a - x) - heatKernel t (b - x) = ∫ η in b..a, -hkD t (η - x) := by
  have hd : ∀ η ∈ uIcc b a, HasDerivAt (fun η => heatKernel t (η - x)) (-hkD t (η - x)) η :=
    fun η _ => by
      have h := (hasDerivAt_heatKernel ht (η - x)).comp η ((hasDerivAt_id η).sub_const x)
      rw [mul_one] at h
      exact h
  have hc : Continuous fun η => -hkD t (η - x) := by
    have := continuous_hkD t
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]

theorem integral_abs_heatKernel_sub_sub_le_of_le {t : ℝ} (ht : 0 < t) {a b : ℝ} (hba : b ≤ a) :
    ∫ x, |heatKernel t (a - x) - heatKernel t (b - x)| ≤ (a - b) / √(π * t) := by
  set ν := volume.restrict (Ioc b a)
  set f : ℝ → ℝ → ℝ := fun x η => |hkD t (η - x)|
  have hcont : Continuous (uncurry f) := by
    simp only [f]
    exact (continuous_hkD t).comp (continuous_snd.sub continuous_fst) |>.abs
  have hslice : ∀ η, Integrable (fun x => f x η) := fun η =>
    ((integrable_hkD ht).abs.comp_sub_left η)
  have hslice_int : ∀ η, ∫ x, f x η = 1 / √(π * t) := fun η => by
    simp only [f]
    rw [integral_sub_left_eq_self (fun x => |hkD t x|) volume η]
    exact integral_abs_hkD ht
  have hprod : Integrable (uncurry f) (volume.prod ν) := by
    rw [integrable_prod_iff' hcont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hslice, ?_⟩
    have : (fun η => ∫ x, ‖uncurry f (x, η)‖) = fun _ => 1 / √(π * t) := by
      funext η
      simp only [uncurry_apply_pair, Real.norm_eq_abs, abs_abs, f]
      exact hslice_int η
    rw [this]
    exact integrable_const _
  have hpoint : ∀ x, |heatKernel t (a - x) - heatKernel t (b - x)| ≤ ∫ η, f x η ∂ν := by
    intro x
    rw [heatKernel_sub_eq ht a b x, intervalIntegral.integral_of_le hba]
    calc |∫ η in Ioc b a, -hkD t (η - x)| ≤ ∫ η in Ioc b a, |-hkD t (η - x)| :=
          abs_integral_le_integral_abs
      _ = ∫ η, f x η ∂ν := by simp only [abs_neg, f, ν]
  have hL : Integrable fun x => |heatKernel t (a - x) - heatKernel t (b - x)| :=
    ((integrable_heatKernel_sub ht a).sub (integrable_heatKernel_sub ht b)).abs
  calc ∫ x, |heatKernel t (a - x) - heatKernel t (b - x)|
      ≤ ∫ x, ∫ η, f x η ∂ν := integral_mono hL hprod.integral_prod_left hpoint
    _ = ∫ η, (∫ x, f x η) ∂ν := integral_integral_swap hprod
    _ = ∫ _, 1 / √(π * t) ∂ν := by congr 1; funext η; exact hslice_int η
    _ = (a - b) / √(π * t) := by
      simp only [ν]
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hba, smul_eq_mul]
      ring

/-- **`L¹` translation bound** for the heat kernel. -/
theorem integral_abs_heatKernel_sub_sub_le {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    ∫ x, |heatKernel t (a - x) - heatKernel t (b - x)| ≤ |a - b| / √(π * t) := by
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact integral_abs_heatKernel_sub_sub_le_of_le ht h
  · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    have := integral_abs_heatKernel_sub_sub_le_of_le ht h
    simpa only [abs_sub_comm] using this

theorem integrable_conv {t : ℝ} (ht : 0 < t) {φ : ℝ → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM : ∀ x, |φ x| ≤ M) (y : ℝ) :
    Integrable fun x => heatKernel t (y - x) * φ x := by
  refine ((integrable_heatKernel_sub ht y).mul_const M).mono'
    (((continuous_heatKernel t).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hφ) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (hM x) (heatKernel_nonneg _ _)

/-- `|G(t) ∗ φ| ≤ M`. -/
theorem abs_heatConv_le {t : ℝ} (ht : 0 < t) {φ : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |φ x| ≤ M) (y : ℝ) :
    |∫ x, heatKernel t (y - x) * φ x| ≤ M := by
  calc |∫ x, heatKernel t (y - x) * φ x| ≤ ∫ x, |heatKernel t (y - x) * φ x| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, M * heatKernel t (y - x) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          ((integrable_heatKernel_sub ht y).const_mul M) (Eventually.of_forall fun x => ?_)
        change |heatKernel t (y - x) * φ x| ≤ M * heatKernel t (y - x)
        rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM x) (heatKernel_nonneg _ _)
    _ = M := by rw [integral_const_mul, integral_heatKernel_sub ht, mul_one]

/-- **Lipschitz bound** for the heat convolution of a bounded measurable function. -/
theorem abs_conv_sub_conv_le {t : ℝ} (ht : 0 < t) {φ : ℝ → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM : ∀ x, |φ x| ≤ M) (a b : ℝ) :
    |(∫ x, heatKernel t (a - x) * φ x) - ∫ x, heatKernel t (b - x) * φ x| ≤
      M * (|a - b| / √(π * t)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [← integral_sub (integrable_conv ht hφ hM a) (integrable_conv ht hφ hM b)]
  calc |∫ x, (heatKernel t (a - x) * φ x - heatKernel t (b - x) * φ x)|
      ≤ ∫ x, |heatKernel t (a - x) * φ x - heatKernel t (b - x) * φ x| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, M * |heatKernel t (a - x) - heatKernel t (b - x)| := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (((integrable_heatKernel_sub ht a).sub (integrable_heatKernel_sub ht b)).abs.const_mul
            M) (Eventually.of_forall fun x => ?_)
        change |heatKernel t (a - x) * φ x - heatKernel t (b - x) * φ x| ≤
          M * |heatKernel t (a - x) - heatKernel t (b - x)|
        rw [← sub_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
    _ = M * ∫ x, |heatKernel t (a - x) - heatKernel t (b - x)| := integral_const_mul _ _
    _ ≤ M * (|a - b| / √(π * t)) :=
        mul_le_mul_of_nonneg_left (integral_abs_heatKernel_sub_sub_le ht a b) hM0

/-- `∫ |x| G(t, x) dx = 2t/√(πt)`. -/
theorem integral_abs_mul_heatKernel {t : ℝ} (ht : 0 < t) :
    ∫ x, |x| * heatKernel t x = 2 * t / √(π * t) := by
  have e : (fun x => |x| * heatKernel t x) = fun x => 2 * t * |hkD t x| := by
    funext x
    unfold hkD
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * t),
      abs_of_nonneg (heatKernel_nonneg t x)]
    field_simp
  rw [e, integral_const_mul, integral_abs_hkD ht]
  ring

end ReactionDiffusionLib.Heat
