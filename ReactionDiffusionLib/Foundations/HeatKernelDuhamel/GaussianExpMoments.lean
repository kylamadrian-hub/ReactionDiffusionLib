/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.HeatKernelMassL1
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Gaussian moments against exponentials

For the heat kernel `G(t, w) = e^{−w²/(4t)}/√(4πt)` (`heatKernel`) and `t > 0`:

* `heatKernel_mul_exp_linear`: completing the square,
  `G(t, w) e^{cw} = e^{c²t} G(t, w − 2ct)`;
* `integral_heatKernel_sub_mul_exp`: `∫ G(t, z − b) e^{c(z−b)} dz = e^{c²t}`;
* `integral_heatKernel_sub_mul_exp_abs_le`: `∫ G(t, z − b) e^{c|z−b|} dz ≤ 2 e^{c²t}`
  for `c ≥ 0`;

together with the corresponding integrability statements.
-/

public section

namespace ReactionDiffusionLib.Heat
open Set Filter Topology MeasureTheory

/-- Completing the square: `G(t,w) e^{cw} = e^{c²t} G(t, w − 2ct)`. -/
lemma heatKernel_mul_exp_linear {t : ℝ} (ht : 0 < t) (c w : ℝ) :
    heatKernel t w * Real.exp (c * w) = Real.exp (c ^ 2 * t) * heatKernel t (w - 2 * c * t) := by
  unfold heatKernel
  rw [div_mul_eq_mul_div, ← Real.exp_add, mul_div_assoc', ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- Integrability of `G(t, z − b) e^{c(z−b)}`. -/
lemma integrable_heatKernel_sub_mul_exp {t : ℝ} (ht : 0 < t) (b c : ℝ) :
    Integrable (fun z => heatKernel t (z - b) * Real.exp (c * (z - b))) := by
  have : (fun z => heatKernel t (z - b) * Real.exp (c * (z - b))) =
      fun z => Real.exp (c ^ 2 * t) * heatKernel t (z - (b + 2 * c * t)) := by
    funext z
    rw [heatKernel_mul_exp_linear ht, sub_sub]
  rw [this]
  exact ((integrable_heatKernel ht).comp_sub_right _).const_mul _

/-- `∫ G(t, z − b) e^{c(z−b)} dz = e^{c²t}`. -/
lemma integral_heatKernel_sub_mul_exp {t : ℝ} (ht : 0 < t) (b c : ℝ) :
    ∫ z, heatKernel t (z - b) * Real.exp (c * (z - b)) = Real.exp (c ^ 2 * t) := by
  have : (fun z => heatKernel t (z - b) * Real.exp (c * (z - b))) =
      fun z => Real.exp (c ^ 2 * t) * heatKernel t (z - (b + 2 * c * t)) := by
    funext z
    rw [heatKernel_mul_exp_linear ht, sub_sub]
  rw [this, integral_const_mul, integral_sub_right_eq_self (heatKernel t), integral_heatKernel ht,
    mul_one]

/-- Integrability of `G(t, z − b) e^{c|z−b|}`. -/
lemma integrable_heatKernel_sub_mul_exp_abs {t : ℝ} (ht : 0 < t) (b c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun z => heatKernel t (z - b) * Real.exp (c * |z - b|)) := by
  refine ((integrable_heatKernel_sub_mul_exp ht b c).add
      (integrable_heatKernel_sub_mul_exp ht b (-c))).mono' ?_ ?_
  · exact (((continuous_heatKernel t).comp (continuous_id.sub continuous_const)).mul
      (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun z => ?_
    have h1 := Real.exp_abs_le (c * (z - b))
    rw [abs_mul, abs_of_nonneg hc] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le)]
    have h2 := heatKernel_nonneg t (z - b)
    have : -(c * (z - b)) = -c * (z - b) := by ring
    rw [this] at h1
    change _ ≤ heatKernel t (z - b) * _ + heatKernel t (z - b) * _
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h1 h2

/-- `∫ G(t, z − b) e^{c|z−b|} dz ≤ 2 e^{c²t}`. -/
lemma integral_heatKernel_sub_mul_exp_abs_le {t : ℝ} (ht : 0 < t) (b c : ℝ) (hc : 0 ≤ c) :
    ∫ z, heatKernel t (z - b) * Real.exp (c * |z - b|) ≤ 2 * Real.exp (c ^ 2 * t) := by
  have hsum := integral_add (integrable_heatKernel_sub_mul_exp ht b c)
      (integrable_heatKernel_sub_mul_exp ht b (-c))
  rw [integral_heatKernel_sub_mul_exp ht, integral_heatKernel_sub_mul_exp ht, neg_sq] at hsum
  rw [two_mul, ← hsum]
  refine integral_mono (integrable_heatKernel_sub_mul_exp_abs ht b c hc)
    ((integrable_heatKernel_sub_mul_exp ht b c).add
        (integrable_heatKernel_sub_mul_exp ht b (-c))) fun z => ?_
  have h1 := Real.exp_abs_le (c * (z - b))
  rw [abs_mul, abs_of_nonneg hc] at h1
  have h2 := heatKernel_nonneg t (z - b)
  have : -(c * (z - b)) = -c * (z - b) := by ring
  rw [this] at h1
  simp only
  nlinarith

end ReactionDiffusionLib.Heat
