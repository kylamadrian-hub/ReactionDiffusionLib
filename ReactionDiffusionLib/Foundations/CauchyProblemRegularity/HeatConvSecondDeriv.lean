/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.HeatKernelGradientPotential
public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.HeatKernelHeatEquation

/-!
# Two derivatives of a heat convolution

For `ε > 0` and bounded measurable `w`, with `hkDD T y = (y²/(4T²) − 1/(2T)) G(T, y)`:

* `hasDerivAt_eqK`: `∂_u eqK(s, u) = hkDD(s, u)` (so `∂_u² G = hkDD`);
* `abs_hkDD_le`: `|hkDD(s, u)| ≤ (4/s) G(2s, u)`;
* `hasDerivAt_conv_heatKernelDeriv`: `∂_y ∫ eqK(s, y − x) w(x) dx = ∫ hkDD(s, y − x) w(x) dx`;
* `hasDerivAt_heatConv_time`: `∂_s ∫ G(s, y − x) w(x) dx = ∫ hkDD(s, y − x) w(x) dx`
  (the heat equation for `G_s ∗ w`).
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory Real
open ReactionDiffusionLib.Heat (hkD hkDD)

theorem eqK_eq_neg_hkD (s u : ℝ) : eqK s u = -hkD s u := by
  unfold eqK hkD; ring

theorem hasDerivAt_eqK {s : ℝ} (hs : 0 < s) (u : ℝ) : HasDerivAt (eqK s) (hkDD s u) u := by
  have h := (ReactionDiffusionLib.Heat.hasDerivAt_hkD hs u).neg
  rw [neg_neg] at h
  have e : eqK s = fun u => -hkD s u := funext (eqK_eq_neg_hkD s)
  rw [e]; exact h

/-- `u² e^{−u²/(8s)} ≤ 8s`. -/
theorem sq_mul_exp_le {s : ℝ} (hs : 0 < s) (u : ℝ) :
    u ^ 2 * exp (-(u ^ 2) / (8 * s)) ≤ 8 * s := by
  have h := add_one_le_exp (u ^ 2 / (8 * s))
  have hE := exp_pos (u ^ 2 / (8 * s))
  have hinv : exp (-(u ^ 2) / (8 * s)) = (exp (u ^ 2 / (8 * s)))⁻¹ := by
    rw [← exp_neg]; ring_nf
  rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hE]
  have : u ^ 2 = 8 * s * (u ^ 2 / (8 * s)) := by field_simp
  nlinarith

/-- `|hkDD(s, u)| ≤ (4/s) G(2s, u)`. -/
theorem abs_hkDD_le {s : ℝ} (hs : 0 < s) (u : ℝ) : |hkDD s u| ≤ 4 / s * heatKernel (2 * s) u := by
  set E := exp (-(u ^ 2) / (8 * s)) with hE
  have hE0 : 0 < E := exp_pos _
  have hE1 : E ≤ 1 := by
    rw [hE, exp_le_one_iff, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg u]
  set A := √(4 * π * s) with hA
  have hA0 : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hG : heatKernel s u = E * E / A := by
    unfold heatKernel; rw [← exp_add]; congr 2; field_simp; ring
  have hG2 : heatKernel (2 * s) u = E / (√2 * A) := by
    unfold heatKernel
    rw [show 4 * π * (2 * s) = 2 * (4 * π * s) by ring, Real.sqrt_mul (by norm_num)]
    congr 2; field_simp; ring
  have hs2 : (1 : ℝ) < √2 * (8 / 5) := by
    have : (1.4 : ℝ) ≤ √2 := by
      rw [show (1.4 : ℝ) = √(1.4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have hsq : √2 ≤ 8 / 5 := by
    rw [show (8 / 5 : ℝ) = √((8 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hk := sq_mul_exp_le hs u
  unfold hkDD
  rw [hG, hG2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ E * E / A)]
  have hb : |u ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| ≤ u ^ 2 / (4 * s ^ 2) + 1 / (2 * s) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, (by positivity : 0 < 1 / (2 * s)),
      (by positivity : 0 ≤ u ^ 2 / (4 * s ^ 2))]
  calc |u ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| * (E * E / A)
      ≤ (u ^ 2 / (4 * s ^ 2) + 1 / (2 * s)) * (E * E / A) := by gcongr
    _ = (u ^ 2 * E) / (4 * s ^ 2) * (E / A) + 1 / (2 * s) * E * (E / A) := by ring
    _ ≤ (8 * s) / (4 * s ^ 2) * (E / A) + 1 / (2 * s) * 1 * (E / A) := by gcongr
    _ = 5 / (2 * s) * (E / A) := by field_simp; ring
    _ ≤ 4 / s * (E / (√2 * A)) := by
        rw [show 4 / s * (E / (√2 * A)) = 4 / (√2 * s) * (E / A) by field_simp]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

/-- `G(2s', u) ≤ 2 G(4s, u)` for `s/2 ≤ s' ≤ 2s`. -/
theorem hk_two_le {s s' : ℝ} (hs : 0 < s) (h1 : s / 2 ≤ s') (h2 : s' ≤ 2 * s) (u : ℝ) :
    heatKernel (2 * s') u ≤ 2 * heatKernel (4 * s) u := by
  have hs' : 0 < s' := by linarith
  unfold heatKernel
  have hA : 0 < √(4 * π * (2 * s')) := Real.sqrt_pos.2 (by positivity)
  have hB : √(4 * π * (4 * s)) = 2 * √(4 * π * s) := by
    rw [show 4 * π * (4 * s) = 4 * (4 * π * s) by ring, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hC : √(4 * π * s) ≤ √(4 * π * (2 * s')) := Real.sqrt_le_sqrt (by nlinarith [pi_pos])
  have hC0 : 0 < √(4 * π * s) := Real.sqrt_pos.2 (by positivity)
  have hexp : exp (-u ^ 2 / (4 * (2 * s'))) ≤ exp (-u ^ 2 / (4 * (4 * s))) := by
    apply exp_le_exp.2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg u]
  rw [hB]
  calc exp (-u ^ 2 / (4 * (2 * s'))) / √(4 * π * (2 * s'))
      ≤ exp (-u ^ 2 / (4 * (4 * s))) / √(4 * π * s) := by
        exact div_le_div₀ (exp_pos _).le hexp hC0 hC
    _ = 2 * (exp (-u ^ 2 / (4 * (4 * s))) / (2 * √(4 * π * s))) := by field_simp

/-- **The second space derivative** of a heat convolution. -/
theorem hasDerivAt_conv_heatKernelDeriv {s M : ℝ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) (hM : ∀ x, |f x| ≤ M) (y₀ : ℝ) :
    HasDerivAt (fun y => ∫ x, eqK s (y - x) * f x) (∫ x, hkDD s (y₀ - x) * f x) y₀ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set B : ℝ → ℝ := fun x => M * (4 / s * (2 * exp (1 / (4 * (2 * s))) *
    heatKernel (2 * (2 * s)) (y₀ - x))) with hB
  have hBi : Integrable B :=
    ((Heat.integrable_heatKernel_sub (by positivity) y₀).const_mul _).const_mul _ |>.const_mul _
  have hmeas : ∀ y, AEStronglyMeasurable (fun x => eqK s (y - x) * f x) volume :=
    fun y => ((by unfold eqK heatKernel; fun_prop : Continuous fun x =>
      eqK s (y - x)).aestronglyMeasurable).mul hf
  have hint : Integrable (fun x => eqK s (y₀ - x) * f x) := by
    refine ((heatKernelDeriv_L1 hs y₀).1.abs.mul_const M).mono' (hmeas y₀)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)
  have h2meas : AEStronglyMeasurable (fun x => hkDD s (y₀ - x) * f x) volume :=
    (((ReactionDiffusionLib.Heat.continuous_hkDD s).comp (continuous_const.sub continuous_id))
      |>.aestronglyMeasurable).mul hf
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y x => eqK s (y - x) * f x) (F' := fun y x => hkDD s (y - x) * f x) (x₀ := y₀)
    (bound := B) (Metric.ball_mem_nhds y₀ one_pos) (Eventually.of_forall hmeas) hint h2meas
    ?_ hBi ?_
  · exact h.2
  · refine Eventually.of_forall fun x y hy => ?_
    rw [Metric.mem_ball, Real.dist_eq] at hy
    simp only [Real.norm_eq_abs, hB, abs_mul]
    rw [mul_comm]
    refine mul_le_mul (hM x) ?_ (abs_nonneg _) hM0
    refine (abs_hkDD_le hs _).trans ?_
    gcongr
    have := heatKernel_add_le (show 0 < 2 * s by positivity) (y₀ - x) (y - y₀) hy.le
    rw [show y₀ - x + (y - y₀) = y - x by ring] at this
    exact this
  · refine Eventually.of_forall fun x y _ => ?_
    have := (hasDerivAt_eqK hs (y - x)).comp y ((hasDerivAt_id y).sub_const x)
    simpa using this.mul_const (f x)

/-- **The heat equation** for a heat convolution: the time derivative. -/
theorem hasDerivAt_heatConv_time {s M : ℝ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) (hM : ∀ x, |f x| ≤ M) (y : ℝ) :
    HasDerivAt (fun s' => ∫ x, heatKernel s' (y - x) * f x) (∫ x, hkDD s (y - x) * f x) s := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set B : ℝ → ℝ := fun x => M * (8 / s * (2 * heatKernel (4 * s) (y - x))) with hB
  have hBi : Integrable B :=
    ((Heat.integrable_heatKernel_sub (by positivity) y).const_mul _).const_mul _ |>.const_mul _
  have hmeas : ∀ s', AEStronglyMeasurable (fun x => heatKernel s' (y - x) * f x) volume :=
    fun s' => ((by unfold heatKernel; fun_prop : Continuous fun x =>
      heatKernel s' (y - x)).aestronglyMeasurable).mul hf
  have hint : Integrable (fun x => heatKernel s (y - x) * f x) := by
    refine ((Heat.integrable_heatKernel_sub hs y).mul_const M).mono' (hmeas s)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Heat.heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hM x) (Heat.heatKernel_nonneg _ _)
  have h2meas : AEStronglyMeasurable (fun x => hkDD s (y - x) * f x) volume :=
    (((ReactionDiffusionLib.Heat.continuous_hkDD s).comp (continuous_const.sub continuous_id))
      |>.aestronglyMeasurable).mul hf
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s' x => heatKernel s' (y - x) * f x) (F' := fun s' x => hkDD s' (y - x) * f x)
    (x₀ := s) (bound := B) (Metric.ball_mem_nhds s (half_pos hs))
    (Eventually.of_forall hmeas) hint h2meas ?_ hBi ?_
  · exact h.2
  · refine Eventually.of_forall fun x s' hs' => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
    have hs'0 : 0 < s' := by linarith
    simp only [Real.norm_eq_abs, hB, abs_mul]
    rw [mul_comm]
    refine mul_le_mul (hM x) ?_ (abs_nonneg _) hM0
    refine (abs_hkDD_le hs'0 _).trans ?_
    have hk := hk_two_le hs (s' := s') (by linarith) (by linarith) (y - x)
    have h8 : 4 / s' ≤ 8 / s := by
      rw [div_le_div_iff₀ hs'0 hs]; linarith
    have hG0 := Heat.heatKernel_nonneg (2 * s') (y - x)
    calc 4 / s' * heatKernel (2 * s') (y - x) ≤ 8 / s * heatKernel (2 * s') (y - x) := by
          gcongr
      _ ≤ 8 / s * (2 * heatKernel (4 * s) (y - x)) := by gcongr
  · refine Eventually.of_forall fun x s' hs' => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
    have hs'0 : 0 < s' := by linarith
    exact (ReactionDiffusionLib.Heat.hasDerivAt_heatKernel_time hs'0 (y - x)).mul_const (f x)

end ReactionDiffusionLib.Cauchy
