/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.DuhamelTimeModulus

/-!
# The heat kernel solves the heat equation; integration by parts

With `hkDD T y = (y²/(4T²) − 1/(2T)) G(T, y)` and `T > 0`:

* `hasDerivAt_hkD`: `∂_y hkD = −hkDD`, so `∂_y² G = hkDD`;
* `hasDerivAt_heatKernel_time`: `∂_T G = hkDD` (the heat equation `G_T = G_yy`);
* `integral_heatKernel_mul_deriv2`: for `v ∈ C²` vanishing outside `[−R, R]`,
  `∫ G(T, z − x) v''(x) dx = ∫ hkDD(T, z − x) v(x) dx`.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

/-- `∂_y² G(T, y) = (y²/(4T²) − 1/(2T)) G(T, y)`. -/
@[expose] noncomputable def hkDD (T y : ℝ) : ℝ :=
  (y ^ 2 / (4 * T ^ 2) - 1 / (2 * T)) * heatKernel T y

theorem hasDerivAt_hkD {T : ℝ} (hT : 0 < T) (y : ℝ) :
    HasDerivAt (hkD T) (-hkDD T y) y := by
  have h1 : HasDerivAt (fun y => y / (2 * T)) (1 / (2 * T)) y := by
    simpa using (hasDerivAt_id y).div_const (2 * T)
  have h2 := h1.mul (hasDerivAt_heatKernel hT y)
  have e : hkD T = fun y => y / (2 * T) * heatKernel T y := by funext y; rfl
  rw [e]
  convert h2 using 1
  unfold hkDD hkD
  field_simp
  ring

theorem hasDerivAt_heatKernel_time {T : ℝ} (hT : 0 < T) (y : ℝ) :
    HasDerivAt (fun T => heatKernel T y) (hkDD T y) T := by
  have hN : HasDerivAt (fun T => exp (-(y ^ 2) / (4 * T)))
      (exp (-(y ^ 2) / (4 * T)) * (y ^ 2 / (4 * T ^ 2))) T := by
    have h0 : HasDerivAt (fun T => -(y ^ 2) / (4 * T)) (y ^ 2 / (4 * T ^ 2)) T := by
      have := ((hasDerivAt_id T).const_mul 4).inv (by positivity : (4 : ℝ) * T ≠ 0)
      have := this.const_mul (-(y ^ 2))
      convert this using 1
      · funext T; simp [div_eq_mul_inv]
      · simp only [id]; field_simp
    exact h0.exp
  have hS : HasDerivAt (fun T => √(4 * π * T)) (4 * π / (2 * √(4 * π * T))) T := by
    have := ((hasDerivAt_id T).const_mul (4 * π)).sqrt (by positivity : 4 * π * T ≠ 0)
    simpa using this
  have hS0 : 0 < √(4 * π * T) := sqrt_pos.2 (by positivity)
  have h := hN.div hS hS0.ne'
  have e : (fun T => heatKernel T y) = fun T => exp (-(y ^ 2) / (4 * T)) / √(4 * π * T) := by
    funext T; rfl
  rw [e]
  convert h using 1
  have hsq : √(4 * T * π) ^ 2 = 4 * T * π := sq_sqrt (by positivity)
  unfold hkDD heatKernel
  field_simp
  rw [hsq]
  ring

theorem continuous_hkDD (T : ℝ) : Continuous (hkDD T) := by
  unfold hkDD; have := continuous_heatKernel T; fun_prop

/-- `x ↦ G(T, z − x)` has derivative `hkD(T, z − x)`. -/
theorem hasDerivAt_heatKernel_sub {T : ℝ} (hT : 0 < T) (z x : ℝ) :
    HasDerivAt (fun x => heatKernel T (z - x)) (hkD T (z - x)) x := by
  have h := (hasDerivAt_heatKernel hT (z - x)).comp x ((hasDerivAt_id x).const_sub z)
  exact h.congr_deriv (by ring)

/-- `x ↦ hkD(T, z − x)` has derivative `hkDD(T, z − x)`. -/
theorem hasDerivAt_hkD_sub {T : ℝ} (hT : 0 < T) (z x : ℝ) :
    HasDerivAt (fun x => hkD T (z - x)) (hkDD T (z - x)) x := by
  have h := (hasDerivAt_hkD hT (z - x)).comp x ((hasDerivAt_id x).const_sub z)
  exact h.congr_deriv (by ring)

theorem hasCompactSupport_of_vanish {v : ℝ → ℝ} {R : ℝ} (h : ∀ x, R < |x| → v x = 0) :
    HasCompactSupport v := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun x hx => h x ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
  exact hx

/-- **Integration by parts twice** against the heat kernel. -/
theorem integral_heatKernel_mul_deriv2 {T R : ℝ} (hT : 0 < T) (z : ℝ) {v v₁ v₂ : ℝ → ℝ}
    (hv : ∀ x, HasDerivAt v (v₁ x) x) (hv₁ : ∀ x, HasDerivAt v₁ (v₂ x) x)
    (cv₁ : Continuous v₁) (cv₂ : Continuous v₂)
    (s0 : ∀ x, R < |x| → v x = 0) (s1 : ∀ x, R < |x| → v₁ x = 0)
    (s2 : ∀ x, R < |x| → v₂ x = 0) :
    ∫ x, heatKernel T (z - x) * v₂ x = ∫ x, hkDD T (z - x) * v x := by
  have cv : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have cG : Continuous fun x => heatKernel T (z - x) :=
    (continuous_heatKernel T).comp (continuous_const.sub continuous_id)
  have cK : Continuous fun x => hkD T (z - x) :=
    (continuous_hkD T).comp (continuous_const.sub continuous_id)
  have cKK : Continuous fun x => hkDD T (z - x) :=
    (continuous_hkDD T).comp (continuous_const.sub continuous_id)
  have k0 := hasCompactSupport_of_vanish s0
  have k1 := hasCompactSupport_of_vanish s1
  have k2 := hasCompactSupport_of_vanish s2
  -- first integration by parts: `∫ G v₂ = −∫ hkD v₁`
  have e1 : ∫ x, heatKernel T (z - x) * v₂ x = -∫ x, hkD T (z - x) * v₁ x := by
    have := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun x => heatKernel T (z - x)) (u' := fun x => hkD T (z - x)) (v := v₁) (v' := v₂)
      (fun x _ => hasDerivAt_heatKernel_sub hT z x) (fun x _ => hv₁ x)
      ((cG.mul cv₂).integrable_of_hasCompactSupport k2.mul_left)
      ((cK.mul cv₁).integrable_of_hasCompactSupport k1.mul_left)
      ((cG.mul cv₁).integrable_of_hasCompactSupport k1.mul_left)
    simpa using this
  -- second: `∫ hkD v₁ = −∫ hkDD v`
  have e2 : ∫ x, hkD T (z - x) * v₁ x = -∫ x, hkDD T (z - x) * v x := by
    have := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun x => hkD T (z - x)) (u' := fun x => hkDD T (z - x)) (v := v) (v' := v₁)
      (fun x _ => hasDerivAt_hkD_sub hT z x) (fun x _ => hv x)
      ((cK.mul cv₁).integrable_of_hasCompactSupport k1.mul_left)
      ((cKK.mul cv).integrable_of_hasCompactSupport k0.mul_left)
      ((cK.mul cv).integrable_of_hasCompactSupport k0.mul_left)
    simpa using this
  rw [e1, e2, neg_neg]

end ReactionDiffusionLib.Heat
