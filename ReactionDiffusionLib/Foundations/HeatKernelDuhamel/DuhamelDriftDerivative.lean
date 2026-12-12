/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.DuhamelRepresentation

/-!
# The Duhamel representation with drift

For `u ∈ C^{1,2}(ℝ²)` vanishing for `|x| > R`, bounded, with `u_t = D u_xx + c u_x + f`:

    u(t, z) = ∫ G(D(t − s), z + c(t − s) − x) u(s, x) dx
              + ∫ₛᵗ ∫ G(D(t − τ), z + c(t − τ) − x) f(τ, x) dx dτ

(`duhamel_isUnitStepRep_drift`). Compared with `duhamel_isUnitStepRep`, the `τ`-derivative of the
kernel gains `c · hkD`, which cancels against `c ∫ G u_x = −c ∫ hkD u` (one integration by parts).
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

/-- Chain rule for `σ ↦ G(T(σ), y(σ))`. -/
theorem hasDerivAt_heatKernel_comp {T y : ℝ → ℝ} {T' y' τ : ℝ} (hT : HasDerivAt T T' τ)
    (hy : HasDerivAt y y' τ) (hpos : 0 < T τ) :
    HasDerivAt (fun σ => heatKernel (T σ) (y σ))
      (hkDD (T τ) (y τ) * T' - hkD (T τ) (y τ) * y') τ := by
  have h4 : 4 * T τ ≠ 0 := by positivity
  have hE : HasDerivAt (fun σ => -(y σ) ^ 2 / (4 * T σ))
      ((-(2 * y τ * y') * (4 * T τ) - -(y τ) ^ 2 * (4 * T')) / (4 * T τ) ^ 2) τ := by
    have := ((hy.pow 2).neg).div (hT.const_mul 4) h4
    convert this using 1
    have : T τ ≠ 0 := hpos.ne'
    simp only [Pi.neg_apply, Pi.pow_apply]
    field_simp
    ring
  have hS0 : 0 < √(4 * π * T τ) := sqrt_pos.2 (by positivity)
  have hS := (hT.const_mul (4 * π)).sqrt (by positivity : 4 * π * T τ ≠ 0)
  have h := hE.exp.div hS hS0.ne'
  have e : (fun σ => heatKernel (T σ) (y σ)) =
      fun σ => exp (-(y σ) ^ 2 / (4 * T σ)) / √(4 * π * T σ) := by
    funext σ; rfl
  rw [e]
  convert h using 1
  have hsq : √(4 * T τ * π) ^ 2 = 4 * T τ * π := sq_sqrt (by positivity)
  unfold hkDD hkD heatKernel
  field_simp
  rw [hsq]
  ring

theorem continuousAt_hkD {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => hkD q.1 q.2) p := by
  unfold hkD
  have h2 : (2 : ℝ) * p.1 ≠ 0 := by positivity
  exact (continuousAt_snd.div (continuousAt_const.mul continuousAt_fst) h2).mul
    (continuousAt_heatKernel hp)

/-- **One integration by parts** against the heat kernel. -/
theorem integral_heatKernel_mul_deriv {T R : ℝ} (hT : 0 < T) (z : ℝ) {v v₁ : ℝ → ℝ}
    (hv : ∀ x, HasDerivAt v (v₁ x) x) (cv₁ : Continuous v₁)
    (s0 : ∀ x, R < |x| → v x = 0) (s1 : ∀ x, R < |x| → v₁ x = 0) :
    ∫ x, heatKernel T (z - x) * v₁ x = -∫ x, hkD T (z - x) * v x := by
  have cv : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have cG : Continuous fun x => heatKernel T (z - x) :=
    (continuous_heatKernel T).comp (continuous_const.sub continuous_id)
  have cK : Continuous fun x => hkD T (z - x) :=
    (continuous_hkD T).comp (continuous_const.sub continuous_id)
  have k0 := hasCompactSupport_of_vanish s0
  have k1 := hasCompactSupport_of_vanish s1
  have := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => heatKernel T (z - x)) (u' := fun x => hkD T (z - x)) (v := v) (v' := v₁)
    (fun x _ => hasDerivAt_heatKernel_sub hT z x) (fun x _ => hv x)
    ((cG.mul cv₁).integrable_of_hasCompactSupport k1.mul_left)
    ((cK.mul cv).integrable_of_hasCompactSupport k0.mul_left)
    ((cG.mul cv).integrable_of_hasCompactSupport k0.mul_left)
  simpa using this

/-- Domination for the drift case. -/
private theorem exists_bound_dPhi_drift {D c t z R τ₀ : ℝ} (hτ₀ : τ₀ < t) (hD : 0 < D)
    {u ut : ℝ → ℝ → ℝ} (cu : Continuous (uncurry u)) (cut : Continuous (uncurry ut)) :
    ∃ C, ∀ τ ∈ Metric.closedBall τ₀ ((t - τ₀) / 2), ∀ x ∈ Icc (-R) R,
      ‖(-D * hkDD (D * (t - τ)) (z + c * (t - τ) - x) +
          c * hkD (D * (t - τ)) (z + c * (t - τ) - x)) * u τ x +
        heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * ut τ x‖ ≤ C := by
  set K := Metric.closedBall τ₀ ((t - τ₀) / 2) ×ˢ Icc (-R) R
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hc : ContinuousOn (fun p : ℝ × ℝ =>
      (-D * hkDD (D * (t - p.1)) (z + c * (t - p.1) - p.2) +
          c * hkD (D * (t - p.1)) (z + c * (t - p.1) - p.2)) * u p.1 p.2 +
        heatKernel (D * (t - p.1)) (z + c * (t - p.1) - p.2) * ut p.1 p.2) K := by
    intro p hp
    have hp1 : p.1 ≤ τ₀ + (t - τ₀) / 2 := by
      have := hp.1
      rw [Metric.mem_closedBall, Real.dist_eq] at this
      linarith [le_abs_self (p.1 - τ₀)]
    have hpos : 0 < D * (t - p.1) := by
      have : 0 < t - p.1 := by linarith
      positivity
    set m : ℝ × ℝ → ℝ × ℝ := fun q => (D * (t - q.1), z + c * (t - q.1) - q.2)
    have hm : Continuous m := by fun_prop
    have h1 : ContinuousAt (fun q : ℝ × ℝ => hkDD (D * (t - q.1)) (z + c * (t - q.1) - q.2)) p :=
      ContinuousAt.comp (f := m) (x := p) (continuousAt_hkDD (p := m p) hpos) hm.continuousAt
    have h1' : ContinuousAt (fun q : ℝ × ℝ => hkD (D * (t - q.1)) (z + c * (t - q.1) - q.2)) p :=
      ContinuousAt.comp (f := m) (x := p) (continuousAt_hkD (p := m p) hpos) hm.continuousAt
    have h2 : ContinuousAt
        (fun q : ℝ × ℝ => heatKernel (D * (t - q.1)) (z + c * (t - q.1) - q.2)) p :=
      ContinuousAt.comp (f := m) (x := p) (continuousAt_heatKernel (p := m p) hpos)
        hm.continuousAt
    have h3 : ContinuousAt (fun q : ℝ × ℝ => u q.1 q.2) p := cu.continuousAt
    have h4 : ContinuousAt (fun q : ℝ × ℝ => ut q.1 q.2) p := cut.continuousAt
    exact ((((continuousAt_const.mul h1).add (continuousAt_const.mul h1')).mul h3).add
      (h2.mul h4)).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨C, fun τ hτ x hx => hC (τ, x) ⟨hτ, hx⟩⟩

/-- **`Φ' = ∫ G f`** for `τ < t`, drift case. -/
theorem hasDerivAt_Phi_drift {D c t z R : ℝ} (hD : 0 < D) {u ut ux uxx f : ℝ → ℝ → ℝ}
    (cu : Continuous (uncurry u)) (cut : Continuous (uncurry ut))
    (cux : Continuous (uncurry ux)) (cuxx : Continuous (uncurry uxx))
    (hut : ∀ τ x, HasDerivAt (fun τ => u τ x) (ut τ x) τ)
    (hux : ∀ τ x, HasDerivAt (u τ) (ux τ x) x) (huxx : ∀ τ x, HasDerivAt (ux τ) (uxx τ x) x)
    (s0 : ∀ τ x, R < |x| → u τ x = 0) (s1 : ∀ τ x, R < |x| → ux τ x = 0)
    (s2 : ∀ τ x, R < |x| → uxx τ x = 0) (st : ∀ τ x, R < |x| → ut τ x = 0)
    (heq : ∀ τ x, ut τ x = D * uxx τ x + c * ux τ x + f τ x) {τ₀ : ℝ} (hτ₀ : τ₀ < t) :
    HasDerivAt (fun τ => ∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * u τ x)
      (∫ x, heatKernel (D * (t - τ₀)) (z + c * (t - τ₀) - x) * f τ₀ x) τ₀ := by
  set r := (t - τ₀) / 2
  have hr : 0 < r := by simp only [r]; linarith
  set F' : ℝ → ℝ → ℝ := fun τ x => (-D * hkDD (D * (t - τ)) (z + c * (t - τ) - x) +
      c * hkD (D * (t - τ)) (z + c * (t - τ) - x)) * u τ x +
    heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * ut τ x
  obtain ⟨C, hC⟩ := exists_bound_dPhi_drift (c := c) (z := z) (R := R) hτ₀ hD cu cut
  set bound : ℝ → ℝ := (Icc (-R) R).indicator fun _ => C
  have hbi : Integrable bound :=
    (integrableOn_const (C := C) (by simp)).integrable_indicator measurableSet_Icc
  have hcs : ∀ τ, Continuous (u τ) := fun τ => cu.comp (Continuous.prodMk_right τ)
  have hpos : ∀ τ ∈ Metric.ball τ₀ r, 0 < D * (t - τ) := by
    intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have : 0 < t - τ := by
      have := le_abs_self (τ - τ₀); simp only [r] at hτ; linarith
    positivity
  have hτ₀pos : 0 < D * (t - τ₀) := by have := sub_pos.2 hτ₀; positivity
  have hG : ∀ T a, Continuous fun x => heatKernel T (a - x) := fun T a =>
    (continuous_heatKernel T).comp (continuous_const.sub continuous_id)
  have hK1 : ∀ T a, Continuous fun x => hkD T (a - x) := fun T a =>
    (continuous_hkD T).comp (continuous_const.sub continuous_id)
  have hK2 : ∀ T a, Continuous fun x => hkDD T (a - x) := fun T a =>
    (continuous_hkDD T).comp (continuous_const.sub continuous_id)
  have hF'c : Continuous (F' τ₀) :=
    ((((hK2 _ _).const_smul (-D)).add ((hK1 _ _).const_smul c)).mul (hcs τ₀)).add
      ((hG _ _).mul (cut.comp (Continuous.prodMk_right τ₀)))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := τ₀)
    (F := fun τ x => heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * u τ x) (F' := F')
    (bound := bound) (Metric.ball_mem_nhds τ₀ hr)
    (Eventually.of_forall fun τ => ((hG _ _).mul (hcs τ)).aestronglyMeasurable)
    (((hG _ _).mul (hcs τ₀)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish (s0 τ₀)).mul_left)
    hF'c.aestronglyMeasurable ?_ hbi ?_
  · refine h.2.congr_deriv ?_
    set a := z + c * (t - τ₀)
    set T := D * (t - τ₀)
    have hcux : Continuous (ux τ₀) := cux.comp (Continuous.prodMk_right τ₀)
    have hcuxx : Continuous (uxx τ₀) := cuxx.comp (Continuous.prodMk_right τ₀)
    have hcf : Continuous (f τ₀) := by
      have e : f τ₀ = fun x => ut τ₀ x - D * uxx τ₀ x - c * ux τ₀ x := by
        funext x; rw [heq]; ring
      rw [e]
      exact ((cut.comp (Continuous.prodMk_right τ₀)).sub (hcuxx.const_smul D)).sub
        (hcux.const_smul c)
    have sf : ∀ x, R < |x| → f τ₀ x = 0 := fun x hx => by
      have := heq τ₀ x; rw [st τ₀ x hx, s2 τ₀ x hx, s1 τ₀ x hx] at this; linarith
    have ibp2 := integral_heatKernel_mul_deriv2 hτ₀pos a (hux τ₀) (huxx τ₀) hcux hcuxx
      (s0 τ₀) (s1 τ₀) (s2 τ₀)
    have ibp1 := integral_heatKernel_mul_deriv hτ₀pos a (hux τ₀) hcux (s0 τ₀) (s1 τ₀)
    have k0 := hasCompactSupport_of_vanish (s0 τ₀)
    have i1 : Integrable fun x => heatKernel T (a - x) * f τ₀ x :=
      ((hG _ _).mul hcf).integrable_of_hasCompactSupport (hasCompactSupport_of_vanish sf).mul_left
    have i2 : Integrable fun x => heatKernel T (a - x) * uxx τ₀ x :=
      ((hG _ _).mul hcuxx).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish (s2 τ₀)).mul_left
    have i3 : Integrable fun x => hkDD T (a - x) * u τ₀ x :=
      ((hK2 _ _).mul (hcs τ₀)).integrable_of_hasCompactSupport k0.mul_left
    have i4 : Integrable fun x => hkD T (a - x) * u τ₀ x :=
      ((hK1 _ _).mul (hcs τ₀)).integrable_of_hasCompactSupport k0.mul_left
    have i5 : Integrable fun x => heatKernel T (a - x) * ux τ₀ x :=
      ((hG _ _).mul hcux).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish (s1 τ₀)).mul_left
    have i23 : Integrable fun x => D * (heatKernel T (a - x) * uxx τ₀ x -
        hkDD T (a - x) * u τ₀ x) := (i2.sub i3).const_mul D
    have i45 : Integrable fun x => c * (hkD T (a - x) * u τ₀ x +
        heatKernel T (a - x) * ux τ₀ x) := (i4.add i5).const_mul c
    have e : F' τ₀ = fun x => heatKernel T (a - x) * f τ₀ x +
        D * (heatKernel T (a - x) * uxx τ₀ x - hkDD T (a - x) * u τ₀ x) +
        c * (hkD T (a - x) * u τ₀ x + heatKernel T (a - x) * ux τ₀ x) := by
      funext x; simp only [F', a, T]; rw [heq]; ring
    have i123 : Integrable fun x => heatKernel T (a - x) * f τ₀ x +
        D * (heatKernel T (a - x) * uxx τ₀ x - hkDD T (a - x) * u τ₀ x) := i1.add i23
    change ∫ x, F' τ₀ x = _
    simp only [e]
    rw [integral_add i123 i45, integral_add i1 i23, integral_const_mul,
      integral_const_mul, integral_sub i2 i3, integral_add i4 i5, ibp2, ibp1]
    ring
  · refine Eventually.of_forall fun x τ hτ => ?_
    by_cases hx : x ∈ Icc (-R) R
    · simp only [bound, indicator_of_mem hx]
      exact hC τ (Metric.ball_subset_closedBall hτ) x hx
    · have hR := lt_abs_of_not_mem_Icc hx
      simp only [bound, indicator_of_notMem hx, F', s0 τ x hR, st τ x hR]
      simp
  · refine Eventually.of_forall fun x τ hτ => ?_
    have hT : HasDerivAt (fun τ => D * (t - τ)) (-D) τ := by
      simpa using ((hasDerivAt_id τ).const_sub t).const_mul D
    have hy : HasDerivAt (fun τ => z + c * (t - τ) - x) (-c) τ := by
      simpa using ((((hasDerivAt_id τ).const_sub t).const_mul c).const_add z).sub_const x
    have h1 := hasDerivAt_heatKernel_comp hT hy (hpos τ hτ)
    exact (h1.mul (hut τ x)).congr_deriv (by simp only [F']; ring)

end ReactionDiffusionLib.Heat
