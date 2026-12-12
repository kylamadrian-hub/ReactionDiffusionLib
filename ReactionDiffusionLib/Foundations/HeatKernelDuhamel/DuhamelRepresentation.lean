/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.HeatApproxIdentity
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The Duhamel representation

For `u ∈ C^{1,2}(ℝ²)` vanishing for `|x| > R`, bounded, with `u_t = D u_xx + f`:

    u(t, z) = ∫ G(D(t − s), z − x) u(s, x) dx + ∫ₛᵗ ∫ G(D(t − τ), z − x) f(τ, x) dx dτ

(`duhamel_isUnitStepRep`). The proof differentiates `Φ(τ) = ∫ G(D(t − τ), z − x) u(τ, x) dx` under
the integral (`hasDerivAt_Phi`), moves both space derivatives onto the kernel
(`integral_heatKernel_mul_deriv2`), and closes at `τ = t` with the approximate identity
(`tendsto_conv_left`).
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

theorem lt_abs_of_not_mem_Icc {R x : ℝ} (hx : x ∉ Icc (-R) R) : R < |x| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · rw [lt_abs]; right; linarith
  · rw [lt_abs]; left; exact h

/-- The `τ`-derivative of `G(D(t − τ), z − x)`. -/
theorem hasDerivAt_heatKernel_back {D t z x τ : ℝ} (hT : 0 < D * (t - τ)) :
    HasDerivAt (fun τ => heatKernel (D * (t - τ)) (z - x))
      (hkDD (D * (t - τ)) (z - x) * (-D)) τ := by
  have hl : HasDerivAt (fun τ => D * (t - τ)) (-D) τ := by
    have := ((hasDerivAt_id τ).const_sub t).const_mul D
    simpa using this
  exact (hasDerivAt_heatKernel_time hT (z - x)).comp τ hl

/-- **Domination** for `∂_τ` of the integrand of `Φ` near `τ₀ < t`. -/
private theorem exists_bound_dPhi {D t z R τ₀ : ℝ} (hD : 0 < D) (hτ₀ : τ₀ < t) {u ut : ℝ → ℝ → ℝ}
    (cu : Continuous (uncurry u)) (cut : Continuous (uncurry ut)) :
    ∃ C, ∀ τ ∈ Metric.closedBall τ₀ ((t - τ₀) / 2), ∀ x ∈ Icc (-R) R,
      ‖-D * hkDD (D * (t - τ)) (z - x) * u τ x +
        heatKernel (D * (t - τ)) (z - x) * ut τ x‖ ≤ C := by
  set K := Metric.closedBall τ₀ ((t - τ₀) / 2) ×ˢ Icc (-R) R
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hc : ContinuousOn (fun p : ℝ × ℝ => -D * hkDD (D * (t - p.1)) (z - p.2) * u p.1 p.2 +
      heatKernel (D * (t - p.1)) (z - p.2) * ut p.1 p.2) K := by
    intro p hp
    have hp1 : p.1 ≤ τ₀ + (t - τ₀) / 2 := by
      have := hp.1
      rw [Metric.mem_closedBall, Real.dist_eq] at this
      linarith [le_abs_self (p.1 - τ₀)]
    have hpos : 0 < D * (t - p.1) := by
      have : 0 < t - p.1 := by linarith
      positivity
    have hm : Continuous fun q : ℝ × ℝ => (D * (t - q.1), z - q.2) := by fun_prop
    have h1 : ContinuousAt (fun q : ℝ × ℝ => hkDD (D * (t - q.1)) (z - q.2)) p :=
      ContinuousAt.comp (f := fun q : ℝ × ℝ => (D * (t - q.1), z - q.2)) (x := p)
        (continuousAt_hkDD (p := (D * (t - p.1), z - p.2)) hpos) hm.continuousAt
    have h2 : ContinuousAt (fun q : ℝ × ℝ => heatKernel (D * (t - q.1)) (z - q.2)) p :=
      ContinuousAt.comp (f := fun q : ℝ × ℝ => (D * (t - q.1), z - q.2)) (x := p)
        (continuousAt_heatKernel (p := (D * (t - p.1), z - p.2)) hpos) hm.continuousAt
    have h3 : ContinuousAt (fun q : ℝ × ℝ => u q.1 q.2) p := cu.continuousAt
    have h4 : ContinuousAt (fun q : ℝ × ℝ => ut q.1 q.2) p := cut.continuousAt
    exact (((continuousAt_const.mul h1).mul h3).add (h2.mul h4)).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨C, fun τ hτ x hx => hC (τ, x) ⟨hτ, hx⟩⟩

/-- **`Φ' = ∫ G f`** for `τ < t`. -/
private theorem hasDerivAt_Phi {D t z R : ℝ} (hD : 0 < D) {u ut ux uxx f : ℝ → ℝ → ℝ}
    (cu : Continuous (uncurry u)) (cut : Continuous (uncurry ut))
    (cux : Continuous (uncurry ux)) (cuxx : Continuous (uncurry uxx))
    (hut : ∀ τ x, HasDerivAt (fun τ => u τ x) (ut τ x) τ)
    (hux : ∀ τ x, HasDerivAt (u τ) (ux τ x) x) (huxx : ∀ τ x, HasDerivAt (ux τ) (uxx τ x) x)
    (s0 : ∀ τ x, R < |x| → u τ x = 0) (s1 : ∀ τ x, R < |x| → ux τ x = 0)
    (s2 : ∀ τ x, R < |x| → uxx τ x = 0) (st : ∀ τ x, R < |x| → ut τ x = 0)
    (heq : ∀ τ x, ut τ x = D * uxx τ x + f τ x) {τ₀ : ℝ} (hτ₀ : τ₀ < t) :
    HasDerivAt (fun τ => ∫ x, heatKernel (D * (t - τ)) (z - x) * u τ x)
      (∫ x, heatKernel (D * (t - τ₀)) (z - x) * f τ₀ x) τ₀ := by
  set r := (t - τ₀) / 2
  have hr : 0 < r := by simp only [r]; linarith
  set F' : ℝ → ℝ → ℝ := fun τ x => -D * hkDD (D * (t - τ)) (z - x) * u τ x +
    heatKernel (D * (t - τ)) (z - x) * ut τ x
  obtain ⟨C, hC⟩ := exists_bound_dPhi (z := z) (R := R) hD hτ₀ cu cut
  set bound : ℝ → ℝ := (Icc (-R) R).indicator fun _ => C
  have hbi : Integrable bound :=
    (integrableOn_const (C := C) (by simp)).integrable_indicator measurableSet_Icc
  have hcont_slice : ∀ τ, Continuous (u τ) := fun τ => cu.comp (Continuous.prodMk_right τ)
  have hpos : ∀ τ ∈ Metric.ball τ₀ r, 0 < D * (t - τ) := by
    intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have : 0 < t - τ := by
      have := le_abs_self (τ - τ₀); simp only [r] at hτ; linarith
    positivity
  have hτ₀pos : 0 < D * (t - τ₀) := by have := sub_pos.2 hτ₀; positivity
  have hG : ∀ T, Continuous fun x => heatKernel T (z - x) := fun T =>
    (continuous_heatKernel T).comp (continuous_const.sub continuous_id)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := τ₀)
    (F := fun τ x => heatKernel (D * (t - τ)) (z - x) * u τ x) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds τ₀ hr)
    (Eventually.of_forall fun τ => ((hG _).mul (hcont_slice τ)).aestronglyMeasurable)
    (((hG _).mul (hcont_slice τ₀)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish (s0 τ₀)).mul_left)
    ((((continuous_hkDD _).comp (continuous_const.sub continuous_id)).const_smul (-D)
      |>.mul (hcont_slice τ₀) |>.add ((hG _).mul (cut.comp (Continuous.prodMk_right τ₀)))
      ).aestronglyMeasurable) ?_ hbi ?_
  · refine h.2.congr_deriv ?_
    -- `∫ F' τ₀ = ∫ G f`
    have hcux : Continuous (ux τ₀) := cux.comp (Continuous.prodMk_right τ₀)
    have hcuxx : Continuous (uxx τ₀) := cuxx.comp (Continuous.prodMk_right τ₀)
    have hcf : Continuous (f τ₀) := by
      have e : f τ₀ = fun x => ut τ₀ x - D * uxx τ₀ x := by
        funext x; rw [heq]; ring
      rw [e]; exact (cut.comp (Continuous.prodMk_right τ₀)).sub (hcuxx.const_smul D)
    have sf : ∀ x, R < |x| → f τ₀ x = 0 := fun x hx => by
      have := heq τ₀ x; rw [st τ₀ x hx, s2 τ₀ x hx] at this; linarith
    have hibp := integral_heatKernel_mul_deriv2 hτ₀pos z (hux τ₀) (huxx τ₀) hcux hcuxx
      (s0 τ₀) (s1 τ₀) (s2 τ₀)
    have i1 : Integrable fun x => heatKernel (D * (t - τ₀)) (z - x) * f τ₀ x :=
      ((hG _).mul hcf).integrable_of_hasCompactSupport (hasCompactSupport_of_vanish sf).mul_left
    have i2 : Integrable fun x => heatKernel (D * (t - τ₀)) (z - x) * uxx τ₀ x :=
      ((hG _).mul hcuxx).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish (s2 τ₀)).mul_left
    have i3 : Integrable fun x => hkDD (D * (t - τ₀)) (z - x) * u τ₀ x :=
      (((continuous_hkDD _).comp (continuous_const.sub continuous_id)).mul
        (hcont_slice τ₀)).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish (s0 τ₀)).mul_left
    have e : F' τ₀ = fun x => heatKernel (D * (t - τ₀)) (z - x) * f τ₀ x +
        D * (heatKernel (D * (t - τ₀)) (z - x) * uxx τ₀ x -
          hkDD (D * (t - τ₀)) (z - x) * u τ₀ x) := by
      funext x; simp only [F']; rw [heq]; ring
    have i23 : Integrable fun x => D * (heatKernel (D * (t - τ₀)) (z - x) * uxx τ₀ x -
        hkDD (D * (t - τ₀)) (z - x) * u τ₀ x) := (i2.sub i3).const_mul D
    change ∫ x, F' τ₀ x = _
    simp only [e]
    rw [integral_add i1 i23, integral_const_mul, integral_sub i2 i3, hibp, sub_self, mul_zero,
      add_zero]
  · refine Eventually.of_forall fun x τ hτ => ?_
    by_cases hx : x ∈ Icc (-R) R
    · simp only [bound, indicator_of_mem hx]
      exact hC τ (Metric.ball_subset_closedBall hτ) x hx
    · have hR := lt_abs_of_not_mem_Icc hx
      simp only [bound, indicator_of_notMem hx, F', s0 τ x hR, st τ x hR]
      simp
  · refine Eventually.of_forall fun x τ hτ => ?_
    have h1 := hasDerivAt_heatKernel_back (z := z) (x := x) (hpos τ hτ)
    exact (h1.mul (hut τ x)).congr_deriv (by simp only [F']; ring)

/-- **The Duhamel representation** for functions with compact support in space. -/
theorem duhamel_isUnitStepRep {D s t R M : ℝ} (hD : 0 < D) (hst : s < t) {u ut ux uxx f : ℝ → ℝ → ℝ}
    (cu : Continuous (uncurry u)) (cut : Continuous (uncurry ut))
    (cux : Continuous (uncurry ux)) (cuxx : Continuous (uncurry uxx))
    (hut : ∀ τ x, HasDerivAt (fun τ => u τ x) (ut τ x) τ)
    (hux : ∀ τ x, HasDerivAt (u τ) (ux τ x) x) (huxx : ∀ τ x, HasDerivAt (ux τ) (uxx τ x) x)
    (hM : ∀ τ x, |u τ x| ≤ M)
    (s0 : ∀ τ x, R < |x| → u τ x = 0) (s1 : ∀ τ x, R < |x| → ux τ x = 0)
    (s2 : ∀ τ x, R < |x| → uxx τ x = 0) (st : ∀ τ x, R < |x| → ut τ x = 0)
    (heq : ∀ τ x, ut τ x = D * uxx τ x + f τ x) (z : ℝ) :
    u t z = (∫ x, heatKernel (D * (t - s)) (z - x) * u s x) +
      ∫ τ in s..t, ∫ x, heatKernel (D * (t - τ)) (z - x) * f τ x := by
  set Φ : ℝ → ℝ := fun τ => ∫ x, heatKernel (D * (t - τ)) (z - x) * u τ x
  set ψ : ℝ → ℝ := fun τ => ∫ x, heatKernel (D * (t - τ)) (z - x) * f τ x
  set Ψ : ℝ → ℝ := fun τ => if τ < t then Φ τ else u t z
  have hΦ : ∀ τ, τ < t → HasDerivAt Φ (ψ τ) τ := fun τ hτ =>
    hasDerivAt_Phi hD cu cut cux cuxx hut hux huxx s0 s1 s2 st heq hτ
  have hΨΦ : ∀ τ, τ < t → Ψ =ᶠ[𝓝 τ] Φ := fun τ hτ =>
    Filter.eventually_of_mem (Iio_mem_nhds hτ) fun σ hσ => by
      simp only [Ψ, Set.mem_Iio.1 hσ, ↓reduceIte]
  -- continuity of `Ψ` on `[s, t]`
  have hcont : ContinuousOn Ψ (Icc s t) := by
    intro τ hτ
    rcases hτ.2.lt_or_eq with hlt | heq'
    · exact ((hΦ τ hlt).continuousAt.congr (hΨΦ τ hlt).symm).continuousWithinAt
    · subst heq'
      have hlim := tendsto_conv_left (t := τ) (z := z) hD cu hM
      have h1 : ContinuousWithinAt Ψ (Iio τ) τ := by
        unfold ContinuousWithinAt
        have hv : Ψ τ = u τ z := by simp [Ψ]
        rw [hv]
        exact hlim.congr' (eventually_nhdsWithin_of_forall fun σ hσ => by
          simp only [Ψ, Φ, Set.mem_Iio.1 hσ, ↓reduceIte])
      exact (continuousWithinAt_Iio_iff_Iic.1 h1).mono Icc_subset_Iic_self
  have hder : ∀ τ ∈ Ioo s t, HasDerivAt Ψ (ψ τ) τ := fun τ hτ =>
    (hΦ τ hτ.2).congr_of_eventuallyEq (hΨΦ τ hτ.2)
  -- integrability of `ψ`
  have hcf : Continuous (uncurry f) := by
    have e : uncurry f = fun p => uncurry ut p - D * uncurry uxx p := by
      funext p; simp only [uncurry]; rw [heq]; ring
    rw [e]; exact cut.sub (cuxx.const_smul D)
  have sf : ∀ τ x, R < |x| → f τ x = 0 := fun τ x hx => by
    have := heq τ x; rw [st τ x hx, s2 τ x hx] at this; linarith
  obtain ⟨F₀, hF₀⟩ := (isCompact_Icc.prod (isCompact_Icc (a := -R) (b := R)))
    |>.exists_bound_of_continuousOn (s := Icc s t ×ˢ Icc (-R) R) hcf.continuousOn
  have hfb : ∀ τ ∈ Icc s t, ∀ x, |f τ x| ≤ max F₀ 0 := by
    intro τ hτ x
    by_cases hx : x ∈ Icc (-R) R
    · have := hF₀ (τ, x) ⟨hτ, hx⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · rw [sf τ x (lt_abs_of_not_mem_Icc hx), abs_zero]; exact le_max_right _ _
  have hψm : StronglyMeasurable ψ := by
    have hm : Measurable fun p : ℝ × ℝ =>
        heatKernel (D * (t - p.1)) (z - p.2) * f p.1 p.2 := by
      have h1 : Measurable fun p : ℝ × ℝ => (D * (t - p.1), z - p.2) := by fun_prop
      exact (measurable_heatKernel.comp h1).mul hcf.measurable
    exact hm.stronglyMeasurable.integral_prod_right'
  have hint : IntervalIntegrable ψ volume s t := by
    refine (intervalIntegrable_const (c := max F₀ 0)).mono_fun' hψm.aestronglyMeasurable ?_
    rw [uIoc_of_le hst.le]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun τ hτ => ?_)
    change ‖ψ τ‖ ≤ max F₀ 0
    rw [Real.norm_eq_abs]
    rcases hτ.2.lt_or_eq with hlt | heq'
    · exact abs_heatConv_le (by have := sub_pos.2 hlt; positivity)
        (hfb τ ⟨hτ.1.le, hτ.2⟩) _
    · subst heq'; simp [ψ, heatKernel_zero]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst.le hcont hder hint
  have hΨt : Ψ t = u t z := by simp [Ψ]
  have hΨs : Ψ s = Φ s := by simp only [Ψ, hst, ↓reduceIte]
  rw [hΨt, hΨs] at hftc
  change u t z = Φ s + ∫ τ in s..t, ψ τ
  linarith

end ReactionDiffusionLib.Heat
