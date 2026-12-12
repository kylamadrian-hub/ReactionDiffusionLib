/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.DuhamelDriftDerivative

/-!
# The Duhamel representation with drift: the theorem

* `tendsto_conv_left_drift`: the approximate identity along the drifting centre
  `z + c(t − τ)`, by translation to `tendsto_conv_left`;
* `duhamel_isUnitStepRep_drift`: the representation for `u_t = D u_xx + c u_x + f`, `u` vanishing
  for `|x| > R`.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

private theorem tendsto_conv_left_drift {D c t z M : ℝ} (hD : 0 < D) {u : ℝ → ℝ → ℝ}
    (hu : Continuous (uncurry u)) (hM : ∀ τ x, |u τ x| ≤ M) :
    Tendsto (fun τ => ∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * u τ x)
      (𝓝[<] t) (𝓝 (u t z)) := by
  set v : ℝ → ℝ → ℝ := fun τ x => u τ (x + c * (t - τ))
  have hv : Continuous (uncurry v) := by
    have : uncurry v = uncurry u ∘ fun p : ℝ × ℝ => (p.1, p.2 + c * (t - p.1)) := rfl
    rw [this]; exact hu.comp (by fun_prop)
  have hvM : ∀ τ x, |v τ x| ≤ M := fun τ x => hM τ _
  have h := tendsto_conv_left (t := t) (z := z) hD hv hvM
  have hvt : v t z = u t z := by simp [v]
  rw [hvt] at h
  refine h.congr fun τ => ?_
  have := integral_add_right_eq_self (μ := volume)
    (fun x => heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * u τ x) (c * (t - τ))
  rw [← this]
  congr 1
  funext x
  simp only [v]
  congr 2
  ring

/-- **The Duhamel representation with drift** for functions with compact support in space. -/
theorem duhamel_isUnitStepRep_drift {D c s t R M : ℝ} (hD : 0 < D) (hst : s < t)
    {u ut ux uxx f : ℝ → ℝ → ℝ}
    (cu : Continuous (uncurry u)) (cut : Continuous (uncurry ut))
    (cux : Continuous (uncurry ux)) (cuxx : Continuous (uncurry uxx))
    (hut : ∀ τ x, HasDerivAt (fun τ => u τ x) (ut τ x) τ)
    (hux : ∀ τ x, HasDerivAt (u τ) (ux τ x) x) (huxx : ∀ τ x, HasDerivAt (ux τ) (uxx τ x) x)
    (hM : ∀ τ x, |u τ x| ≤ M)
    (s0 : ∀ τ x, R < |x| → u τ x = 0) (s1 : ∀ τ x, R < |x| → ux τ x = 0)
    (s2 : ∀ τ x, R < |x| → uxx τ x = 0) (st : ∀ τ x, R < |x| → ut τ x = 0)
    (heq : ∀ τ x, ut τ x = D * uxx τ x + c * ux τ x + f τ x) (z : ℝ) :
    u t z = (∫ x, heatKernel (D * (t - s)) (z + c * (t - s) - x) * u s x) +
      ∫ τ in s..t, ∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * f τ x := by
  set Φ : ℝ → ℝ := fun τ => ∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * u τ x
  set ψ : ℝ → ℝ := fun τ => ∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * f τ x
  set Ψ : ℝ → ℝ := fun τ => if τ < t then Φ τ else u t z
  have hΦ : ∀ τ, τ < t → HasDerivAt Φ (ψ τ) τ := fun τ hτ =>
    hasDerivAt_Phi_drift hD cu cut cux cuxx hut hux huxx s0 s1 s2 st heq hτ
  have hΨΦ : ∀ τ, τ < t → Ψ =ᶠ[𝓝 τ] Φ := fun τ hτ =>
    Filter.eventually_of_mem (Iio_mem_nhds hτ) fun σ hσ => by
      simp only [Ψ, Set.mem_Iio.1 hσ, ↓reduceIte]
  have hcont : ContinuousOn Ψ (Icc s t) := by
    intro τ hτ
    rcases hτ.2.lt_or_eq with hlt | heq'
    · exact ((hΦ τ hlt).continuousAt.congr (hΨΦ τ hlt).symm).continuousWithinAt
    · subst heq'
      have hlim := tendsto_conv_left_drift (t := τ) (z := z) (c := c) hD cu hM
      have h1 : ContinuousWithinAt Ψ (Iio τ) τ := by
        unfold ContinuousWithinAt
        have hv : Ψ τ = u τ z := by simp [Ψ]
        rw [hv]
        exact hlim.congr' (eventually_nhdsWithin_of_forall fun σ hσ => by
          simp only [Ψ, Φ, Set.mem_Iio.1 hσ, ↓reduceIte])
      exact (continuousWithinAt_Iio_iff_Iic.1 h1).mono Icc_subset_Iic_self
  have hder : ∀ τ ∈ Ioo s t, HasDerivAt Ψ (ψ τ) τ := fun τ hτ =>
    (hΦ τ hτ.2).congr_of_eventuallyEq (hΨΦ τ hτ.2)
  have hcf : Continuous (uncurry f) := by
    have e : uncurry f = fun p => uncurry ut p - D * uncurry uxx p - c * uncurry ux p := by
      funext p; simp only [uncurry]; rw [heq]; ring
    rw [e]; exact (cut.sub (cuxx.const_smul D)).sub (cux.const_smul c)
  have sf : ∀ τ x, R < |x| → f τ x = 0 := fun τ x hx => by
    have := heq τ x; rw [st τ x hx, s2 τ x hx, s1 τ x hx] at this; linarith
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
        heatKernel (D * (t - p.1)) (z + c * (t - p.1) - p.2) * f p.1 p.2 := by
      have h1 : Measurable fun p : ℝ × ℝ => (D * (t - p.1), z + c * (t - p.1) - p.2) := by
        fun_prop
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
