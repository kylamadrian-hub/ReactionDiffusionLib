/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.HeatConvTranslation
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Duhamel term is uniformly Lipschitz in space

For `w_t = D w_yy + c w_y + g` the Duhamel representation over a time step `h` is

    w(s + h, y) = ∫ G(Dh, y + ch − x) w(s, x) dx + duhamelStep D c h g(s + ·) y,
    duhamelStep D c h g y = ∫₀ʰ ∫ G(D(h − τ), y + c(h − τ) − x) g(τ, x) dx dτ.

For `|w| ≤ M`, `|g| ≤ F` (`g` jointly measurable) both terms are Lipschitz in `y`:

* `abs_conv_sub_conv_le` (`HeatConvTranslation`): the first with constant `M/√(πDh)`;
* `duhamelStep_lipschitz`: the second with constant `F · 2√h/√(πD)`, using
  `∫₀ʰ (h − τ)^{−1/2} dτ = 2√h` (`inv_sqrt_integral`).

These are the uniform spatial moduli behind the Arzelà–Ascoli step.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

theorem measurable_heatKernel : Measurable (fun p : ℝ × ℝ => heatKernel p.1 p.2) := by
  unfold heatKernel
  fun_prop

theorem heatKernel_zero (x : ℝ) : heatKernel 0 x = 0 := by
  simp [heatKernel]

/-- `∫₀ʰ (h − τ)^{−1/2} dτ = 2√h`. -/
theorem inv_sqrt_integral {h : ℝ} (hh : 0 ≤ h) :
    IntervalIntegrable (fun τ => 1 / √(h - τ)) volume 0 h ∧
      ∫ τ in (0 : ℝ)..h, 1 / √(h - τ) = 2 * √h := by
  set g : ℝ → ℝ := fun τ => -(2 * √(h - τ))
  have hcont : ContinuousOn g (Icc 0 h) := by
    simp only [g]; fun_prop
  have hderiv : ∀ τ ∈ Ioo 0 h, HasDerivAt g (1 / √(h - τ)) τ := by
    intro τ hτ
    have hpos : 0 < h - τ := by linarith [hτ.2]
    have h0 : HasDerivAt (fun x => h - x) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub h
    have h1 := h0.sqrt hpos.ne'
    have h2 := (h1.const_mul 2).neg
    convert h2 using 1
    have : 0 < √(h - τ) := sqrt_pos.2 hpos
    field_simp
  have hpos : ∀ τ ∈ Ioo 0 h, 0 ≤ 1 / √(h - τ) := fun τ _ => by positivity
  have hint : IntervalIntegrable (fun τ => 1 / √(h - τ)) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hpos)
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh hcont hderiv hint]
  simp [g]

/-- The Duhamel term over a step of length `h`. -/
@[expose] noncomputable def duhamelStep (D c h : ℝ) (g : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..h, ∫ x, heatKernel (D * (h - τ)) (y + c * (h - τ) - x) * g τ x

/-- The inner integral, as a function of `τ`. -/
@[expose] noncomputable def duhamelInner (D c h : ℝ) (g : ℝ → ℝ → ℝ) (y τ : ℝ) : ℝ :=
  ∫ x, heatKernel (D * (h - τ)) (y + c * (h - τ) - x) * g τ x

theorem stronglyMeasurable_duhamelInner {D c h : ℝ} {g : ℝ → ℝ → ℝ} (hg : Measurable (uncurry g))
    (y : ℝ) : StronglyMeasurable (duhamelInner D c h g y) := by
  have hm : Measurable fun p : ℝ × ℝ =>
      heatKernel (D * (h - p.1)) (y + c * (h - p.1) - p.2) * g p.1 p.2 := by
    have h1 : Measurable fun p : ℝ × ℝ => (D * (h - p.1), y + c * (h - p.1) - p.2) := by
      fun_prop
    exact (measurable_heatKernel.comp h1).mul hg
  exact hm.stronglyMeasurable.integral_prod_right'

theorem abs_duhamelInner_le {D c h F : ℝ} {g : ℝ → ℝ → ℝ} (hD : 0 < D)
    (hgF : ∀ τ x, |g τ x| ≤ F) (y : ℝ) {τ : ℝ} (hτ : τ ≤ h) :
    |duhamelInner D c h g y τ| ≤ F := by
  have hF : 0 ≤ F := (abs_nonneg _).trans (hgF 0 0)
  unfold duhamelInner
  rcases hτ.lt_or_eq with hlt | heq
  · exact abs_heatConv_le (by have := sub_pos.2 hlt; positivity) (hgF τ) _
  · subst heq; simp [heatKernel_zero, hF]

theorem intervalIntegrable_duhamelInner {D c h F : ℝ} {g : ℝ → ℝ → ℝ} (hD : 0 < D) (hh : 0 ≤ h)
    (hg : Measurable (uncurry g)) (hgF : ∀ τ x, |g τ x| ≤ F) (y : ℝ) :
    IntervalIntegrable (duhamelInner D c h g y) volume 0 h := by
  refine (intervalIntegrable_const (c := F)).mono_fun'
    (stronglyMeasurable_duhamelInner hg y).aestronglyMeasurable ?_
  rw [uIoc_of_le hh]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun τ hτ => ?_)
  change ‖duhamelInner D c h g y τ‖ ≤ F
  rw [Real.norm_eq_abs]
  exact abs_duhamelInner_le hD hgF y hτ.2

/-- **The Duhamel term is Lipschitz in space**, with constant `F · 2√h/√(πD)`. -/
theorem duhamelStep_lipschitz {D c h F : ℝ} {g : ℝ → ℝ → ℝ} (hD : 0 < D) (hh : 0 ≤ h)
    (hg : Measurable (uncurry g)) (hgF : ∀ τ x, |g τ x| ≤ F) (y₁ y₂ : ℝ) :
    |duhamelStep D c h g y₁ - duhamelStep D c h g y₂| ≤ F * |y₁ - y₂| / √(π * D) * (2 * √h) := by
  have hF : 0 ≤ F := (abs_nonneg _).trans (hgF 0 0)
  obtain ⟨hii, hiv⟩ := inv_sqrt_integral hh
  set K := F * |y₁ - y₂| / √(π * D)
  have hK : 0 ≤ K := by positivity
  have i1 := intervalIntegrable_duhamelInner (c := c) hD hh hg hgF y₁
  have i2 := intervalIntegrable_duhamelInner (c := c) hD hh hg hgF y₂
  have e : duhamelStep D c h g y₁ - duhamelStep D c h g y₂ =
      ∫ τ in (0 : ℝ)..h, (duhamelInner D c h g y₁ τ - duhamelInner D c h g y₂ τ) := by
    rw [intervalIntegral.integral_sub i1 i2]; rfl
  rw [e]
  have hpt : ∀ τ ∈ Icc (0 : ℝ) h,
      |duhamelInner D c h g y₁ τ - duhamelInner D c h g y₂ τ| ≤ K * (1 / √(h - τ)) := by
    intro τ hτ
    rcases hτ.2.lt_or_eq with hlt | heq
    · have hs : 0 < h - τ := sub_pos.2 hlt
      have h1 := abs_conv_sub_conv_le (t := D * (h - τ)) (by positivity)
        ((hg.comp measurable_prodMk_left).aestronglyMeasurable) (hgF τ)
        (y₁ + c * (h - τ)) (y₂ + c * (h - τ))
      have hab : y₁ + c * (h - τ) - (y₂ + c * (h - τ)) = y₁ - y₂ := by ring
      rw [hab] at h1
      have hsq : √(π * (D * (h - τ))) = √(π * D) * √(h - τ) := by
        rw [← mul_assoc, sqrt_mul (by positivity)]
      unfold duhamelInner
      calc _ ≤ F * (|y₁ - y₂| / √(π * (D * (h - τ)))) := h1
        _ = K * (1 / √(h - τ)) := by
          rw [hsq]
          have : 0 < √(h - τ) := sqrt_pos.2 hs
          have : 0 < √(π * D) := sqrt_pos.2 (by positivity)
          simp only [K]; field_simp
    · subst heq
      simp [duhamelInner, heatKernel_zero]
  calc |∫ τ in (0 : ℝ)..h, (duhamelInner D c h g y₁ τ - duhamelInner D c h g y₂ τ)|
      ≤ ∫ τ in (0 : ℝ)..h, |duhamelInner D c h g y₁ τ - duhamelInner D c h g y₂ τ| :=
        intervalIntegral.abs_integral_le_integral_abs hh
    _ ≤ ∫ τ in (0 : ℝ)..h, K * (1 / √(h - τ)) :=
        intervalIntegral.integral_mono_on hh (i1.sub i2).abs (hii.const_mul K) hpt
    _ = K * (2 * √h) := by rw [intervalIntegral.integral_const_mul, hiv]

end ReactionDiffusionLib.Heat
