/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.LocalizedDuhamel

/-!
# Estimates for removing the cutoff

* `inv_sqrt_integral'`: `∫ₛᵗ (t − τ)^{−1/2} dτ = 2√(t − s)`;
* `intervalIntegrable_kernelInner`: `τ ↦ ∫ G(D(t − τ), z + c(t − τ) − x) h(τ, x) dx` is
  integrable on `[s, t]` for bounded measurable `h`;
* `abs_cutoffTail_le`: `|∫ G(T, a − x)(χ(x/R) − 1) h(x) dx| ≤ H (2T/√(πT))/(R − |a|)`;
* `abs_cutoffError_le`: `|cutoffError| ≤ M (D K₂/R² + |c| K₁/R + 2D (K₁/R)/√(πD(t − τ)))`.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

/-- `∫ₛᵗ (t − τ)^{−1/2} dτ = 2√(t − s)`. -/
theorem inv_sqrt_integral' {s t : ℝ} (hst : s ≤ t) :
    IntervalIntegrable (fun τ => 1 / √(t - τ)) volume s t ∧
      ∫ τ in s..t, 1 / √(t - τ) = 2 * √(t - s) := by
  set g : ℝ → ℝ := fun τ => -(2 * √(t - τ))
  have hcont : ContinuousOn g (Icc s t) := by
    simp only [g]; fun_prop
  have hderiv : ∀ τ ∈ Ioo s t, HasDerivAt g (1 / √(t - τ)) τ := by
    intro τ hτ
    have hpos : 0 < t - τ := by linarith [hτ.2]
    have h0 : HasDerivAt (fun x => t - x) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub t
    have h2 := ((h0.sqrt hpos.ne').const_mul 2).neg
    convert h2 using 1
    have : 0 < √(t - τ) := sqrt_pos.2 hpos
    field_simp
  have hpos : ∀ τ ∈ Ioo s t, 0 ≤ 1 / √(t - τ) := fun τ _ => by positivity
  have hint : IntervalIntegrable (fun τ => 1 / √(t - τ)) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hpos)
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hcont hderiv hint]
  simp [g]

theorem measurable_hkD : Measurable (fun p : ℝ × ℝ => hkD p.1 p.2) := by
  unfold hkD
  exact (measurable_snd.div (measurable_const.mul measurable_fst)).mul measurable_heatKernel

/-- Integrability in `τ` of a heat convolution of a bounded measurable `h`. -/
theorem intervalIntegrable_kernelInner {D c s t z F : ℝ} (hD : 0 < D) (hst : s ≤ t)
    {h : ℝ → ℝ → ℝ} (hm : Measurable (uncurry h)) (hb : ∀ τ x, |h τ x| ≤ F) :
    IntervalIntegrable (fun τ => ∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * h τ x)
      volume s t := by
  have hF : 0 ≤ F := (abs_nonneg _).trans (hb 0 0)
  have hsm : StronglyMeasurable fun τ =>
      ∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * h τ x := by
    have hmm : Measurable fun p : ℝ × ℝ =>
        heatKernel (D * (t - p.1)) (z + c * (t - p.1) - p.2) * h p.1 p.2 := by
      have h1 : Measurable fun p : ℝ × ℝ => (D * (t - p.1), z + c * (t - p.1) - p.2) := by
        fun_prop
      exact (measurable_heatKernel.comp h1).mul hm
    exact hmm.stronglyMeasurable.integral_prod_right'
  refine (intervalIntegrable_const (c := F)).mono_fun' hsm.aestronglyMeasurable ?_
  rw [uIoc_of_le hst]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun τ hτ => ?_)
  change ‖∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * h τ x‖ ≤ F
  rw [Real.norm_eq_abs]
  rcases hτ.2.lt_or_eq with hlt | heq
  · exact abs_heatConv_le (by have := sub_pos.2 hlt; positivity) (hb τ) _
  · subst heq; simp [heatKernel_zero, hF]

/-- **Tail of the cutoff**: `|∫ G(T, a − x)(χ(x/R) − 1) h(x) dx| ≤ H (2T/√(πT))/(R − |a|)`. -/
theorem abs_cutoffTail_le {T a R H : ℝ} (hT : 0 < T) (hR : |a| < R) {χ h : ℝ → ℝ}
    (hχ1 : ∀ x, |x| ≤ 1 → χ x = 1) (hχb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hH : ∀ x, |h x| ≤ H) :
    |∫ x, heatKernel T (a - x) * ((χ (x / R) - 1) * h x)| ≤
      H * (2 * T / √(π * T)) / (R - |a|) := by
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  have hRa : 0 < R - |a| := by linarith
  have hR0 : 0 < R := by linarith [abs_nonneg a]
  have hA : Integrable fun x => |a - x| * heatKernel T (a - x) := by
    have e : (fun y => |y| * heatKernel T y) = fun y => 2 * T * |hkD T y| := by
      funext y
      unfold hkD
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * T),
        abs_of_nonneg (heatKernel_nonneg _ y)]
      field_simp
    have : Integrable fun y => |y| * heatKernel T y := by
      rw [e]; exact (integrable_hkD hT).abs.const_mul _
    exact this.comp_sub_left a
  have hpt : ∀ x, |heatKernel T (a - x) * ((χ (x / R) - 1) * h x)| ≤
      H / (R - |a|) * (|a - x| * heatKernel T (a - x)) := by
    intro x
    have hG := heatKernel_nonneg T (a - x)
    rw [abs_mul, abs_mul, abs_of_nonneg hG]
    by_cases hx : |x| ≤ R
    · have : χ (x / R) = 1 := hχ1 _ (by rw [abs_div, abs_of_pos hR0, div_le_one hR0]; exact hx)
      rw [this, sub_self, abs_zero, zero_mul, mul_zero]
      positivity
    · push Not at hx
      have h1 : |χ (x / R) - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hχb (x / R)).1, (hχb (x / R)).2]
      have h2 : R - |a| ≤ |a - x| := by
        have := abs_sub_abs_le_abs_sub x a
        rw [abs_sub_comm] at this; linarith
      have h3 : 1 ≤ |a - x| / (R - |a|) := by rw [le_div_iff₀ hRa]; linarith
      calc heatKernel T (a - x) * (|χ (x / R) - 1| * |h x|)
          ≤ heatKernel T (a - x) * (1 * H) := by gcongr; exact hH x
        _ ≤ heatKernel T (a - x) * (|a - x| / (R - |a|) * H) := by gcongr
        _ = H / (R - |a|) * (|a - x| * heatKernel T (a - x)) := by ring
  calc |∫ x, heatKernel T (a - x) * ((χ (x / R) - 1) * h x)|
      ≤ ∫ x, |heatKernel T (a - x) * ((χ (x / R) - 1) * h x)| := abs_integral_le_integral_abs
    _ ≤ ∫ x, H / (R - |a|) * (|a - x| * heatKernel T (a - x)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (hA.const_mul _) (Eventually.of_forall hpt)
    _ = H * (2 * T / √(π * T)) / (R - |a|) := by
        rw [integral_const_mul,
          integral_sub_left_eq_self (fun y => |y| * heatKernel T y) volume a,
          integral_abs_mul_heatKernel hT]
        ring

/-- **The error term is `O(1/R)`.** -/
theorem abs_cutoffError_le {D c t z τ R M K₁ K₂ : ℝ} (hD : 0 < D) (hτ : τ < t) (hR : 0 < R)
    {χ₁ χ₂ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} (hM : ∀ x, |w τ x| ≤ M)
    (hK₁ : ∀ x, |χ₁ x| ≤ K₁) (hK₂ : ∀ x, |χ₂ x| ≤ K₂) :
    |cutoffError D c t z (fun x => χ₁ (x / R) / R) (fun x => χ₂ (x / R) / R ^ 2) w τ| ≤
      M * (D * (K₂ / R ^ 2) + |c| * (K₁ / R) +
        2 * D * (K₁ / R) * (1 / √(π * (D * (t - τ))))) := by
  set T := D * (t - τ)
  have hT : 0 < T := by have := sub_pos.2 hτ; positivity
  set a := z + c * (t - τ)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hK₁0 : 0 ≤ K₁ := (abs_nonneg _).trans (hK₁ 0)
  have hK₂0 : 0 ≤ K₂ := (abs_nonneg _).trans (hK₂ 0)
  have hG := integrable_heatKernel_sub hT a
  have hK : Integrable fun x => |hkD T (a - x)| := (integrable_hkD hT).abs.comp_sub_left a
  have hpt : ∀ x, |(D * heatKernel T (a - x) * (χ₂ (x / R) / R ^ 2) -
      c * heatKernel T (a - x) * (χ₁ (x / R) / R) +
      2 * D * hkD T (a - x) * (χ₁ (x / R) / R)) * w τ x| ≤
      M * ((D * (K₂ / R ^ 2) + |c| * (K₁ / R)) * heatKernel T (a - x) +
        2 * D * (K₁ / R) * |hkD T (a - x)|) := by
    intro x
    have hG0 := heatKernel_nonneg T (a - x)
    have b1 : |χ₁ (x / R) / R| ≤ K₁ / R := by
      rw [abs_div, abs_of_pos hR]; exact div_le_div_of_nonneg_right (hK₁ _) hR.le
    have b2 : |χ₂ (x / R) / R ^ 2| ≤ K₂ / R ^ 2 := by
      rw [abs_div, abs_of_pos (pow_pos hR 2)]
      exact div_le_div_of_nonneg_right (hK₂ _) (pow_pos hR 2).le
    rw [abs_mul]
    have hs : |D * heatKernel T (a - x) * (χ₂ (x / R) / R ^ 2) -
        c * heatKernel T (a - x) * (χ₁ (x / R) / R) +
        2 * D * hkD T (a - x) * (χ₁ (x / R) / R)| ≤
        (D * (K₂ / R ^ 2) + |c| * (K₁ / R)) * heatKernel T (a - x) +
          2 * D * (K₁ / R) * |hkD T (a - x)| := by
      calc _ ≤ |D * heatKernel T (a - x) * (χ₂ (x / R) / R ^ 2)| +
            |c * heatKernel T (a - x) * (χ₁ (x / R) / R)| +
            |2 * D * hkD T (a - x) * (χ₁ (x / R) / R)| := by
            refine (abs_add_le _ _).trans ?_
            gcongr
            exact abs_sub _ _
        _ ≤ D * heatKernel T (a - x) * (K₂ / R ^ 2) + |c| * heatKernel T (a - x) * (K₁ / R) +
            2 * D * |hkD T (a - x)| * (K₁ / R) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hD,
              abs_of_nonneg hG0, abs_of_pos (by positivity : (0 : ℝ) < 2 * D)]
            gcongr
        _ = _ := by ring
    calc _ ≤ ((D * (K₂ / R ^ 2) + |c| * (K₁ / R)) * heatKernel T (a - x) +
          2 * D * (K₁ / R) * |hkD T (a - x)|) * M :=
          mul_le_mul hs (hM x) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  unfold cutoffError
  calc _ ≤ ∫ x, |(D * heatKernel T (a - x) * (χ₂ (x / R) / R ^ 2) -
        c * heatKernel T (a - x) * (χ₁ (x / R) / R) +
        2 * D * hkD T (a - x) * (χ₁ (x / R) / R)) * w τ x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, M * ((D * (K₂ / R ^ 2) + |c| * (K₁ / R)) * heatKernel T (a - x) +
          2 * D * (K₁ / R) * |hkD T (a - x)|) :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (((hG.const_mul _).add (hK.const_mul _)).const_mul M) (Eventually.of_forall hpt)
    _ = M * (D * (K₂ / R ^ 2) + |c| * (K₁ / R) + 2 * D * (K₁ / R) * (1 / √(π * T))) := by
        rw [integral_const_mul, integral_add (hG.const_mul _) (hK.const_mul _),
          integral_const_mul, integral_const_mul, integral_heatKernel_sub hT,
          integral_sub_left_eq_self (fun y => |hkD T y|) volume a, integral_abs_hkD hT]
        ring

end ReactionDiffusionLib.Heat
