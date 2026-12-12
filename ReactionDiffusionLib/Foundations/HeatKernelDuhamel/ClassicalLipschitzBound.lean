/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.BoundedClassicalIsMild

/-!
# Uniform Lipschitz bound for bounded classical solutions

`classical_lipschitz`: a bounded classical solution of `w_t = D w_xx + c w_x + g` with
`|w| ≤ M`, `|g| ≤ F` satisfies `|w(t, z₁) − w(t, z₂)| ≤ (M + 2F)/√(πD) · |z₁ − z₂|` for all
`t`, `z₁`, `z₂`. The constant depends only on `D`, `M`, `F`; it is uniform over all space and time
translates. Proof: the Duhamel formula (`mild_of_classical`) over the unit step `[t − 1, t]`,
then `abs_conv_sub_conv_le` and `duhamelStep_lipschitz`.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

theorem classical_lipschitz {D c M F : ℝ} (hD : 0 < D) {w wt wx wxx g : ℝ → ℝ → ℝ}
    (cw : Continuous (uncurry w)) (cwt : Continuous (uncurry wt))
    (cwx : Continuous (uncurry wx)) (cwxx : Continuous (uncurry wxx))
    (cg : Continuous (uncurry g))
    (hwt : ∀ τ x, HasDerivAt (fun τ => w τ x) (wt τ x) τ)
    (hwx : ∀ τ x, HasDerivAt (w τ) (wx τ x) x) (hwxx : ∀ τ x, HasDerivAt (wx τ) (wxx τ x) x)
    (hM : ∀ τ x, |w τ x| ≤ M) (hF : ∀ τ x, |g τ x| ≤ F)
    (heq : ∀ τ x, wt τ x = D * wxx τ x + c * wx τ x + g τ x) (t z₁ z₂ : ℝ) :
    |w t z₁ - w t z₂| ≤ (M + 2 * F) / √(π * D) * |z₁ - z₂| := by
  have hst : t - 1 < t := by linarith
  have e1 := mild_of_classical (s := t - 1) hD hst cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq z₁
  have e2 := mild_of_classical (s := t - 1) hD hst cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq z₂
  have h1 : t - (t - 1) = 1 := by ring
  rw [h1, mul_one, mul_one] at e1 e2
  -- the Duhamel terms as `duhamelStep` over the unit step
  set g' : ℝ → ℝ → ℝ := fun σ x => g (σ + (t - 1)) x
  have hduh : ∀ z, (∫ τ in (t - 1)..t, ∫ x,
      heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * g τ x) = duhamelStep D c 1 g' z := by
    intro z
    unfold duhamelStep
    have := intervalIntegral.integral_comp_add_right
      (fun τ => ∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * g τ x) (t - 1)
      (a := 0) (b := 1)
    simp only [zero_add, show (1 : ℝ) + (t - 1) = t by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp only [g']
    congr 1; funext x; congr 3 <;> ring
  rw [hduh] at e1 e2
  rw [e1, e2]
  have hg'm : Measurable (uncurry g') :=
    (cg.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + (t - 1), p.2))).measurable
  have ha := abs_conv_sub_conv_le (t := D) hD
    (cw.comp (Continuous.prodMk_right (t - 1))).aestronglyMeasurable (hM (t - 1))
    (z₁ + c) (z₂ + c)
  have hb := duhamelStep_lipschitz (c := c) (h := 1) hD zero_le_one hg'm (fun τ x => hF _ x) z₁ z₂
  rw [show z₁ + c - (z₂ + c) = z₁ - z₂ by ring] at ha
  rw [sqrt_one] at hb
  have hsq : 0 < √(π * D) := sqrt_pos.2 (by positivity)
  calc _ = |((∫ x, heatKernel D (z₁ + c - x) * w (t - 1) x) -
          ∫ x, heatKernel D (z₂ + c - x) * w (t - 1) x) +
        (duhamelStep D c 1 g' z₁ - duhamelStep D c 1 g' z₂)| := by ring_nf
    _ ≤ M * (|z₁ - z₂| / √(π * D)) + F * |z₁ - z₂| / √(π * D) * (2 * 1) :=
        (abs_add_le _ _).trans (add_le_add ha hb)
    _ = (M + 2 * F) / √(π * D) * |z₁ - z₂| := by field_simp

end ReactionDiffusionLib.Heat
