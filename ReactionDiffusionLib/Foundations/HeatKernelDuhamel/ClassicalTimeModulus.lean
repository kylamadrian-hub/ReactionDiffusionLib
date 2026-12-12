/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.ClassicalLipschitzBound

/-!
# Uniform time modulus for bounded classical solutions

`classical_time_modulus`: for `t₁ < t₂`, `h = t₂ − t₁`,

    |w(t₂, z) − w(t₁, z)| ≤ L (|c| h + 2Dh/√(πDh)) + F h,   L = (M + 2F)/√(πD),

so `w` is `½`-Hölder in time, uniformly over all translates. Proof: the Duhamel formula on
`[t₁, t₂]` (`mild_of_classical`), the semigroup estimate for Lipschitz data
(`conv_sub_self_le` with `classical_lipschitz`) and `abs_duhamelStep_le`.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

theorem classical_time_modulus {D c M F : ℝ} (hD : 0 < D) {w wt wx wxx g : ℝ → ℝ → ℝ}
    (cw : Continuous (uncurry w)) (cwt : Continuous (uncurry wt))
    (cwx : Continuous (uncurry wx)) (cwxx : Continuous (uncurry wxx))
    (cg : Continuous (uncurry g))
    (hwt : ∀ τ x, HasDerivAt (fun τ => w τ x) (wt τ x) τ)
    (hwx : ∀ τ x, HasDerivAt (w τ) (wx τ x) x) (hwxx : ∀ τ x, HasDerivAt (wx τ) (wxx τ x) x)
    (hM : ∀ τ x, |w τ x| ≤ M) (hF : ∀ τ x, |g τ x| ≤ F)
    (heq : ∀ τ x, wt τ x = D * wxx τ x + c * wx τ x + g τ x) {t₁ t₂ : ℝ} (h12 : t₁ < t₂)
    (z : ℝ) :
    |w t₂ z - w t₁ z| ≤
      (M + 2 * F) / √(π * D) * (|c| * (t₂ - t₁) +
        2 * (D * (t₂ - t₁)) / √(π * (D * (t₂ - t₁)))) + F * (t₂ - t₁) := by
  set h := t₂ - t₁
  have hh : 0 < h := sub_pos.2 h12
  have e := mild_of_classical (s := t₁) hD h12 cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq z
  set g' : ℝ → ℝ → ℝ := fun σ x => g (σ + t₁) x
  have hduh : (∫ τ in t₁..t₂, ∫ x,
      heatKernel (D * (t₂ - τ)) (z + c * (t₂ - τ) - x) * g τ x) = duhamelStep D c h g' z := by
    unfold duhamelStep
    have := intervalIntegral.integral_comp_add_right
      (fun τ => ∫ x, heatKernel (D * (t₂ - τ)) (z + c * (t₂ - τ) - x) * g τ x) t₁
      (a := 0) (b := h)
    simp only [zero_add, show h + t₁ = t₂ by simp only [h]; ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp only [g']
    congr 1; funext x; congr 3 <;> simp only [h] <;> ring
  rw [hduh] at e
  have hlip : ∀ x y, |w t₁ x - w t₁ y| ≤ (M + 2 * F) / √(π * D) * |x - y| := fun x y =>
    classical_lipschitz hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq t₁ x y
  have hcont : Continuous (w t₁) := cw.comp (Continuous.prodMk_right t₁)
  have ha := conv_sub_self_le (c := c) hD hh hcont (hM t₁) hlip z
  have hg'm : Measurable (uncurry g') :=
    (cg.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + t₁, p.2))).measurable
  have hb := abs_duhamelStep_le (c := c) hD hh.le (g := g') (fun τ x => hF _ x) z
  rw [e, add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

end ReactionDiffusionLib.Heat
