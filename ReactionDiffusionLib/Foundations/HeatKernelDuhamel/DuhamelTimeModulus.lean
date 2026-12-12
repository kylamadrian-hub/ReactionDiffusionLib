/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.DuhamelSpaceLipschitz

/-!
# Time modulus of the Duhamel representation

* `conv_sub_self_le`: for `L`-Lipschitz bounded `φ`,
  `|∫ G(Dh, y + ch − x) φ(x) dx − φ(y)| ≤ L (|c| h + 2Dh/√(πDh))`;
* `abs_duhamelStep_le`: `|duhamelStep D c h g y| ≤ F h` for `|g| ≤ F`.

With the spatial bounds of `DuhamelSpaceLipschitz` these give a uniform `|h| + √|h|` modulus
in time for a Duhamel representation with bounded data and bounded source.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

/-- **The heat semigroup moves Lipschitz data by `O(h + √h)`.** -/
theorem conv_sub_self_le {D c h L M : ℝ} (hD : 0 < D) (hh : 0 < h) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hM : ∀ x, |φ x| ≤ M) (hL : ∀ x y, |φ x - φ y| ≤ L * |x - y|)
    (y : ℝ) :
    |(∫ x, heatKernel (D * h) (y + c * h - x) * φ x) - φ y| ≤
      L * (|c| * h + 2 * (D * h) / √(π * (D * h))) := by
  have ht : 0 < D * h := by positivity
  have hL0 : 0 ≤ L := by
    have := hL 1 0
    norm_num at this
    linarith [abs_nonneg (φ 1 - φ 0)]
  set a := y + c * h
  have hint := integrable_conv ht hφ.aestronglyMeasurable hM a
  have hG := integrable_heatKernel_sub ht a
  have e1 : φ y = ∫ x, heatKernel (D * h) (a - x) * φ y := by
    rw [integral_mul_const, integral_heatKernel_sub ht, one_mul]
  rw [e1, ← integral_sub hint (hG.mul_const _)]
  -- the bound function `L (|c|h G(Dh, a − x) + |a − x| G(Dh, a − x))`
  have hA : Integrable fun z => |z| * heatKernel (D * h) z := by
    have e : (fun z => |z| * heatKernel (D * h) z) = fun z => 2 * (D * h) * |hkD (D * h) z| := by
      funext z
      unfold hkD
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (D * h)),
        abs_of_nonneg (heatKernel_nonneg _ z)]
      field_simp
    rw [e]
    exact (integrable_hkD ht).abs.const_mul _
  have h2 : Integrable fun x => |a - x| * heatKernel (D * h) (a - x) := hA.comp_sub_left a
  have hB : Integrable fun x => L * ((|c| * h) * heatKernel (D * h) (a - x) +
      |a - x| * heatKernel (D * h) (a - x)) := ((hG.const_mul _).add h2).const_mul L
  have hpt : ∀ x, |heatKernel (D * h) (a - x) * φ x - heatKernel (D * h) (a - x) * φ y| ≤
      L * ((|c| * h) * heatKernel (D * h) (a - x) + |a - x| * heatKernel (D * h) (a - x)) := by
    intro x
    have hG0 := heatKernel_nonneg (D * h) (a - x)
    have hxy : |x - y| ≤ |a - x| + |c| * h := by
      have : x - y = -(a - x) + c * h := by simp only [a]; ring
      rw [this]
      calc |-(a - x) + c * h| ≤ |-(a - x)| + |c * h| := abs_add_le _ _
        _ = |a - x| + |c| * h := by rw [abs_neg, abs_mul, abs_of_pos hh]
    rw [← mul_sub, abs_mul, abs_of_nonneg hG0]
    calc heatKernel (D * h) (a - x) * |φ x - φ y|
        ≤ heatKernel (D * h) (a - x) * (L * (|a - x| + |c| * h)) :=
          mul_le_mul_of_nonneg_left ((hL x y).trans (mul_le_mul_of_nonneg_left hxy hL0)) hG0
      _ = _ := by ring
  calc |∫ x, (heatKernel (D * h) (a - x) * φ x - heatKernel (D * h) (a - x) * φ y)|
      ≤ ∫ x, |heatKernel (D * h) (a - x) * φ x - heatKernel (D * h) (a - x) * φ y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, L * ((|c| * h) * heatKernel (D * h) (a - x) +
          |a - x| * heatKernel (D * h) (a - x)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) hB
          (Eventually.of_forall hpt)
    _ = L * (|c| * h + 2 * (D * h) / √(π * (D * h))) := by
      rw [integral_const_mul, integral_add (hG.const_mul _) h2, integral_const_mul,
        integral_heatKernel_sub ht,
        integral_sub_left_eq_self (fun z => |z| * heatKernel (D * h) z) volume a,
        integral_abs_mul_heatKernel ht, mul_one]

/-- `|duhamelStep D c h g y| ≤ F h`. -/
theorem abs_duhamelStep_le {D c h F : ℝ} {g : ℝ → ℝ → ℝ} (hD : 0 < D) (hh : 0 ≤ h)
    (hgF : ∀ τ x, |g τ x| ≤ F) (y : ℝ) : |duhamelStep D c h g y| ≤ F * h := by
  unfold duhamelStep
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := F)
    (f := duhamelInner D c h g y) fun τ hτ => by
      rw [uIoc_of_le hh] at hτ
      rw [Real.norm_eq_abs]
      exact abs_duhamelInner_le hD hgF y hτ.2
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hh] at this
  exact this

end ReactionDiffusionLib.Heat
