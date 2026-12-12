/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.SystemGradientLipschitz

/-!
# Unit-step representations and difference quotients

`IsUnitStepRep D c v φ q` says `v z = ∫ G(D, z + c − x) φ(x) dx + duhamelStep D c 1 q z` for all
`z`.

* `isUnitStepRep_lip`: `|v z₁ − v z₂| ≤ (A + 2B)/√(πD) · |z₁ − z₂|` for `|φ| ≤ A`, `|q| ≤ B`;
* `isUnitStepRep_diff`: difference quotients `δ_k` in space preserve `IsUnitStepRep`, applied to
  `v`, `φ` and `q`;
* `abs_slope_le_of_deriv`: `|δ_k f| ≤ K` when `|f'| ≤ K`.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

/-- A unit-step Duhamel representation. -/
@[expose] def IsUnitStepRep (D c : ℝ) (v φ : ℝ → ℝ) (q : ℝ → ℝ → ℝ) : Prop :=
  ∀ z, v z = (∫ x, heatKernel D (z + c - x) * φ x) + duhamelStep D c 1 q z

/-- The space difference quotient `δ_k f(x) = (f(x + k) − f(x))/k`. -/
@[expose] noncomputable def diffQuot (k : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := k⁻¹ * (f (x + k) - f x)

theorem isUnitStepRep_lip {D c A B : ℝ} (hD : 0 < D) {v φ : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hr : IsUnitStepRep D c v φ q) (hφ : Continuous φ) (hq : Continuous (uncurry q))
    (hA : ∀ x, |φ x| ≤ A) (hB : ∀ σ x, |q σ x| ≤ B) (z₁ z₂ : ℝ) :
    |v z₁ - v z₂| ≤ (A + 2 * B) / √(π * D) * |z₁ - z₂| := by
  rw [hr z₁, hr z₂]
  have ha := abs_conv_sub_conv_le (t := D) hD hφ.aestronglyMeasurable hA (z₁ + c) (z₂ + c)
  have hb := duhamelStep_lipschitz (c := c) (h := 1) hD zero_le_one hq.measurable hB z₁ z₂
  rw [show z₁ + c - (z₂ + c) = z₁ - z₂ by ring] at ha
  rw [sqrt_one] at hb
  calc _ = |((∫ x, heatKernel D (z₁ + c - x) * φ x) - ∫ x, heatKernel D (z₂ + c - x) * φ x) +
        (duhamelStep D c 1 q z₁ - duhamelStep D c 1 q z₂)| := by ring_nf
    _ ≤ A * (|z₁ - z₂| / √(π * D)) + B * |z₁ - z₂| / √(π * D) * (2 * 1) :=
        (abs_add_le _ _).trans (add_le_add ha hb)
    _ = _ := by ring

theorem isUnitStepRep_diff {D c A B k : ℝ} (hD : 0 < D) (hk : k ≠ 0) {v φ : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hr : IsUnitStepRep D c v φ q) (hφ : Continuous φ) (hq : Continuous (uncurry q))
    (hA : ∀ x, |φ x| ≤ A) (hB : ∀ σ x, |q σ x| ≤ B) :
    IsUnitStepRep D c (diffQuot k v) (diffQuot k φ) (fun σ => diffQuot k (q σ)) := by
  intro z
  simp only [diffQuot]
  have hqs : Continuous (uncurry fun σ x => q σ (x + k)) :=
    hq.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2 + k))
  rw [hr (z + k), hr z, show z + k + c = (z + c) + k by ring, conv_shift, duhamelStep_shift]
  have i1 := integrable_conv (φ := fun x => φ (x + k)) hD
    (hφ.comp (continuous_id.add continuous_const)).aestronglyMeasurable (fun x => hA _) (z + c)
  have i2 := integrable_conv hD hφ.aestronglyMeasurable hA (z + c)
  have eA : (∫ x, heatKernel D (z + c - x) * φ (x + k)) - ∫ x, heatKernel D (z + c - x) * φ x =
      k * ∫ x, heatKernel D (z + c - x) * (k⁻¹ * (φ (x + k) - φ x)) := by
    rw [← integral_sub i1 i2, ← integral_const_mul]
    congr 1; funext x; field_simp
  have eB : duhamelStep D c 1 (fun σ x => q σ (x + k)) z - duhamelStep D c 1 q z =
      k * duhamelStep D c 1 (fun σ x => k⁻¹ * (q σ (x + k) - q σ x)) z := by
    rw [duhamelStep_sub hD zero_le_one hqs.measurable hq.measurable (fun τ x => hB _ _) hB,
      ← duhamelStep_const_mul]
    congr 1; funext σ x; field_simp
  have : (∫ x, heatKernel D (z + c - x) * φ (x + k)) + duhamelStep D c 1
      (fun σ x => q σ (x + k)) z -
      ((∫ x, heatKernel D (z + c - x) * φ x) + duhamelStep D c 1 q z) =
      k * ((∫ x, heatKernel D (z + c - x) * (k⁻¹ * (φ (x + k) - φ x))) +
        duhamelStep D c 1 (fun σ x => k⁻¹ * (q σ (x + k) - q σ x)) z) := by
    linear_combination eA + eB
  rw [this, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  rfl

theorem abs_slope_le_of_deriv {f f' : ℝ → ℝ} {K : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hK : ∀ x, |f' x| ≤ K) (k x : ℝ) : |diffQuot k f x| ≤ K := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  rcases eq_or_ne k 0 with h0 | hk
  · simp [diffQuot, h0, hK0]
  have hlip : ∀ a b, |f a - f b| ≤ K * |a - b| := by
    intro a b
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
      (s := univ) (fun x _ => (hf x).hasDerivWithinAt) (fun x _ => by
        rw [Real.norm_eq_abs]; exact hK x) convex_univ (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using this
  simp only [diffQuot]
  rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 hk)]
  have := hlip (x + k) x
  rw [show x + k - x = k by ring] at this
  linarith [mul_comm K |k|]

end ReactionDiffusionLib.Heat
