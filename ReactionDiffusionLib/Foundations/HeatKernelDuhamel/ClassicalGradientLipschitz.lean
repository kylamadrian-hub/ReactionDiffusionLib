/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.ClassicalGradientBound

/-!
# Bootstrap, step 2: `w_y` is uniformly Lipschitz in space

If moreover `g` is `L_g`-Lipschitz in `x`, then

    |w_x(t, z₁) − w_x(t, z₂)| ≤ (L + 2 L_g)/√(πD) · |z₁ − z₂|,   L = (M + 2F)/√(πD)

(`classical_wx_lipschitz`). Proof by difference quotients, with no differentiation under the
integral: `δ_k w = (w(·+k) − w)/k` satisfies the same Duhamel formula over a unit step, with data
`δ_k w(t−1)` bounded by `L` and source `δ_k g` bounded by `L_g`. So `δ_k w(t, ·)` is Lipschitz
uniformly in `k`, and `δ_k w → w_x` as `k → 0`.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

theorem conv_shift {T a k : ℝ} (φ : ℝ → ℝ) :
    ∫ x, heatKernel T (a + k - x) * φ x = ∫ x, heatKernel T (a - x) * φ (x + k) := by
  rw [← integral_add_right_eq_self (μ := volume) (fun x => heatKernel T (a + k - x) * φ x) k]
  congr 1; funext x; congr 2; ring

theorem duhamelStep_shift (D c h : ℝ) (g : ℝ → ℝ → ℝ) (y k : ℝ) :
    duhamelStep D c h g (y + k) = duhamelStep D c h (fun σ x => g σ (x + k)) y := by
  unfold duhamelStep
  congr 1; funext σ
  rw [show y + k + c * (h - σ) = (y + c * (h - σ)) + k by ring]
  exact conv_shift _

theorem duhamelStep_const_mul (D c h k : ℝ) (g : ℝ → ℝ → ℝ) (y : ℝ) :
    duhamelStep D c h (fun σ x => k * g σ x) y = k * duhamelStep D c h g y := by
  unfold duhamelStep
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext σ
  rw [← integral_const_mul]
  congr 1; funext x; ring

theorem duhamelStep_sub {D c h F₁ F₂ : ℝ} (hD : 0 < D) (hh : 0 ≤ h) {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁ : Measurable (uncurry g₁)) (hg₂ : Measurable (uncurry g₂))
    (hb₁ : ∀ τ x, |g₁ τ x| ≤ F₁) (hb₂ : ∀ τ x, |g₂ τ x| ≤ F₂) (y : ℝ) :
    duhamelStep D c h g₁ y - duhamelStep D c h g₂ y = duhamelStep D c h
    (fun σ x => g₁ σ x - g₂ σ x) y := by
  have i1 := intervalIntegrable_duhamelInner (c := c) hD hh hg₁ hb₁ y
  have i2 := intervalIntegrable_duhamelInner (c := c) hD hh hg₂ hb₂ y
  unfold duhamelStep
  change (∫ σ in (0 : ℝ)..h, duhamelInner D c h g₁ y σ) - ∫ σ in (0 : ℝ)..h,
      duhamelInner D c h g₂ y σ =
    _
  rw [← intervalIntegral.integral_sub i1 i2]
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [uIcc_of_le hh] at hσ
  simp only [duhamelInner]
  rcases hσ.2.lt_or_eq with hlt | heq
  · have hT : 0 < D * (h - σ) := by have := sub_pos.2 hlt; positivity
    have j1 : Integrable fun x => heatKernel (D * (h - σ)) (y + c * (h - σ) - x) * g₁ σ x :=
      integrable_conv hT (hg₁.comp measurable_prodMk_left).aestronglyMeasurable (hb₁ σ) _
    have j2 : Integrable fun x => heatKernel (D * (h - σ)) (y + c * (h - σ) - x) * g₂ σ x :=
      integrable_conv hT (hg₂.comp measurable_prodMk_left).aestronglyMeasurable (hb₂ σ) _
    rw [← integral_sub j1 j2]
    congr 1; funext x; ring
  · subst heq; simp [heatKernel_zero]

/-- The Duhamel formula over the unit step `[t − 1, t]`, written with `duhamelStep`. -/
theorem classical_duhamel_unitStep {D c M F : ℝ} (hD : 0 < D) {w wt wx wxx g : ℝ → ℝ → ℝ}
    (cw : Continuous (uncurry w)) (cwt : Continuous (uncurry wt))
    (cwx : Continuous (uncurry wx)) (cwxx : Continuous (uncurry wxx))
    (cg : Continuous (uncurry g))
    (hwt : ∀ τ x, HasDerivAt (fun τ => w τ x) (wt τ x) τ)
    (hwx : ∀ τ x, HasDerivAt (w τ) (wx τ x) x) (hwxx : ∀ τ x, HasDerivAt (wx τ) (wxx τ x) x)
    (hM : ∀ τ x, |w τ x| ≤ M) (hF : ∀ τ x, |g τ x| ≤ F)
    (heq : ∀ τ x, wt τ x = D * wxx τ x + c * wx τ x + g τ x) (t z : ℝ) :
    w t z = (∫ x, heatKernel D (z + c - x) * w (t - 1) x) +
      duhamelStep D c 1 (fun σ x => g (σ + (t - 1)) x) z := by
  have hst : t - 1 < t := by linarith
  have e := mild_of_classical (s := t - 1) hD hst cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq z
  rw [show t - (t - 1) = 1 by ring, mul_one, mul_one] at e
  rw [e]
  congr 1
  unfold duhamelStep
  have := intervalIntegral.integral_comp_add_right
    (fun τ => ∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * g τ x) (t - 1)
    (a := 0) (b := 1)
  simp only [zero_add, show (1 : ℝ) + (t - 1) = t by ring] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  congr 1; funext x; congr 3 <;> ring

/-- **`w_x` is uniformly Lipschitz in space** when `g` is Lipschitz in space. -/
theorem classical_wx_lipschitz {D c M F Lg : ℝ} (hD : 0 < D) {w wt wx wxx g : ℝ → ℝ → ℝ}
    (cw : Continuous (uncurry w)) (cwt : Continuous (uncurry wt))
    (cwx : Continuous (uncurry wx)) (cwxx : Continuous (uncurry wxx))
    (cg : Continuous (uncurry g))
    (hwt : ∀ τ x, HasDerivAt (fun τ => w τ x) (wt τ x) τ)
    (hwx : ∀ τ x, HasDerivAt (w τ) (wx τ x) x) (hwxx : ∀ τ x, HasDerivAt (wx τ) (wxx τ x) x)
    (hM : ∀ τ x, |w τ x| ≤ M) (hF : ∀ τ x, |g τ x| ≤ F)
    (heq : ∀ τ x, wt τ x = D * wxx τ x + c * wx τ x + g τ x)
    (hgL : ∀ τ x y, |g τ x - g τ y| ≤ Lg * |x - y|) (t z₁ z₂ : ℝ) :
    |wx t z₁ - wx t z₂| ≤ ((M + 2 * F) / √(π * D) + 2 * Lg) / √(π * D) * |z₁ - z₂| := by
  set L := (M + 2 * F) / √(π * D)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0 0)
  have hL0 : 0 ≤ L := by positivity
  have hLg0 : 0 ≤ Lg := by
    have := (abs_nonneg _).trans (hgL 0 1 0); norm_num at this; exact this
  set g' : ℝ → ℝ → ℝ := fun σ x => g (σ + (t - 1)) x
  have cg' : Continuous (uncurry g') :=
    cg.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + (t - 1), p.2))
  have hmu := classical_duhamel_unitStep hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq t
  have hlip := classical_lipschitz hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq
  have cw1 : Continuous (w (t - 1)) := cw.comp (Continuous.prodMk_right (t - 1))
  -- difference quotients satisfy the same formula
  set φ : ℝ → ℝ → ℝ := fun k x => k⁻¹ * (w (t - 1) (x + k) - w (t - 1) x)
  set q : ℝ → ℝ → ℝ → ℝ := fun k σ x => k⁻¹ * (g' σ (x + k) - g' σ x)
  have hφb : ∀ k, k ≠ 0 → ∀ x, |φ k x| ≤ L := by
    intro k hk x
    have h1 := hlip (t - 1) (x + k) x
    rw [show x + k - x = k by ring] at h1
    simp only [φ]
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 hk)]
    linarith [mul_comm L |k|]
  have hqb : ∀ k, k ≠ 0 → ∀ σ x, |q k σ x| ≤ Lg := by
    intro k hk σ x
    have h1 := hgL (σ + (t - 1)) (x + k) x
    rw [show x + k - x = k by ring] at h1
    simp only [q, g']
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 hk)]
    linarith [mul_comm Lg |k|]
  have hrep : ∀ k, k ≠ 0 → ∀ z, k⁻¹ * (w t (z + k) - w t z) =
      (∫ x, heatKernel D (z + c - x) * φ k x) + duhamelStep D c 1 (q k) z := by
    intro k hk z
    have hgs : Measurable (uncurry fun σ x => g' σ (x + k)) :=
      (cg'.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2 + k))).measurable
    rw [hmu (z + k), hmu z, show z + k + c = (z + c) + k by ring, conv_shift, duhamelStep_shift]
    have i1 := integrable_conv (φ := fun x => w (t - 1) (x + k)) hD
      (cw1.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (fun x => hM _ _) (z + c)
    have i2 := integrable_conv (φ := w (t - 1)) hD cw1.aestronglyMeasurable (hM _) (z + c)
    have eA : (∫ x, heatKernel D (z + c - x) * w (t - 1) (x + k)) -
        ∫ x, heatKernel D (z + c - x) * w (t - 1) x = k * ∫ x, heatKernel D (z + c - x) * φ k x
        := by
      rw [← integral_sub i1 i2, ← integral_const_mul]
      congr 1; funext x; simp only [φ]; field_simp
    have eB : duhamelStep D c 1 (fun σ x => g' σ (x + k)) z - duhamelStep D c 1 g' z =
        k * duhamelStep D c 1 (q k) z := by
      rw [duhamelStep_sub hD zero_le_one hgs cg'.measurable (fun τ x => hF _ _) (fun τ x => hF _ _),
        ← duhamelStep_const_mul]
      congr 1; funext σ x; simp only [q]; field_simp
    have : (∫ x, heatKernel D (z + c - x) * w (t - 1) (x + k)) +
        duhamelStep D c 1 (fun σ x => g' σ (x + k)) z -
        ((∫ x, heatKernel D (z + c - x) * w (t - 1) x) + duhamelStep D c 1 g' z) =
        k * ((∫ x, heatKernel D (z + c - x) * φ k x) + duhamelStep D c 1 (q k) z) := by
      linear_combination eA + eB
    rw [this, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  -- uniform Lipschitz bound for the difference quotients
  have hbound : ∀ k, k ≠ 0 →
      |k⁻¹ * (w t (z₁ + k) - w t z₁) - k⁻¹ * (w t (z₂ + k) - w t z₂)| ≤
        (L + 2 * Lg) / √(π * D) * |z₁ - z₂| := by
    intro k hk
    rw [hrep k hk z₁, hrep k hk z₂]
    have hφm : AEStronglyMeasurable (φ k) volume :=
      (continuous_const.mul ((cw1.comp (continuous_id.add continuous_const)).sub cw1))
        |>.aestronglyMeasurable
    have hqm : Measurable (uncurry (q k)) :=
      (continuous_const.mul ((cg'.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (p.1, p.2 + k))).sub cg')).measurable
    have ha := abs_conv_sub_conv_le (t := D) hD hφm (hφb k hk) (z₁ + c) (z₂ + c)
    have hb := duhamelStep_lipschitz (c := c) (h := 1) hD zero_le_one hqm (hqb k hk) z₁ z₂
    rw [show z₁ + c - (z₂ + c) = z₁ - z₂ by ring] at ha
    rw [sqrt_one] at hb
    calc _ = |((∫ x, heatKernel D (z₁ + c - x) * φ k x) -
            ∫ x, heatKernel D (z₂ + c - x) * φ k x) +
          (duhamelStep D c 1 (q k) z₁ - duhamelStep D c 1 (q k) z₂)| := by ring_nf
      _ ≤ L * (|z₁ - z₂| / √(π * D)) + Lg * |z₁ - z₂| / √(π * D) * (2 * 1) :=
          (abs_add_le _ _).trans (add_le_add ha hb)
      _ = (L + 2 * Lg) / √(π * D) * |z₁ - z₂| := by ring
  -- pass to the limit `k → 0`
  have t1 := (hwx t z₁).tendsto_slope_zero
  have t2 := (hwx t z₂).tendsto_slope_zero
  simp only [smul_eq_mul] at t1 t2
  exact le_of_tendsto ((t1.sub t2).abs)
    (eventually_nhdsWithin_of_forall fun k hk => hbound k hk)

end ReactionDiffusionLib.Heat
