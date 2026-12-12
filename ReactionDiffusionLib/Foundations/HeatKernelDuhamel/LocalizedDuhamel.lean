/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.SmoothCutoff

/-!
# The localized Duhamel identity

For a classical solution of `w_t = D w_xx + c w_x + g` and the cutoff `χ_R(x) = χ(x/R)`, the
function `u = χ_R w` has compact support and satisfies `u_t = D u_xx + c u_x + f` with
`f = χ_R g − D χ_R'' w − 2D χ_R' w_x − c χ_R' w`. One more integration by parts removes `w_x`:

    χ_R(z) w(t, z) = ∫ G(D(t−s), z + c(t−s) − x) χ_R(x) w(s, x) dx
      + ∫ₛᵗ [∫ G χ_R g + ∫ (D G χ_R'' − c G χ_R' + 2D hkD χ_R') w] dτ

(`localized_duhamel`), with kernels at `(D(t − τ), z + c(t − τ) − x)`. Only `w` and `g` appear.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

/-- The inner error term `∫ (D G χ_R'' − c G χ_R' + 2D hkD χ_R') w`. -/
@[expose] noncomputable def cutoffError (D c t z : ℝ) (c1 c2 : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ x, (D * heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * c2 x -
    c * heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * c1 x +
    2 * D * hkD (D * (t - τ)) (z + c * (t - τ) - x) * c1 x) * w τ x

theorem hkD_zero (y : ℝ) : hkD 0 y = 0 := by simp [hkD, heatKernel_zero]

/-- **IBP for the `w_x` term**: `∫ G χ' w_x = −∫ (hkD χ' + G χ'') w`. -/
private theorem integral_G_c1_wx {T a R : ℝ} (hT : 0 < T) {c1 c2 v vx : ℝ → ℝ}
    (hc1 : ∀ x, HasDerivAt c1 (c2 x) x) (cc1 : Continuous c1) (cc2 : Continuous c2)
    (s1 : ∀ x, R < |x| → c1 x = 0) (s2 : ∀ x, R < |x| → c2 x = 0)
    (hv : ∀ x, HasDerivAt v (vx x) x) (cvx : Continuous vx) :
    ∫ x, heatKernel T (a - x) * c1 x * vx x =
      -∫ x, (hkD T (a - x) * c1 x + heatKernel T (a - x) * c2 x) * v x := by
  have cv : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have cG : Continuous fun x => heatKernel T (a - x) :=
    (continuous_heatKernel T).comp (continuous_const.sub continuous_id)
  have cK : Continuous fun x => hkD T (a - x) :=
    (continuous_hkD T).comp (continuous_const.sub continuous_id)
  have k1 := hasCompactSupport_of_vanish s1
  have k2 := hasCompactSupport_of_vanish s2
  have kp : HasCompactSupport fun x => heatKernel T (a - x) * c1 x := k1.mul_left
  have kq : HasCompactSupport fun x => hkD T (a - x) * c1 x + heatKernel T (a - x) * c2 x :=
    k1.mul_left.add k2.mul_left
  have := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => heatKernel T (a - x) * c1 x)
    (u' := fun x => hkD T (a - x) * c1 x + heatKernel T (a - x) * c2 x) (v := v) (v' := vx)
    (fun x _ => (hasDerivAt_heatKernel_sub hT a x).mul (hc1 x)) (fun x _ => hv x)
    (((cG.mul cc1).mul cvx).integrable_of_hasCompactSupport kp.mul_right)
    ((((cK.mul cc1).add (cG.mul cc2)).mul cv).integrable_of_hasCompactSupport kq.mul_right)
    (((cG.mul cc1).mul cv).integrable_of_hasCompactSupport kp.mul_right)
  simpa using this

/-- The pointwise algebra behind `localized_duhamel`. -/
private theorem inner_split {T a R D c : ℝ} (hT : 0 < T) {cR c1 c2 v vx gg : ℝ → ℝ}
    (hc1 : ∀ x, HasDerivAt c1 (c2 x) x) (ccR : Continuous cR) (cc1 : Continuous c1)
    (cc2 : Continuous c2) (s0 : ∀ x, R < |x| → cR x = 0) (s1 : ∀ x, R < |x| → c1 x = 0)
    (s2 : ∀ x, R < |x| → c2 x = 0) (hv : ∀ x, HasDerivAt v (vx x) x) (cvx : Continuous vx)
    (cgg : Continuous gg) :
    ∫ x, heatKernel T (a - x) * (cR x * gg x - D * c2 x * v x - 2 * D * c1 x * vx x -
        c * c1 x * v x) =
      (∫ x, heatKernel T (a - x) * (cR x * gg x)) +
        ∫ x, (D * heatKernel T (a - x) * c2 x - c * heatKernel T (a - x) * c1 x +
          2 * D * hkD T (a - x) * c1 x) * v x := by
  have cv : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have cG : Continuous fun x => heatKernel T (a - x) :=
    (continuous_heatKernel T).comp (continuous_const.sub continuous_id)
  have cK : Continuous fun x => hkD T (a - x) :=
    (continuous_hkD T).comp (continuous_const.sub continuous_id)
  have k0 := hasCompactSupport_of_vanish s0
  have k1 := hasCompactSupport_of_vanish s1
  have k2 := hasCompactSupport_of_vanish s2
  have i1 : Integrable fun x => heatKernel T (a - x) * (cR x * gg x) :=
    (cG.mul (ccR.mul cgg)).integrable_of_hasCompactSupport k0.mul_right.mul_left
  have i2 : Integrable fun x => (D * heatKernel T (a - x) * c2 x -
      c * heatKernel T (a - x) * c1 x + 2 * D * hkD T (a - x) * c1 x) * v x := by
    refine ((((continuous_const.mul cG).mul cc2).sub ((continuous_const.mul cG).mul cc1)).add
      ((continuous_const.mul cK).mul cc1) |>.mul cv).integrable_of_hasCompactSupport ?_
    exact ((k2.mul_left.sub k1.mul_left).add k1.mul_left).mul_right
  have i3 : Integrable fun x => heatKernel T (a - x) * c1 x * vx x :=
    ((cG.mul cc1).mul cvx).integrable_of_hasCompactSupport k1.mul_left.mul_right
  have i4 : Integrable fun x => (hkD T (a - x) * c1 x + heatKernel T (a - x) * c2 x) * v x :=
    (((cK.mul cc1).add (cG.mul cc2)).mul cv).integrable_of_hasCompactSupport
      (k1.mul_left.add k2.mul_left).mul_right
  have ibp := integral_G_c1_wx (a := a) hT hc1 cc1 cc2 s1 s2 hv cvx
  have e : (fun x => heatKernel T (a - x) * (cR x * gg x - D * c2 x * v x -
      2 * D * c1 x * vx x - c * c1 x * v x)) = fun x =>
      (heatKernel T (a - x) * (cR x * gg x) +
        (D * heatKernel T (a - x) * c2 x - c * heatKernel T (a - x) * c1 x +
          2 * D * hkD T (a - x) * c1 x) * v x) +
      (-2 * D) * (heatKernel T (a - x) * c1 x * vx x +
        (hkD T (a - x) * c1 x + heatKernel T (a - x) * c2 x) * v x) := by
    funext x; ring
  have i12 : Integrable fun x => heatKernel T (a - x) * (cR x * gg x) +
      (D * heatKernel T (a - x) * c2 x - c * heatKernel T (a - x) * c1 x +
        2 * D * hkD T (a - x) * c1 x) * v x := i1.add i2
  have i34 : Integrable fun x => (-2 * D) * (heatKernel T (a - x) * c1 x * vx x +
      (hkD T (a - x) * c1 x + heatKernel T (a - x) * c2 x) * v x) := (i3.add i4).const_mul _
  rw [e, integral_add i12 i34, integral_add i1 i2, integral_const_mul, integral_add i3 i4, ibp]
  ring

/-- **The localized Duhamel identity.** -/
theorem localized_duhamel {D c s t R M : ℝ} (hD : 0 < D) (hst : s < t) (hR : 0 < R)
    {w wt wx wxx g : ℝ → ℝ → ℝ} {χ χ₁ χ₂ : ℝ → ℝ}
    (cw : Continuous (uncurry w)) (cwt : Continuous (uncurry wt))
    (cwx : Continuous (uncurry wx)) (cwxx : Continuous (uncurry wxx))
    (cg : Continuous (uncurry g))
    (hwt : ∀ τ x, HasDerivAt (fun τ => w τ x) (wt τ x) τ)
    (hwx : ∀ τ x, HasDerivAt (w τ) (wx τ x) x) (hwxx : ∀ τ x, HasDerivAt (wx τ) (wxx τ x) x)
    (hM : ∀ τ x, |w τ x| ≤ M) (heq : ∀ τ x, wt τ x = D * wxx τ x + c * wx τ x + g τ x)
    (hχ : ∀ x, HasDerivAt χ (χ₁ x) x) (hχ₁ : ∀ x, HasDerivAt χ₁ (χ₂ x) x)
    (cχ : Continuous χ) (cχ₁ : Continuous χ₁) (cχ₂ : Continuous χ₂)
    (hout : ∀ x, 2 < |x| → χ x = 0 ∧ χ₁ x = 0 ∧ χ₂ x = 0) (hχb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (z : ℝ) :
    χ (z / R) * w t z =
      (∫ x, heatKernel (D * (t - s)) (z + c * (t - s) - x) * (χ (x / R) * w s x)) +
      ∫ τ in s..t, ((∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) *
          (χ (x / R) * g τ x)) +
        cutoffError D c t z (fun x => χ₁ (x / R) / R) (fun x => χ₂ (x / R) / R ^ 2) w τ) := by
  set cR : ℝ → ℝ := fun x => χ (x / R)
  set c1 : ℝ → ℝ := fun x => χ₁ (x / R) / R
  set c2 : ℝ → ℝ := fun x => χ₂ (x / R) / R ^ 2
  have hc : ∀ x, HasDerivAt cR (c1 x) x := fun x => (hasDerivAt_cutoff_scale hχ hχ₁ hR x).1
  have hc1 : ∀ x, HasDerivAt c1 (c2 x) x := fun x => (hasDerivAt_cutoff_scale hχ hχ₁ hR x).2
  have ccR : Continuous cR := cχ.comp (continuous_id.div_const R)
  have cc1 : Continuous c1 := (cχ₁.comp (continuous_id.div_const R)).div_const R
  have cc2 : Continuous c2 := (cχ₂.comp (continuous_id.div_const R)).div_const _
  have hbig : ∀ x, 2 * R < |x| → 2 < |x / R| := fun x hx => by
    rw [abs_div, abs_of_pos hR, lt_div_iff₀ hR]; linarith
  have s0 : ∀ x, 2 * R < |x| → cR x = 0 := fun x hx => (hout _ (hbig x hx)).1
  have s1 : ∀ x, 2 * R < |x| → c1 x = 0 := fun x hx => by
    simp only [c1, (hout _ (hbig x hx)).2.1, zero_div]
  have s2 : ∀ x, 2 * R < |x| → c2 x = 0 := fun x hx => by
    simp only [c2, (hout _ (hbig x hx)).2.2, zero_div]
  have hcs : ∀ τ, Continuous (wx τ) := fun τ => cwx.comp (Continuous.prodMk_right τ)
  have hgs : ∀ τ, Continuous (g τ) := fun τ => cg.comp (Continuous.prodMk_right τ)
  have rep := duhamel_isUnitStepRep_drift (u := fun τ x => cR x * w τ x)
      (ut := fun τ x => cR x * wt τ x)
    (ux := fun τ x => c1 x * w τ x + cR x * wx τ x)
    (uxx := fun τ x => c2 x * w τ x + c1 x * wx τ x + (c1 x * wx τ x + cR x * wxx τ x))
    (f := fun τ x => cR x * g τ x - D * c2 x * w τ x - 2 * D * c1 x * wx τ x -
      c * c1 x * w τ x) (c := c) (R := 2 * R) (M := M) hD hst
    ((ccR.comp continuous_snd).mul cw) ((ccR.comp continuous_snd).mul cwt)
    (((cc1.comp continuous_snd).mul cw).add ((ccR.comp continuous_snd).mul cwx))
    ((((cc2.comp continuous_snd).mul cw).add ((cc1.comp continuous_snd).mul cwx)).add
      (((cc1.comp continuous_snd).mul cwx).add ((ccR.comp continuous_snd).mul cwxx)))
    (fun τ x => (hwt τ x).const_mul (cR x))
    (fun τ x => (hc x).mul (hwx τ x))
    (fun τ x => ((hc1 x).mul (hwx τ x)).add ((hc x).mul (hwxx τ x)))
    (fun τ x => by
      rw [abs_mul, abs_of_nonneg (hχb _).1]
      calc cR x * |w τ x| ≤ 1 * |w τ x| :=
            mul_le_mul_of_nonneg_right (hχb _).2 (abs_nonneg _)
        _ ≤ M := by rw [one_mul]; exact hM τ x)
    (fun τ x hx => by simp only [s0 x hx, zero_mul])
    (fun τ x hx => by simp only [s0 x hx, s1 x hx, zero_mul, add_zero])
    (fun τ x hx => by simp only [s0 x hx, s1 x hx, s2 x hx, zero_mul, add_zero])
    (fun τ x hx => by simp only [s0 x hx, zero_mul])
    (fun τ x => by rw [heq]; ring) z
  refine rep.trans ?_
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hst.le] at hτ
  rcases hτ.2.lt_or_eq with hlt | heq'
  · have hT : 0 < D * (t - τ) := by have := sub_pos.2 hlt; positivity
    exact inner_split (R := 2 * R) hT hc1 ccR cc1 cc2 s0 s1 s2 (hwx τ) (hcs τ) (hgs τ)
  · subst heq'
    simp [cutoffError, heatKernel_zero, hkD_zero]

end ReactionDiffusionLib.Heat
