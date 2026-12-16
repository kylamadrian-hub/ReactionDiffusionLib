/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ScaleMollifierC1

/-!
# The boundary-scale mollifier: all second spatial derivatives (E4) and joint `C¹`

Boundary-straightening argument, Lemma E, (E2), (E4) (the boundary-scale mollifier). Every first
spatial derivative of `E_φ m` has the form `ρ⁻¹ E_ψ m` with a `C¹` kernel `ψ` of mean zero
(`ψ = χ = scaleKernel φ` for `∂_ρ`, `ψ = ∂_k φ = spaceKernel φ k` for `D_y · k`). For such `ψ`:
* `hasDerivAt_inv_mul_scale`: `∂_ρ (ρ⁻¹ E_ψ m) = −ρ⁻² E_ψ m + ρ⁻¹ (ρ⁻¹ E_{χ_ψ} m)`;
* `inv_mul_space_apply`, `hasFDerivAt_inv_mul_space`:
  `D_y (ρ⁻¹ E_ψ m) · j = ρ⁻¹ (ρ⁻¹ E_{∂_j ψ} m)`;
* (E4) `abs_mul_deriv_inv_mul_scale_le`, `abs_mul_deriv_inv_mul_space_le`:
  `ρ |second derivative| ≤ C (H ρ^{2θ − 1} + L)`, with `C` given by moments of the kernels.
Instances: `∂²_ρ` (`ψ = χ`), `∂_ρ D_y` (`ψ = ∂_k φ`), `D_y ∂_ρ` (`ψ = χ`), `D_y²` (`ψ = ∂_k φ`).

`hasStrictFDerivAt_scaleMollify_joint`: `(t, ρ, y) ↦ E_φ m(t, ρ, y)` is strictly differentiable
(`C¹`) at every point with `ρ > 0` (Mathlib's `hasStrictFDerivAt_uncurry_coprod`, with
`continuousAt_scaleMollifySpaceDeriv_joint`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Metric Set Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

variable {θ K L H : ℝ} {m φ ψ : ℝ × E → ℝ}

/-! ### Second derivatives -/

/-- `∂_ρ (ρ⁻¹ E_ψ m) = −ρ⁻² E_ψ m + ρ⁻¹ (ρ⁻¹ E_{χ_ψ} m)` for `ρ > 0`. -/
theorem hasDerivAt_inv_mul_scale (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (y : E) :
    HasDerivAt (fun ρ' => ρ'⁻¹ * scaleMollify ψ m t ρ' y)
      (-(ρ ^ 2)⁻¹ * scaleMollify ψ m t ρ y +
        ρ⁻¹ * (ρ⁻¹ * scaleMollify (scaleKernel ψ) m t ρ y)) ρ := by
  have h1 := hasDerivAt_scaleMollify_scale hm hθ hψ hψc hρ t y
  have h2 := (hasDerivAt_inv hρ.ne').mul h1
  convert h2 using 1

/-- (E4), scale direction: for `ψ` of mean zero and `ρ > 0`,
`ρ |∂_ρ (ρ⁻¹ E_ψ m)| ≤ C (H ρ^{2θ − 1} + L)`. -/
theorem abs_mul_deriv_inv_mul_scale_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (h0 : ∫ q, ψ q = 0) {ρ : ℝ}
    (hρ : 0 < ρ) (t : ℝ) (y : E) :
    |ρ * (-(ρ ^ 2)⁻¹ * scaleMollify ψ m t ρ y +
        ρ⁻¹ * (ρ⁻¹ * scaleMollify (scaleKernel ψ) m t ρ y))| ≤
      (H * ρ ^ (2 * θ - 1) * (∫ q : ℝ × E, |q.1| ^ θ * |ψ q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |ψ q|) +
      (H * ρ ^ (2 * θ - 1) * (∫ q : ℝ × E, |q.1| ^ θ * |scaleKernel ψ q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |scaleKernel ψ q|) := by
  have hA := abs_inv_mul_scaleMollify_le hm hθ hψ.continuous hψc h0 hρ t y
  have hB := abs_inv_mul_scaleMollify_le hm hθ (continuous_scaleKernel hψ)
    (hasCompactSupport_scaleKernel hψ hψc) (integral_scaleKernel hψ hψc) hρ t y
  have heq : ρ * (-(ρ ^ 2)⁻¹ * scaleMollify ψ m t ρ y +
        ρ⁻¹ * (ρ⁻¹ * scaleMollify (scaleKernel ψ) m t ρ y)) =
      -(ρ⁻¹ * scaleMollify ψ m t ρ y) + ρ⁻¹ * scaleMollify (scaleKernel ψ) m t ρ y := by
    field_simp
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add ?_ hB)
  rw [abs_neg]
  exact hA

/-- `D_y (ρ⁻¹ E_ψ m)` for `ρ ≠ 0`. -/
theorem hasFDerivAt_inv_mul_space (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) (y : E) :
    HasFDerivAt (fun y' => ρ⁻¹ * scaleMollify ψ m t ρ y')
      (ρ⁻¹ • scaleMollifySpaceDeriv ψ m t ρ y) y :=
  (hasFDerivAt_scaleMollify_space hm hθ hψ hψc hρ t y).const_mul ρ⁻¹

/-- `D_y (ρ⁻¹ E_ψ m) · j = ρ⁻¹ (ρ⁻¹ E_{∂_j ψ} m)`. -/
theorem inv_mul_space_apply (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (t ρ : ℝ) (y j : E) :
    (ρ⁻¹ • scaleMollifySpaceDeriv ψ m t ρ y) j =
      ρ⁻¹ * (ρ⁻¹ * scaleMollify (spaceKernel ψ j) m t ρ y) := by
  rw [smul_apply, scaleMollifySpaceDeriv_apply hm hθ hψ hψc, smul_eq_mul]

/-- (E4), tangential direction: for `ρ > 0`,
`ρ |D_y (ρ⁻¹ E_ψ m) · j| ≤ H ρ^{2θ − 1} ∫ |s|^θ |∂_j ψ| + L ∫ ‖z‖ |∂_j ψ|`. -/
theorem abs_mul_deriv_inv_mul_space_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ)
    (y j : E) :
    |ρ * (ρ⁻¹ * (ρ⁻¹ * scaleMollify (spaceKernel ψ j) m t ρ y))| ≤
      H * ρ ^ (2 * θ - 1) * (∫ q : ℝ × E, |q.1| ^ θ * |spaceKernel ψ j q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |spaceKernel ψ j q| := by
  have h := abs_inv_mul_scaleMollify_le hm hθ
    ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hasCompactSupport_spaceKernel hψc j) (integral_spaceKernel hψ hψc j) hρ t y
  rwa [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]

/-! ### Joint `C¹` in `(t, ρ, y)` -/

/-- The tangential derivative is jointly continuous in `(t, ρ, y)` at `ρ ≠ 0`. -/
theorem continuousAt_scaleMollifySpaceDeriv_joint (hm : IsBoundaryCoeff θ K L H m)
    (hθ : 0 < θ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {u : ℝ × (ℝ × E)}
    (hu : u.2.1 ≠ 0) :
    ContinuousAt (fun v : ℝ × (ℝ × E) => scaleMollifySpaceDeriv φ m v.1 v.2.1 v.2.2) u := by
  set J : E →L[ℝ] ℝ × E := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  simp_rw [scaleMollifySpaceDeriv_eq_smul]
  refine ((continuous_fst.comp continuous_snd).continuousAt.inv₀ hu).smul
    (Continuous.continuousAt ?_)
  have hdφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hcomp : Continuous fun q : ℝ × E => (fderiv ℝ φ q).comp J :=
    ((ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip J).continuous.comp hdφ
  have hcs : HasCompactSupport fun q : ℝ × E => (fderiv ℝ φ q).comp J :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun A : ℝ × E →L[ℝ] ℝ => A.comp J) (by simp)
  have hmc := hm.continuous hθ
  refine continuous_of_dominated (bound := fun q => K * ‖(fderiv ℝ φ q).comp J‖)
    (fun v => ?_) (fun v => ae_of_all _ fun q => ?_) ?_ (ae_of_all _ fun q => ?_)
  · exact ((hmc.comp (by fun_prop)).smul hcomp).aestronglyMeasurable
  · refine (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [Real.norm_eq_abs]; exact hm.abs_le _
  · exact (continuous_const.mul hcomp.norm).integrable_of_hasCompactSupport hcs.norm.mul_left
  · exact ((hmc.comp (by fun_prop)).smul continuous_const)

/-- `E_φ m` is `C¹` in `(t, ρ, y)` on `{ρ > 0}`: strict derivative
`(h, a, k) ↦ h ρ⁻² E_{∂_s φ} m + a ρ⁻¹ E_χ m + D_y E_φ m · k`. -/
theorem hasStrictFDerivAt_scaleMollify_joint (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {u : ℝ × (ℝ × E)} (hu : 0 < u.2.1) :
    HasStrictFDerivAt (fun v : ℝ × (ℝ × E) => scaleMollify φ m v.1 v.2.1 v.2.2)
      ((((u.2.1 ^ 2)⁻¹ * scaleMollify (timeKernel φ) m u.1 u.2.1 u.2.2) •
          ContinuousLinearMap.id ℝ ℝ).coprod
        (((u.2.1⁻¹ * scaleMollify (scaleKernel φ) m u.1 u.2.1 u.2.2) •
          ContinuousLinearMap.id ℝ ℝ).coprod (scaleMollifySpaceDeriv φ m u.1 u.2.1 u.2.2))) u := by
  have hU : {v : ℝ × (ℝ × E) | 0 < v.2.1} ∈ 𝓝 u :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds hu
  have hEt := continuous_scaleMollify hm hθ (continuous_timeKernel hφ)
    (hasCompactSupport_timeKernel hφc)
  have hEs := continuous_scaleMollify hm hθ (continuous_scaleKernel hφ)
    (hasCompactSupport_scaleKernel hφ hφc)
  have hρc : ContinuousAt (fun v : ℝ × (ℝ × E) => v.2.1) u :=
    (continuous_fst.comp continuous_snd).continuousAt
  refine hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ)
    (f := fun t x => scaleMollify φ m t x.1 x.2)
    (f₁ := fun t x => ((x.1 ^ 2)⁻¹ * scaleMollify (timeKernel φ) m t x.1 x.2) •
      ContinuousLinearMap.id ℝ ℝ)
    (f₂ := fun t x => ((x.1⁻¹ * scaleMollify (scaleKernel φ) m t x.1 x.2) •
      ContinuousLinearMap.id ℝ ℝ).coprod (scaleMollifySpaceDeriv φ m t x.1 x.2)) (u := u)
    ?_ ?_ ?_ ?_
  · filter_upwards [hU] with v hv
    have h := (hasDerivAt_scaleMollify_time hm hθ hφ hφc (ne_of_gt hv) v.1 v.2.2).hasFDerivAt
    refine h.congr_fderiv ?_
    change _ = ((v.2.1 ^ 2)⁻¹ * scaleMollify (timeKernel φ) m v.1 v.2.1 v.2.2) •
      ContinuousLinearMap.id ℝ ℝ
    ext
    simp
  · filter_upwards [hU] with v hv
    exact (hasStrictFDerivAt_scaleMollify_spatial hm hθ hφ hφc v.1 (u := v.2) hv).hasFDerivAt
  · have hc : ContinuousAt (fun v : ℝ × (ℝ × E) =>
        (v.2.1 ^ 2)⁻¹ * scaleMollify (timeKernel φ) m v.1 v.2.1 v.2.2) u :=
      ((hρc.pow 2).inv₀ (pow_ne_zero 2 hu.ne')).mul
        (hEt.comp (by fun_prop :
          Continuous fun v : ℝ × (ℝ × E) => (v.1, v.2.1, v.2.2))).continuousAt
    exact hc.smul continuousAt_const
  · have hc : ContinuousAt (fun v : ℝ × (ℝ × E) =>
        v.2.1⁻¹ * scaleMollify (scaleKernel φ) m v.1 v.2.1 v.2.2) u :=
      (hρc.inv₀ hu.ne').mul
        (hEs.comp (by fun_prop :
          Continuous fun v : ℝ × (ℝ × E) => (v.1, v.2.1, v.2.2))).continuousAt
    exact (hc.smul continuousAt_const).continuousLinearMapCoprod
      (continuousAt_scaleMollifySpaceDeriv_joint hm hθ hφ hφc hu.ne')

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
