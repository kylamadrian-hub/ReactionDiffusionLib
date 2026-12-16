/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ScaleMollifierMixed

/-!
# The boundary-scale mollifier: (E2)–(E4) stated with `deriv` and `fderiv`

Boundary-straightening argument, Lemma E. The bounds of the previous files are stated on the
explicit derivative expressions; here they are restated for the derivatives themselves (`deriv` in
`t` and in the scale `ρ = x¹`, `fderiv` in the tangential variable `y`), for `ρ > 0`:
* (E3) `abs_mul_deriv_time_scaleMollify_le`: `ρ |∂_t E_φ m| ≤ H ρ^{2θ − 1} M`;
* (E2) `abs_deriv_scale_scaleMollify_le`, `norm_fderiv_space_scaleMollify_le`:
  `|∂_ρ E_φ m| ≤ H ρ^{2θ − 1} M + L M'`, `‖D_y E_φ m‖ ≤ L ∫ |φ|`;
* (E4) `abs_mul_deriv_deriv_scale_le` (`∂²_ρ`), `abs_mul_deriv_scale_fderiv_space_le`
  (`∂_ρ D_y`), `abs_mul_fderiv_space_deriv_scale_le` (`D_y ∂_ρ`),
  `abs_mul_fderiv_space_fderiv_space_le` (`D_y²`): `ρ |second derivative| ≤ C (H ρ^{2θ − 1} + L)`.
The constants `M`, `M'`, `C` are moments `∫ |s|^θ |ψ|`, `∫ ‖z‖ |ψ|` of the derivative kernels `ψ`
of `φ`. `E` is any finite-dimensional real normed space with an add-Haar `volume`, e.g.
`EuclideanSpace ℝ (Fin n)` (`isAddHaarMeasure_euclidean` records the instance).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set

theorem isAddHaarMeasure_euclidean (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).IsAddHaarMeasure := inferInstance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

variable {θ K L H : ℝ} {m φ : ℝ × E → ℝ}

/-- (E3): `ρ |∂_t E_φ m| ≤ H ρ^{2θ − 1} ∫ |s|^θ |∂_s φ|` for `ρ > 0`. -/
theorem abs_mul_deriv_time_scaleMollify_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (y : E) :
    |ρ * deriv (fun t' => scaleMollify φ m t' ρ y) t| ≤
      H * ρ ^ (2 * θ - 1) * ∫ q : ℝ × E, |q.1| ^ θ * |timeKernel φ q| := by
  rw [(hasDerivAt_scaleMollify_time hm hθ hφ hφc hρ.ne' t y).deriv]
  exact abs_mul_timeDeriv_scaleMollify_le hm hθ hφ hφc hρ t y

/-- (E2) for `D_1 = ∂_ρ`. -/
theorem abs_deriv_scale_scaleMollify_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (y : E) :
    |deriv (fun ρ' => scaleMollify φ m t ρ' y) ρ| ≤
      H * ρ ^ (2 * θ - 1) * (∫ q : ℝ × E, |q.1| ^ θ * |scaleKernel φ q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |scaleKernel φ q| := by
  rw [(hasDerivAt_scaleMollify_scale hm hθ hφ hφc hρ t y).deriv]
  exact abs_scaleDeriv_scaleMollify_le hm hθ hφ hφc hρ t y

/-- (E2) for `D′ = D_y`. -/
theorem norm_fderiv_space_scaleMollify_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hL : 0 ≤ L) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (t : ℝ) (y : E) :
    ‖fderiv ℝ (fun y' => scaleMollify φ m t ρ y') y‖ ≤ L * ∫ q : ℝ × E, |φ q| := by
  rw [(hasFDerivAt_scaleMollify_space hm hθ hφ hφc hρ t y).fderiv]
  exact norm_scaleMollifySpaceDeriv_le hm hθ hL hφ hφc hρ t y

/-- The scale derivative near `ρ > 0`, as a function. -/
theorem deriv_scale_eventuallyEq (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (y : E) :
    deriv (fun ρ' => scaleMollify φ m t ρ' y) =ᶠ[𝓝 ρ]
      fun ρ' => ρ'⁻¹ * scaleMollify (scaleKernel φ) m t ρ' y := by
  filter_upwards [Ioi_mem_nhds hρ] with ρ' hρ'
  exact (hasDerivAt_scaleMollify_scale hm hθ hφ hφc hρ' t y).deriv

/-- (E4) for `∂²_ρ`. -/
theorem abs_mul_deriv_deriv_scale_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (y : E) :
    |ρ * deriv (deriv fun ρ' => scaleMollify φ m t ρ' y) ρ| ≤
      (H * ρ ^ (2 * θ - 1) * (∫ q : ℝ × E, |q.1| ^ θ * |scaleKernel φ q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |scaleKernel φ q|) +
      (H * ρ ^ (2 * θ - 1) * (∫ q : ℝ × E, |q.1| ^ θ * |scaleKernel (scaleKernel φ) q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |scaleKernel (scaleKernel φ) q|) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  rw [(deriv_scale_eventuallyEq hm hθ hφ1 hφc hρ t y).deriv_eq,
    (hasDerivAt_inv_mul_scale hm hθ (contDiff_scaleKernel hφ)
      (hasCompactSupport_scaleKernel hφ1 hφc) hρ t y).deriv]
  exact abs_mul_deriv_inv_mul_scale_le hm hθ (contDiff_scaleKernel hφ)
    (hasCompactSupport_scaleKernel hφ1 hφc) (integral_scaleKernel hφ1 hφc) hρ t y

/-- (E4) for `∂_ρ D_y` (in the direction `k`). -/
theorem abs_mul_deriv_scale_fderiv_space_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ)
    (y k : E) :
    |ρ * deriv (fun ρ' => fderiv ℝ (fun y' => scaleMollify φ m t ρ' y') y k) ρ| ≤
      (H * ρ ^ (2 * θ - 1) * (∫ q : ℝ × E, |q.1| ^ θ * |spaceKernel φ k q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |spaceKernel φ k q|) +
      (H * ρ ^ (2 * θ - 1) * (∫ q : ℝ × E, |q.1| ^ θ * |scaleKernel (spaceKernel φ k) q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |scaleKernel (spaceKernel φ k) q|) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hψ := contDiff_spaceKernel hφ k
  have hψc := hasCompactSupport_spaceKernel hφc k
  have heq : (fun ρ' => fderiv ℝ (fun y' => scaleMollify φ m t ρ' y') y k) =ᶠ[𝓝 ρ]
      fun ρ' => ρ'⁻¹ * scaleMollify (spaceKernel φ k) m t ρ' y := by
    filter_upwards [Ioi_mem_nhds hρ] with ρ' hρ'
    rw [(hasFDerivAt_scaleMollify_space hm hθ hφ1 hφc (ne_of_gt hρ') t y).fderiv,
      scaleMollifySpaceDeriv_apply hm hθ hφ1 hφc]
  rw [heq.deriv_eq, (hasDerivAt_inv_mul_scale hm hθ hψ hψc hρ t y).deriv]
  exact abs_mul_deriv_inv_mul_scale_le hm hθ hψ hψc (integral_spaceKernel hφ1 hφc k) hρ t y

/-- (E4) for `D_y ∂_ρ` (in the direction `j`). -/
theorem abs_mul_fderiv_space_deriv_scale_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ)
    (y j : E) :
    |ρ * fderiv ℝ (fun y' => deriv (fun ρ' => scaleMollify φ m t ρ' y') ρ) y j| ≤
      H * ρ ^ (2 * θ - 1) * (∫ q : ℝ × E, |q.1| ^ θ * |spaceKernel (scaleKernel φ) j q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |spaceKernel (scaleKernel φ) j q| := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hψ := contDiff_scaleKernel hφ
  have hψc := hasCompactSupport_scaleKernel hφ1 hφc
  have heq : (fun y' => deriv (fun ρ' => scaleMollify φ m t ρ' y') ρ) =
      fun y' => ρ⁻¹ * scaleMollify (scaleKernel φ) m t ρ y' := by
    funext y'
    exact (hasDerivAt_scaleMollify_scale hm hθ hφ1 hφc hρ t y').deriv
  rw [heq, (hasFDerivAt_inv_mul_space hm hθ hψ hψc hρ.ne' t y).fderiv,
    inv_mul_space_apply hm hθ hψ hψc]
  exact abs_mul_deriv_inv_mul_space_le hm hθ hψ hψc hρ t y j

/-- (E4) for `D_y²` (in the directions `k`, `j`). -/
theorem abs_mul_fderiv_space_fderiv_space_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ)
    (y k j : E) :
    |ρ * fderiv ℝ (fun y' => fderiv ℝ (fun y'' => scaleMollify φ m t ρ y'') y' k) y j| ≤
      H * ρ ^ (2 * θ - 1) * (∫ q : ℝ × E, |q.1| ^ θ * |spaceKernel (spaceKernel φ k) j q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |spaceKernel (spaceKernel φ k) j q| := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hψ := contDiff_spaceKernel hφ k
  have hψc := hasCompactSupport_spaceKernel hφc k
  have heq : (fun y' => fderiv ℝ (fun y'' => scaleMollify φ m t ρ y'') y' k) =
      fun y' => ρ⁻¹ * scaleMollify (spaceKernel φ k) m t ρ y' := by
    funext y'
    rw [(hasFDerivAt_scaleMollify_space hm hθ hφ1 hφc hρ.ne' t y').fderiv,
      scaleMollifySpaceDeriv_apply hm hθ hφ1 hφc]
  rw [heq, (hasFDerivAt_inv_mul_space hm hθ hψ hψc hρ.ne' t y).fderiv,
    inv_mul_space_apply hm hθ hψ hψc]
  exact abs_mul_deriv_inv_mul_space_le hm hθ hψ hψc hρ t y j

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
