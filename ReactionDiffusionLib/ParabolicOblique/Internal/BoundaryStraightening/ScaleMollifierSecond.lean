/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ScaleMollifierScale
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ScaleMollifierSpace

/-!
# The boundary-scale mollifier: derivative kernels and second derivatives, (E4)

Boundary-straightening argument (Lemma E, (E2), (E4)). Every first derivative
of `E_φ m` is `ρ^{-k} E_ψ m` with a derivative kernel `ψ` of `φ` (`timeKernel`, `spaceKernel`,
`scaleKernel`), which is again `C¹` and compactly supported when `φ` is `C²`
(`contDiff_timeKernel`, `contDiff_spaceKernel`, `contDiff_scaleKernel`), and has mean zero
(`integral_timeKernel`, `integral_spaceKernel`, `integral_scaleKernel`). So the first-derivative
theorems apply again and give every second derivative, e.g. (`hasDerivAt_scaleDeriv_scale`)
`∂_ρ (ρ⁻¹ E_χ m) = −ρ⁻² E_χ m + ρ⁻² E_{χ'} m`, `χ' = scaleKernel χ`.
The generic bound `abs_inv_mul_scaleMollify_le` (`ψ` of mean zero, `ρ > 0`):
`|ρ⁻¹ E_ψ m| ≤ H ρ^{2θ − 1} ∫ |s|^θ |ψ| + L ∫ ‖z‖ |ψ|`
then gives (E4) term by term, e.g. `ρ |∂²_ρ E_φ m| ≤ C (H ρ^{2θ − 1} + L)`
(`abs_mul_scaleDeriv_scale_le`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Kernels

variable {φ : ℝ × E → ℝ}

theorem contDiff_timeKernel (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (timeKernel φ) :=
  (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem contDiff_spaceKernel (hφ : ContDiff ℝ 2 φ) (k : E) : ContDiff ℝ 1 (spaceKernel φ k) :=
  (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem hasCompactSupport_spaceKernel (hφc : HasCompactSupport φ) (k : E) :
    HasCompactSupport (spaceKernel φ k) :=
  (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun A : ℝ × E →L[ℝ] ℝ => A (0, k)) (by simp)

theorem contDiff_scaleKernel (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (scaleKernel φ) := by
  have hU : IsOpen {p : ℝ × (ℝ × E) | p.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have h1 := ((contDiffOn_dilateFamily hφ).fderiv_of_isOpen hU (m := 1) (by norm_num)).comp_contDiff
    (f := fun q : ℝ × E => ((1 : ℝ), q)) (by fun_prop) (fun q => by simp)
  exact h1.clm_apply contDiff_const

omit [NormedSpace ℝ E] in
theorem isBoundaryCoeff_one : IsBoundaryCoeff 1 1 0 0 (fun _ : ℝ × E => (1 : ℝ)) :=
  ⟨fun _ => by simp, fun _ _ _ => by simp, fun _ _ _ => by simp⟩

end Kernels

variable [MeasureSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

variable {θ K L H : ℝ} {m φ ψ : ℝ × E → ℝ}

/-- The time kernel has mean zero. -/
theorem integral_timeKernel (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ q : ℝ × E, timeKernel φ q = 0 := by
  have hd := hasDerivAt_scaleMollify_time isBoundaryCoeff_one one_pos hφ hφc one_ne_zero 0
    (0 : E)
  have hconst : (fun t' => scaleMollify φ (fun _ : ℝ × E => (1 : ℝ)) t' 1 (0 : E)) =
      fun _ => ∫ q, φ q := by
    funext t'; simp [scaleMollify]
  rw [hconst] at hd
  have := hd.unique (hasDerivAt_const _ _)
  simpa [scaleMollify] using this

/-- The tangential kernels have mean zero. -/
theorem integral_spaceKernel (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (k : E) :
    ∫ q : ℝ × E, spaceKernel φ k q = 0 := by
  have hd := hasFDerivAt_scaleMollify_space isBoundaryCoeff_one one_pos hφ hφc one_ne_zero 0
    (0 : E)
  have hconst : (fun y' => scaleMollify φ (fun _ : ℝ × E => (1 : ℝ)) 0 1 y') =
      fun _ => ∫ q, φ q := by
    funext y'; simp [scaleMollify]
  rw [hconst] at hd
  have h0 := hd.unique (hasFDerivAt_const _ _)
  have := congrArg (fun A : E →L[ℝ] ℝ => A k) h0
  simp only [zero_apply] at this
  rw [scaleMollifySpaceDeriv_apply isBoundaryCoeff_one one_pos hφ hφc] at this
  simpa [scaleMollify] using this

/-- Generic bound for a mean-zero kernel: for `ρ > 0`,
`|ρ⁻¹ E_ψ m| ≤ H ρ^{2θ − 1} ∫ |s|^θ |ψ| + L ∫ ‖z‖ |ψ|`. -/
theorem abs_inv_mul_scaleMollify_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (h0 : ∫ q, ψ q = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (t : ℝ) (y : E) :
    |ρ⁻¹ * scaleMollify ψ m t ρ y| ≤
      H * ρ ^ (2 * θ - 1) * (∫ q : ℝ × E, |q.1| ^ θ * |ψ q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |ψ q| := by
  have h := abs_scaleMollify_le_of_integral_eq_zero hm hθ hψ hψc h0 t ρ y
  have hpow : (ρ ^ 2) ^ θ = ρ ^ (2 * θ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
  have hpow' : ρ⁻¹ * ρ ^ (2 * θ) = ρ ^ (2 * θ - 1) := by
    rw [Real.rpow_sub hρ, Real.rpow_one]; field_simp
  rw [abs_mul, abs_of_pos (inv_pos.2 hρ)]
  calc ρ⁻¹ * |scaleMollify ψ m t ρ y|
      ≤ ρ⁻¹ * (H * (ρ ^ 2) ^ θ * (∫ q : ℝ × E, |q.1| ^ θ * |ψ q|) +
        L * |ρ| * ∫ q : ℝ × E, ‖q.2‖ * |ψ q|) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hρ.le)
    _ = _ := by
        rw [abs_of_pos hρ, hpow, ← hpow']
        field_simp

/-- The second derivative in the scale: with `χ = scaleKernel φ`, `χ' = scaleKernel χ`,
`∂_ρ (ρ⁻¹ E_χ m) = −ρ⁻² E_χ m + ρ⁻¹ (ρ⁻¹ E_{χ'} m)` for `ρ > 0`. -/
theorem hasDerivAt_scaleDeriv_scale (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (y : E) :
    HasDerivAt (fun ρ' => ρ'⁻¹ * scaleMollify (scaleKernel φ) m t ρ' y)
      (-(ρ ^ 2)⁻¹ * scaleMollify (scaleKernel φ) m t ρ y +
        ρ⁻¹ * (ρ⁻¹ * scaleMollify (scaleKernel (scaleKernel φ)) m t ρ y)) ρ := by
  have h1 := hasDerivAt_scaleMollify_scale hm hθ (contDiff_scaleKernel hφ)
    (hasCompactSupport_scaleKernel (hφ.of_le (by norm_num)) hφc) hρ t y
  have h2 := (hasDerivAt_inv hρ.ne').mul h1
  convert h2 using 1

/-- (E4) for `∂²_ρ`: for `ρ > 0`, `ρ |∂²_ρ E_φ m| ≤ C (H ρ^{2θ − 1} + L)`, with the explicit
constants given by moments of `χ` and `χ'`. -/
theorem abs_mul_scaleDeriv_scale_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (y : E) :
    |ρ * (-(ρ ^ 2)⁻¹ * scaleMollify (scaleKernel φ) m t ρ y +
        ρ⁻¹ * (ρ⁻¹ * scaleMollify (scaleKernel (scaleKernel φ)) m t ρ y))| ≤
      (H * ρ ^ (2 * θ - 1) * (∫ q : ℝ × E, |q.1| ^ θ * |scaleKernel φ q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |scaleKernel φ q|) +
      (H * ρ ^ (2 * θ - 1) * (∫ q : ℝ × E, |q.1| ^ θ * |scaleKernel (scaleKernel φ) q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |scaleKernel (scaleKernel φ) q|) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hχ := contDiff_scaleKernel hφ
  have hχc := hasCompactSupport_scaleKernel hφ1 hφc
  have hA := abs_inv_mul_scaleMollify_le hm hθ (continuous_scaleKernel hφ1) hχc
    (integral_scaleKernel hφ1 hφc) hρ t y
  have hB := abs_inv_mul_scaleMollify_le hm hθ (continuous_scaleKernel hχ)
    (hasCompactSupport_scaleKernel hχ hχc) (integral_scaleKernel hχ hχc) hρ t y
  have heq : ρ * (-(ρ ^ 2)⁻¹ * scaleMollify (scaleKernel φ) m t ρ y +
        ρ⁻¹ * (ρ⁻¹ * scaleMollify (scaleKernel (scaleKernel φ)) m t ρ y)) =
      -(ρ⁻¹ * scaleMollify (scaleKernel φ) m t ρ y) +
        ρ⁻¹ * scaleMollify (scaleKernel (scaleKernel φ)) m t ρ y := by
    field_simp
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add ?_ hB)
  rw [abs_neg]
  exact hA

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
