/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ScaleMollifierSecond
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The boundary-scale mollifier is `C¹` in the spatial variables `x = (ρ, y)`

Boundary-straightening argument (Lemma E, (E2)): for fixed `t` and `ρ > 0`,
`(ρ, y) ↦ E_φ m(t, ρ, y)` is strictly differentiable, with derivative
`(a, k) ↦ a ρ⁻¹ E_χ m(t, ρ, y) + D_y E_φ m(t, ρ, y) k`
(`hasStrictFDerivAt_scaleMollify_spatial`). The partial derivatives are those of
`hasDerivAt_scaleMollify_scale` and `hasFDerivAt_scaleMollify_space`; both are continuous in
`(ρ, y)` (`continuousAt_scaleMollifySpaceDeriv`), and Mathlib's
`hasStrictFDerivAt_uncurry_coprod` (continuous partial derivatives) combines them.

`norm_scaleMollifySpaceDeriv_le`: `‖D_y E_φ m‖ ≤ L ∫ |φ|` ((E2) for `D′`, from the Lipschitz
inheritance, no derivative of `m`).

`exists_probabilityKernel`: a kernel `ψ` as required in Lemma E exists (smooth, compactly
supported, `ψ ≥ 0`, `∫ ψ = 1`), from Mathlib's normed bump functions.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Metric Set Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

variable {θ K L H : ℝ} {m φ : ℝ × E → ℝ}

omit [MeasureSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem tangentialShift_eq_smul (ρ : ℝ) :
    tangentialShift (E := E) ρ = ρ⁻¹ • (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E) := by
  ext k <;> simp [tangentialShift]

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- `D_y E_φ m = ρ⁻¹ ∫ m(t − ρ² s, y − ρ z) Dφ(s, z)(0, ·)`. -/
theorem scaleMollifySpaceDeriv_eq_smul (φ m : ℝ × E → ℝ) (t ρ : ℝ) (y : E) :
    scaleMollifySpaceDeriv φ m t ρ y = ρ⁻¹ • ∫ q : ℝ × E, m (t - ρ ^ 2 * q.1, y - ρ • q.2) •
      (fderiv ℝ φ q).comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) := by
  rw [scaleMollifySpaceDeriv, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [tangentialShift_eq_smul, ContinuousLinearMap.comp_smul, smul_comm]

/-- The tangential derivative is continuous in `(ρ, y)` at every `ρ ≠ 0`. -/
theorem continuousAt_scaleMollifySpaceDeriv (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (t : ℝ) {u : ℝ × E} (hu : u.1 ≠ 0) :
    ContinuousAt (fun v : ℝ × E => scaleMollifySpaceDeriv φ m t v.1 v.2) u := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  set J : E →L[ℝ] ℝ × E := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  simp_rw [scaleMollifySpaceDeriv_eq_smul]
  refine (continuousAt_fst.inv₀ hu).smul (Continuous.continuousAt ?_)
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

/-- `E_φ m(t, ·, ·)` is `C¹` in `x = (ρ, y)` for `ρ > 0`: strict derivative
`(a, k) ↦ a ρ⁻¹ E_χ m(t, ρ, y) + D_y E_φ m(t, ρ, y) k`. -/
theorem hasStrictFDerivAt_scaleMollify_spatial (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (t : ℝ) {u : ℝ × E} (hu : 0 < u.1) :
    HasStrictFDerivAt (fun v : ℝ × E => scaleMollify φ m t v.1 v.2)
      (((u.1⁻¹ * scaleMollify (scaleKernel φ) m t u.1 u.2) • ContinuousLinearMap.id ℝ ℝ).coprod
        (scaleMollifySpaceDeriv φ m t u.1 u.2)) u := by
  have hU : {v : ℝ × E | 0 < v.1} ∈ 𝓝 u :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hu
  refine hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (f := fun ρ y => scaleMollify φ m t ρ y)
    (f₁ := fun ρ y => (ρ⁻¹ * scaleMollify (scaleKernel φ) m t ρ y) • ContinuousLinearMap.id ℝ ℝ)
    (f₂ := fun ρ y => scaleMollifySpaceDeriv φ m t ρ y) (u := u) ?_ ?_ ?_ ?_
  · filter_upwards [hU] with v hv
    have h := (hasDerivAt_scaleMollify_scale hm hθ hφ hφc hv t v.2).hasFDerivAt
    refine h.congr_fderiv ?_
    change _ = (v.1⁻¹ * scaleMollify (scaleKernel φ) m t v.1 v.2) • ContinuousLinearMap.id ℝ ℝ
    ext
    simp
  · filter_upwards [hU] with v hv
    exact hasFDerivAt_scaleMollify_space hm hθ hφ hφc hv.ne' t v.2
  · have hE := continuous_scaleMollify hm hθ (continuous_scaleKernel hφ)
      (hasCompactSupport_scaleKernel hφ hφc)
    have hc : ContinuousAt
        (fun v : ℝ × E => v.1⁻¹ * scaleMollify (scaleKernel φ) m t v.1 v.2) u :=
      (continuousAt_fst.inv₀ hu.ne').mul
        (hE.comp (by fun_prop : Continuous fun v : ℝ × E => (t, v.1, v.2))).continuousAt
    exact hc.smul continuousAt_const
  · exact continuousAt_scaleMollifySpaceDeriv hm hθ hφ hφc t hu.ne'

/-- (E2) for `D′`: `‖D_y E_φ m(t, ρ, y)‖ ≤ L ∫ |φ|` (`= L` for a probability kernel). -/
theorem norm_scaleMollifySpaceDeriv_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hL : 0 ≤ L) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (t : ℝ) (y : E) :
    ‖scaleMollifySpaceDeriv φ m t ρ y‖ ≤ L * ∫ q : ℝ × E, |φ q| := by
  refine (hasFDerivAt_scaleMollify_space hm hθ hφ hφc hρ t y).le_of_lip'
    (mul_nonneg hL (integral_nonneg fun _ => abs_nonneg _)) (Eventually.of_forall fun y' => ?_)
  have h := abs_scaleMollify_sub_scaleMollify_space_le hm hθ hφ.continuous hφc t ρ y' y
  rw [Real.norm_eq_abs]
  exact h.trans (le_of_eq (by ring))

/-- A probability kernel for Lemma E: smooth, compactly supported, nonnegative, `∫ ψ = 1`. -/
theorem exists_probabilityKernel :
    ∃ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ (∀ q, 0 ≤ ψ q) ∧
      ∫ q, ψ q = 1 := by
  have : (volume : Measure (ℝ × E)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let f : ContDiffBump (0 : ℝ × E) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, f.nonneg_normed,
    f.integral_normed⟩

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
