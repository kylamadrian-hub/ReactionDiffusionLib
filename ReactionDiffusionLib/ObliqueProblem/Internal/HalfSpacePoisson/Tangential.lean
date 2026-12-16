/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.HalfSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic

/-!
# Tangential derivatives of the half-space Poisson integral

Let `v` be a unit vector of `ℝⁿ`, `H = (ℝ ∙ v)ᗮ` the bounding hyperplane and `P[g]` the Poisson
integral `TauCeti.halfSpacePoissonIntegral` of data `g` on `H`. Since the Poisson kernel is
invariant under translations along `H`, a derivative of `P[g]` in a direction `w ∈ H` is the
Poisson integral of the corresponding derivative of the data:

`D_w P[g] = P[D_w g]` in the open half-space, for `g ∈ C¹` bounded with bounded derivative

(`ReactionDiffusionLib.ObliqueProblem.fderiv_halfSpacePoissonIntegral_apply`). We also record
the maximum-principle bound `|P[g]| ≤ sup |g|`
(`ReactionDiffusionLib.ObliqueProblem.abs_halfSpacePoissonIntegral_le`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem

open InnerProductSpace MeasureTheory Metric Module Set Filter Real TauCeti

open scoped RealInnerProductSpace Topology

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "U" => {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1}

/-- **Maximum principle for the Poisson integral.** In the open half-space, the Poisson integral
of measurable data bounded by `M` is bounded by `M`. -/
theorem abs_halfSpacePoissonIntegral_le (v : U) {g : (ℝ ∙ (v : E))ᗮ → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g) (hM : ∀ y, |g y| ≤ M) {x : E} (hx : 0 < ⟪(v : E), x⟫) :
    |halfSpacePoissonIntegral v g x| ≤ M := by
  have hi := integrable_halfSpacePoissonKernel_mul v hg hM hx
  have hc : ∀ c : ℝ, Integrable fun y : (ℝ ∙ (v : E))ᗮ ↦ halfSpacePoissonKernel n v x y * c :=
    fun c ↦ (integrable_halfSpacePoissonKernel v hx).mul_const c
  rw [abs_le]
  constructor
  · have := halfSpacePoissonIntegral_mono v (hc (-M)) hi (fun y ↦ (abs_le.1 (hM y)).1) hx
    rwa [halfSpacePoissonIntegral_const v hx] at this
  · have := halfSpacePoissonIntegral_mono v hi (hc M) (fun y ↦ (abs_le.1 (hM y)).2) hx
    rwa [halfSpacePoissonIntegral_const v hx] at this

/-- The Poisson kernel is invariant under translations along the hyperplane. -/
private theorem halfSpacePoissonKernel_add (v : U) (x : E) (y a : (ℝ ∙ (v : E))ᗮ) :
    halfSpacePoissonKernel n v (x + (a : E)) ((y + a : (ℝ ∙ (v : E))ᗮ) : E) =
      halfSpacePoissonKernel n v x y := by
  have ha : ⟪(v : E), (a : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 a.2
  rw [halfSpacePoissonKernel_def, halfSpacePoissonKernel_def, inner_add_right, ha, add_zero,
    Submodule.coe_add, add_sub_add_right_eq_sub]

/-- Moving the pole along the hyperplane is the same as translating the data. -/
private theorem halfSpacePoissonIntegral_add_smul (v : U) (g : (ℝ ∙ (v : E))ᗮ → ℝ) (x : E)
    (w : (ℝ ∙ (v : E))ᗮ) (s : ℝ) :
    halfSpacePoissonIntegral v g (x + s • (w : E)) =
      ∫ y : (ℝ ∙ (v : E))ᗮ, halfSpacePoissonKernel n v x y * g (y + s • w) := by
  rw [halfSpacePoissonIntegral_def, ← integral_add_right_eq_self _ (s • w)]
  congr 1
  ext y
  rw [← halfSpacePoissonKernel_add v x y (s • w), Submodule.coe_smul]

/-- **Tangential derivatives commute with the Poisson integral.** Let `g` be a `C¹` function on
the hyperplane `⟪v, ·⟫ = 0`, bounded with bounded derivative. At every point `x` of the open
half-space and for every direction `w` in the hyperplane, `D_w P[g](x) = P[D_w g](x)`. -/
theorem fderiv_halfSpacePoissonIntegral_apply (v : U) {g : (ℝ ∙ (v : E))ᗮ → ℝ} {M L : ℝ}
    (hg : ContDiff ℝ 1 g) (hM : ∀ y, |g y| ≤ M) (hL : ∀ y, ‖fderiv ℝ g y‖ ≤ L) {x : E}
    (hx : 0 < ⟪(v : E), x⟫) (w : (ℝ ∙ (v : E))ᗮ) :
    fderiv ℝ (halfSpacePoissonIntegral v g) x w =
      halfSpacePoissonIntegral v (fun y ↦ fderiv ℝ g y w) x := by
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hcont : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hKm : Measurable fun y : (ℝ ∙ (v : E))ᗮ ↦ halfSpacePoissonKernel n v x y := by
    simp_rw [halfSpacePoissonKernel_def]
    fun_prop
  have hKi := integrable_halfSpacePoissonKernel (n := n) v hx
  have hK : ∀ y : (ℝ ∙ (v : E))ᗮ, 0 ≤ halfSpacePoissonKernel n v x y := fun y ↦
    (halfSpacePoissonKernel_pos_on_hyperplane v hx y).le
  -- Differentiate `s ↦ ∫ K(x, y) g(y + s w) dy` under the integral sign at `s = 0`.
  have hline : ∀ s : ℝ, ∀ y : (ℝ ∙ (v : E))ᗮ,
      HasDerivAt (fun s : ℝ ↦ g (y + s • w)) (fderiv ℝ g (y + s • w) w) s := by
    intro s y
    have h1 : HasDerivAt (fun s : ℝ ↦ y + s • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add y
    exact (hdiff _).hasFDerivAt.comp_hasDerivAt s h1
  have hgi := integrable_halfSpacePoissonKernel_mul v hdiff.continuous.aestronglyMeasurable hM hx
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := (0 : ℝ))
    (F := fun s (y : (ℝ ∙ (v : E))ᗮ) ↦ halfSpacePoissonKernel n v x y * g (y + s • w))
    (F' := fun s (y : (ℝ ∙ (v : E))ᗮ) ↦
      halfSpacePoissonKernel n v x y * fderiv ℝ g (y + s • w) w)
    (bound := fun (y : (ℝ ∙ (v : E))ᗮ) ↦ halfSpacePoissonKernel n v x y * (L * ‖w‖)) univ_mem
    (Eventually.of_forall fun s ↦ hKm.aestronglyMeasurable.mul
      (hdiff.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (by simpa using hgi)
    (hKm.aestronglyMeasurable.mul
      ((hcont.clm_apply continuous_const).comp (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun y s _ ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK y)]
      exact mul_le_mul_of_nonneg_left
        (((fderiv ℝ g (y + s • w)).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _))) (hK y))
    (hKi.mul_const _)
    (ae_of_all _ fun y s _ ↦ (hline s y).const_mul _)
  have hint := hmain.2
  simp only [zero_smul, add_zero] at hint
  -- The same function is `s ↦ P[g](x + s w)`, whose derivative at `0` is `D_w P[g](x)`.
  have hfun : (fun s : ℝ ↦
        ∫ y : (ℝ ∙ (v : E))ᗮ, halfSpacePoissonKernel n v x y * g (y + s • w)) =
      fun s ↦ halfSpacePoissonIntegral v g (x + s • (w : E)) :=
    funext fun s ↦ (halfSpacePoissonIntegral_add_smul v g x w s).symm
  rw [hfun] at hint
  have hharm := harmonicOnNhd_halfSpacePoissonIntegral v hdiff.continuous.aestronglyMeasurable hM
  have hP : DifferentiableAt ℝ (halfSpacePoissonIntegral v g) x :=
    (hharm x hx).analyticAt.differentiableAt
  have hlineP : HasDerivAt (fun s : ℝ ↦ halfSpacePoissonIntegral v g (x + s • (w : E)))
      (fderiv ℝ (halfSpacePoissonIntegral v g) x w) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • (w : E)) (w : E) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w : E)).const_add x
    exact hP.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  rw [hlineP.unique hint, halfSpacePoissonIntegral_def]

end ReactionDiffusionLib.ObliqueProblem
