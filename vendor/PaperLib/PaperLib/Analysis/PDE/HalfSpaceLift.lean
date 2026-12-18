/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.HalfSpaceGeometry
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import TauCeti.Analysis.Holder.Normed
import PaperLib.Analysis.Convolution.HalfSpaceMollifier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Half-Space Boundary Trace, Normal Profile, and Boundary Mollification Lift

Provides the analytic building blocks for lifting boundary data on the upper half-space
`HalfSpace m = {x : ℝ^{m+1} | 0 < x 0}` into `C^{2,α}` functions:

1. **Boundary trace** `boundaryTrace g`: continuous tangential trace on `{x 0 = 0}` obtained as
   the uniform limit of `g (proj₀ x + (j + 1)⁻¹ e₀)`, linear in `g`, with
   `|g x - boundaryTrace g x| ≤ ‖g‖ (x 0)^α`.
2. **Normal profile** `normalProfile m x = cutoffQuad (x 0)`: smooth function equal to
   `(x 0)² / 2` on `0 < x 0 < 1` and vanishing for `x 0 ≥ 2`, with explicit `D¹, D², D³`
   formulas and uniform bounds.
3. **Homogeneous boundary mollifier** `mollifyBoundary g`: constant for `m = 0`, and transported
   from `PaperLib.Analysis.Convolution.halfSpaceMollifierCore` along the canonical coordinate
   splitting isometry `ℝ^{k+2} ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ^{k+1})` for `m = k + 1`, yielding
   `C³` regularity and singular derivative bounds `‖D^j v x‖ ≤ C_j ‖g‖ (x 0)^{α - j}` for
   `j = 1, 2, 3`.

## Main definitions

* `PaperLib.Analysis.PDE.boundaryTrace`: continuous tangential trace of
  `g ∈ HolderSpace α (HalfSpace m) ℝ`.
* `PaperLib.Analysis.PDE.normalProfile`: smooth quadratic-cutoff profile in the normal coordinate
  `x 0`.
* `PaperLib.Analysis.PDE.mollifyBoundary`: smooth boundary mollification of `boundaryTrace g` on
  `HalfSpace m`.

## Main results

* `PaperLib.Analysis.PDE.boundaryTrace_zero`: the boundary trace of `0` vanishes identically.
* `PaperLib.Analysis.PDE.abs_apply_sub_boundaryTrace_le`: pointwise convergence rate
  `|g x - boundaryTrace g x| ≤ ‖g‖ (x 0)^α`.
* `PaperLib.Analysis.PDE.exists_normalProfile_props`: regularity, exact inner/outer formulas, and
  derivative bounds for `normalProfile m`.
* `PaperLib.Analysis.PDE.mollifyBoundary_zero`, `PaperLib.Analysis.PDE.mollifyBoundary_add`,
  `PaperLib.Analysis.PDE.mollifyBoundary_smul`: linearity of `mollifyBoundary` on `HalfSpace m`.
* `PaperLib.Analysis.PDE.exists_mollifyBoundary_bounds`: uniform `C³` regularity, boundary
  approximation, and singular derivative estimates for `mollifyBoundary g`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001. DOI: 10.1007/978-3-642-61798-0.
* S. Agmon, A. Douglis, and L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions. I*, Comm. Pure Appl. Math.
  12 (1959), 623–727. DOI: 10.1002/cpa.3160120405.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics 12, AMS, 1996. DOI: 10.1090/gsm/012.
-/

public section
noncomputable section

namespace PaperLib.Analysis.PDE

open MeasureTheory Set Filter Topology Real Metric TauCeti TauCeti.PDE
open PaperLib.Analysis.Convolution
open scoped NNReal ENNReal

section HalfSpaceLift

variable {m : ℕ} {α : ℝ≥0}

/-! ### Step 1: Tangential projection and boundary trace -/

/-- Orthogonal projection of `ℝ^{m+1}` onto the boundary hyperplane `{x 0 = 0}`. -/
private def projZero (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1))) -
    (coordZeroL m).smulRight (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))

private theorem projZero_apply_zero (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    projZero m x 0 = 0 := by
  simp [projZero]

private theorem projZero_apply_of_ne (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1)))
    {i : Fin (m + 1)} (hi : i ≠ 0) :
    projZero m x i = x i := by
  simp [projZero, hi]

private theorem projZero_eq_zero_of_zero (x : EuclideanSpace ℝ (Fin 1)) :
    projZero 0 x = 0 := by
  ext i
  rw [Fin.eq_zero i, projZero_apply_zero]; rfl

private theorem projZero_eq_mkCoord_zero (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 2))) :
    projZero (k + 1) x = mkCoord k 0 (tailCLM k x) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rw [projZero_apply_zero, mkCoord_zero]
  · intro j
    rw [projZero_apply_of_ne (k + 1) x (Fin.succ_ne_zero j), mkCoord_succ, tailCLM_apply]

private theorem mem_halfSpace_projZero_add (x : EuclideanSpace ℝ (Fin (m + 1))) {t : ℝ}
    (ht : 0 < t) :
    projZero m x + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) ∈ HalfSpace m := by
  rw [mem_sdHalf]
  simp only [PiLp.add_apply, PiLp.smul_apply, projZero_apply_zero, PiLp.single_eq_same,
    smul_eq_mul, mul_one, zero_add]
  exact ht

/-- Boundary trace sequence `j ↦ g (projZero x + (j + 1)⁻¹ e₀)`. -/
private def traceSeq (g : HolderSpace α (HalfSpace m) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (j : ℕ) : ℝ :=
  g ⟨projZero m x + (((j : ℝ) + 1)⁻¹) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ),
    mem_halfSpace_projZero_add x (by positivity)⟩

/-- Continuous boundary trace of `g ∈ C^{0,α}(HalfSpace m)` extended constantly in `x 0`. -/
def boundaryTrace (g : HolderSpace α (HalfSpace m) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  limUnder atTop (traceSeq g x)

/-- The boundary trace of the zero function vanishes identically. -/
@[simp]
theorem boundaryTrace_zero (x : EuclideanSpace ℝ (Fin (m + 1))) :
    boundaryTrace (0 : HolderSpace α (HalfSpace m) ℝ) x = 0 := by
  have hseq : traceSeq (0 : HolderSpace α (HalfSpace m) ℝ) x = fun _ ↦ (0 : ℝ) := by
    funext j; simp [traceSeq]
  rw [boundaryTrace, hseq]
  exact tendsto_const_nhds.limUnder_eq

private theorem tendsto_traceSeq (hα : 0 < α) (g : HolderSpace α (HalfSpace m) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    Tendsto (traceSeq g x) atTop (𝓝 (boundaryTrace g x)) := by
  have hcauchy : CauchySeq (traceSeq g x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ ↦ ‖g‖ * (((n : ℝ) + 1)⁻¹) ^ (α : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ (α : ℝ)) atTop (𝓝 (0 ^ (α : ℝ))) :=
        (Real.continuous_rpow_const α.coe_nonneg).continuousAt.tendsto.comp h1
      rw [Real.zero_rpow (by exact_mod_cast hα.ne')] at h2
      simpa only [mul_zero] using h2.const_mul ‖g‖
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨N, fun j hj l hl ↦ ?_⟩
    set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
    have hH := g.holderWith_nnnorm.dist_le
      ⟨projZero m x + (((j : ℝ) + 1)⁻¹) • e₀, mem_halfSpace_projZero_add x (by positivity)⟩
      ⟨projZero m x + (((l : ℝ) + 1)⁻¹) • e₀, mem_halfSpace_projZero_add x (by positivity)⟩
    have hdist : dist (⟨projZero m x + (((j : ℝ) + 1)⁻¹) • e₀,
          mem_halfSpace_projZero_add x (by positivity)⟩ : HalfSpace m)
        ⟨projZero m x + (((l : ℝ) + 1)⁻¹) • e₀,
          mem_halfSpace_projZero_add x (by positivity)⟩ =
        |((j : ℝ) + 1)⁻¹ - ((l : ℝ) + 1)⁻¹| := by
      change ‖(projZero m x + (((j : ℝ) + 1)⁻¹) • e₀) -
          (projZero m x + (((l : ℝ) + 1)⁻¹) • e₀)‖ = _
      have hsub : (projZero m x + (((j : ℝ) + 1)⁻¹) • e₀) -
          (projZero m x + (((l : ℝ) + 1)⁻¹) • e₀) =
          (((j : ℝ) + 1)⁻¹ - ((l : ℝ) + 1)⁻¹) • e₀ := by module
      rw [hsub, norm_smul, Real.norm_eq_abs]
      simp [e₀]
    have habs : |((j : ℝ) + 1)⁻¹ - ((l : ℝ) + 1)⁻¹| ≤ ((N : ℝ) + 1)⁻¹ := by
      have hj' : ((j : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
      have hl' : ((l : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hl 1)
      have hj0 : 0 ≤ ((j : ℝ) + 1)⁻¹ := by positivity
      have hl0 : 0 ≤ ((l : ℝ) + 1)⁻¹ := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hrpow : |((j : ℝ) + 1)⁻¹ - ((l : ℝ) + 1)⁻¹| ^ (α : ℝ) ≤
        (((N : ℝ) + 1)⁻¹) ^ (α : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) habs α.coe_nonneg
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    change dist (traceSeq g x j) (traceSeq g x l) < ε
    calc dist (traceSeq g x j) (traceSeq g x l)
        ≤ ‖g‖ * |((j : ℝ) + 1)⁻¹ - ((l : ℝ) + 1)⁻¹| ^ (α : ℝ) := by
          simpa only [traceSeq, coe_nnNorm, hdist] using hH
      _ ≤ ‖g‖ * (((N : ℝ) + 1)⁻¹) ^ (α : ℝ) := mul_le_mul_of_nonneg_left hrpow (norm_nonneg g)
      _ < ε := hN'
  exact hcauchy.tendsto_limUnder

private theorem abs_boundaryTrace_le (hα : 0 < α) (g : HolderSpace α (HalfSpace m) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    |boundaryTrace g x| ≤ ‖g‖ := by
  refine le_of_tendsto ((tendsto_traceSeq hα g x).abs) (Filter.Eventually.of_forall fun j ↦ ?_)
  simpa only [traceSeq, Real.norm_eq_abs] using g.norm_apply_le _

private theorem abs_boundaryTrace_sub_le (hα : 0 < α) (g : HolderSpace α (HalfSpace m) ℝ)
    (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    |boundaryTrace g x - boundaryTrace g y| ≤ ‖g‖ * ‖projZero m x - projZero m y‖ ^ (α : ℝ) := by
  have hlim : Tendsto (fun j ↦ |traceSeq g x j - traceSeq g y j|) atTop
      (𝓝 |boundaryTrace g x - boundaryTrace g y|) :=
    ((tendsto_traceSeq hα g x).sub (tendsto_traceSeq hα g y)).abs
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun j ↦ ?_)
  have hH := g.holderWith_nnnorm.dist_le
    ⟨projZero m x + (((j : ℝ) + 1)⁻¹) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ),
      mem_halfSpace_projZero_add x (by positivity)⟩
    ⟨projZero m y + (((j : ℝ) + 1)⁻¹) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ),
      mem_halfSpace_projZero_add y (by positivity)⟩
  have hsub : (projZero m x + (((j : ℝ) + 1)⁻¹) •
        EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) -
      (projZero m y + (((j : ℝ) + 1)⁻¹) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) =
      projZero m x - projZero m y := by abel
  simpa only [traceSeq, Real.dist_eq, coe_nnNorm, Subtype.dist_eq, dist_eq_norm,
    Real.norm_eq_abs, hsub] using hH

/-- Pointwise convergence rate of `g` to `boundaryTrace g` at the boundary `{x 0 = 0}`. -/
theorem abs_apply_sub_boundaryTrace_le (hα : 0 < α)
    (g : HolderSpace α (HalfSpace m) ℝ) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ HalfSpace m) :
    |g ⟨x, hx⟩ - boundaryTrace g x| ≤ ‖g‖ * (x 0) ^ (α : ℝ) := by
  set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have hlim_lhs : Tendsto (fun j ↦ |g ⟨x, hx⟩ - traceSeq g x j|) atTop
      (𝓝 |g ⟨x, hx⟩ - boundaryTrace g x|) :=
    (tendsto_const_nhds.sub (tendsto_traceSeq hα g x)).abs
  have hlim_rhs : Tendsto (fun j : ℕ ↦ ‖g‖ * |x 0 - ((j : ℝ) + 1)⁻¹| ^ (α : ℝ)) atTop
      (𝓝 (‖g‖ * (x 0) ^ (α : ℝ))) := by
    have h1 : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun j : ℕ ↦ |x 0 - ((j : ℝ) + 1)⁻¹|) atTop (𝓝 (x 0)) := by
      have hpos : 0 < x 0 := mem_sdHalf.mp hx
      simpa only [sub_zero, abs_of_pos hpos] using ((tendsto_const_nhds (x := x 0)).sub h1).abs
    exact ((Real.continuous_rpow_const α.coe_nonneg).continuousAt.tendsto.comp h2).const_mul ‖g‖
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall fun j ↦ ?_)
  have hH := g.holderWith_nnnorm.dist_le ⟨x, hx⟩
    ⟨projZero m x + (((j : ℝ) + 1)⁻¹) • e₀, mem_halfSpace_projZero_add x (by positivity)⟩
  have hsub : x - (projZero m x + (((j : ℝ) + 1)⁻¹) • e₀) = (x 0 - ((j : ℝ) + 1)⁻¹) • e₀ := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp [e₀, projZero_apply_zero]
    · simp [e₀, projZero_apply_of_ne m x hi, hi]
  have hnorm : ‖x - (projZero m x + (((j : ℝ) + 1)⁻¹) • e₀)‖ = |x 0 - ((j : ℝ) + 1)⁻¹| := by
    rw [hsub, norm_smul, Real.norm_eq_abs]; simp [e₀]
  simpa only [traceSeq, Real.dist_eq, coe_nnNorm, Subtype.dist_eq, dist_eq_norm,
    Real.norm_eq_abs, hnorm] using hH

private theorem boundaryTrace_add (hα : 0 < α) (g₁ g₂ : HolderSpace α (HalfSpace m) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    boundaryTrace (g₁ + g₂) x = boundaryTrace g₁ x + boundaryTrace g₂ x := by
  have h1 : Tendsto (traceSeq (g₁ + g₂) x) atTop (𝓝 (boundaryTrace g₁ x + boundaryTrace g₂ x)) :=
    (tendsto_traceSeq hα g₁ x).add (tendsto_traceSeq hα g₂ x)
  exact tendsto_nhds_unique (tendsto_traceSeq hα (g₁ + g₂) x) h1

private theorem boundaryTrace_smul (hα : 0 < α) (c : ℝ) (g : HolderSpace α (HalfSpace m) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    boundaryTrace (c • g) x = c * boundaryTrace g x := by
  have h1 : Tendsto (traceSeq (c • g) x) atTop (𝓝 (c * boundaryTrace g x)) :=
    (tendsto_traceSeq hα g x).const_mul c
  exact tendsto_nhds_unique (tendsto_traceSeq hα (c • g) x) h1

private theorem continuous_boundaryTrace_mkCoord {k : ℕ} (hα : 0 < α)
    (g : HolderSpace α (HalfSpace (k + 1)) ℝ) :
    Continuous (fun w : EuclideanSpace ℝ (Fin (k + 1)) ↦ boundaryTrace g (mkCoord k 0 w)) := by
  refine continuous_iff_continuousAt.mpr fun w ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hlip : ∀ w', |boundaryTrace g (mkCoord k 0 w') - boundaryTrace g (mkCoord k 0 w)| ≤
      ‖g‖ * ‖w' - w‖ ^ (α : ℝ) := fun w' ↦ by
    have h := abs_boundaryTrace_sub_le hα g (mkCoord k 0 w') (mkCoord k 0 w)
    rw [projZero_eq_mkCoord_zero, projZero_eq_mkCoord_zero, tailCLM_mkCoord,
      tailCLM_mkCoord, norm_mkCoord_sub_mkCoord_same_zero] at h
    exact h
  have hpos : 0 < ‖g‖ + 1 := by positivity
  refine ⟨(ε / (‖g‖ + 1)) ^ ((α : ℝ)⁻¹), Real.rpow_pos_of_pos (div_pos hε hpos) _,
    fun w' hw' ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hw'
  calc |boundaryTrace g (mkCoord k 0 w') - boundaryTrace g (mkCoord k 0 w)|
      ≤ ‖g‖ * ‖w' - w‖ ^ (α : ℝ) := hlip w'
    _ ≤ (‖g‖ + 1) * ‖w' - w‖ ^ (α : ℝ) := by gcongr; linarith
    _ < (‖g‖ + 1) * ((ε / (‖g‖ + 1)) ^ ((α : ℝ)⁻¹)) ^ (α : ℝ) := by gcongr
    _ = ε := by
        rw [← Real.rpow_mul (div_pos hε hpos).le,
          inv_mul_cancel₀ (by exact_mod_cast hα.ne'), Real.rpow_one]
        field_simp [hpos.ne']

/-! ### Step 2: Smooth 1D cutoff `cutoffQuad` and normal profile `normalProfile` -/

/-- Smooth 1D bump equal to `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
private def cutoffBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Smooth 1D profile equal to `t^2 / 2` on `[-1, 1]` and `0` for `|t| ≥ 2`. -/
private def cutoffQuad (t : ℝ) : ℝ :=
  (t ^ 2 / 2) * cutoffBump t

private theorem contDiff_cutoffQuad : ContDiff ℝ (4 : ℕ) cutoffQuad :=
  ((contDiff_id.pow 2).div_const 2).mul cutoffBump.contDiff

private theorem cutoffQuad_eq_sq_div_two {t : ℝ} (ht : |t| ≤ 1) :
    cutoffQuad t = t ^ 2 / 2 := by
  have hmem : t ∈ closedBall (0 : ℝ) cutoffBump.rIn := by
    simpa [cutoffBump, Real.dist_eq] using ht
  rw [cutoffQuad, cutoffBump.one_of_mem_closedBall hmem, mul_one]

private theorem cutoffQuad_eq_zero_of_ge {t : ℝ} (ht : 2 ≤ t) :
    cutoffQuad t = 0 := by
  have hle : cutoffBump.rOut ≤ dist t 0 := by
    simp only [cutoffBump, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith : 0 ≤ t)]
    exact ht
  rw [cutoffQuad, cutoffBump.zero_of_le_dist hle, mul_zero]

private theorem abs_cutoffQuad_le {t : ℝ} : |cutoffQuad t| ≤ t ^ 2 / 2 := by
  rw [cutoffQuad, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2),
    abs_of_nonneg cutoffBump.nonneg]
  exact mul_le_of_le_one_right (by positivity) cutoffBump.le_one

private theorem deriv_cutoffQuad_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    deriv cutoffQuad t = t := by
  have hev : cutoffQuad =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 / 2 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
      cutoffQuad_eq_sq_div_two (abs_le.mpr ⟨hs.1.le, hs.2.le⟩)
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
    have h1 := ((hasDerivAt_pow 2 t).div_const 2)
    convert h1 using 1; ring
  exact hd.deriv

private theorem deriv2_cutoffQuad_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    deriv (deriv cutoffQuad) t = 1 := by
  have hev : deriv cutoffQuad =ᶠ[𝓝 t] fun s : ℝ ↦ s :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ deriv_cutoffQuad_of_mem_Ioo hs
  rw [hev.deriv_eq, deriv_id'']

private theorem deriv3_cutoffQuad_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    deriv (deriv (deriv cutoffQuad)) t = 0 := by
  have hev : deriv (deriv cutoffQuad) =ᶠ[𝓝 t] fun _ : ℝ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ deriv2_cutoffQuad_of_mem_Ioo hs
  rw [hev.deriv_eq, deriv_const]

private theorem deriv_cutoffQuad_eq_zero_of_ge {t : ℝ} (ht : 2 ≤ t) :
    deriv cutoffQuad t = 0 := by
  have hcd1 : ContDiff ℝ (3 : ℕ) (deriv cutoffQuad) := contDiff_cutoffQuad.deriv'
  have hcl : IsClosed {s : ℝ | deriv cutoffQuad s = 0} :=
    isClosed_eq hcd1.continuous continuous_const
  have hsub : Ioi (2 : ℝ) ⊆ {s : ℝ | deriv cutoffQuad s = 0} := fun s hs ↦ by
    have hev : cutoffQuad =ᶠ[𝓝 s] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun r hr ↦
        cutoffQuad_eq_zero_of_ge (le_of_lt hr)
    rw [Set.mem_ofPred_eq, hev.deriv_eq, deriv_const]
  have hmem : t ∈ closure (Ioi (2 : ℝ)) := by rw [closure_Ioi]; exact ht
  exact hcl.closure_subset_iff.mpr hsub hmem

private theorem deriv2_cutoffQuad_eq_zero_of_ge {t : ℝ} (ht : 2 ≤ t) :
    deriv (deriv cutoffQuad) t = 0 := by
  have hcd1 : ContDiff ℝ (3 : ℕ) (deriv cutoffQuad) := contDiff_cutoffQuad.deriv'
  have hcd2 : ContDiff ℝ (2 : ℕ) (deriv (deriv cutoffQuad)) := hcd1.deriv'
  have hcl : IsClosed {s : ℝ | deriv (deriv cutoffQuad) s = 0} :=
    isClosed_eq hcd2.continuous continuous_const
  have hsub : Ioi (2 : ℝ) ⊆ {s : ℝ | deriv (deriv cutoffQuad) s = 0} := fun s hs ↦ by
    have hev : deriv cutoffQuad =ᶠ[𝓝 s] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun r hr ↦
        deriv_cutoffQuad_eq_zero_of_ge (le_of_lt hr)
    rw [Set.mem_ofPred_eq, hev.deriv_eq, deriv_const]
  have hmem : t ∈ closure (Ioi (2 : ℝ)) := by rw [closure_Ioi]; exact ht
  exact hcl.closure_subset_iff.mpr hsub hmem

private theorem deriv3_cutoffQuad_eq_zero_of_ge {t : ℝ} (ht : 2 ≤ t) :
    deriv (deriv (deriv cutoffQuad)) t = 0 := by
  have hcd1 : ContDiff ℝ (3 : ℕ) (deriv cutoffQuad) := contDiff_cutoffQuad.deriv'
  have hcd2 : ContDiff ℝ (2 : ℕ) (deriv (deriv cutoffQuad)) := hcd1.deriv'
  have hcd3 : ContDiff ℝ (1 : ℕ) (deriv (deriv (deriv cutoffQuad))) := hcd2.deriv'
  have hcl : IsClosed {s : ℝ | deriv (deriv (deriv cutoffQuad)) s = 0} :=
    isClosed_eq hcd3.continuous continuous_const
  have hsub : Ioi (2 : ℝ) ⊆ {s : ℝ | deriv (deriv (deriv cutoffQuad)) s = 0} := fun s hs ↦ by
    have hev : deriv (deriv cutoffQuad) =ᶠ[𝓝 s] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun r hr ↦
        deriv2_cutoffQuad_eq_zero_of_ge (le_of_lt hr)
    rw [Set.mem_ofPred_eq, hev.deriv_eq, deriv_const]
  have hmem : t ∈ closure (Ioi (2 : ℝ)) := by rw [closure_Ioi]; exact ht
  exact hcl.closure_subset_iff.mpr hsub hmem

private theorem exists_cutoffQuad_bounds :
    ∃ A₁ A₂ A₃ : ℝ, 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ 0 ≤ A₃ ∧
      (∀ t : ℝ, 0 ≤ t → |deriv cutoffQuad t| ≤ A₁ * t) ∧
      (∀ t : ℝ, 0 ≤ t → |deriv (deriv cutoffQuad) t| ≤ A₂) ∧
      (∀ t : ℝ, 0 ≤ t → |deriv (deriv (deriv cutoffQuad)) t| ≤ A₃) := by
  have hcd1 : ContDiff ℝ (3 : ℕ) (deriv cutoffQuad) := contDiff_cutoffQuad.deriv'
  have hcd2 : ContDiff ℝ (2 : ℕ) (deriv (deriv cutoffQuad)) := hcd1.deriv'
  have hcd3 : ContDiff ℝ (1 : ℕ) (deriv (deriv (deriv cutoffQuad))) := hcd2.deriv'
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcd1.continuous.continuousOn (s := Icc (0 : ℝ) 2))
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcd2.continuous.continuousOn (s := Icc (0 : ℝ) 2))
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcd3.continuous.continuousOn (s := Icc (0 : ℝ) 2))
  refine ⟨max 1 M₁, max 0 M₂, max 0 M₃, by positivity, le_max_left _ _, le_max_left _ _,
    ?_, ?_, ?_⟩
  · intro t ht
    by_cases ht1 : t < 1
    · by_cases ht0 : t = 0
      · subst ht0
        have hd0 : deriv cutoffQuad 0 = 0 := deriv_cutoffQuad_of_mem_Ioo (by norm_num)
        simp [hd0]
      · have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        rw [deriv_cutoffQuad_of_mem_Ioo ⟨by linarith, ht1⟩, abs_of_pos hpos]
        exact le_mul_of_one_le_left hpos.le (le_max_left 1 M₁)
    · push Not at ht1
      by_cases ht2 : t ≤ 2
      · calc |deriv cutoffQuad t| ≤ M₁ := by
              simpa [Real.norm_eq_abs] using hM₁ t ⟨ht, ht2⟩
          _ ≤ max 1 M₁ := le_max_right _ _
          _ ≤ max 1 M₁ * t := le_mul_of_one_le_right (by positivity) ht1
      · rw [deriv_cutoffQuad_eq_zero_of_ge (le_of_not_ge ht2), abs_zero]
        positivity
  · intro t ht
    by_cases ht2 : t ≤ 2
    · exact (by simpa [Real.norm_eq_abs] using hM₂ t ⟨ht, ht2⟩ :
        |deriv (deriv cutoffQuad) t| ≤ M₂).trans (le_max_right _ _)
    · rw [deriv2_cutoffQuad_eq_zero_of_ge (le_of_not_ge ht2), abs_zero]
      exact le_max_left _ _
  · intro t ht
    by_cases ht2 : t ≤ 2
    · exact (by simpa [Real.norm_eq_abs] using hM₃ t ⟨ht, ht2⟩ :
        |deriv (deriv (deriv cutoffQuad)) t| ≤ M₃).trans (le_max_right _ _)
    · rw [deriv3_cutoffQuad_eq_zero_of_ge (le_of_not_ge ht2), abs_zero]
      exact le_max_left _ _

/-- Normal profile `p x = cutoffQuad (x 0)` on `ℝ^{m+1}`. -/
def normalProfile (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  cutoffQuad (coordZeroL m x)

private theorem contDiff_normalProfile (m : ℕ) : ContDiff ℝ (4 : ℕ) (normalProfile m) :=
  contDiff_cutoffQuad.comp (coordZeroL m).contDiff

private theorem fderiv_normalProfile (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (normalProfile m) x = deriv cutoffQuad (x 0) • coordZeroL m := by
  have h1 : HasDerivAt cutoffQuad (deriv cutoffQuad (coordZeroL m x)) (coordZeroL m x) :=
    (contDiff_cutoffQuad.differentiable (by norm_num) _).hasDerivAt
  have hcomp : normalProfile m = cutoffQuad ∘ coordZeroL m := rfl
  rw [hcomp]
  simpa only [coordZeroL_apply] using
    (h1.comp_hasFDerivAt x (coordZeroL m).hasFDerivAt).fderiv

private theorem fderiv2_normalProfile (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (fderiv ℝ (normalProfile m)) x =
      deriv (deriv cutoffQuad) (x 0) • (coordZeroL m).smulRight (coordZeroL m) := by
  have heq : fderiv ℝ (normalProfile m) =
      fun y ↦ deriv cutoffQuad (coordZeroL m y) • coordZeroL m :=
    funext fun y ↦ by rw [fderiv_normalProfile, coordZeroL_apply]
  rw [heq]
  have hcd1 : ContDiff ℝ (3 : ℕ) (deriv cutoffQuad) := contDiff_cutoffQuad.deriv'
  have h1 : HasDerivAt (deriv cutoffQuad) (deriv (deriv cutoffQuad) (coordZeroL m x))
      (coordZeroL m x) :=
    (hcd1.differentiable (by norm_num) _).hasDerivAt
  have h2 : HasFDerivAt (fun y ↦ deriv cutoffQuad (coordZeroL m y) • coordZeroL m)
      ((deriv (deriv cutoffQuad) (coordZeroL m x) • coordZeroL m).smulRight (coordZeroL m)) x :=
    (h1.comp_hasFDerivAt x (coordZeroL m).hasFDerivAt).smul_const (coordZeroL m)
  rw [h2.fderiv, coordZeroL_apply]
  ext v w
  simp [ContinuousLinearMap.smulRight_apply]
  ring

private theorem fderiv3_normalProfile (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (normalProfile m))) x =
      deriv (deriv (deriv cutoffQuad)) (x 0) •
        (coordZeroL m).smulRight ((coordZeroL m).smulRight (coordZeroL m)) := by
  have heq : fderiv ℝ (fderiv ℝ (normalProfile m)) =
      fun y ↦ deriv (deriv cutoffQuad) (coordZeroL m y) •
        (coordZeroL m).smulRight (coordZeroL m) :=
    funext fun y ↦ by rw [fderiv2_normalProfile, coordZeroL_apply]
  rw [heq]
  have hcd1 : ContDiff ℝ (3 : ℕ) (deriv cutoffQuad) := contDiff_cutoffQuad.deriv'
  have hcd2 : ContDiff ℝ (2 : ℕ) (deriv (deriv cutoffQuad)) := hcd1.deriv'
  have h1 : HasDerivAt (deriv (deriv cutoffQuad))
      (deriv (deriv (deriv cutoffQuad)) (coordZeroL m x)) (coordZeroL m x) :=
    (hcd2.differentiable (by norm_num) _).hasDerivAt
  have h2 : HasFDerivAt (fun y ↦ deriv (deriv cutoffQuad) (coordZeroL m y) •
        (coordZeroL m).smulRight (coordZeroL m))
      ((deriv (deriv (deriv cutoffQuad)) (coordZeroL m x) • coordZeroL m).smulRight
        ((coordZeroL m).smulRight (coordZeroL m))) x :=
    (h1.comp_hasFDerivAt x (coordZeroL m).hasFDerivAt).smul_const
      ((coordZeroL m).smulRight (coordZeroL m))
  rw [h2.fderiv, coordZeroL_apply]
  ext u v w
  simp [ContinuousLinearMap.smulRight_apply]
  ring

/-- Complete regularity, derivative bounds, and inner/outer formulas for `normalProfile m`. -/
theorem exists_normalProfile_props (m : ℕ) :
    ContDiff ℝ (4 : ℕ) (normalProfile m) ∧
    (∃ A₁ A₂ A₃ : ℝ, 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ 0 ≤ A₃ ∧
      (∀ x, |normalProfile m x| ≤ (x 0) ^ 2 / 2) ∧
      (∀ x, 0 ≤ x 0 → ‖fderiv ℝ (normalProfile m) x‖ ≤ A₁ * x 0) ∧
      (∀ x, 0 ≤ x 0 → ‖fderiv ℝ (fderiv ℝ (normalProfile m)) x‖ ≤ A₂) ∧
      (∀ x, 0 ≤ x 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (normalProfile m))) x‖ ≤ A₃)) ∧
    (∀ x, 0 < x 0 → x 0 < 1 →
      normalProfile m x = (x 0) ^ 2 / 2 ∧
      fderiv ℝ (normalProfile m) x = (x 0) • coordZeroL m ∧
      fderiv ℝ (fderiv ℝ (normalProfile m)) x = (coordZeroL m).smulRight (coordZeroL m) ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ (normalProfile m))) x = 0) ∧
    (∀ x, 2 ≤ x 0 →
      normalProfile m x = 0 ∧
      fderiv ℝ (normalProfile m) x = 0 ∧
      fderiv ℝ (fderiv ℝ (normalProfile m)) x = 0 ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ (normalProfile m))) x = 0) := by
  obtain ⟨A₁, A₂, A₃, hA₁, hA₂, hA₃, hq1, hq2, hq3⟩ := exists_cutoffQuad_bounds
  have hL1 : ‖(coordZeroL m).smulRight (coordZeroL m)‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    nlinarith [norm_coordZeroL_le m, norm_nonneg (coordZeroL m)]
  have hL2 : ‖(coordZeroL m).smulRight ((coordZeroL m).smulRight (coordZeroL m))‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    nlinarith [norm_coordZeroL_le m, norm_nonneg (coordZeroL m),
      norm_nonneg ((coordZeroL m).smulRight (coordZeroL m))]
  refine ⟨contDiff_normalProfile m,
    ⟨A₁, A₂, A₃, hA₁, hA₂, hA₃, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    rw [normalProfile, coordZeroL_apply]
    exact abs_cutoffQuad_le
  · intro x hx
    rw [fderiv_normalProfile, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_coordZeroL_le m)).trans (hq1 (x 0) hx)
  · intro x hx
    rw [fderiv2_normalProfile, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hL1).trans (hq2 (x 0) hx)
  · intro x hx
    rw [fderiv3_normalProfile, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hL2).trans (hq3 (x 0) hx)
  · intro x hx0 hx1
    have hmem : x 0 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hx1⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [normalProfile, coordZeroL_apply]
      exact cutoffQuad_eq_sq_div_two (abs_le.mpr ⟨by linarith, hx1.le⟩)
    · rw [fderiv_normalProfile, deriv_cutoffQuad_of_mem_Ioo hmem]
    · rw [fderiv2_normalProfile, deriv2_cutoffQuad_of_mem_Ioo hmem, one_smul]
    · rw [fderiv3_normalProfile, deriv3_cutoffQuad_of_mem_Ioo hmem]; simp
  · intro x hx2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [normalProfile, coordZeroL_apply]
      exact cutoffQuad_eq_zero_of_ge hx2
    · rw [fderiv_normalProfile, deriv_cutoffQuad_eq_zero_of_ge hx2, zero_smul]
    · rw [fderiv2_normalProfile, deriv2_cutoffQuad_eq_zero_of_ge hx2, zero_smul]
    · rw [fderiv3_normalProfile, deriv3_cutoffQuad_eq_zero_of_ge hx2]; simp

/-! ### Step 3: Coordinate splitting isometry and derivative transport -/

/-- Canonical linear isometry equivalence splitting `ℝ^{k+2}` into `WithLp 2 (ℝ × ℝ^{k+1})`. -/
private def splitHalfSpaceLIE (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 2)) ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (k + 1))) where
  toFun x := WithLp.toLp 2 (x 0, tailCLM k x)
  map_add' x y := by
    apply (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin (k + 1)))).injective
    ext
    · simp
    · simp [map_add]
  map_smul' c x := by
    apply (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin (k + 1)))).injective
    ext
    · simp
    · simp [map_smul]
  invFun p := mkCoord k p.fst p.snd
  left_inv x := mkCoord_coordZero_tail k x
  right_inv p := by
    apply (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin (k + 1)))).injective
    ext
    · simp
    · simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (x 0, tailCLM k x)‖ = ‖x‖
    rw [WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
      EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      EuclideanSpace.norm_eq]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [tailCLM_apply]

private theorem splitHalfSpaceLIE_fst (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 2))) :
    (splitHalfSpaceLIE k x).fst = x 0 := rfl

private theorem splitHalfSpaceLIE_snd (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 2))) :
    (splitHalfSpaceLIE k x).snd = tailCLM k x := rfl

private theorem splitHalfSpaceLIE_mem_iff (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 2))) :
    x ∈ HalfSpace (k + 1) ↔
      splitHalfSpaceLIE k x ∈
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (k + 1))) 0 :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (k + 1))))) := by
  rw [mem_sdHalf, SetLike.mem_coe, mem_normalHalfSpace]
  rfl

/-- Transport `C²` regularity, third-order differentiability, and `D¹, D², D³` operator-norm
bounds along a linear isometry equivalence `e : E₁ ≃ₗᵢ[ℝ] E₂`. -/
private theorem fderiv_bounds_comp_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) {Ω₁ : Set E₁} {Ω₂ : Set E₂} (hΩ₁ : IsOpen Ω₁)
    (he : ∀ x, x ∈ Ω₁ ↔ e x ∈ Ω₂) {u : E₂ → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u Ω₂)
    (hu_d3 : ∀ y ∈ Ω₂, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) y) :
    ContDiffOn ℝ 2 (u ∘ e) Ω₁ ∧
    (∀ x ∈ Ω₁, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x) ∧
    (∀ x ∈ Ω₁, ‖fderiv ℝ (u ∘ e) x‖ ≤ ‖fderiv ℝ u (e x)‖) ∧
    (∀ x ∈ Ω₁, ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ ≤ ‖fderiv ℝ (fderiv ℝ u) (e x)‖) ∧
    (∀ x ∈ Ω₁, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x)‖) := by
  let eL : E₁ →L[ℝ] E₂ := e.toContinuousLinearEquiv.toContinuousLinearMap
  have heL_apply : ∀ x, eL x = e x := fun _ ↦ rfl
  have heL_norm : ‖eL‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, heL_apply, e.norm_map]
  have hΩ₂_open : IsOpen Ω₂ := by
    have hpre : Ω₂ = e.symm ⁻¹' Ω₁ := by
      ext y
      simp only [mem_preimage, he, LinearIsometryEquiv.apply_symm_apply]
    rw [hpre]
    exact hΩ₁.preimage e.symm.continuous
  have hcd : ContDiffOn ℝ 2 (u ∘ e) Ω₁ :=
    hu_cd.comp eL.contDiff.contDiffOn fun x hx ↦ (he x).mp hx
  let L₁ : (E₂ →L[ℝ] ℝ) →L[ℝ] (E₁ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E₁ E₂ ℝ).flip eL
  have hL₁_norm : ‖L₁‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le f eL).trans
        (mul_le_of_le_one_right (norm_nonneg f) heL_norm)
  let L₂ : (E₂ →L[ℝ] E₂ →L[ℝ] ℝ) →L[ℝ] (E₁ →L[ℝ] E₁ →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ E₁ E₂ (E₁ →L[ℝ] ℝ)).flip eL).comp
      (ContinuousLinearMap.compL ℝ E₂ (E₂ →L[ℝ] ℝ) (E₁ →L[ℝ] ℝ) L₁)
  have hL₂_norm : ‖L₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ by
      rw [one_mul]
      change ‖(L₁.comp M).comp eL‖ ≤ ‖M‖
      calc ‖(L₁.comp M).comp eL‖
          ≤ ‖L₁.comp M‖ * ‖eL‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖L₁.comp M‖ := mul_le_of_le_one_right (norm_nonneg _) heL_norm
        _ ≤ ‖L₁‖ * ‖M‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖M‖ := mul_le_of_le_one_left (norm_nonneg M) hL₁_norm
  have hD1 : ∀ x ∈ Ω₁, fderiv ℝ (u ∘ e) x = L₁ (fderiv ℝ u (e x)) := fun x hx ↦ by
    have hdu : DifferentiableAt ℝ u (e x) :=
      (hu_cd.contDiffAt (hΩ₂_open.mem_nhds ((he x).mp hx))).differentiableAt two_ne_zero
    exact (hdu.hasFDerivAt.comp x eL.hasFDerivAt).fderiv
  have hD2_has : ∀ x ∈ Ω₁,
      HasFDerivAt (fderiv ℝ (u ∘ e)) (L₂ (fderiv ℝ (fderiv ℝ u) (e x))) x := fun x hx ↦ by
    have hd2u : DifferentiableAt ℝ (fderiv ℝ u) (e x) :=
      ((hu_cd.fderiv_of_isOpen hΩ₂_open (m := 1) le_rfl).contDiffAt
        (hΩ₂_open.mem_nhds ((he x).mp hx))).differentiableAt one_ne_zero
    have hcomp : HasFDerivAt (fun y ↦ L₁ (fderiv ℝ u (e y)))
        (L₂ (fderiv ℝ (fderiv ℝ u) (e x))) x :=
      (L₁.hasFDerivAt.comp (e x) hd2u.hasFDerivAt).comp x eL.hasFDerivAt
    exact hcomp.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ₁.mem_nhds hx) hD1)
  have hD3_has : ∀ x ∈ Ω₁,
      HasFDerivAt (fderiv ℝ (fderiv ℝ (u ∘ e)))
        ((L₂.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x))).comp eL) x := fun x hx ↦ by
    have hd3u : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) (e x) :=
      hu_d3 (e x) ((he x).mp hx)
    have hcomp : HasFDerivAt (fun y ↦ L₂ (fderiv ℝ (fderiv ℝ u) (e y)))
        ((L₂.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x))).comp eL) x :=
      (L₂.hasFDerivAt.comp (e x) hd3u.hasFDerivAt).comp x eL.hasFDerivAt
    exact hcomp.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ₁.mem_nhds hx) fun y hy ↦ (hD2_has y hy).fderiv)
  refine ⟨hcd, fun x hx ↦ (hD3_has x hx).differentiableAt, ?_, ?_, ?_⟩
  · intro x hx
    rw [hD1 x hx]
    exact (L₁.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL₁_norm)
  · intro x hx
    rw [(hD2_has x hx).fderiv]
    exact (L₂.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL₂_norm)
  · intro x hx
    rw [(hD3_has x hx).fderiv]
    calc ‖(L₂.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x))).comp eL‖
        ≤ ‖L₂.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x))‖ * ‖eL‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L₂.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x))‖ :=
          mul_le_of_le_one_right (norm_nonneg _) heL_norm
      _ ≤ ‖L₂‖ * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x)‖ :=
          mul_le_of_le_one_left (norm_nonneg _) hL₂_norm

/-! ### Step 4: Boundary mollifier on `HalfSpace m` and `C³` singular bounds -/

/-- Boundary mollification `mollifyBoundary g` on `ℝ^{m+1}`: constant for `m = 0`, and
obtained via `halfSpaceMollifierCore` on `ℝ^{k+1}` along `splitHalfSpaceLIE k` for `m = k + 1`. -/
def mollifyBoundary : ∀ {m : ℕ}, HolderSpace α (HalfSpace m) ℝ →
    EuclideanSpace ℝ (Fin (m + 1)) → ℝ
  | 0, g, _ => boundaryTrace g 0
  | k + 1, g, x =>
      halfSpaceMollifierCore (fun w : EuclideanSpace ℝ (Fin (k + 1)) ↦
        boundaryTrace g (mkCoord k 0 w)) (splitHalfSpaceLIE k x)

/-- The boundary mollification of the zero function vanishes identically. -/
@[simp]
theorem mollifyBoundary_zero (x : EuclideanSpace ℝ (Fin (m + 1))) :
    mollifyBoundary (0 : HolderSpace α (HalfSpace m) ℝ) x = 0 := by
  cases m with
  | zero => exact boundaryTrace_zero 0
  | succ k =>
    have h0 : (fun w : EuclideanSpace ℝ (Fin (k + 1)) ↦
        boundaryTrace (0 : HolderSpace α (HalfSpace (k + 1)) ℝ) (mkCoord k 0 w)) = 0 := by
      funext w; exact boundaryTrace_zero _
    simp only [mollifyBoundary, h0, halfSpaceMollifierCore_zero]

/-- Additivity of `mollifyBoundary` at interior points of `HalfSpace m`. -/
theorem mollifyBoundary_add (hα : 0 < α) (g₁ g₂ : HolderSpace α (HalfSpace m) ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (_hx : x ∈ HalfSpace m) :
    mollifyBoundary (g₁ + g₂) x = mollifyBoundary g₁ x + mollifyBoundary g₂ x := by
  cases m with
  | zero => exact boundaryTrace_add hα g₁ g₂ 0
  | succ k =>
    have hfun : (fun w : EuclideanSpace ℝ (Fin (k + 1)) ↦
        boundaryTrace (g₁ + g₂) (mkCoord k 0 w)) =
        (fun w ↦ boundaryTrace g₁ (mkCoord k 0 w)) +
          (fun w ↦ boundaryTrace g₂ (mkCoord k 0 w)) := by
      funext w; exact boundaryTrace_add hα g₁ g₂ _
    simp only [mollifyBoundary, hfun]
    exact halfSpaceMollifierCore_add_of_continuous
      (continuous_boundaryTrace_mkCoord hα g₁)
      (continuous_boundaryTrace_mkCoord hα g₂)
      (splitHalfSpaceLIE k x)

/-- Scalar homogeneity of `mollifyBoundary`. -/
theorem mollifyBoundary_smul (hα : 0 < α) (c : ℝ) (g : HolderSpace α (HalfSpace m) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    mollifyBoundary (c • g) x = c * mollifyBoundary g x := by
  cases m with
  | zero => exact boundaryTrace_smul hα c g 0
  | succ k =>
    have hfun : (fun w : EuclideanSpace ℝ (Fin (k + 1)) ↦
        boundaryTrace (c • g) (mkCoord k 0 w)) =
        c • (fun w ↦ boundaryTrace g (mkCoord k 0 w)) := by
      funext w; exact boundaryTrace_smul hα c g _
    simp only [mollifyBoundary, hfun]
    exact halfSpaceMollifierCore_smul c _ (splitHalfSpaceLIE k x)

/-- Uniform `C³` regularity, boundary approximation, and singular derivative estimates for
`mollifyBoundary g` on `HalfSpace m`, across both `m = 0` and `m = k + 1`. -/
theorem exists_mollifyBoundary_bounds (m : ℕ) (hα : 0 < α) :
    ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ g : HolderSpace α (HalfSpace m) ℝ,
        ContDiffOn ℝ 2 (mollifyBoundary g) (HalfSpace m) ∧
        (∀ x ∈ HalfSpace m, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (mollifyBoundary g))) x) ∧
        (∀ x ∈ HalfSpace m, |mollifyBoundary g x| ≤ ‖g‖) ∧
        (∀ x ∈ HalfSpace m, |mollifyBoundary g x - boundaryTrace g x| ≤ ‖g‖ * (x 0) ^ (α : ℝ)) ∧
        (∀ x ∈ HalfSpace m, ‖fderiv ℝ (mollifyBoundary g) x‖ ≤
          C₁ * ‖g‖ * (x 0) ^ ((α : ℝ) - 1)) ∧
        (∀ x ∈ HalfSpace m, ‖fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x‖ ≤
          C₂ * ‖g‖ * (x 0) ^ ((α : ℝ) - 2)) ∧
        (∀ x ∈ HalfSpace m, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (mollifyBoundary g))) x‖ ≤
          C₃ * ‖g‖ * (x 0) ^ ((α : ℝ) - 3)) := by
  cases m with
  | zero =>
    refine ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, fun g ↦ ?_⟩
    have hconst : mollifyBoundary g = fun _ ↦ boundaryTrace g 0 := rfl
    refine ⟨contDiffOn_const, fun x _ ↦ ?_, fun x _ ↦ abs_boundaryTrace_le hα g 0,
      fun x hx ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · simp [hconst]
    · have htr : boundaryTrace g x = boundaryTrace g 0 := by
        have h := abs_boundaryTrace_sub_le hα g x 0
        rw [projZero_eq_zero_of_zero, projZero_eq_zero_of_zero, sub_self, norm_zero,
          Real.zero_rpow (by exact_mod_cast hα.ne'), mul_zero, abs_nonpos_iff, sub_eq_zero] at h
        exact h
      rw [hconst, htr, sub_self, abs_zero]
      have hx0 : 0 < x 0 := mem_sdHalf.mp hx
      positivity
    · simp [hconst]
    · simp [hconst]
    · simp [hconst]
  | succ k =>
    obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hcore⟩ :=
      exists_halfSpaceMollifierCore_holder_bounds (EuclideanSpace ℝ (Fin (k + 1)))
    refine ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, fun g ↦ ?_⟩
    set g₀ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun w ↦ boundaryTrace g (mkCoord k 0 w)
    have hg₀_cont : Continuous g₀ := continuous_boundaryTrace_mkCoord hα g
    have hg₀_bdd : ∀ w, |g₀ w| ≤ ‖g‖ := fun w ↦ abs_boundaryTrace_le hα g (mkCoord k 0 w)
    have hg₀_hol : ∀ w₁ w₂, |g₀ w₁ - g₀ w₂| ≤ ‖g‖ * ‖w₁ - w₂‖ ^ (α : ℝ) := fun w₁ w₂ ↦ by
      have h := abs_boundaryTrace_sub_le hα g (mkCoord k 0 w₁) (mkCoord k 0 w₂)
      rw [projZero_eq_mkCoord_zero, projZero_eq_mkCoord_zero, tailCLM_mkCoord,
        tailCLM_mkCoord, norm_mkCoord_sub_mkCoord_same_zero] at h
      exact h
    obtain ⟨hu_cd, hu_d3, hu_b0, hu_tr, hu_d1b, hu_d2b, hu_d3b⟩ :=
      hcore (norm_nonneg g) (norm_nonneg g) hg₀_cont hg₀_bdd hg₀_hol
    obtain ⟨hv_cd, hv_d3, hv_n1, hv_n2, hv_n3⟩ :=
      fderiv_bounds_comp_linearIsometryEquiv (splitHalfSpaceLIE k) (isOpen_sdHalf (k + 1))
        (splitHalfSpaceLIE_mem_iff k) hu_cd hu_d3
    have hv_eq : mollifyBoundary g = halfSpaceMollifierCore g₀ ∘ splitHalfSpaceLIE k := rfl
    rw [hv_eq]
    refine ⟨hv_cd, hv_d3, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact hu_b0 _ ((splitHalfSpaceLIE_mem_iff k x).mp hx)
    · intro x hx
      have htr : boundaryTrace g x = g₀ (splitHalfSpaceLIE k x).snd := by
        rw [splitHalfSpaceLIE_snd]
        have h := abs_boundaryTrace_sub_le hα g x (mkCoord k 0 (tailCLM k x))
        rw [projZero_eq_mkCoord_zero, projZero_eq_mkCoord_zero, tailCLM_mkCoord, sub_self,
          norm_zero, Real.zero_rpow (by exact_mod_cast hα.ne'), mul_zero, abs_nonpos_iff,
          sub_eq_zero] at h
        exact h
      rw [Function.comp_apply, htr, ← splitHalfSpaceLIE_fst k x]
      exact hu_tr _ ((splitHalfSpaceLIE_mem_iff k x).mp hx)
    · intro x hx
      exact (hv_n1 x hx).trans (by
        simpa only [splitHalfSpaceLIE_fst] using hu_d1b _ ((splitHalfSpaceLIE_mem_iff k x).mp hx))
    · intro x hx
      exact (hv_n2 x hx).trans (by
        simpa only [splitHalfSpaceLIE_fst] using hu_d2b _ ((splitHalfSpaceLIE_mem_iff k x).mp hx))
    · intro x hx
      exact (hv_n3 x hx).trans (by
        simpa only [splitHalfSpaceLIE_fst] using hu_d3b _ ((splitHalfSpaceLIE_mem_iff k x).mp hx))

end HalfSpaceLift

end PaperLib.Analysis.PDE
