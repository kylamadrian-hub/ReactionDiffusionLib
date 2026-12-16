/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.HalfSpace
import ReactionDiffusionLib.ObliqueProblem.Internal.HalfSpacePoisson.Derivatives
import ReactionDiffusionLib.ObliqueProblem.Internal.HalfSpacePoisson.Tangential
import ReactionDiffusionLib.ObliqueProblem.Internal.SchwarzReflection.OddExtension

/-!
# The Poisson extension of data on `ℝ^m` to the half-space `{xₙ > 0}` of `ℝ^{m+1}`

Write points of `ℝⁿ = ℝ^{m+1}` as `x = (x', xₙ)` with `xₙ = x (Fin.last m)`, and let
`x' = dropLast m x`. For bounded continuous `g` on `ℝ^m`, `flatPoissonExt g` is the half-space
Poisson integral of `g` (`TauCeti.halfSpacePoissonIntegral`, for the unit normal `eₙ`) at points
with `xₙ > 0`, and `g(x')` at the other points. It is harmonic in `{xₙ > 0}`, continuous on
`{xₙ ≥ 0}`, and equal to `g(x')` on `{xₙ = 0}`. If moreover `g ∈ C¹` with `|g| ≤ K`, `‖Dg‖ ≤ K`
and `‖Dg(y) - Dg(z)‖ ≤ K ‖y - z‖^α`, then at height `xₙ > 0` it satisfies the Kellogg-type
bounds `|V| ≤ K`, `‖DV‖ ≤ C K`, `‖D²V‖ ≤ C K xₙ^(α-1)`, `‖D³V‖ ≤ C K xₙ^(α-2)`, `C = C(n, α)`.

## The argument

The bounding hyperplane `(ℝ ∙ eₙ)ᗮ` of the half-space used by `TauCeti` is identified with
`ℝ^m` through `dropLast m`, which is `1`-Lipschitz, so the data `g ∘ dropLast m` on the
hyperplane satisfies the same bounds as `g`, and
`ReactionDiffusionLib.ObliqueProblem.exists_halfSpacePoissonIntegral_bounds` applies.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem

open InnerProductSpace MeasureTheory Metric Set Filter Topology TauCeti

open scoped RealInnerProductSpace

variable {m : ℕ}

/-- The last unit vector `eₙ` of `ℝ^{m+1}`, as a unit vector. -/
@[expose] def lastUnit (m : ℕ) : {w : EuclideanSpace ℝ (Fin (m + 1)) // ‖w‖ = 1} :=
  ⟨EuclideanSpace.single (Fin.last m) 1, by simp⟩

theorem inner_lastUnit (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪((lastUnit m : {w : EuclideanSpace ℝ (Fin (m + 1)) // ‖w‖ = 1}) :
      EuclideanSpace ℝ (Fin (m + 1))), x⟫ = x (Fin.last m) := by
  simp [lastUnit, EuclideanSpace.inner_single_left]

/-- The projection `x ↦ x'` of `ℝ^{m+1}` onto `ℝ^m`, dropping the last coordinate. -/
@[expose] def dropLast (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ x (Fin.castSucc i)
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }

@[simp] theorem dropLast_apply (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    dropLast m x i = x (Fin.castSucc i) := rfl

theorem norm_dropLast_le (x : EuclideanSpace ℝ (Fin (m + 1))) : ‖dropLast m x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_castSucc]
  simp only [dropLast_apply]
  exact le_add_of_nonneg_right (by positivity)

theorem norm_dropLast_clm_le : ‖dropLast m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact norm_dropLast_le x

/-- A point with `xₙ = 0` is `(x', 0)`. -/
theorem toLp_snoc_dropLast {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x (Fin.last m) = 0) :
    WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (dropLast m x).ofLp 0) = x := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [hx]
  · simp

/-- The Poisson extension of `g` to `{xₙ > 0}`, extended by `g(x')` to `{xₙ ≤ 0}`. -/
@[expose] def flatPoissonExt (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦
  if 0 < x (Fin.last m) then halfSpacePoissonIntegral (lastUnit m) (fun y ↦ g (dropLast m y)) x
  else g (dropLast m x)

theorem flatPoissonExt_of_nonpos (g : EuclideanSpace ℝ (Fin m) → ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x (Fin.last m) ≤ 0) :
    flatPoissonExt g x = g (dropLast m x) := by
  simp [flatPoissonExt, not_lt.2 hx]

private theorem setOf_inner_lastUnit_pos :
    {x : EuclideanSpace ℝ (Fin (m + 1)) |
      0 < ⟪((lastUnit m : {w : EuclideanSpace ℝ (Fin (m + 1)) // ‖w‖ = 1}) :
        EuclideanSpace ℝ (Fin (m + 1))), x⟫} = {x | 0 < x (Fin.last m)} := by
  ext x
  simp [inner_lastUnit]

/-- Near a point with `xₙ > 0`, the extension is the Poisson integral. -/
private theorem flatPoissonExt_eventuallyEq (g : EuclideanSpace ℝ (Fin m) → ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : 0 < x (Fin.last m)) :
    flatPoissonExt g =ᶠ[𝓝 x]
      halfSpacePoissonIntegral (lastUnit m) (fun y ↦ g (dropLast m y)) := by
  filter_upwards [(isOpen_lt continuous_const (continuous_apply_last (m := m))).mem_nhds
    (show x ∈ {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y (Fin.last m)} from hx)] with y hy
  simp [flatPoissonExt, show 0 < y (Fin.last m) from hy]

/-- The Poisson extension of bounded continuous data is harmonic in `{xₙ > 0}`. -/
theorem harmonicOnNhd_flatPoissonExt {g : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ}
    (hg : Continuous g) (hK : ∀ y, |g y| ≤ K) :
    HarmonicOnNhd (flatPoissonExt g) {x | 0 < x (Fin.last m)} := by
  have hP := harmonicOnNhd_halfSpacePoissonIntegral (lastUnit m)
    (g := fun y ↦ g (dropLast m y)) (hg.comp ((dropLast m).continuous.comp
      continuous_subtype_val)).aestronglyMeasurable (fun y ↦ hK _)
  rw [setOf_inner_lastUnit_pos] at hP
  exact fun x hx ↦ (harmonicAt_congr_nhds (flatPoissonExt_eventuallyEq g hx)).2 (hP x hx)

/-- The Poisson extension of bounded continuous data is continuous on `{xₙ ≥ 0}`. -/
theorem continuousOn_flatPoissonExt {g : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ}
    (hg : Continuous g) (hK : ∀ y, |g y| ≤ K) :
    ContinuousOn (flatPoissonExt g) {x | 0 ≤ x (Fin.last m)} := by
  intro x hx
  rcases (le_iff_lt_or_eq.1 (show 0 ≤ x (Fin.last m) from hx)) with hx0 | hx0
  · exact ((harmonicOnNhd_flatPoissonExt hg hK x hx0).1.continuousAt).continuousWithinAt
  have hunion : {x : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ x (Fin.last m)} =
      {x | 0 < x (Fin.last m)} ∪ {x | x (Fin.last m) ≤ 0 ∧ 0 ≤ x (Fin.last m)} := by
    ext y
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · intro h; rcases lt_or_eq_of_le h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm.le, h.le⟩
    · rintro (h | h)
      exacts [h.le, h.2]
  rw [hunion]
  have hcomp : Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ g (dropLast m y) :=
    hg.comp (dropLast m).continuous
  refine ContinuousWithinAt.union ?_ ?_
  · -- Approach through the open half-space: the Poisson integral attains the boundary values.
    have hxS : x ∈ (ℝ ∙ ((lastUnit m : {w : EuclideanSpace ℝ (Fin (m + 1)) // ‖w‖ = 1}) :
        EuclideanSpace ℝ (Fin (m + 1))))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_lastUnit]
      exact hx0.symm
    have ht := tendsto_halfSpacePoissonIntegral (lastUnit m) (g := fun y ↦ g (dropLast m y))
      (hcomp.comp continuous_subtype_val).aestronglyMeasurable (fun y ↦ hK _)
      (ξ := ⟨x, hxS⟩) (hcomp.comp continuous_subtype_val).continuousAt
    rw [setOf_inner_lastUnit_pos] at ht
    rw [ContinuousWithinAt, flatPoissonExt_of_nonpos g hx0.symm.le]
    refine ht.congr' (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_)
    simp [flatPoissonExt, show 0 < y (Fin.last m) from hy]
  · refine (hcomp.continuousWithinAt).congr (fun y hy ↦ flatPoissonExt_of_nonpos g hy.1)
      (flatPoissonExt_of_nonpos g hx0.symm.le)

/-- **Kellogg-type bounds for the Poisson extension.** For `0 < α < 1` there is
`C = C(n, α) ≥ 0` such that, if `g ∈ C¹(ℝ^m)` satisfies `|g| ≤ K`, `‖Dg‖ ≤ K` and
`‖Dg(y) - Dg(z)‖ ≤ K ‖y - z‖^α`, then `V = flatPoissonExt g` satisfies, at every point `x` with
`xₙ > 0`, `|V(x)| ≤ K`, `‖DV(x)‖ ≤ C K`, `‖D²V(x)‖ ≤ C K xₙ^(α-1)` and
`‖D³V(x)‖ ≤ C K xₙ^(α-2)`. -/
theorem exists_flatPoissonExt_bounds (m : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : EuclideanSpace ℝ (Fin m) → ℝ) (K : ℝ), ContDiff ℝ 1 g →
      (∀ y, |g y| ≤ K) → (∀ y, ‖fderiv ℝ g y‖ ≤ K) →
      (∀ y z, ‖fderiv ℝ g y - fderiv ℝ g z‖ ≤ K * ‖y - z‖ ^ α) →
      ∀ x : EuclideanSpace ℝ (Fin (m + 1)), 0 < x (Fin.last m) →
        |flatPoissonExt g x| ≤ K ∧ ‖fderiv ℝ (flatPoissonExt g) x‖ ≤ C * K ∧
          ‖iteratedFDeriv ℝ 2 (flatPoissonExt g) x‖ ≤ C * K * x (Fin.last m) ^ (α - 1) ∧
          ‖iteratedFDeriv ℝ 3 (flatPoissonExt g) x‖ ≤ C * K * x (Fin.last m) ^ (α - 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_halfSpacePoissonIntegral_bounds (n := m + 1) hα0 hα1
  refine ⟨C, hC0, fun g K hg hK0 hK1 hKα x hx ↦ ?_⟩
  set v := lastUnit m
  set S := (ℝ ∙ ((v : {w : EuclideanSpace ℝ (Fin (m + 1)) // ‖w‖ = 1}) :
    EuclideanSpace ℝ (Fin (m + 1))))ᗮ
  set L : S →L[ℝ] EuclideanSpace ℝ (Fin m) := (dropLast m).comp S.subtypeL
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul]
    exact norm_dropLast_le (y : EuclideanSpace ℝ (Fin (m + 1)))
  have hD : ∀ y : S, fderiv ℝ (fun y : S ↦ g (L y)) y = (fderiv ℝ g (L y)).comp L := fun y ↦
    ((hg.differentiable one_ne_zero (L y)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have hcomp : ContDiff ℝ 1 (fun y : S ↦ g (L y)) := hg.comp L.contDiff
  have hb := hC v (fun y ↦ g (L y)) K hcomp (fun y ↦ hK0 _)
    (fun y ↦ by
      rw [hD]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hL).trans (hK1 _)))
    (fun y z ↦ by
      rw [hD, hD, ← ContinuousLinearMap.sub_comp]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hL).trans ((hKα _ _).trans ?_))
      have hK : 0 ≤ K := (abs_nonneg _).trans (hK0 0)
      gcongr
      rw [← map_sub]
      exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL))
    x (by rw [inner_lastUnit]; exact hx)
  rw [inner_lastUnit] at hb
  have hev := flatPoissonExt_eventuallyEq g hx
  rw [hev.eq_of_nhds, hev.fderiv_eq, (hev.iteratedFDeriv ℝ 2).eq_of_nhds,
    (hev.iteratedFDeriv ℝ 3).eq_of_nhds]
  exact hb

end ReactionDiffusionLib.ObliqueProblem
