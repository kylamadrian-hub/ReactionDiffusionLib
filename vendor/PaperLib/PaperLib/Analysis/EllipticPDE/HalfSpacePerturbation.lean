module

public import PaperLib.Analysis.EllipticPDE.DirichletHolderSpace
public import PaperLib.Analysis.EllipticPDE.HalfSpaceGeometry
public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import PaperLib.Analysis.EllipticPDE.HalfSpaceResolvent
import PaperLib.Analysis.EllipticPDE.WholeSpaceResolvent
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.Ellipticity.ConstantCoefficient

/-!
# Half-Space Perturbation, Constant-Coefficient Conjugation, and Bootstrap

This module bridges the model half-space Laplacian resolvent `(Δ - 1)⁻¹`
(`PaperLib.Analysis.EllipticPDE.HalfSpaceResolvent`) to variable-coefficient uniformly
elliptic non-divergence operators on `HalfSpace m` with small coefficient oscillation:

* `TauCeti.PDE.radialRetract`: Lipschitz radial retraction onto `closedBall x₀ R` preserving
  `HalfSpace m` when `x₀ = 0`, used to extend local elliptic and `C^{0,α}` coefficients.
* `TauCeti.PDE.exists_halfSpace_linearEquiv_laplacian_comp`: straightens any constant elliptic
  matrix `A₀` into the Laplacian via a half-space-preserving linear automorphism `e` with
  uniform norm bounds `‖e‖ ≤ √Lam` and `‖e⁻¹‖ ≤ (√lam)⁻¹`.
* `TauCeti.PDE.exists_halfSpace_bootstrap_and_bound`: for any variable-coefficient elliptic
  operator `nonDivergenceOp a b c - id` on `HalfSpace m` with `c ≤ 0` and coefficients within
  `δ₀(m, α, lam, Lam)` of a constant elliptic matrix `A₀`, any bounded classical solution
  `v ∈ C⁰(closure H) ∩ C²(H)` vanishing on `frontier H` with `L v - v = g ∈ C^{0,α}(H)`
  coincides on `closure H` with a `DirichletC2AlphaSpace` element `u` satisfying
  `‖u‖ ≤ C_pert * ‖g‖`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open InnerProductSpace Laplacian Metric Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### Radial retraction for coefficient extension -/

section RadialRetract

/-- Radial retraction onto `closedBall x₀ R`: identity inside the ball, radial projection onto
the sphere outside. -/
def radialRetract {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if ‖x - x₀‖ ≤ R then x else x₀ + (R / ‖x - x₀‖) • (x - x₀)

/-- `radialRetract x₀ R` fixes every point in `closedBall x₀ R`. -/
@[simp]
theorem radialRetract_eq_self {n : ℕ} {x₀ x : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hx : x ∈ closedBall x₀ R) : radialRetract x₀ R x = x := by
  have hle : ‖x - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hx
  simp only [radialRetract, hle, ↓reduceIte]

/-- `radialRetract x₀ R` maps every point into `closedBall x₀ R` when `0 ≤ R`. -/
theorem radialRetract_mem_closedBall {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin n)) :
    radialRetract x₀ R x ∈ closedBall x₀ R := by
  rw [mem_closedBall, dist_eq_norm]
  by_cases h : ‖x - x₀‖ ≤ R
  · simp only [radialRetract, h, ↓reduceIte]
  · have hpos : 0 < ‖x - x₀‖ := lt_of_le_of_lt hR (lt_of_not_ge h)
    simp only [radialRetract, h, ↓reduceIte, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ _ hpos.ne', le_rfl]

/-- `radialRetract 0 R` maps `HalfSpace m` into itself when `0 < R`. -/
theorem radialRetract_zero_mem_halfSpace {m : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ HalfSpace m) :
    radialRetract 0 R x ∈ HalfSpace m := by
  rw [mem_sdHalf] at hx ⊢
  by_cases h : ‖x‖ ≤ R
  · simpa only [radialRetract, sub_zero, h, ↓reduceIte] using hx
  · have hpos : 0 < ‖x‖ := lt_trans hR (lt_of_not_ge h)
    simp only [radialRetract, sub_zero, h, ↓reduceIte, zero_add, PiLp.smul_apply, smul_eq_mul]
    exact mul_pos (div_pos hR hpos) hx

private lemma norm_radialRetract_sub_le {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 ≤ R) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖radialRetract x₀ R x - radialRetract x₀ R y‖ ≤ 2 * ‖x - y‖ := by
  set u := x - x₀
  set v := y - x₀
  have huv : u - v = x - y := by simp only [u, v]; abel
  by_cases hu : ‖u‖ ≤ R <;> by_cases hv : ‖v‖ ≤ R
  · simp only [radialRetract, u, v, hu, hv, ↓reduceIte]
    linarith [norm_nonneg (x - y)]
  · have hv_gt : R < ‖v‖ := lt_of_not_ge hv
    have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt hR hv_gt
    have hdiff : radialRetract x₀ R x - radialRetract x₀ R y =
        (u - v) + (1 - R / ‖v‖) • v := by
      simp only [radialRetract, u, v, hu, hv, ↓reduceIte]
      rw [sub_smul, one_smul]
      abel
    rw [hdiff, huv]
    have h1 : ‖(1 - R / ‖v‖) • v‖ = ‖v‖ - R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hv_pos).mpr
        hv_gt.le)), sub_mul, one_mul, div_mul_cancel₀ _ hv_pos.ne']
    have h2 : ‖v‖ - R ≤ ‖x - y‖ := by
      have htri : ‖v‖ - ‖u‖ ≤ ‖v - u‖ := norm_sub_norm_le v u
      rw [show v - u = -(x - y) by simp only [u, v]; abel, norm_neg] at htri
      linarith
    calc ‖(x - y) + (1 - R / ‖v‖) • v‖
        ≤ ‖x - y‖ + ‖(1 - R / ‖v‖) • v‖ := norm_add_le _ _
      _ = ‖x - y‖ + (‖v‖ - R) := by rw [h1]
      _ ≤ 2 * ‖x - y‖ := by linarith
  · have hu_gt : R < ‖u‖ := lt_of_not_ge hu
    have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt hR hu_gt
    have hdiff : radialRetract x₀ R y - radialRetract x₀ R x =
        (v - u) + (1 - R / ‖u‖) • u := by
      simp only [radialRetract, u, v, hu, hv, ↓reduceIte]
      rw [sub_smul, one_smul]
      abel
    rw [← norm_neg, neg_sub, hdiff]
    have hvu : v - u = y - x := by simp only [u, v]; abel
    rw [hvu]
    have h1 : ‖(1 - R / ‖u‖) • u‖ = ‖u‖ - R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hu_pos).mpr
        hu_gt.le)), sub_mul, one_mul, div_mul_cancel₀ _ hu_pos.ne']
    have h2 : ‖u‖ - R ≤ ‖x - y‖ := by
      have htri : ‖u‖ - ‖v‖ ≤ ‖u - v‖ := norm_sub_norm_le u v
      rw [huv] at htri
      linarith
    calc ‖(y - x) + (1 - R / ‖u‖) • u‖
        ≤ ‖y - x‖ + ‖(1 - R / ‖u‖) • u‖ := norm_add_le _ _
      _ = ‖x - y‖ + (‖u‖ - R) := by rw [norm_sub_rev, h1]
      _ ≤ 2 * ‖x - y‖ := by linarith
  · have hu_gt : R < ‖u‖ := lt_of_not_ge hu
    have hv_gt : R < ‖v‖ := lt_of_not_ge hv
    have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt hR hu_gt
    have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt hR hv_gt
    have hdiff : radialRetract x₀ R x - radialRetract x₀ R y =
        (R / ‖u‖) • (u - v) + (R / ‖u‖ - R / ‖v‖) • v := by
      have hx' : radialRetract x₀ R x = x₀ + (R / ‖u‖) • u := by
        unfold radialRetract
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hu
      have hy' : radialRetract x₀ R y = x₀ + (R / ‖v‖) • v := by
        unfold radialRetract
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hv
      rw [hx', hy']
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, huv]
    have h1 : ‖(R / ‖u‖) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hu_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hu_pos).mpr hu_gt.le)
    have h2 : ‖(R / ‖u‖ - R / ‖v‖) • v‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hsub : R / ‖u‖ - R / ‖v‖ = R * (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by
        field_simp [hu_pos.ne', hv_pos.ne']
      rw [hsub, abs_div, abs_mul, abs_of_nonneg hR, abs_of_pos (mul_pos hu_pos hv_pos)]
      have htri : |‖v‖ - ‖u‖| ≤ ‖x - y‖ := by
        simpa [huv, abs_sub_comm] using abs_norm_sub_norm_le u v
      have hmul : R * |‖v‖ - ‖u‖| / (‖u‖ * ‖v‖) * ‖v‖ = (R / ‖u‖) * |‖v‖ - ‖u‖| := by
        field_simp [hu_pos.ne', hv_pos.ne']
      rw [hmul]
      calc (R / ‖u‖) * |‖v‖ - ‖u‖|
          ≤ 1 * |‖v‖ - ‖u‖| :=
            mul_le_mul_of_nonneg_right ((div_le_one hu_pos).mpr hu_gt.le) (abs_nonneg _)
        _ = |‖v‖ - ‖u‖| := one_mul _
        _ ≤ ‖x - y‖ := htri
    calc ‖(R / ‖u‖) • (x - y) + (R / ‖u‖ - R / ‖v‖) • v‖
        ≤ ‖(R / ‖u‖) • (x - y)‖ + ‖(R / ‖u‖ - R / ‖v‖) • v‖ := norm_add_le _ _
      _ ≤ 2 * ‖x - y‖ := by linarith

/-- `radialRetract x₀ R` is `2`-Lipschitz whenever `0 ≤ R`. -/
theorem lipschitzWith_radialRetract {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 ≤ R) : LipschitzWith 2 (radialRetract x₀ R) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using norm_radialRetract_sub_le x₀ hR x y

/-- Precomposing an `α`-Hölder map with `radialRetract x₀ R` multiplies its Hölder constant by at
most `2 ^ α`. -/
theorem holderOnWith_comp_radialRetract {n : ℕ} {F : Type*} [PseudoMetricSpace F]
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 ≤ R) {K α : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → F} {S T : Set (EuclideanSpace ℝ (Fin n))}
    (hf : HolderOnWith K α f S) (hmap : MapsTo (radialRetract x₀ R) T S) :
    HolderOnWith (K * (2 : ℝ≥0) ^ (α : ℝ)) α (f ∘ radialRetract x₀ R) T := by
  have hcomp := hf.comp ((lipschitzWith_radialRetract x₀ hR).holderWith.holderOnWith T) hmap
  simpa only [mul_one, one_mul, NNReal.coe_one, NNReal.rpow_one] using hcomp

/-- Precomposing a uniformly elliptic coefficient field with `radialRetract x₀ R` preserves
uniform ellipticity with the same constants. -/
theorem uniformlyEllipticOn_comp_radialRetract {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam Lam : ℝ} {S T : Set (EuclideanSpace ℝ (Fin n))}
    (hEll : UniformlyEllipticOn S a lam Lam) (hmap : MapsTo (radialRetract x₀ R) T S) :
    UniformlyEllipticOn T (a ∘ radialRetract x₀ R) lam Lam :=
  uniformlyEllipticOn_iff.mpr
    ⟨hEll.pos, hEll.le, fun _ hx ↦
      ⟨fun ξ ↦ hEll.lower_bound (hmap hx) ξ, fun η ξ ↦ hEll.upper_bound (hmap hx) η ξ⟩⟩

end RadialRetract

/-! ### Half-space straightening of constant-coefficient elliptic operators -/

section HalfSpaceStraightening

variable {m : ℕ} {α : ℝ≥0}

private lemma halfSpace_equiv_preserves_closure_frontier
    {e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
    (he : ∀ y, e y ∈ HalfSpace m ↔ y ∈ HalfSpace m) :
    (∀ y, e y ∈ closure (HalfSpace m) ↔ y ∈ closure (HalfSpace m)) ∧
      (∀ y, e y ∈ frontier (HalfSpace m) ↔ y ∈ frontier (HalfSpace m)) := by
  have hpre : e.toHomeomorph ⁻¹' HalfSpace m = HalfSpace m := Set.ext he
  have hcl : e ⁻¹' closure (HalfSpace m) = closure (HalfSpace m) := by
    change e.toHomeomorph ⁻¹' closure (HalfSpace m) = closure (HalfSpace m)
    rw [e.toHomeomorph.preimage_closure, hpre]
  have hfr : e ⁻¹' frontier (HalfSpace m) = frontier (HalfSpace m) := by
    change e.toHomeomorph ⁻¹' frontier (HalfSpace m) = frontier (HalfSpace m)
    rw [e.toHomeomorph.preimage_frontier, hpre]
  exact ⟨fun y ↦ by rw [← Set.mem_preimage, hcl], fun y ↦ by rw [← Set.mem_preimage, hfr]⟩

/-- **Half-space straightening lemma**: for any constant elliptic matrix `A₀` satisfying
`lam ‖ξ‖² ≤ ξᵀ A₀ ξ ≤ Lam ‖ξ‖²` (`0 < lam`), there exists a continuous linear automorphism `e`
preserving `HalfSpace m` with `‖e.symm‖ ≤ (√lam)⁻¹`, `‖e‖ ≤ √Lam`, and
`Δ (u ∘ e) y = ∑ᵢⱼ A₀ i j * ∂ᵢ∂ⱼu (e y)` whenever `u` is `C²` at `e y`. -/
theorem exists_halfSpace_linearEquiv_laplacian_comp
    {A₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ} (hlam : 0 < lam)
    (hA_lo : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), lam * ‖ξ‖ ^ 2 ≤ A₀.toQuadraticForm' ξ)
    (hA_hi : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), A₀.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) :
    ∃ e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      (∀ y, e y ∈ HalfSpace m ↔ y ∈ HalfSpace m) ∧
      (∀ x, ‖e.symm x‖ ≤ (√lam)⁻¹ * ‖x‖) ∧
      (∀ y, ‖e y‖ ≤ √Lam * ‖y‖) ∧
      ∀ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (y : EuclideanSpace ℝ (Fin (m + 1))),
        ContDiffAt ℝ 2 u (e y) →
        Δ (u ∘ e) y = ∑ i, ∑ j, A₀ i j *
          fderiv ℝ (fderiv ℝ u) (e y) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) := by
  obtain ⟨e₀, he₀_symm, he₀_norm, he₀_lap⟩ :=
    exists_continuousLinearEquiv_laplacian_comp_eq (F := ℝ) hlam hA_lo hA_hi
  set ν : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  have hν_norm : ‖ν‖ = 1 := by simp [ν]
  have hcoord : ∀ z : EuclideanSpace ℝ (Fin (m + 1)), ⟪z, ν⟫_ℝ = z 0 := fun z ↦ by
    simp [ν, EuclideanSpace.inner_single_right]
  set v : EuclideanSpace ℝ (Fin (m + 1)) := e₀.toContinuousLinearMap.adjoint ν
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : ⟪e₀ (e₀.symm ν), ν⟫_ℝ = ⟪e₀.symm ν, v⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_right e₀.toContinuousLinearMap (e₀.symm ν) ν).symm
    rw [e₀.apply_symm_apply, hv0, inner_zero_right, real_inner_self_eq_norm_sq, hν_norm] at h1
    norm_num at h1
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set w : EuclideanSpace ℝ (Fin (m + 1)) := ‖v‖⁻¹ • v
  have hw_norm : ‖ν‖ = ‖w‖ := by
    rw [hν_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
      inv_mul_cancel₀ hv_pos.ne']
  set O : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (ℝ ∙ (ν - w))ᗮ.reflection
  have hOν : O ν = w := Submodule.reflection_sub hw_norm
  have hOw : O w = ν := by rw [← hOν, Submodule.reflection_reflection]
  have hOO : ∀ x, O (O x) = x := Submodule.reflection_reflection _
  have hOinner : ∀ x y, ⟪O x, y⟫_ℝ = ⟪x, O y⟫_ℝ := fun x y ↦ by
    rw [← O.inner_map_map x (O y), hOO]
  set e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    O.toContinuousLinearEquiv.trans e₀
  have he_coord : ∀ y, (e y) 0 = ‖v‖ * y 0 := fun y ↦ by
    calc (e y) 0 = ⟪e₀ (O y), ν⟫_ℝ := (hcoord (e₀ (O y))).symm
      _ = ⟪O y, v⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right e₀.toContinuousLinearMap (O y) ν).symm
      _ = ⟪O y, ‖v‖ • w⟫_ℝ := by
          congr 1
          rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      _ = ‖v‖ * ⟪O y, w⟫_ℝ := inner_smul_right _ _ _
      _ = ‖v‖ * ⟪y, O w⟫_ℝ := by rw [hOinner]
      _ = ‖v‖ * ⟪y, ν⟫_ℝ := by rw [hOw]
      _ = ‖v‖ * y 0 := by rw [hcoord]
  refine ⟨e, fun y ↦ ?_, fun x ↦ ?_, fun y ↦ ?_, fun u y hu ↦ ?_⟩
  · rw [mem_sdHalf, mem_sdHalf, he_coord]
    exact mul_pos_iff_of_pos_left hv_pos
  · change ‖O.symm (e₀.symm x)‖ ≤ _
    rw [O.symm.norm_map]
    exact he₀_symm x
  · change ‖e₀ (O y)‖ ≤ _
    exact (he₀_norm (O y)).trans_eq (by rw [O.norm_map])
  · have hcomp : u ∘ e = (u ∘ e₀) ∘ O := rfl
    rw [hcomp, congrFun (laplacian_comp_linearIsometryEquiv_right O (u ∘ e₀)) y,
      Function.comp_apply]
    have hey : e y = e₀ (O y) := rfl
    rw [hey]
    simpa only [smul_eq_mul] using he₀_lap u (O y) hu

/-- Bounded precomposition operator on `HolderSpace α (HalfSpace m) ℝ` for a half-space-preserving
linear automorphism `e`. -/
private def compHolderHalfSpaceL (hα : 0 < α)
    (e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (he : ∀ y, e y ∈ HalfSpace m ↔ y ∈ HalfSpace m) :
    HolderSpace α (HalfSpace m) ℝ →L[ℝ] HolderSpace α (HalfSpace m) ℝ :=
  let C : ℝ := 1 + ‖e.toContinuousLinearMap‖ ^ (α : ℝ)
  have hmap : MapsTo (fun y ↦ e y) (HalfSpace m) (HalfSpace m) := fun _ hy ↦ (he _).mpr hy
  have hmk : ∀ g : HolderSpace α (HalfSpace m) ℝ,
      (∀ x ∈ HalfSpace m, ‖extendZero (HalfSpace m) g (e x)‖ ≤ ‖g‖) ∧
      HolderOnWith (‖g‖₊ * ‖e.toContinuousLinearMap‖₊ ^ (α : ℝ)) α
        (fun x ↦ extendZero (HalfSpace m) g (e x)) (HalfSpace m) := fun g ↦ by
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [extendZero_of_mem _ (hmap hx)]
      exact g.norm_apply_le _
    · have hgH : HolderOnWith ‖g‖₊ α (extendZero (HalfSpace m) g) (HalfSpace m) := by
        intro x hx y hy
        rw [extendZero_of_mem _ hx, extendZero_of_mem _ hy]
        exact g.holderWith_nnnorm ⟨x, hx⟩ ⟨y, hy⟩
      have heH : HolderOnWith ‖e.toContinuousLinearMap‖₊ 1
          (fun x ↦ e x) (HalfSpace m) :=
        e.toContinuousLinearMap.lipschitzWith.holderWith.holderOnWith _
      have hcomp := hgH.comp heH hmap
      simpa only [mul_one, one_mul, NNReal.coe_one, NNReal.rpow_one, Function.comp_def] using hcomp
  LinearMap.mkContinuous
    { toFun := fun g ↦ holderSpaceOfHolderOnWith hα (fun x ↦ extendZero (HalfSpace m) g (e x))
        (hmk g).1 (hmk g).2
      map_add' := fun g₁ g₂ ↦ by
        ext ⟨x, hx⟩
        rw [HolderSpace.add_apply, holderSpaceOfHolderOnWith_apply,
          holderSpaceOfHolderOnWith_apply, holderSpaceOfHolderOnWith_apply,
          extendZero_of_mem _ (hmap hx), extendZero_of_mem _ (hmap hx),
          extendZero_of_mem _ (hmap hx), HolderSpace.add_apply]
      map_smul' := fun r g ↦ by
        ext ⟨x, hx⟩
        rw [RingHom.id_apply, HolderSpace.smul_apply, holderSpaceOfHolderOnWith_apply,
          holderSpaceOfHolderOnWith_apply, extendZero_of_mem _ (hmap hx),
          extendZero_of_mem _ (hmap hx), HolderSpace.smul_apply] }
    C
    (fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (norm_holderSpaceOfHolderOnWith_le hα _ (norm_nonneg g) (hmk g).1 (hmk g).2).trans ?_
      push_cast [coe_nnNorm, C]
      linarith)

private theorem compHolderHalfSpaceL_apply (hα : 0 < α)
    (e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (he : ∀ y, e y ∈ HalfSpace m ↔ y ∈ HalfSpace m)
    (g : HolderSpace α (HalfSpace m) ℝ) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ HalfSpace m) :
    compHolderHalfSpaceL hα e he g ⟨x, hx⟩ = g ⟨e x, (he x).mpr hx⟩ := by
  dsimp only [compHolderHalfSpaceL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [holderSpaceOfHolderOnWith_apply, extendZero_of_mem _ ((he x).mpr hx)]

private theorem norm_compHolderHalfSpaceL_le (hα : 0 < α)
    (e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (he : ∀ y, e y ∈ HalfSpace m ↔ y ∈ HalfSpace m) :
    ‖compHolderHalfSpaceL hα e he‖ ≤ 1 + ‖e.toContinuousLinearMap‖ ^ (α : ℝ) := by
  dsimp only [compHolderHalfSpaceL]
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

private lemma compDirichletHalfSpace_props
    (e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (he : ∀ y, e y ∈ HalfSpace m ↔ y ∈ HalfSpace m)
    (w : DirichletC2AlphaSpace α (isOpen_sdHalf m)) :
    ContinuousOn ((w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ∘ e) (closure (HalfSpace m)) ∧
    ContDiffOn ℝ 2 ((w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ∘ e) (HalfSpace m) ∧
    (∀ z ∈ frontier (HalfSpace m), (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (e z) = 0) ∧
    (∀ x ∈ closure (HalfSpace m), |(w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (e x)| ≤ ‖w‖) ∧
    (∀ x ∈ HalfSpace m,
      ‖fderiv ℝ ((w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ∘ e) x‖ ≤
        ‖e.toContinuousLinearMap‖ * ‖w‖) ∧
    (∀ x ∈ HalfSpace m,
      ‖iteratedFDeriv ℝ 2 ((w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ∘ e) x‖ ≤
        ‖e.toContinuousLinearMap‖ ^ 2 * ‖w‖) ∧
    HolderOnWith
      (‖w‖₊ * ‖e.toContinuousLinearMap‖₊ ^ 2 * ‖e.toContinuousLinearMap‖₊ ^ (α : ℝ)) α
      (iteratedFDeriv ℝ 2 ((w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ∘ e)) (HalfSpace m) := by
  have hcf := halfSpace_equiv_preserves_closure_frontier he
  refine ⟨w.continuousOn_closure.comp e.continuous.continuousOn fun _ hx ↦ (hcf.1 _).mpr hx,
    w.contDiffOn_two.comp e.contDiff.contDiffOn fun _ hx ↦ (he _).mpr hx,
    fun z hz ↦ w.eq_zero_of_mem_frontier ((hcf.2 z).mpr hz),
    fun x hx ↦ w.abs_le_norm ((hcf.1 x).mpr hx),
    fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have h1 := e.norm_iteratedFDeriv_comp_right_le (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x 1
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, pow_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (w.norm_fderiv_le_norm ((he x).mpr hx))
      (norm_nonneg e.toContinuousLinearMap))
  · have h2 := e.norm_iteratedFDeriv_comp_right_le (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x 2
    exact h2.trans (mul_le_mul_of_nonneg_left
      (w.norm_iteratedFDeriv_two_le_norm ((he x).mpr hx)) (sq_nonneg ‖e.toContinuousLinearMap‖))
  · have hwH : HolderOnWith ‖w‖₊ α
        (iteratedFDeriv ℝ 2 (((w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ∘ e) ∘ e.symm))
        (e.symm ⁻¹' HalfSpace m) := by
      have hcomp : ((w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ∘ e) ∘ e.symm =
          (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
        funext z; simp
      have hpre : e.symm ⁻¹' HalfSpace m = HalfSpace m := Set.ext fun z ↦ by
        rw [Set.mem_preimage, ← he (e.symm z), e.apply_symm_apply]
      rw [hcomp, hpre]
      exact w.holderOnWith_iteratedFDeriv_two.mono_const (by exact_mod_cast w.norm_hess_le)
    have hres := e.symm.holderOnWith_iteratedFDeriv_of_comp_right hwH
    simpa only [ContinuousLinearEquiv.symm_symm] using hres

/-- Bounded precomposition operator on `DirichletC2AlphaSpace α (isOpen_sdHalf m)` for a
half-space-preserving linear automorphism `e`. -/
private def compDirichletHalfSpaceL (hα : 0 < α)
    (e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (he : ∀ y, e y ∈ HalfSpace m ↔ y ∈ HalfSpace m) :
    DirichletC2AlphaSpace α (isOpen_sdHalf m) →L[ℝ]
      DirichletC2AlphaSpace α (isOpen_sdHalf m) :=
  let ne : ℝ := ‖e.toContinuousLinearMap‖
  let C : ℝ := 1 + ne + ne ^ 2 + ne ^ 2 * ne ^ (α : ℝ)
  LinearMap.mkContinuous
    { toFun := fun w ↦
        let h := compDirichletHalfSpace_props e he w
        DirichletC2AlphaSpace.mkOfContDiffOn hα h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
          h.2.2.2.2.2.1 h.2.2.2.2.2.2
      map_add' := fun w₁ w₂ ↦ by
        apply DirichletC2AlphaSpace.ext
        intro x hx
        rw [DirichletC2AlphaSpace.add_apply,
          DirichletC2AlphaSpace.mkOfContDiffOn_apply hα _ _ _ _ _ _ _ hx,
          DirichletC2AlphaSpace.mkOfContDiffOn_apply hα _ _ _ _ _ _ _ hx,
          DirichletC2AlphaSpace.mkOfContDiffOn_apply hα _ _ _ _ _ _ _ hx,
          Function.comp_apply, Function.comp_apply, Function.comp_apply,
          DirichletC2AlphaSpace.add_apply]
      map_smul' := fun r w ↦ by
        apply DirichletC2AlphaSpace.ext
        intro x hx
        rw [RingHom.id_apply, DirichletC2AlphaSpace.smul_apply,
          DirichletC2AlphaSpace.mkOfContDiffOn_apply hα _ _ _ _ _ _ _ hx,
          DirichletC2AlphaSpace.mkOfContDiffOn_apply hα _ _ _ _ _ _ _ hx,
          Function.comp_apply, Function.comp_apply, DirichletC2AlphaSpace.smul_apply] }
    C
    (fun w ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (DirichletC2AlphaSpace.norm_mkOfContDiffOn_le hα _ _ _ (norm_nonneg w)
        (by positivity) (by positivity) _ _ _ _).trans ?_
      have hne : 0 ≤ ne := norm_nonneg _
      have hw : 0 ≤ ‖w‖ := norm_nonneg w
      have hpow : 0 ≤ ne ^ (α : ℝ) := Real.rpow_nonneg hne _
      have h1 : ‖w‖ ≤ C * ‖w‖ := by
        simp only [C]
        nlinarith [sq_nonneg ne, mul_nonneg (sq_nonneg ne) hpow]
      have h2 : ne * ‖w‖ ≤ C * ‖w‖ := by
        simp only [C]
        nlinarith [sq_nonneg ne, mul_nonneg (sq_nonneg ne) hpow]
      have h3 : ne ^ 2 * ‖w‖ +
          ((‖w‖₊ * ‖e.toContinuousLinearMap‖₊ ^ 2 *
            ‖e.toContinuousLinearMap‖₊ ^ (α : ℝ) : ℝ≥0) : ℝ) ≤
          C * ‖w‖ := by
        push_cast [coe_nnNorm]
        simp only [C, ne]
        nlinarith [mul_nonneg hne hw]
      exact max_le h1 (max_le h2 h3))

private theorem compDirichletHalfSpaceL_apply (hα : 0 < α)
    (e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (he : ∀ y, e y ∈ HalfSpace m ↔ y ∈ HalfSpace m)
    (w : DirichletC2AlphaSpace α (isOpen_sdHalf m))
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ closure (HalfSpace m)) :
    compDirichletHalfSpaceL hα e he w x = w (e x) := by
  dsimp only [compDirichletHalfSpaceL, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact DirichletC2AlphaSpace.mkOfContDiffOn_apply hα _ _ _ _ _ _ _ hx

private theorem norm_compDirichletHalfSpaceL_le (hα : 0 < α)
    (e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (he : ∀ y, e y ∈ HalfSpace m ↔ y ∈ HalfSpace m) :
    ‖compDirichletHalfSpaceL hα e he‖ ≤
      1 + ‖e.toContinuousLinearMap‖ +
        ‖e.toContinuousLinearMap‖ ^ 2 +
        ‖e.toContinuousLinearMap‖ ^ 2 * ‖e.toContinuousLinearMap‖ ^ (α : ℝ) := by
  dsimp only [compDirichletHalfSpaceL]
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Constant-coefficient resolvent bound `C₀(m, α, lam, Lam)` uniform over all matrices `A₀`
with ellipticity constants `(lam, Lam)`. -/
private def constCoeffResolventConst (m : ℕ) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (lam Lam : ℝ) : ℝ :=
  (1 + (√lam)⁻¹ + (√lam)⁻¹ ^ 2 + (√lam)⁻¹ ^ 2 * (√lam)⁻¹ ^ (α : ℝ)) *
    (‖halfSpaceResolventL (m := m) hα hα1‖ + 1) * (1 + (√Lam) ^ (α : ℝ))

private lemma constCoeffResolventConst_pos (m : ℕ) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam : ℝ} (hlam : 0 < lam) :
    0 < constCoeffResolventConst m hα hα1 lam Lam := by
  have h1 : 0 < 1 + (√lam)⁻¹ + (√lam)⁻¹ ^ 2 + (√lam)⁻¹ ^ 2 * (√lam)⁻¹ ^ (α : ℝ) := by positivity
  have h2 : 0 < ‖halfSpaceResolventL (m := m) hα hα1‖ + 1 := by positivity
  have h3 : 0 < 1 + (√Lam) ^ (α : ℝ) := by positivity
  exact mul_pos (mul_pos h1 h2) h3

/-- Existence of a bounded linear resolvent `(L_{A₀} - 1)⁻¹` on `HalfSpace m` with operator norm
bounded by `constCoeffResolventConst m hα hα1 lam Lam`, independent of `A₀`. -/
private theorem exists_constCoeffResolventL (hα : 0 < α) (hα1 : α < 1)
    {A₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ} (hlam : 0 < lam)
    (hA_lo : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), lam * ‖ξ‖ ^ 2 ≤ A₀.toQuadraticForm' ξ)
    (hA_hi : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), A₀.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) :
    ∃ R₀ : HolderSpace α (HalfSpace m) ℝ →L[ℝ] DirichletC2AlphaSpace α (isOpen_sdHalf m),
      ‖R₀‖ ≤ constCoeffResolventConst m hα hα1 lam Lam ∧
      ∀ (g : HolderSpace α (HalfSpace m) ℝ) {x : EuclideanSpace ℝ (Fin (m + 1))}
        (hx : x ∈ HalfSpace m),
        ∑ i, ∑ j, A₀ i j *
          fderiv ℝ (fderiv ℝ (R₀ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          R₀ g x = g ⟨x, hx⟩ := by
  obtain ⟨e, he_hs, he_symm, he_norm, he_lap⟩ :=
    exists_halfSpace_linearEquiv_laplacian_comp hlam hA_lo hA_hi
  have he_symm_hs : ∀ x, e.symm x ∈ HalfSpace m ↔ x ∈ HalfSpace m := fun x ↦ by
    rw [← he_hs (e.symm x), e.apply_symm_apply]
  have he_op : ‖e.toContinuousLinearMap‖ ≤ √Lam :=
    ContinuousLinearMap.opNorm_le_bound e.toContinuousLinearMap (Real.sqrt_nonneg Lam) he_norm
  have he_symm_op : ‖e.symm.toContinuousLinearMap‖ ≤ (√lam)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound e.symm.toContinuousLinearMap (by positivity) he_symm
  let L_pre := compHolderHalfSpaceL hα e he_hs
  let L_post := compDirichletHalfSpaceL hα e.symm he_symm_hs
  let R₀ := L_post.comp ((halfSpaceResolventL (m := m) hα hα1).comp L_pre)
  refine ⟨R₀, ?_, fun g x hx ↦ ?_⟩
  · have hpost : ‖L_post‖ ≤
        1 + (√lam)⁻¹ + (√lam)⁻¹ ^ 2 + (√lam)⁻¹ ^ 2 * (√lam)⁻¹ ^ (α : ℝ) := by
      refine (norm_compDirichletHalfSpaceL_le hα e.symm he_symm_hs).trans ?_
      have hsq : ‖e.symm.toContinuousLinearMap‖ ^ 2 ≤ (√lam)⁻¹ ^ 2 := by
        gcongr
      have hrp : ‖e.symm.toContinuousLinearMap‖ ^ (α : ℝ) ≤ (√lam)⁻¹ ^ (α : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) he_symm_op α.coe_nonneg
      have hmul : ‖e.symm.toContinuousLinearMap‖ ^ 2 * ‖e.symm.toContinuousLinearMap‖ ^ (α : ℝ) ≤
          (√lam)⁻¹ ^ 2 * (√lam)⁻¹ ^ (α : ℝ) :=
        mul_le_mul hsq hrp (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
      linarith
    have hpre : ‖L_pre‖ ≤ 1 + (√Lam) ^ (α : ℝ) := by
      refine (norm_compHolderHalfSpaceL_le hα e he_hs).trans ?_
      have hrp : ‖e.toContinuousLinearMap‖ ^ (α : ℝ) ≤ (√Lam) ^ (α : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) he_op α.coe_nonneg
      linarith
    calc ‖R₀‖ ≤ ‖L_post‖ * ‖(halfSpaceResolventL (m := m) hα hα1).comp L_pre‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L_post‖ * (‖halfSpaceResolventL (m := m) hα hα1‖ * ‖L_pre‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖L_post‖ * ((‖halfSpaceResolventL (m := m) hα hα1‖ + 1) * ‖L_pre‖) := by
          gcongr; linarith
      _ ≤ (1 + (√lam)⁻¹ + (√lam)⁻¹ ^ 2 + (√lam)⁻¹ ^ 2 * (√lam)⁻¹ ^ (α : ℝ)) *
            ((‖halfSpaceResolventL (m := m) hα hα1‖ + 1) * (1 + (√Lam) ^ (α : ℝ))) := by
          gcongr
      _ = constCoeffResolventConst m hα hα1 lam Lam := by
          simp only [constCoeffResolventConst]; ring
  · set w : DirichletC2AlphaSpace α (isOpen_sdHalf m) :=
      halfSpaceResolventL hα hα1 (L_pre g)
    set y : EuclideanSpace ℝ (Fin (m + 1)) := e.symm x
    have hy : y ∈ HalfSpace m := (he_symm_hs x).mpr hx
    have hey : e y = x := e.apply_symm_apply x
    have hR₀_eq : ∀ z ∈ HalfSpace m,
        (R₀ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (e z) = w z := fun z hz ↦ by
      change L_post w (e z) = w z
      rw [compDirichletHalfSpaceL_apply hα e.symm he_symm_hs w (subset_closure ((he_hs z).mpr hz)),
        e.symm_apply_apply]
    have hcomp_ev : ((R₀ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ∘ e) =ᶠ[𝓝 y]
        (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
      Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hy) hR₀_eq
    have hlap_eq : Δ ((R₀ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ∘ e) y =
        Δ (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y := by
      rw [laplacian_eq_sum_single, laplacian_eq_sum_single]
      have hfd1 : fderiv ℝ ((R₀ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ∘ e) =ᶠ[𝓝 y]
          fderiv ℝ (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
        Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hy) fun z hz ↦ by
          have hz_ev : ((R₀ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ∘ e) =ᶠ[𝓝 z]
              (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
            Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hz) hR₀_eq
          exact hz_ev.fderiv_eq
      rw [hfd1.fderiv_eq]
    have hcd_x : ContDiffAt ℝ 2 (R₀ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (e y) := by
      rw [hey]
      exact (R₀ g).contDiffOn_two.contDiffAt ((isOpen_sdHalf m).mem_nhds hx)
    have hlap_A₀ := he_lap (R₀ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y hcd_x
    rw [hey] at hlap_A₀
    have hpde := laplacian_sub_halfSpaceResolventL hα hα1 (L_pre g) hy
    have hLpre : L_pre g ⟨y, hy⟩ = g ⟨x, hx⟩ := by
      rw [compHolderHalfSpaceL_apply hα e he_hs g hy]
      congr 1
      exact Subtype.ext hey
    have hR₀x : R₀ g x = w y := by
      rw [← hey]
      exact hR₀_eq y hy
    rw [← hlap_A₀, hlap_eq, hR₀x, hpde, hLpre]

end HalfSpaceStraightening

/-! ### Variable-coefficient perturbation and half-space bootstrap -/

section Perturbation

variable {m : ℕ} {α : ℝ≥0}

private lemma holderOnWith_of_convex_norm_le_fderiv_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS_conv : Convex ℝ S) {f : E → F} {M : ℝ} (hM : 0 ≤ M)
    (hα1 : α ≤ 1)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hb0 : ∀ x ∈ S, ‖f x‖ ≤ M) (hb1 : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ M) :
    HolderOnWith (2 * M.toNNReal) α f S := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  rw [Real.coe_toNNReal M hM]
  by_cases h1 : ‖x - y‖ ≤ 1
  · have hmv : ‖f x - f y‖ ≤ M * ‖x - y‖ :=
      hS_conv.norm_image_sub_le_of_norm_fderiv_le hdiff hb1 hy hx
    by_cases hxy : ‖x - y‖ = 0
    · rw [hxy, mul_zero] at hmv
      have h0 : f x = f y := sub_eq_zero.mp (norm_le_zero_iff.mp hmv)
      rw [h0, sub_self, norm_zero]
      positivity
    · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
      have hrpow : ‖x - y‖ ≤ ‖x - y‖ ^ (α : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hpos h1 (y := (1 : ℝ)) (NNReal.coe_le_one.mpr hα1)
      calc ‖f x - f y‖ ≤ M * ‖x - y‖ := hmv
        _ ≤ M * ‖x - y‖ ^ (α : ℝ) := mul_le_mul_of_nonneg_left hrpow hM
        _ ≤ 2 * M * ‖x - y‖ ^ (α : ℝ) := by
            have : 0 ≤ M * ‖x - y‖ ^ (α : ℝ) := by positivity
            linarith
  · push Not at h1
    have hrpow : 1 ≤ ‖x - y‖ ^ (α : ℝ) := Real.one_le_rpow h1.le α.coe_nonneg
    calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hb0 x hx) (hb0 y hy)
      _ = 2 * M * 1 := by ring
      _ ≤ 2 * M * ‖x - y‖ ^ (α : ℝ) := mul_le_mul_of_nonneg_left hrpow (by positivity)

private lemma holderOnWith_apply_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {L : E → (E →L[ℝ] ℝ)} {b : E → E} {ML HL Mb Hb : ℝ}
    (hML : 0 ≤ ML) (hHL : 0 ≤ HL) (hMb : 0 ≤ Mb) (hHb : 0 ≤ Hb)
    (hL0 : ∀ x ∈ S, ‖L x‖ ≤ ML) (hLH : HolderOnWith HL.toNNReal α L S)
    (hb0 : ∀ x ∈ S, ‖b x‖ ≤ Mb) (hbH : HolderOnWith Hb.toNNReal α b S) :
    HolderOnWith (ML * Hb + HL * Mb).toNNReal α (fun x ↦ L x (b x)) S := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (by positivity)]
  have hsplit : L x (b x) - L y (b y) = L x (b x - b y) + (L x - L y) (b y) := by
    simp only [map_sub, sub_apply]; ring
  rw [hsplit]
  have ht1 : |L x (b x - b y)| ≤ ML * Hb * ‖x - y‖ ^ (α : ℝ) := by
    have h1 : |L x (b x - b y)| ≤ ‖L x‖ * ‖b x - b y‖ := by
      simpa only [Real.norm_eq_abs] using (L x).le_opNorm (b x - b y)
    have h2 : ‖b x - b y‖ ≤ Hb * ‖x - y‖ ^ (α : ℝ) := by
      simpa only [dist_eq_norm, Real.coe_toNNReal _ hHb] using hbH.dist_le hx hy
    calc |L x (b x - b y)| ≤ ‖L x‖ * ‖b x - b y‖ := h1
      _ ≤ ML * (Hb * ‖x - y‖ ^ (α : ℝ)) :=
          mul_le_mul (hL0 x hx) h2 (norm_nonneg _) hML
      _ = ML * Hb * ‖x - y‖ ^ (α : ℝ) := by ring
  have ht2 : |(L x - L y) (b y)| ≤ HL * Mb * ‖x - y‖ ^ (α : ℝ) := by
    have h1 : |(L x - L y) (b y)| ≤ ‖L x - L y‖ * ‖b y‖ := by
      simpa only [Real.norm_eq_abs] using (L x - L y).le_opNorm (b y)
    have h2 : ‖L x - L y‖ ≤ HL * ‖x - y‖ ^ (α : ℝ) := by
      simpa only [dist_eq_norm, Real.coe_toNNReal _ hHL] using hLH.dist_le hx hy
    calc |(L x - L y) (b y)| ≤ ‖L x - L y‖ * ‖b y‖ := h1
      _ ≤ (HL * ‖x - y‖ ^ (α : ℝ)) * Mb :=
          mul_le_mul h2 (hb0 y hy) (norm_nonneg _) (by positivity)
      _ = HL * Mb * ‖x - y‖ ^ (α : ℝ) := by ring
  calc |L x (b x - b y) + (L x - L y) (b y)|
      ≤ |L x (b x - b y)| + |(L x - L y) (b y)| := abs_add_le _ _
    _ ≤ ML * Hb * ‖x - y‖ ^ (α : ℝ) + HL * Mb * ‖x - y‖ ^ (α : ℝ) := add_le_add ht1 ht2
    _ = (ML * Hb + HL * Mb) * ‖x - y‖ ^ (α : ℝ) := by ring

private lemma holderOnWith_mul_real {E : Type*} [NormedAddCommGroup E]
    {S : Set E} {p q : E → ℝ} {Mp Hp Mq Hq : ℝ}
    (hMp : 0 ≤ Mp) (hHp : 0 ≤ Hp) (hMq : 0 ≤ Mq) (hHq : 0 ≤ Hq)
    (hp0 : ∀ x ∈ S, |p x| ≤ Mp) (hpH : HolderOnWith Hp.toNNReal α p S)
    (hq0 : ∀ x ∈ S, |q x| ≤ Mq) (hqH : HolderOnWith Hq.toNNReal α q S) :
    HolderOnWith (Mp * Hq + Hp * Mq).toNNReal α (fun x ↦ p x * q x) S := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (by positivity)]
  have hsplit : p x * q x - p y * q y = p x * (q x - q y) + (p x - p y) * q y := by ring
  rw [hsplit]
  have ht1 : |p x * (q x - q y)| ≤ Mp * Hq * ‖x - y‖ ^ (α : ℝ) := by
    rw [abs_mul]
    have h2 : |q x - q y| ≤ Hq * ‖x - y‖ ^ (α : ℝ) := by
      have hd := hqH.dist_le hx hy
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hHq] at hd
      exact hd
    calc |p x| * |q x - q y| ≤ Mp * (Hq * ‖x - y‖ ^ (α : ℝ)) :=
          mul_le_mul (hp0 x hx) h2 (abs_nonneg _) hMp
      _ = Mp * Hq * ‖x - y‖ ^ (α : ℝ) := by ring
  have ht2 : |(p x - p y) * q y| ≤ Hp * Mq * ‖x - y‖ ^ (α : ℝ) := by
    rw [abs_mul]
    have h2 : |p x - p y| ≤ Hp * ‖x - y‖ ^ (α : ℝ) := by
      have hd := hpH.dist_le hx hy
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hHp] at hd
      exact hd
    calc |p x - p y| * |q y| ≤ (Hp * ‖x - y‖ ^ (α : ℝ)) * Mq :=
          mul_le_mul h2 (hq0 y hy) (abs_nonneg _) (by positivity)
      _ = Hp * Mq * ‖x - y‖ ^ (α : ℝ) := by ring
  calc |p x * (q x - q y) + (p x - p y) * q y|
      ≤ |p x * (q x - q y)| + |(p x - p y) * q y| := abs_add_le _ _
    _ ≤ Mp * Hq * ‖x - y‖ ^ (α : ℝ) + Hp * Mq * ‖x - y‖ ^ (α : ℝ) := add_le_add ht1 ht2
    _ = (Mp * Hq + Hp * Mq) * ‖x - y‖ ^ (α : ℝ) := by ring

private def pertDiffFun
    (A₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (u : DirichletC2AlphaSpace α (isOpen_sdHalf m))
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  ∑ i, ∑ j, (a x i j - A₀ i j) *
      fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
    fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x (b x) + c x * u x

private lemma pertDiffFun_bounds (hα1 : α < 1)
    {A₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha_osc : ∀ x ∈ HalfSpace m, ∀ i j, |a x i j - A₀ i j| ≤ δ)
    (ha_hol : ∀ i j, HolderOnWith δ.toNNReal α (fun x ↦ a x i j) (HalfSpace m))
    (hb_bdd : ∀ x ∈ HalfSpace m, ‖b x‖ ≤ δ)
    (hb_hol : HolderOnWith δ.toNNReal α b (HalfSpace m))
    (hc_bdd : ∀ x ∈ HalfSpace m, |c x| ≤ δ)
    (hc_hol : HolderOnWith δ.toNNReal α c (HalfSpace m))
    (u : DirichletC2AlphaSpace α (isOpen_sdHalf m)) :
    (∀ x ∈ HalfSpace m, ‖pertDiffFun A₀ a b c u x‖ ≤
        (((m + 1 : ℝ) ^ 2 + 2) * δ) * ‖u‖) ∧
      HolderOnWith (((2 * (m + 1 : ℝ) ^ 2 + 6) * δ) * ‖u‖).toNNReal α
        (pertDiffFun A₀ a b c u) (HalfSpace m) := by
  have hu_norm : 0 ≤ ‖u‖ := norm_nonneg u
  have hu_H : HolderOnWith (2 * ‖u‖.toNNReal) α
      (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (HalfSpace m) :=
    holderOnWith_of_convex_norm_le_fderiv_le (convex_sdHalf m) hu_norm hα1.le
      (fun x hx ↦ (u.hasFDerivAt_of_mem hx).differentiableAt)
      (fun x hx ↦ by rw [Real.norm_eq_abs]; exact u.abs_le_norm (subset_closure hx))
      (fun x hx ↦ u.norm_fderiv_le_norm hx)
  have hDu_H : HolderOnWith (2 * ‖u‖.toNNReal) α
      (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) (HalfSpace m) :=
    holderOnWith_of_convex_norm_le_fderiv_le (convex_sdHalf m) hu_norm hα1.le
      (fun x hx ↦ (u.hasFDerivAt_fderiv_of_mem hx).differentiableAt)
      (fun x hx ↦ u.norm_fderiv_le_norm hx)
      (fun x hx ↦ by
        rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two,
          (continuousMultilinearCurryFin2 ℝ _ ℝ).norm_map]
        exact u.norm_iteratedFDeriv_two_le_norm hx)
  have h2u_bdd : ∀ i j, ∀ x ∈ HalfSpace m,
      |fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖u‖ := fun i j x hx ↦ by
    have h1 := ((fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x)
      (EuclideanSpace.single i 1)).le_opNorm (EuclideanSpace.single j 1)
    have h2 := (fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x).le_opNorm
      (EuclideanSpace.single i 1)
    have hi : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    have hj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    rw [Real.norm_eq_abs, hj, mul_one] at h1
    rw [hi, mul_one] at h2
    refine (h1.trans h2).trans ?_
    rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two,
      (continuousMultilinearCurryFin2 ℝ _ ℝ).norm_map]
    exact u.norm_iteratedFDeriv_two_le_norm hx
  have h2u_hol : ∀ i j, HolderOnWith ‖u‖.toNNReal α
      (fun x ↦ fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (HalfSpace m) := fun i j ↦ by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hu_norm]
    have hsub : fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x -
          fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) y)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      simp only [sub_apply]
    rw [hsub]
    have h1 := ((fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x -
        fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) y)
      (EuclideanSpace.single i 1)).le_opNorm (EuclideanSpace.single j 1)
    have h2 := (fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x -
        fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) y).le_opNorm
      (EuclideanSpace.single i 1)
    have hi : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    have hj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    rw [Real.norm_eq_abs, hj, mul_one] at h1
    rw [hi, mul_one] at h2
    refine (h1.trans h2).trans ?_
    have hH := u.holderOnWith_iteratedFDeriv_two.dist_le hx hy
    rw [dist_eq_norm, dist_eq_norm, coe_nnNorm] at hH
    have heq : ‖fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x -
        fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) y‖ =
        ‖iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x -
          iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y‖ := by
      rw [← (continuousMultilinearCurryFin2 ℝ _ ℝ).norm_map, map_sub,
        continuousMultilinearCurryFin2_iteratedFDeriv_two,
        continuousMultilinearCurryFin2_iteratedFDeriv_two]
    rw [heq]
    exact hH.trans (mul_le_mul_of_nonneg_right u.norm_hess_le (by positivity))
  have hterm_ij : ∀ i j, HolderOnWith (2 * δ * ‖u‖).toNNReal α
      (fun x ↦ (a x i j - A₀ i j) *
        fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (HalfSpace m) := fun i j ↦ by
    have ha_sub_hol : HolderOnWith δ.toNNReal α (fun x ↦ a x i j - A₀ i j) (HalfSpace m) := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      have h := (ha_hol i j).dist_le hx hy
      simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using h
    have hm := holderOnWith_mul_real (α := α) hδ hδ hu_norm hu_norm
      (fun x hx ↦ ha_osc x hx i j) ha_sub_hol (h2u_bdd i j) (h2u_hol i j)
    have hEq : (δ * ‖u‖ + δ * ‖u‖).toNNReal = (2 * δ * ‖u‖).toNNReal := by congr 1; ring
    rwa [hEq] at hm
  have hterm_b : HolderOnWith (3 * δ * ‖u‖).toNNReal α
      (fun x ↦ fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x (b x)) (HalfSpace m) := by
    have hDu_H' : HolderOnWith (2 * ‖u‖).toNNReal α
        (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) (HalfSpace m) := by
      have hEq : (2 * ‖u‖).toNNReal = 2 * ‖u‖.toNNReal := by
        rw [Real.toNNReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; simp
      rwa [hEq]
    have hm := holderOnWith_apply_eval (α := α) hu_norm (by positivity) hδ hδ
      (fun x hx ↦ u.norm_fderiv_le_norm hx) hDu_H' hb_bdd hb_hol
    have hEq : (‖u‖ * δ + 2 * ‖u‖ * δ).toNNReal = (3 * δ * ‖u‖).toNNReal := by congr 1; ring
    rwa [hEq] at hm
  have hterm_c : HolderOnWith (3 * δ * ‖u‖).toNNReal α
      (fun x ↦ c x * u x) (HalfSpace m) := by
    have hu_H' : HolderOnWith (2 * ‖u‖).toNNReal α
        (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (HalfSpace m) := by
      have hEq : (2 * ‖u‖).toNNReal = 2 * ‖u‖.toNNReal := by
        rw [Real.toNNReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; simp
      rwa [hEq]
    have hm := holderOnWith_mul_real (α := α) hδ hδ hu_norm (by positivity)
      hc_bdd hc_hol (fun x hx ↦ u.abs_le_norm (subset_closure hx)) hu_H'
    have hEq : (δ * (2 * ‖u‖) + δ * ‖u‖).toNNReal = (3 * δ * ‖u‖).toNNReal := by congr 1; ring
    rwa [hEq] at hm
  refine ⟨fun x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · rw [Real.norm_eq_abs, pertDiffFun]
    have hsum : |∑ i, ∑ j, (a x i j - A₀ i j) *
        fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        (m + 1 : ℝ) ^ 2 * (δ * ‖u‖) := by
      calc |∑ i, ∑ j, (a x i j - A₀ i j) *
              fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
          ≤ ∑ i, |∑ j, (a x i j - A₀ i j) *
              fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, |(a x i j - A₀ i j) *
              fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), δ * ‖u‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (ha_osc x hx i j) (h2u_bdd i j x hx) (abs_nonneg _) hδ
        _ = (m + 1 : ℝ) ^ 2 * (δ * ‖u‖) := by
            simp [Finset.sum_const, Finset.card_univ, sq, mul_assoc]
    have hb_term : |fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x (b x)| ≤ δ * ‖u‖ := by
      have h1 : |fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x (b x)| ≤
          ‖fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ * ‖b x‖ := by
        simpa only [Real.norm_eq_abs] using
          (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x).le_opNorm (b x)
      calc |fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x (b x)|
          ≤ ‖fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ * ‖b x‖ := h1
        _ ≤ ‖u‖ * δ := mul_le_mul (u.norm_fderiv_le_norm hx) (hb_bdd x hx) (norm_nonneg _) hu_norm
        _ = δ * ‖u‖ := mul_comm _ _
    have hc_term : |c x * u x| ≤ δ * ‖u‖ := by
      rw [abs_mul]
      exact mul_le_mul (hc_bdd x hx) (u.abs_le_norm (subset_closure hx)) (abs_nonneg _) hδ
    have ha1 := abs_add_le
      (∑ i, ∑ j, (a x i j - A₀ i j) *
          fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x (b x))
      (c x * u x)
    have ha2 := abs_add_le
      (∑ i, ∑ j, (a x i j - A₀ i j) *
        fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x (b x))
    linarith
  · rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    let F : Fin (m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun i j z ↦
      (a z i j - A₀ i j) *
        fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have hsplit : pertDiffFun A₀ a b c u x - pertDiffFun A₀ a b c u y =
        (∑ i, ∑ j, (F i j x - F i j y)) +
        (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x (b x) -
          fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y (b y)) +
        (c x * u x - c y * u y) := by
      simp only [pertDiffFun, F, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    have hsum : |∑ i, ∑ j, (F i j x - F i j y)| ≤
        (m + 1 : ℝ) ^ 2 * (2 * δ * ‖u‖ * ‖x - y‖ ^ (α : ℝ)) := by
      calc |∑ i, ∑ j, (F i j x - F i j y)|
          ≤ ∑ i, |∑ j, (F i j x - F i j y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, |F i j x - F i j y| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1),
              2 * δ * ‖u‖ * ‖x - y‖ ^ (α : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              have hd := (hterm_ij i j).dist_le hx hy
              rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hd
              exact hd
        _ = (m + 1 : ℝ) ^ 2 * (2 * δ * ‖u‖ * ‖x - y‖ ^ (α : ℝ)) := by
            simp [Finset.sum_const, Finset.card_univ, sq, mul_assoc]
    have hb_d : |fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x (b x) -
        fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y (b y)| ≤
        3 * δ * ‖u‖ * ‖x - y‖ ^ (α : ℝ) := by
      have hd := hterm_b.dist_le hx hy
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hd
      exact hd
    have hc_d : |c x * u x - c y * u y| ≤ 3 * δ * ‖u‖ * ‖x - y‖ ^ (α : ℝ) := by
      have hd := hterm_c.dist_le hx hy
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hd
      exact hd
    have ha1 := abs_add_le
      ((∑ i, ∑ j, (F i j x - F i j y)) +
        (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x (b x) -
          fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y (b y)))
      (c x * u x - c y * u y)
    have ha2 := abs_add_le (∑ i, ∑ j, (F i j x - F i j y))
      (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x (b x) -
        fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y (b y))
    linarith

private def pertDiffL (hα : 0 < α) (hα1 : α < 1)
    {A₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha_osc : ∀ x ∈ HalfSpace m, ∀ i j, |a x i j - A₀ i j| ≤ δ)
    (ha_hol : ∀ i j, HolderOnWith δ.toNNReal α (fun x ↦ a x i j) (HalfSpace m))
    (hb_bdd : ∀ x ∈ HalfSpace m, ‖b x‖ ≤ δ)
    (hb_hol : HolderOnWith δ.toNNReal α b (HalfSpace m))
    (hc_bdd : ∀ x ∈ HalfSpace m, |c x| ≤ δ)
    (hc_hol : HolderOnWith δ.toNNReal α c (HalfSpace m)) :
    DirichletC2AlphaSpace α (isOpen_sdHalf m) →L[ℝ] HolderSpace α (HalfSpace m) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ holderSpaceOfHolderOnWith hα (pertDiffFun A₀ a b c u)
        (pertDiffFun_bounds hα1 hδ ha_osc ha_hol hb_bdd hb_hol hc_bdd hc_hol u).1
        (pertDiffFun_bounds hα1 hδ ha_osc ha_hol hb_bdd hb_hol hc_bdd hc_hol u).2
      map_add' := fun u₁ u₂ ↦ by
        ext ⟨x, hx⟩
        rw [HolderSpace.add_apply, holderSpaceOfHolderOnWith_apply,
          holderSpaceOfHolderOnWith_apply, holderSpaceOfHolderOnWith_apply]
        have hfun : (u₁ + u₂ : DirichletC2AlphaSpace α (isOpen_sdHalf m)) =ᶠ[𝓝 x]
            (u₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) +
              (u₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
          Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hx) fun y _ ↦ by
            simp only [DirichletC2AlphaSpace.add_apply, Pi.add_apply]
        have h1_ev : fderiv ℝ ((u₁ + u₂ : DirichletC2AlphaSpace α (isOpen_sdHalf m)) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᶠ[𝓝 x]
            fderiv ℝ ((u₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) +
              (u₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) :=
          Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hx) fun y hy ↦ by
            have hy_ev : ((u₁ + u₂ : DirichletC2AlphaSpace α (isOpen_sdHalf m)) :
                EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᶠ[𝓝 y]
                (u₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) +
                  (u₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
              Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hy) fun z _ ↦ by
                simp only [DirichletC2AlphaSpace.add_apply, Pi.add_apply]
            exact hy_ev.fderiv_eq
        have hu1_at : ContDiffAt ℝ 2 (u₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x :=
          u₁.contDiffOn_two.contDiffAt ((isOpen_sdHalf m).mem_nhds hx)
        have hu2_at : ContDiffAt ℝ 2 (u₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x :=
          u₂.contDiffOn_two.contDiffAt ((isOpen_sdHalf m).mem_nhds hx)
        have hd1 : fderiv ℝ ((u₁ + u₂ : DirichletC2AlphaSpace α (isOpen_sdHalf m)) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
            fderiv ℝ (u₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x +
              fderiv ℝ (u₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
          rw [hfun.fderiv_eq, fderiv_add (hu1_at.differentiableAt two_ne_zero)
            (hu2_at.differentiableAt two_ne_zero)]
        have hd2 : fderiv ℝ (fderiv ℝ ((u₁ + u₂ : DirichletC2AlphaSpace α (isOpen_sdHalf m)) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x =
            fderiv ℝ (fderiv ℝ (u₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x +
              fderiv ℝ (fderiv ℝ (u₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x := by
          rw [h1_ev.fderiv_eq]
          ext v₁ v₂
          simpa [iteratedFDeriv_two_apply] using
            congrArg (· ![v₁, v₂]) (iteratedFDeriv_add_apply hu1_at hu2_at)
        simp only [pertDiffFun, hd1, hd2, DirichletC2AlphaSpace.add_apply, add_apply, mul_add,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun r u ↦ by
        ext ⟨x, hx⟩
        rw [RingHom.id_apply, HolderSpace.smul_apply, holderSpaceOfHolderOnWith_apply,
          holderSpaceOfHolderOnWith_apply]
        have hfun : ((r • u : DirichletC2AlphaSpace α (isOpen_sdHalf m)) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᶠ[𝓝 x]
            r • (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
          Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hx) fun y _ ↦ by
            simp only [DirichletC2AlphaSpace.smul_apply, Pi.smul_apply, smul_eq_mul]
        have h1_ev : fderiv ℝ ((r • u : DirichletC2AlphaSpace α (isOpen_sdHalf m)) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᶠ[𝓝 x]
            fderiv ℝ (r • (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) :=
          Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hx) fun y hy ↦ by
            have hy_ev : ((r • u : DirichletC2AlphaSpace α (isOpen_sdHalf m)) :
                EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᶠ[𝓝 y]
                r • (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
              Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hy) fun z _ ↦ by
                simp only [DirichletC2AlphaSpace.smul_apply, Pi.smul_apply, smul_eq_mul]
            exact hy_ev.fderiv_eq
        have hu_at : ContDiffAt ℝ 2 (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x :=
          u.contDiffOn_two.contDiffAt ((isOpen_sdHalf m).mem_nhds hx)
        have hd1 : fderiv ℝ ((r • u : DirichletC2AlphaSpace α (isOpen_sdHalf m)) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
            r • fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
          rw [hfun.fderiv_eq, fderiv_const_smul (hu_at.differentiableAt two_ne_zero)]
        have hd2 : fderiv ℝ (fderiv ℝ ((r • u : DirichletC2AlphaSpace α (isOpen_sdHalf m)) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x =
            r • fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x := by
          have hsmul_ev : fderiv ℝ (r • (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) =ᶠ[𝓝 x]
              r • fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
            Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hx) fun y hy ↦ by
              have hy_at := u.contDiffOn_two.contDiffAt ((isOpen_sdHalf m).mem_nhds hy)
              exact fderiv_const_smul (hy_at.differentiableAt two_ne_zero) r
          rw [h1_ev.fderiv_eq, hsmul_ev.fderiv_eq]
          exact fderiv_const_smul ((hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero) r
        simp only [pertDiffFun, hd1, hd2, DirichletC2AlphaSpace.smul_apply, smul_apply,
          smul_eq_mul, mul_add]
        have hsum : ∑ i, ∑ j, (a x i j - A₀ i j) *
            (r * fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
            r * ∑ i, ∑ j, (a x i j - A₀ i j) *
              fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]
        ring }
    ((3 * (m + 1 : ℝ) ^ 2 + 8) * δ)
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (norm_holderSpaceOfHolderOnWith_le hα _ (by positivity)
        (pertDiffFun_bounds hα1 hδ ha_osc ha_hol hb_bdd hb_hol hc_bdd hc_hol u).1
        (pertDiffFun_bounds hα1 hδ ha_osc ha_hol hb_bdd hb_hol hc_bdd hc_hol u).2).trans ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      linarith)

private theorem pertDiffL_apply (hα : 0 < α) (hα1 : α < 1)
    {A₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha_osc : ∀ x ∈ HalfSpace m, ∀ i j, |a x i j - A₀ i j| ≤ δ)
    (ha_hol : ∀ i j, HolderOnWith δ.toNNReal α (fun x ↦ a x i j) (HalfSpace m))
    (hb_bdd : ∀ x ∈ HalfSpace m, ‖b x‖ ≤ δ)
    (hb_hol : HolderOnWith δ.toNNReal α b (HalfSpace m))
    (hc_bdd : ∀ x ∈ HalfSpace m, |c x| ≤ δ)
    (hc_hol : HolderOnWith δ.toNNReal α c (HalfSpace m))
    (u : DirichletC2AlphaSpace α (isOpen_sdHalf m))
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ HalfSpace m) :
    pertDiffL hα hα1 hδ ha_osc ha_hol hb_bdd hb_hol hc_bdd hc_hol u ⟨x, hx⟩ =
      pertDiffFun A₀ a b c u x := by
  dsimp only [pertDiffL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact holderSpaceOfHolderOnWith_apply hα _ _ _ ⟨x, hx⟩

private theorem norm_pertDiffL_le (hα : 0 < α) (hα1 : α < 1)
    {A₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha_osc : ∀ x ∈ HalfSpace m, ∀ i j, |a x i j - A₀ i j| ≤ δ)
    (ha_hol : ∀ i j, HolderOnWith δ.toNNReal α (fun x ↦ a x i j) (HalfSpace m))
    (hb_bdd : ∀ x ∈ HalfSpace m, ‖b x‖ ≤ δ)
    (hb_hol : HolderOnWith δ.toNNReal α b (HalfSpace m))
    (hc_bdd : ∀ x ∈ HalfSpace m, |c x| ≤ δ)
    (hc_hol : HolderOnWith δ.toNNReal α c (HalfSpace m)) :
    ‖pertDiffL hα hα1 hδ ha_osc ha_hol hb_bdd hb_hol hc_bdd hc_hol‖ ≤
      (3 * (m + 1 : ℝ) ^ 2 + 8) * δ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **Half-space variable-coefficient perturbation, bootstrap, and `C^{2,α}` a priori bound**:
for any ellipticity constants `0 < lam ≤ Lam` and Hölder exponent `0 < α < 1`, there exist
universal constants `δ₀ > 0` and `C_pert > 0` (depending only on `m, α, lam, Lam`) such that for
every variable-coefficient uniformly elliptic operator `nonDivergenceOp a b c` on `HalfSpace m`
with `c ≤ 0` whose coefficients lie within `δ₀` of a constant elliptic matrix `A₀` in `C^{0,α}`,
every bounded classical solution `v ∈ C⁰(closure H) ∩ C²(H)` vanishing on `frontier H` with
`nonDivergenceOp a b c v - v = g ∈ C^{0,α}(H)` coincides on `closure H` with a
`DirichletC2AlphaSpace` element `u` satisfying `‖u‖ ≤ C_pert * ‖g‖`. -/
theorem exists_halfSpace_bootstrap_and_bound (m : ℕ) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ δ₀ C_pert : ℝ, 0 < δ₀ ∧ 0 < C_pert ∧
      ∀ {A₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
        {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        (_hA_lo : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), lam * ‖ξ‖ ^ 2 ≤ A₀.toQuadraticForm' ξ)
        (_hA_hi : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), A₀.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
        (_hEll : UniformlyEllipticOn (HalfSpace m) a lam Lam)
        (_hc_nonpos : ∀ x ∈ HalfSpace m, c x ≤ 0)
        (_ha_osc : ∀ x ∈ HalfSpace m, ∀ i j, |a x i j - A₀ i j| ≤ δ₀)
        (_ha_hol : ∀ i j, HolderOnWith δ₀.toNNReal α (fun x ↦ a x i j) (HalfSpace m))
        (_hb_bdd : ∀ x ∈ HalfSpace m, ‖b x‖ ≤ δ₀)
        (_hb_hol : HolderOnWith δ₀.toNNReal α b (HalfSpace m))
        (_hc_bdd : ∀ x ∈ HalfSpace m, |c x| ≤ δ₀)
        (_hc_hol : HolderOnWith δ₀.toNNReal α c (HalfSpace m))
        (g : HolderSpace α (HalfSpace m) ℝ)
        {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        (_hv_cont : ContinuousOn v (closure (HalfSpace m)))
        (_hv_cd : ContDiffOn ℝ 2 v (HalfSpace m))
        (_hv_bdry : ∀ z ∈ frontier (HalfSpace m), v z = 0)
        (_hv_bdd : Bornology.IsBounded (v '' closure (HalfSpace m)))
        (_hv_pde : ∀ x (hx : x ∈ HalfSpace m),
          nonDivergenceOp a b c v x - v x = g ⟨x, hx⟩),
        ∃ u : DirichletC2AlphaSpace α (isOpen_sdHalf m),
          (∀ x ∈ closure (HalfSpace m), v x = u x) ∧ ‖u‖ ≤ C_pert * ‖g‖ := by
  set C₀ : ℝ := constCoeffResolventConst m hα hα1 lam Lam
  have hC₀ : 0 < C₀ := constCoeffResolventConst_pos m hα hα1 hlam
  set K_op : ℝ := 3 * (m + 1 : ℝ) ^ 2 + 8
  have hK_op : 0 < K_op := by positivity
  set δ₀ : ℝ := 1 / (2 * C₀ * K_op + 1)
  have hδ₀ : 0 < δ₀ := by positivity
  refine ⟨δ₀, 2 * C₀, hδ₀, by positivity, ?_⟩
  intro A₀ a b c hA_lo hA_hi hEll hc_nonpos ha_osc ha_hol hb_bdd hb_hol hc_bdd hc_hol
    g v hv_cont hv_cd hv_bdry hv_bdd hv_pde
  obtain ⟨R₀, hR₀_norm, hR₀_pde⟩ := exists_constCoeffResolventL hα hα1 hlam hA_lo hA_hi
  let D := pertDiffL hα hα1 hδ₀.le ha_osc ha_hol hb_bdd hb_hol hc_bdd hc_hol
  have hD_norm : ‖D‖ ≤ K_op * δ₀ := norm_pertDiffL_le hα hα1 hδ₀.le ha_osc ha_hol
    hb_bdd hb_hol hc_bdd hc_hol
  have hCD : C₀ * (K_op * δ₀) ≤ 1 / 2 := by
    have hden : 0 < 2 * C₀ * K_op + 1 := by positivity
    have hmul : C₀ * (K_op * δ₀) = (C₀ * K_op) / (2 * C₀ * K_op + 1) := by
      simp only [δ₀]; ring
    rw [hmul, div_le_div_iff₀ hden two_pos]
    linarith
  let Φ : DirichletC2AlphaSpace α (isOpen_sdHalf m) →
      DirichletC2AlphaSpace α (isOpen_sdHalf m) := fun u ↦ R₀ (g - D u)
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : Φ u₁ - Φ u₂ = R₀ (D (u₂ - u₁)) := by
      simp only [Φ, ← map_sub, sub_sub_sub_cancel_left]
    rw [hsub]
    calc ‖R₀ (D (u₂ - u₁))‖
        ≤ ‖R₀‖ * ‖D (u₂ - u₁)‖ := R₀.le_opNorm _
      _ ≤ C₀ * (‖D‖ * ‖u₂ - u₁‖) :=
          mul_le_mul hR₀_norm (D.le_opNorm _) (norm_nonneg _) hC₀.le
      _ ≤ C₀ * ((K_op * δ₀) * ‖u₂ - u₁‖) := by gcongr
      _ = (C₀ * (K_op * δ₀)) * ‖u₁ - u₂‖ := by rw [norm_sub_rev]; ring
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖u₁ - u₂‖ := by push_cast; gcongr
  obtain ⟨u, hu_fix, -, -⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
  have hu_eq : u = R₀ (g - D u) := hu_fix.symm
  have hu_norm : ‖u‖ ≤ 2 * C₀ * ‖g‖ := by
    have h1 : ‖u‖ ≤ C₀ * ‖g - D u‖ := by
      nth_rw 1 [hu_eq]
      exact (R₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR₀_norm (norm_nonneg _))
    have h2 : ‖g - D u‖ ≤ ‖g‖ + ‖D u‖ := norm_sub_le _ _
    have h3 : ‖D u‖ ≤ (K_op * δ₀) * ‖u‖ :=
      (D.le_opNorm u).trans (mul_le_mul_of_nonneg_right hD_norm (norm_nonneg u))
    have h4 : C₀ * ‖D u‖ ≤ (1 / 2) * ‖u‖ := by
      calc C₀ * ‖D u‖ ≤ C₀ * ((K_op * δ₀) * ‖u‖) := mul_le_mul_of_nonneg_left h3 hC₀.le
        _ = (C₀ * (K_op * δ₀)) * ‖u‖ := by ring
        _ ≤ (1 / 2) * ‖u‖ := mul_le_mul_of_nonneg_right hCD (norm_nonneg u)
    have h5 : ‖u‖ ≤ C₀ * ‖g‖ + C₀ * ‖D u‖ := by nlinarith
    linarith
  have hu_pde : ∀ x (hx : x ∈ HalfSpace m),
      nonDivergenceOp a b c (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - u x = g ⟨x, hx⟩ := by
    intro x hx
    have h0 := hR₀_pde (g - D u) hx
    rw [← hu_eq, HolderSpace.sub_apply,
      pertDiffL_apply hα hα1 hδ₀.le ha_osc ha_hol hb_bdd hb_hol hc_bdd hc_hol u hx] at h0
    simp only [nonDivergenceOp_apply, pertDiffFun] at h0 ⊢
    have hsum : ∑ i, ∑ j, a x i j *
          fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        ∑ i, ∑ j, A₀ i j *
          fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, ∑ j, (a x i j - A₀ i j) *
          fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hv_eq_u : ∀ x ∈ closure (HalfSpace m), v x = u x := by
    intro x hx
    have hu_bdd : Bornology.IsBounded
        ((u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) '' closure (HalfSpace m)) :=
      isBounded_iff_forall_norm_le.mpr ⟨‖u‖, by
        rintro _ ⟨y, hy, rfl⟩
        rw [Real.norm_eq_abs]
        exact u.abs_le_norm hy⟩
    have hdiff_bdd : Bornology.IsBounded
        ((v - (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) '' closure (HalfSpace m)) := by
      obtain ⟨Mv, hMv⟩ := isBounded_iff_forall_norm_le.mp hv_bdd
      refine isBounded_iff_forall_norm_le.mpr ⟨Mv + ‖u‖, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [Pi.sub_apply, Real.norm_eq_abs]
      have hvy : |v y| ≤ Mv := by
        simpa only [Real.norm_eq_abs] using hMv (v y) ⟨y, hy, rfl⟩
      calc |v y - u y| ≤ |v y| + |u y| := abs_sub _ _
        _ ≤ Mv + ‖u‖ := add_le_add hvy (u.abs_le_norm hy)
    exact eq_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_halfSpace
      (γ := fun y ↦ 1 - c y) (γ₀ := 1) (β := δ₀) (T := (m + 1 : ℝ) * Lam)
      one_pos
      (fun y hy ξ ↦ hEll.quadraticForm_nonneg hy ξ)
      (fun y hy ↦ by simpa [Fintype.card_fin] using hEll.trace_le hy)
      hb_bdd
      (fun y hy ↦ by linarith [hc_nonpos y hy])
      hv_cont u.continuousOn_closure hv_cd u.contDiffOn_two
      (fun z hz ↦ by rw [hv_bdry z hz, u.eq_zero_of_mem_frontier hz])
      hdiff_bdd
      (fun y hy ↦ by
        have hv_y := hv_pde y hy
        have hu_y := hu_pde y hy
        simp only [nonDivergenceOp_apply] at hv_y hu_y
        linarith)
      hx
  exact ⟨u, hv_eq_u, hu_norm⟩

/-- Quantitative `C^{2,α}` consequences of agreeing with a `DirichletC2AlphaSpace` element on
`closure (HalfSpace m)`. -/
theorem halfSpace_bounds_of_eqOn_closure {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {u : DirichletC2AlphaSpace α (isOpen_sdHalf m)}
    (heq : ∀ x ∈ closure (HalfSpace m), v x = u x) :
    (∀ x ∈ closure (HalfSpace m), |v x| ≤ ‖u‖) ∧
      (∀ x ∈ HalfSpace m, ‖fderiv ℝ v x‖ ≤ ‖u‖) ∧
      (∀ x ∈ HalfSpace m, ‖iteratedFDeriv ℝ 2 v x‖ ≤ ‖u‖) ∧
      HolderOnWith ‖u‖₊ α (iteratedFDeriv ℝ 2 v) (HalfSpace m) := by
  have hv_ev : ∀ x ∈ HalfSpace m, v =ᶠ[𝓝 x] (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
    fun x hx ↦ Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hx)
      fun y hy ↦ heq y (subset_closure hy)
  have hv_d1 : ∀ x ∈ HalfSpace m,
      fderiv ℝ v x = fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x :=
    fun x hx ↦ (hv_ev x hx).fderiv_eq
  have hv_d2 : ∀ x ∈ HalfSpace m,
      iteratedFDeriv ℝ 2 v x =
        iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := fun x hx ↦ by
    have h1 : fderiv ℝ v =ᶠ[𝓝 x] fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
      Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hx) hv_d1
    apply (continuousMultilinearCurryFin2 ℝ _ ℝ).injective
    rw [continuousMultilinearCurryFin2_iteratedFDeriv_two,
      continuousMultilinearCurryFin2_iteratedFDeriv_two]
    exact h1.fderiv_eq
  refine ⟨fun x hx ↦ by rw [heq x hx]; exact u.abs_le_norm hx,
    fun x hx ↦ by rw [hv_d1 x hx]; exact u.norm_fderiv_le_norm hx,
    fun x hx ↦ by rw [hv_d2 x hx]; exact u.norm_iteratedFDeriv_two_le_norm hx,
    fun x hx y hy ↦ by
      rw [hv_d2 x hx, hv_d2 y hy]
      exact (u.holderOnWith_iteratedFDeriv_two.mono_const
        (by exact_mod_cast u.norm_hess_le)) x hx y hy⟩

end Perturbation

end TauCeti.PDE
