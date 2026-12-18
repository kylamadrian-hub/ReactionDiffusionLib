module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.ProdHalfSpace

/-!
# Geometric Outward Unit Normal Identification for Smooth Neumann Domains

This module identifies the abstract outward unit normal `D.outwardNormal` carried by any smooth
$C^{2,\theta}$ Neumann domain `IsSmoothNeumannDomain θ D` with the geometric outward unit normal of
every local `BoundaryGraphChart` matching `D.interiorSet`, via a local graph-sheared divergence
identity built on `TauCeti.integral_prod_fderiv_normal` and `TauCeti.integral_prod_fderiv_tangent`.

## Main declarations

* `MeasureTheory.BoundaryGraphChart.graphPoint`, `MeasureTheory.BoundaryGraphChart.height`,
  `MeasureTheory.BoundaryGraphChart.inwardNormal`,
  `MeasureTheory.BoundaryGraphChart.unitOutwardNormal`: graph parameterization, signed height
  function, inward graph normal, and outward unit normal of a `BoundaryGraphChart`.
* `MeasureTheory.BoundaryGraphChart.gradient_height_eq`: exact identity
  `gradient C.height x = C.inwardNormal (tangentialCoord (C.toCoord x))`.
* `MeasureTheory.BoundaryGraphChart.integral_fderivDivergence_eq`: local graph divergence identity
  for compactly supported $C^1$ vector fields supported inside `ball C.center r₀`.
* `TauCeti.PDE.IsSmoothNeumannDomain.outwardNormal_eq_unitOutwardNormal`: pointwise equality
  `D.outwardNormal x = C.unitOutwardNormal (tangentialCoord (C.toCoord x))` on
  `ball C.center r₀ ∩ D.boundarySet`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

namespace MeasureTheory

section BoundaryGraphGeometry

variable {n : ℕ}

/-- Point on the graph of `C` above tangential coordinate `y'`, mapped into ambient space. -/
def BoundaryGraphChart.graphPoint (C : BoundaryGraphChart n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) : EuclideanSpace ℝ (Fin n) :=
  C.fromCoord (@euclideanSplitJoin n y' (C.profile y'))

/-- Definitional unfolding of `BoundaryGraphChart.graphPoint`. -/
@[simp, grind =] theorem BoundaryGraphChart.graphPoint_apply (C : BoundaryGraphChart n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    C.graphPoint y' = C.fromCoord (@euclideanSplitJoin n y' (C.profile y')) := by rfl

/-- Local signed height $t_C(x) = y_n - \psi(y')$ above the graph of `C` in chart coordinates. -/
def BoundaryGraphChart.height (C : BoundaryGraphChart n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x))

/-- Definitional unfolding of `BoundaryGraphChart.height`. -/
@[simp, grind =] theorem BoundaryGraphChart.height_apply (C : BoundaryGraphChart n)
    (x : EuclideanSpace ℝ (Fin n)) :
    C.height x = verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)) := by rfl

/-- Unnormalized inward normal $Q^{-1}(-\nabla \psi(y'), 1)$ of a boundary graph chart `C`. -/
def BoundaryGraphChart.inwardNormal (C : BoundaryGraphChart n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) : EuclideanSpace ℝ (Fin n) :=
  C.rotation.symm (@euclideanSplitJoin n (-gradient C.profile y') 1)

/-- Definitional unfolding of `BoundaryGraphChart.inwardNormal`. -/
@[simp, grind =] theorem BoundaryGraphChart.inwardNormal_apply (C : BoundaryGraphChart n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    C.inwardNormal y' = C.rotation.symm (@euclideanSplitJoin n (-gradient C.profile y') 1) := by
  rfl

/-- Geometric outward unit normal $-\|N_C(y')\|^{-1} N_C(y')$ of a boundary graph chart `C`. -/
def BoundaryGraphChart.unitOutwardNormal (C : BoundaryGraphChart n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) : EuclideanSpace ℝ (Fin n) :=
  -(‖C.inwardNormal y'‖⁻¹ • C.inwardNormal y')

/-- Definitional unfolding of `BoundaryGraphChart.unitOutwardNormal`. -/
@[simp, grind =] theorem BoundaryGraphChart.unitOutwardNormal_apply (C : BoundaryGraphChart n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    C.unitOutwardNormal y' = -(‖C.inwardNormal y'‖⁻¹ • C.inwardNormal y') := by rfl

/-- Squared norm identity $\|N_C(y')\|^2 = 1 + \|\nabla \psi(y')\|^2$ when $n > 0$. -/
theorem BoundaryGraphChart.norm_sq_inwardNormal (C : BoundaryGraphChart n) (hn : 0 < n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖C.inwardNormal y'‖ ^ 2 = 1 + ‖gradient C.profile y'‖ ^ 2 := by
  rw [BoundaryGraphChart.inwardNormal_apply, C.rotation.symm.norm_map,
    norm_sq_euclideanSplitJoin hn, norm_neg]
  ring

/-- Lower bound $1 \le \|N_C(y')\|$ for the inward graph normal when $n > 0$. -/
theorem BoundaryGraphChart.one_le_norm_inwardNormal (C : BoundaryGraphChart n) (hn : 0 < n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    1 ≤ ‖C.inwardNormal y'‖ := by
  have hsq := C.norm_sq_inwardNormal hn y'
  nlinarith [norm_nonneg (C.inwardNormal y'), sq_nonneg ‖gradient C.profile y'‖]

/-- Positivity $0 < \|N_C(y')\|$ for the inward graph normal when $n > 0$. -/
theorem BoundaryGraphChart.norm_inwardNormal_pos (C : BoundaryGraphChart n) (hn : 0 < n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    0 < ‖C.inwardNormal y'‖ :=
  lt_of_lt_of_le zero_lt_one (C.one_le_norm_inwardNormal hn y')

/-- The geometric outward normal has unit Euclidean norm when $n > 0$. -/
theorem BoundaryGraphChart.norm_unitOutwardNormal (C : BoundaryGraphChart n) (hn : 0 < n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖C.unitOutwardNormal y'‖ = 1 := by
  have hpos := C.norm_inwardNormal_pos hn y'
  rw [BoundaryGraphChart.unitOutwardNormal_apply, norm_neg, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Pairing between inward normal and outward unit normal:
$\langle N_C(y'), \nu_C(y') \rangle = -\|N_C(y')\|$. -/
theorem BoundaryGraphChart.inner_inwardNormal_unitOutwardNormal (C : BoundaryGraphChart n)
    (hn : 0 < n) (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    ⟪C.inwardNormal y', C.unitOutwardNormal y'⟫_ℝ = -‖C.inwardNormal y'‖ := by
  have hpos := C.norm_inwardNormal_pos hn y'
  rw [BoundaryGraphChart.unitOutwardNormal_apply, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hpos.ne']

/-- The unnormalized outward normal equals $\|N_C(y')\| \cdot \nu_C(y')$. -/
theorem BoundaryGraphChart.neg_inwardNormal_eq_smul_unitOutwardNormal (C : BoundaryGraphChart n)
    (hn : 0 < n) (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    -C.inwardNormal y' = ‖C.inwardNormal y'‖ • C.unitOutwardNormal y' := by
  have hpos := C.norm_inwardNormal_pos hn y'
  rw [BoundaryGraphChart.unitOutwardNormal_apply, smul_neg, smul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul]

/-- Continuous linear map form of `tangentialCoord`. -/
private def tangentialCoordCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := @tangentialCoord n
      map_add' := tangentialCoord_add
      map_smul' := fun r x ↦ by ext i; simp }

/-- Continuous linear map form of `verticalCoord`. -/
private def verticalCoordCLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := @verticalCoord n
      map_add' := verticalCoord_add
      map_smul' := fun r x ↦ by by_cases hn : 0 < n <;> simp [verticalCoord_def, hn] }

private lemma inner_euclideanSplitJoin (hn : 0 < n)
    (a' b' : EuclideanSpace ℝ (Fin (n - 1))) (a_n b_n : ℝ) :
    ⟪@euclideanSplitJoin n a' a_n, @euclideanSplitJoin n b' b_n⟫_ℝ =
      ⟪a', b'⟫_ℝ + a_n * b_n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [Nat.add_sub_cancel, euclideanSplitJoin_apply, Fin.val_castSucc, Fin.is_lt,
      ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false, RCLike.inner_apply,
      conj_trivial]
    rw [mul_comm b_n a_n]; rfl

/-- The gradient of `C.height` at any point $x \in \mathbb{R}^n$ equals `C.inwardNormal` evaluated
at the tangential chart coordinate of $x$. -/
theorem BoundaryGraphChart.gradient_height_eq (C : BoundaryGraphChart n) (hn : 0 < n)
    (hprof : ContDiff ℝ 1 C.profile) (x : EuclideanSpace ℝ (Fin n)) :
    gradient C.height x = C.inwardNormal (tangentialCoord (C.toCoord x)) := by
  have hto : HasFDerivAt C.toCoord C.rotation.toContinuousLinearMap x := by
    have heq : C.toCoord =
        fun y ↦ C.rotation.toContinuousLinearMap y - C.rotation C.center := by
      funext y; rw [BoundaryGraphChart.toCoord_apply, map_sub]; rfl
    rw [heq]
    exact C.rotation.toContinuousLinearMap.hasFDerivAt.sub_const (C.rotation C.center)
  have hvert : HasFDerivAt (fun y ↦ verticalCoord (C.toCoord y))
      ((verticalCoordCLM n).comp C.rotation.toContinuousLinearMap) x :=
    (verticalCoordCLM n).hasFDerivAt.comp x hto
  have htan : HasFDerivAt (fun y ↦ tangentialCoord (C.toCoord y))
      ((tangentialCoordCLM n).comp C.rotation.toContinuousLinearMap) x :=
    (tangentialCoordCLM n).hasFDerivAt.comp x hto
  have hcomp : HasFDerivAt (fun y ↦ C.profile (tangentialCoord (C.toCoord y)))
      ((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp
        ((tangentialCoordCLM n).comp C.rotation.toContinuousLinearMap)) x :=
    (hprof.differentiable one_ne_zero _).hasFDerivAt.comp x htan
  have hdiff : HasFDerivAt C.height
      (((verticalCoordCLM n).comp C.rotation.toContinuousLinearMap) -
        (fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp
          ((tangentialCoordCLM n).comp C.rotation.toContinuousLinearMap)) x :=
    hvert.sub hcomp
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hdiff.fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, tangentialCoordCLM, verticalCoordCLM,
    LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← inner_gradient_left, BoundaryGraphChart.inwardNormal_apply,
    ← C.rotation.inner_map_map, C.rotation.apply_symm_apply]
  have hsplit := (euclideanSplitJoin_tangentialCoord_verticalCoord (C.rotation v)).symm
  conv_rhs => rw [hsplit]
  rw [inner_euclideanSplitJoin hn, inner_neg_left, one_mul]
  ring

/-- Orthogonal conjugation preserves coordinate divergence on $\mathbb{R}^n$. -/
private lemma fderivDivergence_conj_linearIsometryEquiv
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n))
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F)
    (y : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun w ↦ Q (F (z + Q.symm w))) y = fderivDivergence F (z + Q.symm y) := by
  let x := z + Q.symm y
  have hFx : DifferentiableAt ℝ F x := hF.differentiable one_ne_zero x
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ F x
  have hconj_fd : HasFDerivAt (fun w ↦ Q (F (z + Q.symm w)))
      (Q.toContinuousLinearMap.comp (A.comp Q.symm.toContinuousLinearMap)) y := by
    have haff : HasFDerivAt (fun w ↦ z + Q.symm w) Q.symm.toContinuousLinearMap y :=
      Q.symm.toContinuousLinearMap.hasFDerivAt.const_add z
    exact Q.toContinuousLinearMap.hasFDerivAt.comp y (hFx.hasFDerivAt.comp y haff)
  have hdiv_lhs : fderivDivergence (fun w ↦ Q (F (z + Q.symm w))) y =
      ∑ i : Fin n, ⟪Q.symm (EuclideanSpace.single i 1),
        A (Q.symm (EuclideanSpace.single i 1))⟫_ℝ := by
    rw [fderivDivergence_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hpi : HasFDerivAt (fun w ↦ Q (F (z + Q.symm w)) i)
        (pi.comp (Q.toContinuousLinearMap.comp (A.comp Q.symm.toContinuousLinearMap))) y :=
      pi.hasFDerivAt.comp y hconj_fd
    rw [hpi.fderiv]
    simp only [ContinuousLinearMap.comp_apply, pi, PiLp.proj_apply,
      LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    have hsing : ⟪EuclideanSpace.single i (1 : ℝ),
        Q (A (Q.symm (EuclideanSpace.single i 1)))⟫_ℝ =
        (Q (A (Q.symm (EuclideanSpace.single i 1)))).ofLp i := by
      simp [EuclideanSpace.inner_single_left]
    rw [← hsing, ← Q.symm.inner_map_map, Q.symm_apply_apply]
  have hdiv_rhs : fderivDivergence F x =
      ∑ j : Fin n, ⟪EuclideanSpace.single j 1, A (EuclideanSpace.single j 1)⟫_ℝ := by
    rw [fderivDivergence_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hpj : HasFDerivAt (fun w ↦ F w j) (pj.comp A) x := pj.hasFDerivAt.comp x hFx.hasFDerivAt
    rw [hpj.fderiv]
    simp only [ContinuousLinearMap.comp_apply, pj, PiLp.proj_apply]
    simp [EuclideanSpace.inner_single_left]
  rw [hdiv_lhs, hdiv_rhs]
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).map Q.symm
  have hb_apply : ∀ i : Fin n, b i = Q.symm (EuclideanSpace.single i 1) := fun i ↦ by
    simp [b, EuclideanSpace.basisFun_apply]
  let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  have he_apply : ∀ j : Fin n, e j = EuclideanSpace.single j 1 := fun j ↦ by
    simp [e, EuclideanSpace.basisFun_apply]
  simp_rw [← hb_apply, ← he_apply]
  have hexpand : ∀ i : Fin n,
      ⟪b i, A (b i)⟫_ℝ =
        ∑ j : Fin n, ∑ k : Fin n,
          ⟪b i, e j⟫_ℝ * ⟪b i, e k⟫_ℝ * ⟪e j, A (e k)⟫_ℝ := by
    intro i
    have hbi : b i = ∑ j : Fin n, ⟪e j, b i⟫_ℝ • e j := (e.sum_repr' (b i)).symm
    conv_lhs => rw [hbi]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, real_inner_smul_right, real_inner_comm (e j) (b i),
      real_inner_comm (e k) (b i)]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner_jk : ∀ k : Fin n,
      ∑ i : Fin n, ⟪b i, e j⟫_ℝ * ⟪b i, e k⟫_ℝ * ⟪e j, A (e k)⟫_ℝ =
        (if j = k then 1 else 0) * ⟪e j, A (e k)⟫_ℝ := by
    intro k
    rw [← Finset.sum_mul]
    congr 1
    have hsum : ∑ i : Fin n, ⟪b i, e j⟫_ℝ * ⟪b i, e k⟫_ℝ = ⟪e j, e k⟫_ℝ := by
      have hrepr : e j = ∑ i : Fin n, ⟪b i, e j⟫_ℝ • b i := (b.sum_repr' (e j)).symm
      conv_rhs => rw [hrepr]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
    rw [hsum, orthonormal_iff_ite.mp e.orthonormal j k]
  simp_rw [hinner_jk]
  simp

/-- Linear isometry equivalence between `WithLp 2 (ℝ × ℝ^{n-1})` and `ℝ^n` via
vertical/tangential splitting when $n > 0$. -/
private def splitProdLIE (hn : 0 < n) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toLinearEquiv := LinearEquiv.ofLinearMap
      { toFun := fun p ↦ @euclideanSplitJoin n (WithLp.ofLp p).2 (WithLp.ofLp p).1
        map_add' := fun p q ↦ by
          ext i
          rw [PiLp.add_apply, euclideanSplitJoin_apply, euclideanSplitJoin_apply,
            euclideanSplitJoin_apply]
          split_ifs <;> simp
        map_smul' := fun r p ↦ by
          ext i
          rw [PiLp.smul_apply, euclideanSplitJoin_apply, euclideanSplitJoin_apply, smul_eq_mul]
          split_ifs <;> simp }
      { toFun := fun y ↦ WithLp.toLp 2 (verticalCoord y, tangentialCoord y)
        map_add' := fun x y ↦ by
          apply WithLp.ofLp_injective; ext <;> simp
        map_smul' := fun r x ↦ by
          apply WithLp.ofLp_injective
          ext
          · simp [hn]
          · simp }
      (by
        ext y i
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          euclideanSplitJoin_tangentialCoord_verticalCoord])
      (by
        apply LinearMap.ext; intro p; apply WithLp.ofLp_injective
        ext
        · simp [hn]
        · simp)
    norm_map' := fun p ↦ by
      change ‖@euclideanSplitJoin n (WithLp.ofLp p).2 (WithLp.ofLp p).1‖ = ‖p‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclideanSplitJoin hn,
        WithLp.prod_norm_sq_eq_of_L2]
      simp [add_comm] }

private lemma shear_div_identity (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F)
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (s : ℝ) (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    let E' := EuclideanSpace ℝ (Fin (n - 1))
    let p : WithLp 2 (ℝ × E') := WithLp.toLp 2 (s, y')
    let Φ : WithLp 2 (ℝ × E') → EuclideanSpace ℝ (Fin n) :=
      fun q ↦ @euclideanSplitJoin n (WithLp.ofLp q).2 ((WithLp.ofLp q).1 + ψ (WithLp.ofLp q).2)
    let Gvert : WithLp 2 (ℝ × E') → ℝ :=
      fun q ↦ verticalCoord (F (Φ q)) -
        ∑ i : Fin (n - 1), F (Φ q) ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ *
          gradient ψ (WithLp.ofLp q).2 i
    let Gtan : Fin (n - 1) → WithLp 2 (ℝ × E') → ℝ :=
      fun i q ↦ F (Φ q) ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
    fderivDivergence F (Φ p) =
      fderiv ℝ Gvert p (WithLp.toLp 2 (1, (0 : E'))) +
        ∑ i : Fin (n - 1),
          fderiv ℝ (Gtan i) p (WithLp.toLp 2 (0, EuclideanSpace.single i 1)) := by
  intro E' p Φ Gvert Gtan
  let toProd : WithLp 2 (ℝ × E') ≃L[ℝ] (ℝ × E') :=
    WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E'
  have hΦ_c1 : ContDiff ℝ 1 Φ := by
    have h1 : ContDiff ℝ 1 (fun q : WithLp 2 (ℝ × E') ↦ (toProd q).1 + ψ (toProd q).2) :=
      (contDiff_fst.comp toProd.contDiff).add
        ((hψ.of_le (by norm_num)).comp (contDiff_snd.comp toProd.contDiff))
    have h2 : ContDiff ℝ 1 (fun q : WithLp 2 (ℝ × E') ↦ (toProd q).2) :=
      contDiff_snd.comp toProd.contDiff
    have hΦ_eq : Φ = (splitProdLIE hn).toContinuousLinearEquiv ∘ toProd.symm ∘
        fun q ↦ ((toProd q).1 + ψ (toProd q).2, (toProd q).2) := by
      funext q; rfl
    rw [hΦ_eq]
    exact (splitProdLIE hn).toContinuousLinearEquiv.contDiff.comp
      (toProd.symm.contDiff.comp (h1.prodMk h2))
  have hΦ_diff : DifferentiableAt ℝ Φ p := hΦ_c1.differentiable one_ne_zero p
  have hψ_diff : DifferentiableAt ℝ ψ y' :=
    (hψ.of_le (by norm_num)).differentiable one_ne_zero y'
  have harg_s : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 (τ, y'))
      (WithLp.toLp 2 (1, (0 : E'))) s := by
    have heq : (fun τ : ℝ ↦ WithLp.toLp 2 (τ, y')) =
        fun τ ↦ WithLp.toLp 2 ((0 : ℝ), y') + τ • WithLp.toLp 2 ((1 : ℝ), (0 : E')) := by
      funext τ; apply WithLp.ofLp_injective; ext <;> simp
    rw [heq]
    exact (((hasDerivAt_id s).smul_const _).const_add _).congr_deriv (one_smul _ _)
  have hΦ_dir_s : fderiv ℝ Φ p (WithLp.toLp 2 (1, (0 : E'))) =
      EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1 := by
    have hd1 : HasDerivAt (fun τ : ℝ ↦ Φ (WithLp.toLp 2 (τ, y')))
        (fderiv ℝ Φ p (WithLp.toLp 2 (1, (0 : E')))) s := by
      simpa only [Function.comp_def] using hΦ_diff.hasFDerivAt.comp_hasDerivAt s harg_s
    have hd2 : HasDerivAt (fun τ : ℝ ↦ Φ (WithLp.toLp 2 (τ, y')))
        (EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1) s := by
      have heq : (fun τ : ℝ ↦ Φ (WithLp.toLp 2 (τ, y'))) =
          fun τ ↦ @euclideanSplitJoin n y' (ψ y') +
            τ • EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1 := by
        funext τ; ext j
        simp only [Φ, euclideanSplitJoin_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
        split_ifs with h1 h2 h2
        · exfalso; have := congrArg Fin.val h2; dsimp at this; omega
        · ring
        · ring
        · exfalso; apply h2; ext; dsimp; have := j.isLt; omega
      rw [heq]
      exact (((hasDerivAt_id s).smul_const _).const_add _).congr_deriv (one_smul _ _)
    exact hd1.unique hd2
  have hΦ_dir_tan : ∀ i : Fin (n - 1),
      fderiv ℝ Φ p (WithLp.toLp 2 (0, EuclideanSpace.single i 1)) =
        EuclideanSpace.single ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ 1 +
          gradient ψ y' i • EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1 := by
    intro i
    let ei : E' := EuclideanSpace.single i 1
    let ei_n : EuclideanSpace ℝ (Fin n) :=
      EuclideanSpace.single ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ 1
    let en : EuclideanSpace ℝ (Fin n) :=
      EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1
    have hd1 : HasDerivAt (fun τ : ℝ ↦ Φ (WithLp.toLp 2 (s, y' + τ • ei)))
        (fderiv ℝ Φ p (WithLp.toLp 2 (0, ei))) 0 := by
      have harg : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 (s, y' + τ • ei))
          (WithLp.toLp 2 (0, ei)) 0 := by
        have heq : (fun τ : ℝ ↦ WithLp.toLp 2 (s, y' + τ • ei)) =
            fun τ ↦ p + τ • WithLp.toLp 2 ((0 : ℝ), ei) := by
          funext τ; apply WithLp.ofLp_injective; ext <;> simp [p]
        rw [heq]
        exact (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (one_smul _ _)
      have h0 : WithLp.toLp 2 (s, y' + (0 : ℝ) • ei) = p := by simp [p]
      rw [← h0] at hΦ_diff
      exact (hΦ_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) harg).congr_deriv (by rw [h0])
    have hd2 : HasDerivAt (fun τ : ℝ ↦ Φ (WithLp.toLp 2 (s, y' + τ • ei)))
        (ei_n + gradient ψ y' i • en) 0 := by
      have heq : (fun τ : ℝ ↦ Φ (WithLp.toLp 2 (s, y' + τ • ei))) =
          fun τ ↦ @euclideanSplitJoin n y' s + τ • ei_n + ψ (y' + τ • ei) • en := by
        funext τ; ext j
        simp only [Φ, euclideanSplitJoin_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, ei, ei_n, en, EuclideanSpace.single, PiLp.single_apply]
        split_ifs with h1 h2 h3 h3 h2 h3 h3
        · exfalso; have := congrArg Fin.val h3; dsimp at this; omega
        · have hj : (⟨j.1, h1⟩ : Fin (n - 1)) = i :=
            Fin.ext (by simpa using congrArg Fin.val h2)
          rw [hj, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            PiLp.ofLp_single, Pi.single_eq_same, mul_one]; ring
        · exfalso; have := congrArg Fin.val h3; dsimp at this; omega
        · have hj : (⟨j.1, h1⟩ : Fin (n - 1)) ≠ i :=
            fun h ↦ h2 (Fin.ext (by simpa using congrArg Fin.val h))
          rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            PiLp.ofLp_single, Pi.single_eq_of_ne hj, mul_zero, add_zero]; ring
        · exfalso; have := congrArg Fin.val h2; dsimp at this; omega
        · exfalso; have := congrArg Fin.val h2; dsimp at this; omega
        · ring
        · exfalso; apply h3; ext; dsimp; have := j.isLt; omega
      rw [heq]
      have hψ_line : HasDerivAt (fun τ : ℝ ↦ ψ (y' + τ • ei)) (gradient ψ y' i) 0 := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ y' + τ • ei) ei 0 :=
          (((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add y').congr_deriv (one_smul _ _)
        have h0 : y' + (0 : ℝ) • ei = y' := by simp
        rw [← h0] at hψ_diff
        have hcomp := hψ_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
        rw [h0] at hcomp
        exact hcomp.congr_deriv (by rw [TauCeti.PDE.gradient_apply_eq_fderiv])
      have hlin_n : HasDerivAt (fun τ : ℝ ↦ @euclideanSplitJoin n y' s + τ • ei_n) ei_n 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const ei_n).const_add _).congr_deriv (one_smul _ _)
      exact hlin_n.fun_add (hψ_line.smul_const en)
    exact hd1.unique hd2
  have hF_diff : ∀ j : Fin n, DifferentiableAt ℝ (fun x ↦ F x j) (Φ p) := fun j ↦
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hF)
      |>.differentiable one_ne_zero (Φ p)
  have htan_deriv : ∀ i : Fin (n - 1),
      fderiv ℝ (Gtan i) p (WithLp.toLp 2 (0, EuclideanSpace.single i 1)) =
        fderiv ℝ (fun x ↦ F x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) (Φ p)
          (EuclideanSpace.single ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ 1) +
        gradient ψ y' i *
          fderiv ℝ (fun x ↦ F x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) (Φ p)
            (EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1) := by
    intro i
    have hcomp := (hF_diff ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩).hasFDerivAt.comp p
      hΦ_diff.hasFDerivAt
    have hGtan_eq : Gtan i =
        (fun x ↦ F x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) ∘ Φ := rfl
    rw [hGtan_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply, hΦ_dir_tan i, map_add, map_smul,
      smul_eq_mul]
  have hvert_deriv : fderiv ℝ Gvert p (WithLp.toLp 2 (1, (0 : E'))) =
      fderiv ℝ (fun x ↦ F x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (Φ p)
        (EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1) -
      ∑ i : Fin (n - 1),
        fderiv ℝ (fun x ↦ F x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) (Φ p)
          (EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1) * gradient ψ y' i := by
    have hGvert_line : (fun τ : ℝ ↦ Gvert (WithLp.toLp 2 (τ, y'))) =
        fun τ ↦ F (Φ (WithLp.toLp 2 (τ, y'))) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ -
          ∑ i : Fin (n - 1),
            F (Φ (WithLp.toLp 2 (τ, y'))) ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ *
              gradient ψ y' i := by
      funext τ; simp [Gvert, verticalCoord_apply_of_pos hn]
    have hGvert_diff : DifferentiableAt ℝ Gvert p := by
      have hv_d : DifferentiableAt ℝ (fun q ↦ verticalCoord (F (Φ q))) p :=
        ((verticalCoordCLM n).hasFDerivAt.comp p
          ((hF.differentiable one_ne_zero (Φ p)).hasFDerivAt.comp p
            hΦ_diff.hasFDerivAt)).differentiableAt
      have hgrad_c1 : ContDiff ℝ 1 (gradient ψ) := TauCeti.PDE.contDiff_gradient (k := 1) hψ
      have hsum_d : DifferentiableAt ℝ (fun q ↦ ∑ i : Fin (n - 1),
          F (Φ q) ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ *
            gradient ψ (WithLp.ofLp q).2 i) p := by
        refine DifferentiableAt.fun_sum fun i _ ↦ ?_
        have h1 : DifferentiableAt ℝ
            (fun q ↦ F (Φ q) ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) p :=
          ((hF_diff _).hasFDerivAt.comp p hΦ_diff.hasFDerivAt).differentiableAt
        have h2 : DifferentiableAt ℝ (fun q : WithLp 2 (ℝ × E') ↦
            gradient ψ (WithLp.ofLp q).2 i) p :=
          ((EuclideanSpace.proj i : E' →L[ℝ] ℝ).contDiff.comp
            (hgrad_c1.comp (contDiff_snd.comp toProd.contDiff))).differentiable one_ne_zero p
        exact h1.mul h2
      exact hv_d.sub hsum_d
    have hd1 : HasDerivAt (fun τ : ℝ ↦ Gvert (WithLp.toLp 2 (τ, y')))
        (fderiv ℝ Gvert p (WithLp.toLp 2 (1, (0 : E')))) s := by
      simpa only [Function.comp_def] using hGvert_diff.hasFDerivAt.comp_hasDerivAt s harg_s
    have hΦ_line_deriv : HasDerivAt (fun τ : ℝ ↦ Φ (WithLp.toLp 2 (τ, y')))
        (EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1) s := by
      rw [← hΦ_dir_s]
      exact hΦ_diff.hasFDerivAt.comp_hasDerivAt s harg_s
    have hd2 : HasDerivAt (fun τ : ℝ ↦ Gvert (WithLp.toLp 2 (τ, y')))
        (fderiv ℝ (fun x ↦ F x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (Φ p)
          (EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1) -
        ∑ i : Fin (n - 1),
          fderiv ℝ (fun x ↦ F x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) (Φ p)
            (EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1) *
              gradient ψ y' i) s := by
      rw [hGvert_line]
      have hterm1 := (hF_diff ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).hasFDerivAt.comp_hasDerivAt s
        hΦ_line_deriv
      have hterm2 : HasDerivAt (fun τ : ℝ ↦ ∑ i : Fin (n - 1),
          F (Φ (WithLp.toLp 2 (τ, y'))) ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ *
            gradient ψ y' i)
          (∑ i : Fin (n - 1),
            fderiv ℝ (fun x ↦ F x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) (Φ p)
              (EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1) *
                gradient ψ y' i) s :=
        HasDerivAt.fun_sum fun i _ ↦
          ((hF_diff _).hasFDerivAt.comp_hasDerivAt s hΦ_line_deriv).mul_const _
      exact hterm1.sub hterm2
    exact hd1.unique hd2
  rw [hvert_deriv]
  simp_rw [htan_deriv, Finset.sum_add_distrib]
  rw [fderivDivergence_apply]
  cases n with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    simp only [Nat.add_sub_cancel]
    have hcast : ∀ i : Fin m,
        (⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le (m + 1) 1)⟩ : Fin (m + 1)) = i.castSucc :=
      fun _ ↦ rfl
    have hlast : (⟨m, Nat.sub_lt hn zero_lt_one⟩ : Fin (m + 1)) = Fin.last m := rfl
    simp_rw [hcast, hlast]
    have hcomm : ∀ i : Fin m,
        gradient ψ y' i *
          fderiv ℝ (fun x ↦ F x i.castSucc) (Φ p) (EuclideanSpace.single (Fin.last m) 1) =
        fderiv ℝ (fun x ↦ F x i.castSucc) (Φ p) (EuclideanSpace.single (Fin.last m) 1) *
          gradient ψ y' i := fun _ ↦ mul_comm _ _
    simp_rw [hcomm]
    rw [sub_add_eq_add_sub, ← add_assoc, add_sub_cancel_right, add_comm]; rfl

private lemma continuous_fderivDivergence_of_c1
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F) :
    Continuous (fderivDivergence F) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hF).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Local graph divergence identity: for any $C^1$ vector field $F$ compactly supported inside
`ball C.center r₀`, the integral of $\mathrm{div}\,F$ over an open domain $\Omega$ matching `C`
equals the graph integral against `-C.inwardNormal`. -/
theorem BoundaryGraphChart.integral_fderivDivergence_eq (C : BoundaryGraphChart n)
    {r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hr₀ : 0 < r₀)
    (hM : 0 ≤ M) (hΩ : IsOpen Ω) (hprof : ContDiff ℝ 2 C.profile)
    (hmatch : C.MatchesCylinder r₀ M Ω)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hFsupp : tsupport F ⊆ ball C.center r₀) :
    ∫ x in Ω, fderivDivergence F x =
      ∫ y' : EuclideanSpace ℝ (Fin (n - 1)),
        ⟪F (C.graphPoint y'), -C.inwardNormal y'⟫_ℝ := by
  let E' := EuclideanSpace ℝ (Fin (n - 1))
  let Ftilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ C.rotation (F (C.fromCoord y))
  have hfrom_eq : C.fromCoord = (fun x ↦ C.center + x) ∘ C.rotation.symm := by
    funext y; exact C.fromCoord_apply y
  have hfrom_cont : Continuous C.fromCoord := by
    rw [BoundaryGraphChart.fromCoord_def]
    exact continuous_const.add C.rotation.symm.continuous
  have hFtilde_c1 : ContDiff ℝ 1 Ftilde := by
    have hfrom : ContDiff ℝ 1 C.fromCoord := by
      rw [BoundaryGraphChart.fromCoord_def]
      exact contDiff_const.add C.rotation.symm.toContinuousLinearEquiv.contDiff
    exact C.rotation.toContinuousLinearEquiv.contDiff.comp (hF.comp hfrom)
  have hFtilde_supp : tsupport Ftilde ⊆ ball 0 r₀ := by
    intro y hy
    have hmem : C.fromCoord y ∈ tsupport F := by
      have hsub : tsupport Ftilde ⊆ C.fromCoord ⁻¹' tsupport F := by
        refine closure_minimal ?_ ((isClosed_tsupport F).preimage hfrom_cont)
        intro w hw
        exact subset_tsupport F fun h0 ↦ hw (by simp [Ftilde, h0])
      exact hsub hy
    have hball := hFsupp hmem
    rw [mem_ball, dist_eq_norm, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
      C.rotation.symm.norm_map] at hball
    simpa [mem_ball, dist_zero_right] using hball
  have hdiv_zero_out : ∀ y, y ∉ ball 0 r₀ → fderivDivergence Ftilde y = 0 := fun y hy ↦ by
    have hnot : y ∉ tsupport Ftilde := fun h ↦ hy (hFtilde_supp h)
    have h0 : Ftilde =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    rw [fderivDivergence_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : (fun w ↦ Ftilde w j) =ᶠ[𝓝 y] 0 := h0.mono fun w hw ↦ by simp [hw]
    rw [hj.fderiv_eq]; simp
  have hdiv_cs : HasCompactSupport (fderivDivergence Ftilde) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
      fun y hy ↦ by
        by_contra hout
        exact hy (hdiv_zero_out y fun hb ↦ hout (ball_subset_closedBall hb))
  have hdiv_int : Integrable (fderivDivergence Ftilde) :=
    (continuous_fderivDivergence_of_c1 hFtilde_c1).integrable_of_hasCompactSupport hdiv_cs
  have hmp_from : MeasurePreserving C.fromCoord volume volume := by
    rw [hfrom_eq]
    exact (measurePreserving_add_left volume C.center).comp C.rotation.symm.measurePreserving
  have hfrom_emb : MeasurableEmbedding C.fromCoord := by
    rw [hfrom_eq]
    exact (C.rotation.symm.toHomeomorph.trans (Homeomorph.addLeft C.center)).measurableEmbedding
  have hpre_eq : C.fromCoord ⁻¹' Ω = C.toCoord '' Ω := by
    ext y; exact (C.mem_image_toCoord (S := Ω)).symm
  have hto_open : IsOpen (C.toCoord '' Ω) := by
    rw [← hpre_eq]
    exact hΩ.preimage hfrom_cont
  have hstep1 : ∫ x in Ω, fderivDivergence F x =
      ∫ y in C.toCoord '' Ω, fderivDivergence Ftilde y := by
    rw [← hmp_from.setIntegral_preimage_emb hfrom_emb, hpre_eq]
    refine setIntegral_congr_fun hto_open.measurableSet fun y _ ↦ ?_
    have hFtilde_eq : Ftilde = fun w ↦ C.rotation (F (C.center + C.rotation.symm w)) := by
      funext w; simp [Ftilde, BoundaryGraphChart.fromCoord_apply]
    rw [hFtilde_eq, BoundaryGraphChart.fromCoord_apply]
    exact (fderivDivergence_conj_linearIsometryEquiv C.rotation C.center hF y).symm
  let H : Set (EuclideanSpace ℝ (Fin n)) := {y | C.profile (tangentialCoord y) < verticalCoord y}
  have hH_open : IsOpen H :=
    isOpen_lt (hprof.continuous.comp (tangentialCoordCLM n).continuous) (continuous_verticalCoord n)
  have hind_eq : (C.toCoord '' Ω).indicator (fderivDivergence Ftilde) =
      H.indicator (fderivDivergence Ftilde) := by
    funext y
    by_cases hy : y ∈ ball 0 r₀
    · have hy_from : C.fromCoord y ∈ ball C.center r₀ := by
        rw [mem_ball, dist_eq_norm, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
          C.rotation.symm.norm_map]
        simpa [mem_ball, dist_zero_right] using hy
      have hcyl : y ∈ boundaryCylinder n r₀ M := by
        simpa using C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM hy_from
      have hiff : y ∈ C.toCoord '' Ω ↔ y ∈ H := by
        have hm := Set.ext_iff.mp (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1 y
        simp only [mem_inter_iff, mem_ofPred_eq, hcyl, and_true, true_and] at hm
        exact hm
      by_cases hmem : y ∈ H
      · rw [indicator_of_mem (hiff.mpr hmem), indicator_of_mem hmem]
      · rw [indicator_of_notMem (mt hiff.mp hmem), indicator_of_notMem hmem]
    · simp [indicator, hdiv_zero_out y hy]
  have hstep2 : ∫ y in C.toCoord '' Ω, fderivDivergence Ftilde y =
      ∫ y in H, fderivDivergence Ftilde y := by
    rw [← integral_indicator hto_open.measurableSet, ← integral_indicator hH_open.measurableSet,
      hind_eq]
  let eProd : ℝ × E' → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ splitProdLIE hn (WithLp.toLp 2 p)
  have heProd_mp : MeasurePreserving eProd (volume.prod volume) volume :=
    (splitProdLIE hn).measurePreserving.comp (WithLp.volume_preserving_toLp ℝ E')
  have heProd_emb : MeasurableEmbedding eProd :=
    ((WithLp.homeomorphProd 2 ℝ E').symm.trans (splitProdLIE hn).toHomeomorph).measurableEmbedding
  have hstep3 : ∫ y in H, fderivDivergence Ftilde y =
      ∫ p : ℝ × E', fderivDivergence Ftilde
          (@euclideanSplitJoin n p.2 (p.1 + C.profile p.2))
        ∂((volume.restrict (Ioi 0)).prod volume) := by
    rw [← integral_indicator hH_open.measurableSet, ← heProd_mp.integral_comp heProd_emb]
    have hint_prod : Integrable (fun p : ℝ × E' ↦
        H.indicator (fderivDivergence Ftilde) (eProd p)) (volume.prod volume) :=
      (heProd_mp.integrable_comp_emb heProd_emb).mpr (hdiv_int.indicator hH_open.measurableSet)
    rw [integral_prod_symm _ hint_prod]
    have hshift : ∀ y' : E',
        ∫ s : ℝ, H.indicator (fderivDivergence Ftilde) (eProd (s, y')) =
          ∫ s in Ioi (0 : ℝ),
            fderivDivergence Ftilde (@euclideanSplitJoin n y' (s + C.profile y')) := by
      intro y'
      rw [← integral_add_right_eq_self
        (fun s : ℝ ↦ H.indicator (fderivDivergence Ftilde) (eProd (s, y'))) (C.profile y')]
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      have hmem : eProd (s + C.profile y', y') ∈ H ↔ s ∈ Ioi (0 : ℝ) := by
        simp [H, eProd, splitProdLIE, hn]
      by_cases hs : s ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem (hmem.mpr hs), indicator_of_mem hs]; rfl
      · rw [indicator_of_notMem (mt hmem.mp hs), indicator_of_notMem hs]
    simp_rw [hshift]
    have hint_shear : Integrable (fun p : ℝ × E' ↦
        fderivDivergence Ftilde (@euclideanSplitJoin n p.2 (p.1 + C.profile p.2)))
        ((volume.restrict (Ioi 0)).prod volume) := by
      have hcont_sh : Continuous (fun p : ℝ × E' ↦
          fderivDivergence Ftilde (@euclideanSplitJoin n p.2 (p.1 + C.profile p.2))) := by
        refine (continuous_fderivDivergence_of_c1 hFtilde_c1).comp ?_
        have hcomp : (fun p : ℝ × E' ↦ @euclideanSplitJoin n p.2 (p.1 + C.profile p.2)) =
            fun p ↦ eProd (p.1 + C.profile p.2, p.2) := rfl
        rw [hcomp]
        exact ((splitProdLIE hn).continuous.comp
          (WithLp.homeomorphProd 2 ℝ E').symm.continuous).comp
            ((continuous_fst.add (hprof.continuous.comp continuous_snd)).prodMk continuous_snd)
      obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E') r₀).exists_bound_of_continuousOn
        hprof.continuous.continuousOn
      have hcs_sh : HasCompactSupport (fun p : ℝ × E' ↦
          fderivDivergence Ftilde (@euclideanSplitJoin n p.2 (p.1 + C.profile p.2))) := by
        refine HasCompactSupport.of_support_subset_isCompact
          ((isCompact_closedBall (0 : ℝ) (r₀ + max B 0)).prod
            (isCompact_closedBall (0 : E') r₀))
          fun p hp ↦ ?_
        have hlt : ‖@euclideanSplitJoin n p.2 (p.1 + C.profile p.2)‖ < r₀ := by
          by_contra hge
          exact hp (hdiv_zero_out _ (by simpa [mem_ball, dist_zero_right] using hge))
        have hp2 : ‖p.2‖ ≤ r₀ := by
          have := norm_tangentialCoord_le (@euclideanSplitJoin n p.2 (p.1 + C.profile p.2))
          rw [tangentialCoord_euclideanSplitJoin] at this
          exact this.trans hlt.le
        have hprof_le : |C.profile p.2| ≤ max B 0 :=
          (hB p.2 (by simpa [mem_closedBall, dist_zero_right] using hp2)).trans (le_max_left _ _)
        have hsum_le : |p.1 + C.profile p.2| ≤ r₀ := by
          have hsq := norm_sq_euclideanSplitJoin hn p.2 (p.1 + C.profile p.2)
          have h1 : (p.1 + C.profile p.2) ^ 2 ≤ r₀ ^ 2 := by
            nlinarith [sq_nonneg ‖p.2‖,
              norm_nonneg (@euclideanSplitJoin n p.2 (p.1 + C.profile p.2))]
          nlinarith [sq_abs (p.1 + C.profile p.2), abs_nonneg (p.1 + C.profile p.2)]
        have hp1 : |p.1| ≤ r₀ + max B 0 := by
          have := abs_sub (p.1 + C.profile p.2) (C.profile p.2)
          rw [add_sub_cancel_right] at this
          linarith
        exact ⟨by simpa [mem_closedBall, dist_zero_right] using hp1,
          by simpa [mem_closedBall, dist_zero_right] using hp2⟩
      exact (hcont_sh.integrable_of_hasCompactSupport hcs_sh).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    exact (integral_prod_symm _ hint_shear).symm
  let Φ : WithLp 2 (ℝ × E') → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ @euclideanSplitJoin n (WithLp.ofLp q).2
      ((WithLp.ofLp q).1 + C.profile (WithLp.ofLp q).2)
  let Gvert : WithLp 2 (ℝ × E') → ℝ :=
    fun q ↦ verticalCoord (Ftilde (Φ q)) -
      ∑ i : Fin (n - 1), Ftilde (Φ q) ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ *
        gradient C.profile (WithLp.ofLp q).2 i
  let Gtan : Fin (n - 1) → WithLp 2 (ℝ × E') → ℝ :=
    fun i q ↦ Ftilde (Φ q) ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
  let toProd : WithLp 2 (ℝ × E') ≃L[ℝ] (ℝ × E') :=
    WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E'
  have hΦ_c1 : ContDiff ℝ 1 Φ := by
    have h1 : ContDiff ℝ 1
        (fun q : WithLp 2 (ℝ × E') ↦ (toProd q).1 + C.profile (toProd q).2) :=
      (contDiff_fst.comp toProd.contDiff).add
        ((hprof.of_le (by norm_num)).comp (contDiff_snd.comp toProd.contDiff))
    have h2 : ContDiff ℝ 1 (fun q : WithLp 2 (ℝ × E') ↦ (toProd q).2) :=
      contDiff_snd.comp toProd.contDiff
    have hΦ_eq : Φ = (splitProdLIE hn).toContinuousLinearEquiv ∘ toProd.symm ∘
        fun q ↦ ((toProd q).1 + C.profile (toProd q).2, (toProd q).2) := by
      funext q; rfl
    rw [hΦ_eq]
    exact (splitProdLIE hn).toContinuousLinearEquiv.contDiff.comp
      (toProd.symm.contDiff.comp (h1.prodMk h2))
  have hGtan_c1 : ∀ i : Fin (n - 1), ContDiff ℝ 1 (Gtan i) := fun i ↦
    (EuclideanSpace.proj ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp (hFtilde_c1.comp hΦ_c1)
  have hGvert_c1 : ContDiff ℝ 1 Gvert := by
    have h1 : ContDiff ℝ 1 (fun q ↦ verticalCoord (Ftilde (Φ q))) :=
      (verticalCoordCLM n).contDiff.comp (hFtilde_c1.comp hΦ_c1)
    have hgrad_c1 : ContDiff ℝ 1 (gradient C.profile) :=
      TauCeti.PDE.contDiff_gradient (k := 1) hprof
    have h2 : ContDiff ℝ 1 (fun q : WithLp 2 (ℝ × E') ↦ ∑ i : Fin (n - 1),
        Gtan i q * gradient C.profile (WithLp.ofLp q).2 i) :=
      ContDiff.sum fun i _ ↦ (hGtan_c1 i).mul
        ((EuclideanSpace.proj i : E' →L[ℝ] ℝ).contDiff.comp
          (hgrad_c1.comp (contDiff_snd.comp toProd.contDiff)))
    exact h1.sub h2
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E') r₀).exists_bound_of_continuousOn
    hprof.continuous.continuousOn
  have hΦ_ball_bound : ∀ q : WithLp 2 (ℝ × E'), Φ q ∈ ball 0 r₀ →
      q ∈ closedBall (0 : WithLp 2 (ℝ × E')) (2 * r₀ + max B 0) := by
    intro q hq
    rw [mem_ball, dist_zero_right] at hq
    have hq2 : ‖(WithLp.ofLp q).2‖ ≤ r₀ := by
      have := norm_tangentialCoord_le (Φ q)
      rw [tangentialCoord_euclideanSplitJoin] at this
      exact this.trans hq.le
    have hprof_le : |C.profile (WithLp.ofLp q).2| ≤ max B 0 :=
      (hB _ (by simpa [mem_closedBall, dist_zero_right] using hq2)).trans (le_max_left _ _)
    have hsum_le : |(WithLp.ofLp q).1 + C.profile (WithLp.ofLp q).2| ≤ r₀ := by
      have hsq := norm_sq_euclideanSplitJoin hn (WithLp.ofLp q).2
        ((WithLp.ofLp q).1 + C.profile (WithLp.ofLp q).2)
      have h1 : ((WithLp.ofLp q).1 + C.profile (WithLp.ofLp q).2) ^ 2 ≤ r₀ ^ 2 := by
        nlinarith [sq_nonneg ‖(WithLp.ofLp q).2‖, norm_nonneg (Φ q)]
      nlinarith [sq_abs ((WithLp.ofLp q).1 + C.profile (WithLp.ofLp q).2),
        abs_nonneg ((WithLp.ofLp q).1 + C.profile (WithLp.ofLp q).2)]
    have hq1 : |(WithLp.ofLp q).1| ≤ r₀ + max B 0 := by
      have := abs_sub ((WithLp.ofLp q).1 + C.profile (WithLp.ofLp q).2)
        (C.profile (WithLp.ofLp q).2)
      rw [add_sub_cancel_right] at this
      linarith
    rw [mem_closedBall, dist_zero_right]
    have hsq : ‖q‖ ^ 2 = |(WithLp.ofLp q).1| ^ 2 + ‖(WithLp.ofLp q).2‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    have hnn : 0 ≤ 2 * r₀ + max B 0 := by linarith [le_max_right B 0]
    have hsq_le : ‖q‖ ^ 2 ≤ (2 * r₀ + max B 0) ^ 2 := by
      have h1 : |(WithLp.ofLp q).1| ^ 2 ≤ (r₀ + max B 0) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (WithLp.ofLp q).1, le_max_right B 0]) hq1
      have h2 : ‖(WithLp.ofLp q).2‖ ^ 2 ≤ r₀ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (WithLp.ofLp q).2]) hq2
      nlinarith [le_max_right B 0, hr₀]
    nlinarith [norm_nonneg q]
  have hGtan_cs : ∀ i : Fin (n - 1), HasCompactSupport (Gtan i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : WithLp 2 (ℝ × E')) (2 * r₀ + max B 0))
      fun q hq ↦ hΦ_ball_bound q (by
        by_contra hout
        have hz : Ftilde (Φ q) = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hout (hFtilde_supp h)
        exact hq (by simp [Gtan, hz]))
  have hGvert_cs : HasCompactSupport Gvert :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : WithLp 2 (ℝ × E')) (2 * r₀ + max B 0))
      fun q hq ↦ hΦ_ball_bound q (by
        by_contra hout
        have hz : Ftilde (Φ q) = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hout (hFtilde_supp h)
        exact hq (by simp [Gvert, hz, verticalCoord_def]))
  have hstep4 :
      ∫ p : ℝ × E', fderivDivergence Ftilde (@euclideanSplitJoin n p.2 (p.1 + C.profile p.2))
        ∂((volume.restrict (Ioi 0)).prod volume) =
      -∫ y' : E', Gvert (WithLp.toLp 2 (0, y')) := by
    have hfun : (fun p : ℝ × E' ↦
        fderivDivergence Ftilde (@euclideanSplitJoin n p.2 (p.1 + C.profile p.2))) =
        fun p ↦ fderiv ℝ Gvert (WithLp.toLp 2 p) (WithLp.toLp 2 (1, (0 : E'))) +
          ∑ i : Fin (n - 1),
            fderiv ℝ (Gtan i) (WithLp.toLp 2 p)
              (WithLp.toLp 2 (0, EuclideanSpace.single i 1)) := by
      funext ⟨s, y'⟩
      exact shear_div_identity hn hFtilde_c1 hprof s y'
    rw [hfun]
    have hint_v := TauCeti.integrable_fderiv_apply_prod hGvert_c1 hGvert_cs 0
      (WithLp.toLp 2 (1, (0 : E')))
    have hint_t : ∀ i : Fin (n - 1),
        Integrable (fun p : ℝ × E' ↦
          fderiv ℝ (Gtan i) (WithLp.toLp 2 p) (WithLp.toLp 2 (0, EuclideanSpace.single i 1)))
          ((volume.restrict (Ioi 0)).prod volume) := fun i ↦
      TauCeti.integrable_fderiv_apply_prod (hGtan_c1 i) (hGtan_cs i) 0
        (WithLp.toLp 2 (0, EuclideanSpace.single i 1))
    rw [integral_add hint_v (integrable_finsetSum _ fun i _ ↦ hint_t i),
      integral_finsetSum _ fun i _ ↦ hint_t i,
      TauCeti.integral_prod_fderiv_normal hGvert_c1 hGvert_cs 0]
    simp_rw [TauCeti.integral_prod_fderiv_tangent (hGtan_c1 _) (hGtan_cs _) 0]
    simp
  rw [hstep1, hstep2, hstep3, hstep4, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
  dsimp only [Gvert, Φ, Ftilde]
  rw [zero_add]
  have hinner : ⟪F (C.graphPoint y'), -C.inwardNormal y'⟫_ℝ =
      ⟪C.rotation (F (C.graphPoint y')),
        -@euclideanSplitJoin n (-gradient C.profile y') 1⟫_ℝ := by
    rw [BoundaryGraphChart.inwardNormal_apply, inner_neg_right, inner_neg_right,
      ← C.rotation.inner_map_map, C.rotation.apply_symm_apply]
  rw [hinner, inner_neg_right, BoundaryGraphChart.graphPoint_apply]
  have hsplit := (euclideanSplitJoin_tangentialCoord_verticalCoord
    (C.rotation (F (C.fromCoord (@euclideanSplitJoin n y' (C.profile y')))))).symm
  conv_rhs => rw [hsplit]
  rw [inner_euclideanSplitJoin hn, inner_neg_right, mul_one, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, tangentialCoord_apply]
  have hsum : ∑ i : Fin (n - 1),
      gradient C.profile y' i *
        C.rotation (F (C.fromCoord (@euclideanSplitJoin n y' (C.profile y'))))
          ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ =
      ∑ i : Fin (n - 1),
        C.rotation (F (C.fromCoord (@euclideanSplitJoin n y' (C.profile y'))))
          ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ *
          gradient C.profile y' i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hsum]
  ring

end BoundaryGraphGeometry

end MeasureTheory

namespace TauCeti.PDE

open MeasureTheory

/-- On any smooth $C^{2,\theta}$ Neumann domain `D`, the abstract outward unit normal
`D.outwardNormal` agrees pointwise with the geometric outward unit normal `C.unitOutwardNormal`
of every local $C^2$ boundary graph chart `C` matching `D.interiorSet`. -/
theorem IsSmoothNeumannDomain.outwardNormal_eq_unitOutwardNormal {n : ℕ} {θ r₀ M : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D) (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (C : BoundaryGraphChart n) (hprof : ContDiff ℝ 2 C.profile)
    (hmatch : C.MatchesCylinder r₀ M D.interiorSet)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ball C.center r₀ ∩ D.boundarySet) :
    D.outwardNormal x₀ = C.unitOutwardNormal (tangentialCoord (C.toCoord x₀)) := by
  have hn : 0 < n := lt_of_lt_of_le zero_lt_two hD.two_le_dim
  let y'₀ : EuclideanSpace ℝ (Fin (n - 1)) := tangentialCoord (C.toCoord x₀)
  let ν₀ : EuclideanSpace ℝ (Fin n) := C.unitOutwardNormal y'₀
  have hν₀_norm : ‖ν₀‖ = 1 := C.norm_unitOutwardNormal hn y'₀
  have hD₀_norm : ‖D.outwardNormal x₀‖ = 1 := hD.norm_outwardNormal_eq_one x₀ hx₀.2
  by_contra hne
  let w : EuclideanSpace ℝ (Fin n) := ν₀ - D.outwardNormal x₀
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hinner_lt : ⟪ν₀, D.outwardNormal x₀⟫_ℝ < 1 := by
    have hsq : ‖w‖ ^ 2 =
        ‖ν₀‖ ^ 2 - 2 * ⟪ν₀, D.outwardNormal x₀⟫_ℝ +
          ‖D.outwardNormal x₀‖ ^ 2 :=
      norm_sub_sq_real ν₀ (D.outwardNormal x₀)
    rw [hν₀_norm, hD₀_norm] at hsq
    linarith
  have hw_geom_pos : 0 < ⟪w, ν₀⟫_ℝ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hν₀_norm, real_inner_comm]
    linarith
  have hw_abs_neg : ⟪w, D.outwardNormal x₀⟫_ℝ < 0 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hD₀_norm]
    linarith
  have hinw_cont : Continuous C.inwardNormal := by
    have heq : C.inwardNormal = fun y' ↦ C.rotation.symm
        ((splitProdLIE hn) (WithLp.toLp 2 ((1 : ℝ), -gradient C.profile y'))) := by
      funext y'; simp [BoundaryGraphChart.inwardNormal_apply, splitProdLIE]
    rw [heq]
    exact C.rotation.symm.continuous.comp ((splitProdLIE hn).continuous.comp
      ((WithLp.homeomorphProd 2 ℝ _).symm.continuous.comp
        (continuous_const.prodMk (contDiff_gradient (k := 1) hprof).continuous.neg)))
  have hcont_geom : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      ⟪w, C.unitOutwardNormal (tangentialCoord (C.toCoord x))⟫_ℝ) := by
    have hunit : Continuous C.unitOutwardNormal := by
      have heq : C.unitOutwardNormal =
          fun y' ↦ -(‖C.inwardNormal y'‖⁻¹ • C.inwardNormal y') := rfl
      rw [heq]
      exact ((hinw_cont.norm.inv₀ fun y' ↦
        (C.norm_inwardNormal_pos hn y').ne').smul hinw_cont).neg
    have htan :
        Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ tangentialCoord (C.toCoord x)) := by
      have hto : Continuous C.toCoord := by
        rw [BoundaryGraphChart.toCoord_def]
        exact C.rotation.continuous.comp (continuous_id.sub continuous_const)
      exact (tangentialCoordCLM n).continuous.comp hto
    exact continuous_const.inner (hunit.comp htan)
  have hmem_geom :
      {x | 0 < ⟪w, C.unitOutwardNormal (tangentialCoord (C.toCoord x))⟫_ℝ} ∈ 𝓝 x₀ :=
    (isOpen_lt continuous_const hcont_geom).mem_nhds hw_geom_pos
  have hmem_abs : {x | ⟪w, D.outwardNormal x⟫_ℝ < 0} ∈ 𝓝[D.boundarySet] x₀ := by
    have hcont_abs : ContinuousOn (fun x ↦ ⟪w, D.outwardNormal x⟫_ℝ) D.boundarySet :=
      continuousOn_const.inner hD.continuousOn_outwardNormal
    exact hcont_abs.continuousWithinAt hx₀.2 |>.preimage_mem_nhdsWithin (Iio_mem_nhds hw_abs_neg)
  rw [Metric.mem_nhdsWithin_iff] at hmem_abs
  obtain ⟨ε₁, hε₁, hsub₁⟩ := hmem_abs
  obtain ⟨ε₂, hε₂, hsub₂⟩ := Metric.mem_nhds_iff.mp hmem_geom
  obtain ⟨ε₃, hε₃, hsub₃⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hx₀.1)
  set ε : ℝ := min ε₁ (min ε₂ ε₃)
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ hε₃)
  let φ : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ φ x • w
  have hF_c1 : ContDiff ℝ 1 F := (φ.contDiff (n := 1)).smul contDiff_const
  have hF_tsupp_ball_eps : tsupport F ⊆ ball x₀ ε := by
    have hsub : tsupport F ⊆ tsupport φ := by
      refine closure_minimal ?_ (isClosed_tsupport φ)
      intro x hx
      exact subset_tsupport φ fun h0 ↦ hx (by simp [F, h0])
    refine hsub.trans ?_
    rw [φ.tsupport_eq]
    exact closedBall_subset_ball (by change ε / 2 < ε; linarith)
  have hF_tsupp_chart : tsupport F ⊆ ball C.center r₀ :=
    hF_tsupp_ball_eps.trans
      ((ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hsub₃)
  have hgg := (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.2.2.2.2.2 F hF_c1
  have hdiv_graph := C.integral_fderivDivergence_eq hn hr₀ hM hD.isOpen hprof hmatch hF_c1
    hF_tsupp_chart
  have hlhs_le :
      ∫ x in frontier D.interiorSet,
        ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure ≤ 0 := by
    refine setIntegral_nonpos measurableSet_frontier fun x hx ↦ ?_
    rw [← hD.boundarySet_eq] at hx
    by_cases hxb : x ∈ ball x₀ ε
    · have hneg : ⟪w, D.outwardNormal x⟫_ℝ < 0 :=
        hsub₁ ⟨ball_subset_ball (min_le_left _ _) hxb, hx⟩
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos φ.nonneg hneg.le
    · have h0 : φ x = 0 := by
        have hnot : x ∉ tsupport F := fun ht ↦ hxb (hF_tsupp_ball_eps ht)
        have hF0 : F x = 0 := image_eq_zero_of_notMem_tsupport hnot
        have : φ x • w = 0 := hF0
        exact (smul_eq_zero.mp this).resolve_right hw_ne
      simp [F, h0]
  let g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
    fun y' ↦ ⟪F (C.graphPoint y'), -C.inwardNormal y'⟫_ℝ
  have hg_cont : Continuous g := by
    have hgraph_cont : Continuous C.graphPoint := by
      have heq : C.graphPoint = fun y' ↦ C.center +
          C.rotation.symm ((splitProdLIE hn) (WithLp.toLp 2 (C.profile y', y'))) := by
        funext y'; simp [BoundaryGraphChart.graphPoint_apply, BoundaryGraphChart.fromCoord_apply,
          splitProdLIE]
      rw [heq]
      exact continuous_const.add (C.rotation.symm.continuous.comp ((splitProdLIE hn).continuous.comp
        ((WithLp.homeomorphProd 2 ℝ _).symm.continuous.comp
          (hprof.continuous.prodMk continuous_id))))
    exact (hF_c1.continuous.comp hgraph_cont).inner hinw_cont.neg
  have hg_cs : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r₀)
      fun y' hy' ↦ ?_
    have hmem : C.graphPoint y' ∈ ball C.center r₀ := by
      by_contra hout
      have hF0 : F (C.graphPoint y') = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hout (hF_tsupp_chart h)
      exact hy' (by dsimp only [g]; rw [hF0, inner_zero_left])
    rw [mem_ball, dist_eq_norm, BoundaryGraphChart.graphPoint_apply,
      BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left, C.rotation.symm.norm_map] at hmem
    have hle := norm_tangentialCoord_le (@euclideanSplitJoin n y' (C.profile y'))
    rw [tangentialCoord_euclideanSplitJoin] at hle
    simpa [mem_closedBall, dist_zero_right] using hle.trans hmem.le
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_cs
  have hg_nn : 0 ≤ g := fun y' ↦ by
    dsimp only [g, F]
    rw [real_inner_smul_left, C.neg_inwardNormal_eq_smul_unitOutwardNormal hn y',
      real_inner_smul_right]
    by_cases hxb : C.graphPoint y' ∈ ball x₀ ε
    · have hpos :
          0 < ⟪w, C.unitOutwardNormal (tangentialCoord (C.toCoord (C.graphPoint y')))⟫_ℝ :=
        hsub₂ (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hxb)
      have htan_eq : tangentialCoord (C.toCoord (C.graphPoint y')) = y' := by
        simp [BoundaryGraphChart.graphPoint_apply]
      rw [htan_eq] at hpos
      exact mul_nonneg φ.nonneg (mul_nonneg (norm_nonneg _) hpos.le)
    · have h0 : φ (C.graphPoint y') = 0 := by
        have hnot : C.graphPoint y' ∉ tsupport F := fun ht ↦ hxb (hF_tsupp_ball_eps ht)
        have hF0 : F (C.graphPoint y') = 0 := image_eq_zero_of_notMem_tsupport hnot
        exact (smul_eq_zero.mp hF0).resolve_right hw_ne
      rw [h0, zero_mul]
      exact le_rfl
  have hgraph_y'₀ : C.graphPoint y'₀ = x₀ := by
    have hmem : x₀ ∈ ball C.center r₀ ∩ frontier D.interiorSet := by
      rwa [← hD.boundarySet_eq]
    rw [C.inter_ball_frontier_eq hmatch hr₀ hM, mem_ofPred_eq] at hmem
    rw [BoundaryGraphChart.graphPoint_apply, ← hmem.2,
      euclideanSplitJoin_tangentialCoord_verticalCoord, C.fromCoord_toCoord]
  have hg_pos_at : 0 < g y'₀ := by
    dsimp only [g, F]
    rw [hgraph_y'₀, φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le), one_smul,
      C.neg_inwardNormal_eq_smul_unitOutwardNormal hn y'₀, real_inner_smul_right]
    exact mul_pos (C.norm_inwardNormal_pos hn y'₀) hw_geom_pos
  have hrhs_pos : 0 < ∫ y', g y' :=
    integral_pos_of_integrable_nonneg_ne_zero hg_cont hg_int hg_nn hg_pos_at.ne'
  linarith [hgg.2.2, hdiv_graph]

end TauCeti.PDE
