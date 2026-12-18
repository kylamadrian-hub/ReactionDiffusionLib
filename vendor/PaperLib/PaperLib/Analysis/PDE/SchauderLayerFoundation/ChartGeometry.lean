/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.Holder.CkDomainNormal
public import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryNormal
public import TauCeti.MeasureTheory.Function.AreaFormula.Graph

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Chart Primitives and Boundary Geometry for `C^{1,α}` Layer-Potential Schauder Theory

This module provides shared rigid affine chart coordinates, identifications with
`TauCeti.normalGraphEmbedding` and `TauCeti.PDE.c1OutwardNormal` on
`MeasureTheory.BoundaryGraphChart`, enclosing-ball containment, and surface-measure finiteness
lemmas for bounded `C^{1,α}` domains `Ω ⊆ ℝⁿ` (`n ≥ 2`) under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.chartRigidEquiv`:
  ambient rigid affine isometry matching
  `TauCeti.normalGraphEmbedding` and `MeasureTheory.BoundaryGraphChart.graphPoint`.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.graphPoint_eq_symm_normalGraphEmbedding`:
  identification of
  `MeasureTheory.BoundaryGraphChart.graphPoint` with `TauCeti.normalGraphEmbedding` under
  `chartRigidEquiv`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.c1OutwardNormal_graphPoint_eq`: identification of
  `MeasureTheory.BoundaryGraphChart.unitOutwardNormal` with `TauCeti.PDE.c1OutwardNormal` on
  `C¹` boundary graph charts.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.exists_ball_containing_closure` and
  `isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain`: enclosing balls and
  surface-measure finiteness on bounded `C^{k,γ}` domains.

## References

* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, rev. ed.,
  CRC Press, 2015, Chapter 3.
* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapters 2–3.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapters 2 and 4.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section ChartPrimitives

private def tanCoordCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ tangentialCoord x
      map_add' := fun x y ↦ tangentialCoord_add x y
      map_smul' := fun c x ↦ by ext i; simp }
    1 (fun x ↦ by
      change ‖tangentialCoord x‖ ≤ 1 * ‖x‖
      rw [one_mul]; exact norm_tangentialCoord_le x)

@[simp] private theorem tanCoordCLM_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    tanCoordCLM n x = tangentialCoord x := rfl

private lemma vertCoord_smul' {n : ℕ} (hn : 0 < n) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : verticalCoord (c • x) = c • verticalCoord x := by
  rw [verticalCoord_apply_of_pos hn, verticalCoord_apply_of_pos hn, PiLp.smul_apply]

private def vertCoordCLM {n : ℕ} (hn : 0 < n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ verticalCoord x
      map_add' := fun x y ↦ verticalCoord_add x y
      map_smul' := fun c x ↦ vertCoord_smul' hn c x }
    1 (fun x ↦ by
      change ‖verticalCoord x‖ ≤ 1 * ‖x‖
      rw [one_mul, verticalCoord_apply_of_pos hn, Real.norm_eq_abs]
      exact PiLp.norm_apply_le x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)

@[simp] private theorem vertCoordCLM_apply {n : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) :
    vertCoordCLM hn x = verticalCoord x := rfl

private def joinVertCLM {n : ℕ} (hn : 0 < n) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun r ↦ @euclideanSplitJoin n 0 r
      map_add' := fun a b ↦ by
        ext i; by_cases hi : i.1 < n - 1 <;> simp [euclideanSplitJoin_apply, hi]
      map_smul' := fun c a ↦ by
        ext i; by_cases hi : i.1 < n - 1 <;> simp [euclideanSplitJoin_apply, hi] }
    1 (fun r ↦ by
      change ‖@euclideanSplitJoin n 0 r‖ ≤ 1 * ‖r‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclideanSplitJoin hn,
        norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs])

private def joinTanCLM {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun y' ↦ @euclideanSplitJoin n y' 0
      map_add' := fun y₁' y₂' ↦ by
        ext i; by_cases hi : i.1 < n - 1 <;> simp [euclideanSplitJoin_apply, hi]
      map_smul' := fun c y' ↦ by
        ext i; by_cases hi : i.1 < n - 1 <;> simp [euclideanSplitJoin_apply, hi] }
    1 (fun y' ↦ by
      change ‖@euclideanSplitJoin n y' 0‖ ≤ 1 * ‖y'‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclideanSplitJoin hn,
        zero_pow two_ne_zero, add_zero])

private lemma euclideanSplitJoin_eq_sum {n : ℕ} (hn : 0 < n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (r : ℝ) :
    @euclideanSplitJoin n y' r = joinTanCLM hn y' + joinVertCLM hn r := by
  ext i
  by_cases hi : i.1 < n - 1 <;> simp [euclideanSplitJoin_apply, joinTanCLM, joinVertCLM, hi]

private def putHeadCLM {n : ℕ} (hn : 0 < n) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun r ↦ EuclideanSpace.single ⟨0, hn⟩ r
      map_add' := fun a b ↦ by
        ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
      map_smul' := fun c a ↦ by
        ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi] }
    1 (fun r ↦ by
      change ‖(EuclideanSpace.single ⟨0, hn⟩ r : EuclideanSpace ℝ (Fin n))‖ ≤ 1 * ‖r‖
      rw [one_mul, PiLp.norm_single])

private def putTailCLM {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun y' ↦ WithLp.toLp 2 fun i : Fin n ↦
        if hi : i.1 = 0 then 0 else y' ⟨i.1 - 1, by omega⟩
      map_add' := fun a b ↦ by ext i; by_cases hi : i.1 = 0 <;> simp [hi]
      map_smul' := fun c a ↦ by ext i; by_cases hi : i.1 = 0 <;> simp [hi] }
    1 (fun y' ↦ by
      change ‖WithLp.toLp 2 fun i : Fin n ↦
        if hi : i.1 = 0 then 0 else y' ⟨i.1 - 1, by omega⟩‖ ≤ 1 * ‖y'‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      let f : Fin (n - 1) → Fin n := fun k ↦ ⟨k.1 + 1, by omega⟩
      have hf_inj : Function.Injective f := fun a b h ↦
        Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
      have hsum :
          (∑ i : Fin n, (if hi : i.1 = 0 then (0 : ℝ) else y' ⟨i.1 - 1, by omega⟩) ^ 2) =
            ∑ k : Fin (n - 1), (y' k) ^ 2 := by
        calc
          _ = ∑ i ∈ (Finset.univ.image f),
                (if hi : i.1 = 0 then (0 : ℝ) else y' ⟨i.1 - 1, by omega⟩) ^ 2 := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
              by_cases h0 : i.1 = 0
              · simp [h0]
              · exfalso; apply hi
                refine Finset.mem_image.mpr ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
                ext; dsimp [f]; omega
          _ = ∑ k : Fin (n - 1),
                (if hi : (f k).1 = 0 then (0 : ℝ) else y' ⟨(f k).1 - 1, by omega⟩) ^ 2 :=
              Finset.sum_image fun a _ b _ h ↦ hf_inj h
          _ = ∑ k : Fin (n - 1), (y' k) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hne : (f k).1 ≠ 0 := Nat.succ_ne_zero k.1
              have hidx : (⟨(f k).1 - 1, by omega⟩ : Fin (n - 1)) = k := Fin.ext rfl
              rw [dite_eq_right hne, hidx]
      rw [hsum])

private def getHeadCLM {n : ℕ} (hn : 0 < n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ y ⟨0, hn⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun y ↦ by
      change ‖y ⟨0, hn⟩‖ ≤ 1 * ‖y‖
      rw [one_mul, Real.norm_eq_abs]; exact PiLp.norm_apply_le y ⟨0, hn⟩)

private def getTailCLM {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 fun k : Fin (n - 1) ↦ y ⟨k.1 + 1, by omega⟩
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }
    1 (fun y ↦ by
      change ‖WithLp.toLp 2 fun k : Fin (n - 1) ↦ y ⟨k.1 + 1, by omega⟩‖ ≤ 1 * ‖y‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      let f : Fin (n - 1) → Fin n := fun k ↦ ⟨k.1 + 1, by omega⟩
      have hf_inj : Function.Injective f := fun a b h ↦
        Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
      calc
        ∑ k : Fin (n - 1), (y (f k)) ^ 2
          = ∑ i ∈ (Finset.univ.image f), (y i) ^ 2 :=
              (Finset.sum_image (f := fun i : Fin n ↦ (y i) ^ 2)
                fun a _ b _ h ↦ hf_inj h).symm
        _ ≤ ∑ i : Fin n, (y i) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (y i))

private lemma getHeadCLM_apply {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    getHeadCLM hn y = y ⟨0, hn⟩ := rfl

private lemma getTailCLM_apply {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n))
    (k : Fin (n - 1)) : getTailCLM hn y k = y ⟨k.1 + 1, by omega⟩ := rfl

private lemma putHeadCLM_apply {n : ℕ} (hn : 0 < n) (r : ℝ) :
    putHeadCLM hn r = EuclideanSpace.single ⟨0, hn⟩ r := rfl

private lemma putTailCLM_apply {n : ℕ} (hn : 0 < n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin n) :
    putTailCLM hn y' i = if hi : i.1 = 0 then 0 else y' ⟨i.1 - 1, by omega⟩ := rfl

private def chartFlattenPhi {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  putHeadCLM hn (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x))) +
    putTailCLM hn (tangentialCoord (C.toCoord x))

private def chartFlattenPsi {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  C.fromCoord (joinTanCLM hn (getTailCLM hn y) +
    joinVertCLM hn (getHeadCLM hn y + C.profile (getTailCLM hn y)))

private lemma chartFlattenPhi_apply_zero {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (x : EuclideanSpace ℝ (Fin n)) :
    chartFlattenPhi hn C x ⟨0, hn⟩ =
      verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)) := by
  simp [chartFlattenPhi, putHeadCLM_apply, putTailCLM_apply]

private lemma chartFlattenPsi_Phi {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (x : EuclideanSpace ℝ (Fin n)) : chartFlattenPsi hn C (chartFlattenPhi hn C x) = x := by
  have hhead : getHeadCLM hn (chartFlattenPhi hn C x) =
      verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)) :=
    chartFlattenPhi_apply_zero hn C x
  have htail : getTailCLM hn (chartFlattenPhi hn C x) = tangentialCoord (C.toCoord x) := by
    ext k
    rw [getTailCLM_apply]
    have hne : (⟨k.1 + 1, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ :=
      Fin.ne_of_val_ne (Nat.succ_ne_zero k.1)
    have hnz : (⟨k.1 + 1, by omega⟩ : Fin n).1 ≠ 0 := Nat.succ_ne_zero k.1
    have hidx : (⟨(⟨k.1 + 1, by omega⟩ : Fin n).1 - 1, by omega⟩ : Fin (n - 1)) = k := Fin.ext rfl
    simp only [chartFlattenPhi, PiLp.add_apply, putHeadCLM_apply, PiLp.single_apply, hne,
      ↓reduceIte, zero_add, putTailCLM_apply, dite_eq_right hnz, hidx]
  rw [chartFlattenPsi, hhead, htail, sub_add_cancel, ← euclideanSplitJoin_eq_sum hn,
    euclideanSplitJoin_tangentialCoord_verticalCoord, C.fromCoord_toCoord]

private lemma chartFlattenPhi_Psi {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (y : EuclideanSpace ℝ (Fin n)) : chartFlattenPhi hn C (chartFlattenPsi hn C y) = y := by
  have hto : C.toCoord (chartFlattenPsi hn C y) =
      @euclideanSplitJoin n (getTailCLM hn y)
        (getHeadCLM hn y + C.profile (getTailCLM hn y)) := by
    rw [chartFlattenPsi, C.toCoord_fromCoord, ← euclideanSplitJoin_eq_sum hn]
  have htan : tangentialCoord (C.toCoord (chartFlattenPsi hn C y)) = getTailCLM hn y := by
    rw [hto, tangentialCoord_euclideanSplitJoin]
  have hvert : verticalCoord (C.toCoord (chartFlattenPsi hn C y)) =
      getHeadCLM hn y + C.profile (getTailCLM hn y) := by
    rw [hto, verticalCoord_euclideanSplitJoin hn]
  ext i
  by_cases hi : i.1 = 0
  · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
    subst hi0
    rw [chartFlattenPhi_apply_zero, htan, hvert, add_sub_cancel_right, getHeadCLM_apply]
  · have hii : i ≠ ⟨0, hn⟩ := fun h ↦ hi (congrArg Fin.val h)
    simp only [chartFlattenPhi, PiLp.add_apply, putHeadCLM_apply, PiLp.single_apply, hii,
      ↓reduceIte, zero_add, putTailCLM_apply, dite_eq_right hi, htan, getTailCLM_apply]
    exact congrArg y (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)))

private lemma chartFlattenPhi_contDiff {n : ℕ} (hn : 0 < n) {C : BoundaryGraphChart n}
    (hcd : ContDiff ℝ 1 C.profile) : ContDiff ℝ 1 (chartFlattenPhi hn C) := by
  have hto : ContDiff ℝ 1 C.toCoord := by
    have heq : C.toCoord = fun x ↦ C.rotation.toContinuousLinearMap (x - C.center) := by
      ext x; simp [BoundaryGraphChart.toCoord_apply]
    rw [heq]
    exact (C.rotation.toContinuousLinearMap.contDiff.comp
      (contDiff_id.sub contDiff_const)).of_le le_top
  have h1 : ContDiff ℝ 1 (fun x ↦ vertCoordCLM hn (C.toCoord x) -
      C.profile (tanCoordCLM n (C.toCoord x))) :=
    ((vertCoordCLM hn).contDiff.of_le le_top |>.comp hto).sub
      (hcd.comp ((tanCoordCLM n).contDiff.of_le le_top |>.comp hto))
  have h2 : ContDiff ℝ 1 (fun x ↦ tanCoordCLM n (C.toCoord x)) :=
    (tanCoordCLM n).contDiff.of_le le_top |>.comp hto
  exact ((putHeadCLM hn).contDiff.of_le le_top |>.comp h1).add
    ((putTailCLM hn).contDiff.of_le le_top |>.comp h2)

private lemma chartFlattenPsi_contDiff {n : ℕ} (hn : 0 < n) {C : BoundaryGraphChart n}
    (hcd : ContDiff ℝ 1 C.profile) : ContDiff ℝ 1 (chartFlattenPsi hn C) := by
  have hfrom : ContDiff ℝ 1 C.fromCoord := by
    have heq : C.fromCoord = fun y ↦ C.center + C.rotation.symm.toContinuousLinearMap y := by
      ext y; simp [BoundaryGraphChart.fromCoord_apply]
    rw [heq]
    exact (contDiff_const.add C.rotation.symm.toContinuousLinearMap.contDiff).of_le le_top
  have htail : ContDiff ℝ 1 (getTailCLM hn) := (getTailCLM hn).contDiff.of_le le_top
  have hhead : ContDiff ℝ 1 (getHeadCLM hn) := (getHeadCLM hn).contDiff.of_le le_top
  have hinner : ContDiff ℝ 1 fun y ↦ joinTanCLM hn (getTailCLM hn y) +
      joinVertCLM hn (getHeadCLM hn y + C.profile (getTailCLM hn y)) :=
    ((joinTanCLM hn).contDiff.of_le le_top |>.comp htail).add
      ((joinVertCLM hn).contDiff.of_le le_top |>.comp (hhead.add (hcd.comp htail)))
  exact hfrom.comp hinner

/-- Rigid affine isometry from `ℝⁿ` to `WithLp 2 (ℝ × ℝ^{n-1})` adapted to a boundary graph
chart `C`. -/
def chartRigidEquiv {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n) :
    EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
  (AffineIsometryEquiv.constVAdd ℝ _ (-C.center)).trans
    (C.rotation.toAffineIsometryEquiv.trans
      (TauCeti.PDE.euclideanSplitEquiv hn).toAffineIsometryEquiv)

/-- Forward evaluation of `chartRigidEquiv` in terms of `TauCeti.PDE.euclideanSplitEquiv`. -/
theorem chartRigidEquiv_apply {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (x : EuclideanSpace ℝ (Fin n)) :
    chartRigidEquiv hn C x = TauCeti.PDE.euclideanSplitEquiv hn (C.toCoord x) := by
  rw [chartRigidEquiv]
  simp [BoundaryGraphChart.toCoord_apply, vadd_eq_add, sub_eq_neg_add]

/-- Inverse evaluation of `chartRigidEquiv` in terms of `C.fromCoord`. -/
theorem chartRigidEquiv_symm_apply {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :
    (chartRigidEquiv hn C).symm w =
      C.fromCoord ((TauCeti.PDE.euclideanSplitEquiv hn).symm w) := by
  refine (chartRigidEquiv hn C).symm_apply_eq.mpr ?_
  simp only [chartRigidEquiv_apply, BoundaryGraphChart.toCoord_fromCoord,
    LinearIsometryEquiv.apply_symm_apply]

/-- Identification of `MeasureTheory.BoundaryGraphChart.graphPoint` with
`TauCeti.normalGraphEmbedding` under the rigid affine isometry `chartRigidEquiv`. -/
theorem graphPoint_eq_symm_normalGraphEmbedding {n : ℕ} (hn : 0 < n)
    (C : BoundaryGraphChart n) (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    C.graphPoint y' =
      (chartRigidEquiv hn C).symm (TauCeti.normalGraphEmbedding C.profile y') := by
  rw [BoundaryGraphChart.graphPoint_apply, chartRigidEquiv_symm_apply]
  congr 1
  symm
  rw [TauCeti.PDE.euclideanSplitEquiv_symm_apply hn, TauCeti.normalGraphEmbedding_fst,
    TauCeti.normalGraphEmbedding_snd]

/-- On a bounded `C^{1,α}` domain `Ω`, `TauCeti.PDE.c1OutwardNormal` agrees on a graph chart patch
with `MeasureTheory.BoundaryGraphChart.unitOutwardNormal`. -/
theorem c1OutwardNormal_graphPoint_eq {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {C : BoundaryGraphChart n} {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 1 C.profile) (hmatch : C.MatchesCylinder r₀ M Ω)
    {y' : EuclideanSpace ℝ (Fin (n - 1))} (hy' : C.graphPoint y' ∈ ball C.center r₀) :
    TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω
        (C.graphPoint y') =
      C.unitOutwardNormal y' := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  have hmem : C.graphPoint y' ∈ ball C.center r₀ ∩ frontier Ω := by
    rw [C.inter_ball_frontier_eq hmatch hr₀ hM, mem_ofPred_eq]
    refine ⟨hy', ?_⟩
    rw [BoundaryGraphChart.graphPoint_apply, C.toCoord_fromCoord,
      verticalCoord_euclideanSplitJoin hn, tangentialCoord_euclideanSplitJoin]
  have hy'_fr : C.graphPoint y' ∈ frontier Ω := hmem.2
  let Φ := chartFlattenPhi hn C
  let Ψ := chartFlattenPsi hn C
  let U : Set (EuclideanSpace ℝ (Fin n)) := ball C.center r₀
  let V : Set (EuclideanSpace ℝ (Fin n)) := Ψ ⁻¹' U
  have hV : IsOpen V := isOpen_ball.preimage (chartFlattenPsi_contDiff hn hcd).continuous
  have hΦUV : MapsTo Φ U V := fun w hw ↦ by
    change Ψ (Φ w) ∈ U; dsimp only [Ψ, Φ]; rwa [chartFlattenPsi_Phi]
  have hchart : ∀ w ∈ U, w ∈ Ω ↔ 0 < Φ w ⟨0, hn⟩ := fun w hw ↦ by
    have hcyl := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM hw
    have heq := (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1
    have hmem' : C.toCoord w ∈ C.toCoord '' Ω ∩ boundaryCylinder n r₀ M ↔
        C.toCoord w ∈ {z | z ∈ boundaryCylinder n r₀ M ∧
          C.profile (tangentialCoord z) < verticalCoord z} := by rw [heq]
    simp only [mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord, mem_ofPred_eq] at hmem'
    rw [chartFlattenPhi_apply_zero hn C w, sub_pos]
    exact ⟨fun hwΩ ↦ (hmem'.mp ⟨hwΩ, hcyl⟩).2, fun hlt ↦ (hmem'.mpr ⟨hcyl, hlt⟩).1⟩
  have hν := TauCeti.PDE.c1OutwardNormal_eq_of_chart hΩ.isOpen isOpen_ball hV hΦUV
    (fun _ h ↦ h) (fun w _ ↦ chartFlattenPsi_Phi hn C w)
    (fun w _ ↦ chartFlattenPhi_Psi hn C w) (chartFlattenPhi_contDiff hn hcd).contDiffOn
    (chartFlattenPsi_contDiff hn hcd).contDiffOn hchart hy' hy'_fr
  have hphi_eq : (fun w ↦ Φ w ⟨0, hn⟩) = C.height := by
    ext w
    rw [chartFlattenPhi_apply_zero, BoundaryGraphChart.height_apply]
  have htp : tangentialCoord (C.toCoord (C.graphPoint y')) = y' := by
    simp [BoundaryGraphChart.graphPoint_apply]
  have hgrad : ∇ (fun w ↦ Φ w ⟨0, hn⟩) (C.graphPoint y') = C.inwardNormal y' := by
    rw [hphi_eq, C.gradient_height_eq hn hcd, htp]
  rw [hν, hgrad, BoundaryGraphChart.unitOutwardNormal_apply]

end ChartPrimitives

section DomainAndWitnesses

/-- Every bounded subset `Ω ⊆ ℝⁿ` has `closure Ω ⊆ ball 0 R` for some `R > 0`. -/
theorem exists_ball_containing_closure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) : ∃ R : ℝ, 0 < R ∧ closure Ω ⊆ ball 0 R := by
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  refine ⟨max R₀ 0 + 1, by positivity, (closure_minimal hR₀ isClosed_closedBall).trans ?_⟩
  intro _ hx
  exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith [le_max_left R₀ 0]))

/-- Every bounded `C^{1,γ}` domain has a finite Euclidean surface measure
`euclideanSurfaceMeasure Ω`. -/
theorem isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain
    {n k : ℕ} {γ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain k γ Ω) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  refine ⟨?_⟩
  rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
  have hlt :=
    TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
      hΩ.isBoundedLipschitzDomain
  rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet,
    inter_self] at hlt

/- Positive witness in `ℝ³`: the open unit ball `ball 0 1` is a bounded `C^{1,α}` domain with
strictly positive finite surface measure for every `0 ≤ α ≤ 1`. -/
example {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B ∧
      0 < TauCeti.PDE.euclideanSurfaceMeasure B (frontier B) ∧
      TauCeti.PDE.euclideanSurfaceMeasure B (frontier B) < ⊤ := by
  have hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ)
      (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl α.coe_nonneg hα one_pos 0
  exact ⟨hB,
    TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
      hB.isBoundedLipschitzDomain hB.nonempty,
    TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
      hB.isBoundedLipschitzDomain⟩

end DomainAndWitnesses

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
