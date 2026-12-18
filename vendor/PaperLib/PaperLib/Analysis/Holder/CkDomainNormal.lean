module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Topology.MetricSpace.Holder

/-!
# `C^1` Chart Bridge and Outward Normal Hölder Regularity for `C^{1,α}` Domains

This module bridges `TauCeti.PDE.IsBoundedCkHolderDomain k γ Ω` to `TauCeti.PDE.IsC1Domain`,
proves `α`-Hölder regularity of the canonical outward unit normal `TauCeti.PDE.c1OutwardNormal`
along `frontier Ω` for bounded `C^{1,α}` domains (`α ≤ 1`), packages the normal vector field in
`TauCeti.HolderSpace α (frontier Ω) ℝⁿ`, and provides the tangential differential of constant
functions along `frontier Ω`.

## Main declarations

* `HolderPotential.isC1Domain_of_isBoundedCkHolderDomain`: every bounded `C^{k,γ}` domain
  (`k ≥ 1`) satisfies `TauCeti.PDE.IsC1Domain`.
* `HolderPotential.holderOnWith_c1OutwardNormal_of_isBoundedCkHolderDomain`: `α`-Hölder bound on
  `TauCeti.PDE.c1OutwardNormal` along `frontier Ω` when `α ≤ 1`.
* `HolderPotential.c1OutwardNormalHolder`, `HolderPotential.c1OutwardNormalHolder_apply`:
  `TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n))` representative of the outward
  unit normal.
* `HolderPotential.hasFDerivWithinAt_const_inner_c1OutwardNormal`: any constant function on
  `frontier Ω` has tangential Fréchet derivative `innerSL ℝ (ν x)` within `frontier Ω`.

## Source correspondence

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapters 4 and 6.
-/

public section

noncomputable section

namespace HolderPotential

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Gradient NNReal RealInnerProductSpace

section ChartHelpers

private def tangentialCoordCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ tangentialCoord x
      map_add' := fun x y ↦ tangentialCoord_add x y
      map_smul' := fun c x ↦ by ext i; simp }
    1 (fun x ↦ by
      change ‖tangentialCoord x‖ ≤ 1 * ‖x‖
      rw [one_mul]; exact norm_tangentialCoord_le x)

@[simp] private theorem tangentialCoordCLM_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    tangentialCoordCLM n x = tangentialCoord x := rfl

private lemma verticalCoord_smul' {n : ℕ} (hn : 0 < n) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : verticalCoord (c • x) = c • verticalCoord x := by
  rw [verticalCoord_apply_of_pos hn, verticalCoord_apply_of_pos hn, PiLp.smul_apply]

private def verticalCoordCLM {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ verticalCoord x
      map_add' := fun x y ↦ verticalCoord_add x y
      map_smul' := fun c x ↦ verticalCoord_smul' hn c x }
    1 (fun x ↦ by
      change ‖verticalCoord x‖ ≤ 1 * ‖x‖
      rw [one_mul, verticalCoord_apply_of_pos hn, Real.norm_eq_abs]
      exact PiLp.norm_apply_le x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)

@[simp] private theorem verticalCoordCLM_apply {n : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) :
    verticalCoordCLM hn x = verticalCoord x := rfl

private def joinVerticalCLM {n : ℕ} (hn : 0 < n) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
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

@[simp] private theorem joinVerticalCLM_apply {n : ℕ} (hn : 0 < n) (r : ℝ) :
    joinVerticalCLM hn r = @euclideanSplitJoin n 0 r := rfl

private def joinTangentialCLM {n : ℕ} (hn : 0 < n) :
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

@[simp] private theorem joinTangentialCLM_apply {n : ℕ} (hn : 0 < n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    joinTangentialCLM hn y' = @euclideanSplitJoin n y' 0 := rfl

private lemma euclideanSplitJoin_eq_add {n : ℕ} (hn : 0 < n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (r : ℝ) :
    @euclideanSplitJoin n y' r = joinTangentialCLM hn y' + joinVerticalCLM hn r := by
  ext i
  by_cases hi : i.1 < n - 1 <;> simp [euclideanSplitJoin_apply, hi]

private def putHeadCLM {n : ℕ} (hn : 0 < n) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun r ↦ EuclideanSpace.single ⟨0, hn⟩ r
      map_add' := fun a b ↦ by
        ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
      map_smul' := fun c a ↦ by
        ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi] }
    1 (fun r ↦ by
      change ‖(EuclideanSpace.single ⟨0, hn⟩ r : EuclideanSpace ℝ (Fin n))‖ ≤ 1 * ‖r‖
      rw [one_mul, PiLp.norm_single])

@[simp] private theorem putHeadCLM_apply {n : ℕ} (hn : 0 < n) (r : ℝ) :
    putHeadCLM hn r = EuclideanSpace.single ⟨0, hn⟩ r := rfl

private def putTailCLM {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun y' ↦ WithLp.toLp 2 fun i : Fin n ↦
        if hi : i.1 = 0 then 0 else y' ⟨i.1 - 1, by omega⟩
      map_add' := fun a b ↦ by
        ext i; by_cases hi : i.1 = 0 <;> simp [hi]
      map_smul' := fun c a ↦ by
        ext i; by_cases hi : i.1 = 0 <;> simp [hi] }
    1 (fun y' ↦ by
      change ‖WithLp.toLp 2 fun i : Fin n ↦
        if hi : i.1 = 0 then 0 else y' ⟨i.1 - 1, by omega⟩‖ ≤ 1 * ‖y'‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      let f : Fin (n - 1) → Fin n := fun k ↦ ⟨k.1 + 1, by omega⟩
      have hf_inj : Function.Injective f := fun a b h ↦
        Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
      have hsum : (∑ i : Fin n, (if hi : i.1 = 0 then (0 : ℝ) else y' ⟨i.1 - 1, by omega⟩) ^ 2) =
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

@[simp] private theorem putTailCLM_apply {n : ℕ} (hn : 0 < n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin n) :
    putTailCLM hn y' i = if hi : i.1 = 0 then 0 else y' ⟨i.1 - 1, by omega⟩ := rfl

private def getHeadCLM {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ y ⟨0, hn⟩
      map_add' := fun a b ↦ rfl
      map_smul' := fun c a ↦ rfl }
    1 (fun y ↦ by
      change ‖y ⟨0, hn⟩‖ ≤ 1 * ‖y‖
      rw [one_mul, Real.norm_eq_abs]
      exact PiLp.norm_apply_le y ⟨0, hn⟩)

@[simp] private theorem getHeadCLM_apply {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    getHeadCLM hn y = y ⟨0, hn⟩ := rfl

private def getTailCLM {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 fun k : Fin (n - 1) ↦ y ⟨k.1 + 1, by omega⟩
      map_add' := fun a b ↦ by ext k; rfl
      map_smul' := fun c a ↦ by ext k; rfl }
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

@[simp] private theorem getTailCLM_apply {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n))
    (k : Fin (n - 1)) :
    getTailCLM hn y k = y ⟨k.1 + 1, by omega⟩ := rfl

private def chartPhi {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  putHeadCLM hn (verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x))) +
    putTailCLM hn (tangentialCoord (C.toCoord x))

private def chartPsi {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  C.fromCoord (joinTangentialCLM hn (getTailCLM hn y) +
    joinVerticalCLM hn (getHeadCLM hn y + C.profile (getTailCLM hn y)))

private lemma chartPhi_apply_zero {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (x : EuclideanSpace ℝ (Fin n)) :
    chartPhi hn C x ⟨0, hn⟩ =
      verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)) := by
  simp [chartPhi]

private lemma chartPsi_chartPhi {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (x : EuclideanSpace ℝ (Fin n)) : chartPsi hn C (chartPhi hn C x) = x := by
  have hhead : getHeadCLM hn (chartPhi hn C x) =
      verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)) :=
    chartPhi_apply_zero hn C x
  have htail : getTailCLM hn (chartPhi hn C x) = tangentialCoord (C.toCoord x) := by
    ext k
    rw [getTailCLM_apply]
    have hne : (⟨k.1 + 1, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ :=
      Fin.ne_of_val_ne (Nat.succ_ne_zero k.1)
    have hnz : (⟨k.1 + 1, by omega⟩ : Fin n).1 ≠ 0 := Nat.succ_ne_zero k.1
    have hidx : (⟨(⟨k.1 + 1, by omega⟩ : Fin n).1 - 1, by omega⟩ : Fin (n - 1)) = k := Fin.ext rfl
    simp only [chartPhi, PiLp.add_apply, putHeadCLM_apply, PiLp.single_apply, hne, ↓reduceIte,
      zero_add, putTailCLM_apply, dite_eq_right hnz, hidx]
  rw [chartPsi, hhead, htail, sub_add_cancel, ← euclideanSplitJoin_eq_add hn,
    euclideanSplitJoin_tangentialCoord_verticalCoord, C.fromCoord_toCoord]

private lemma chartPhi_chartPsi {n : ℕ} (hn : 0 < n) (C : BoundaryGraphChart n)
    (y : EuclideanSpace ℝ (Fin n)) : chartPhi hn C (chartPsi hn C y) = y := by
  have hto : C.toCoord (chartPsi hn C y) =
      @euclideanSplitJoin n (getTailCLM hn y) (getHeadCLM hn y + C.profile (getTailCLM hn y)) := by
    rw [chartPsi, C.toCoord_fromCoord, ← euclideanSplitJoin_eq_add hn]
  have htan : tangentialCoord (C.toCoord (chartPsi hn C y)) = getTailCLM hn y := by
    rw [hto, tangentialCoord_euclideanSplitJoin]
  have hvert : verticalCoord (C.toCoord (chartPsi hn C y)) =
      getHeadCLM hn y + C.profile (getTailCLM hn y) := by
    rw [hto, verticalCoord_euclideanSplitJoin hn]
  ext i
  by_cases hi : i.1 = 0
  · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
    subst hi0
    rw [chartPhi_apply_zero, htan, hvert, add_sub_cancel_right, getHeadCLM_apply]
  · have hii : i ≠ ⟨0, hn⟩ := fun h ↦ hi (congrArg Fin.val h)
    simp only [chartPhi, PiLp.add_apply, putHeadCLM_apply, PiLp.single_apply, hii, ↓reduceIte,
      zero_add, putTailCLM_apply, dite_eq_right hi, htan, getTailCLM_apply]
    exact congrArg y (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)))

private lemma toCoord_contDiff {n : ℕ} (C : BoundaryGraphChart n) :
    ContDiff ℝ 1 C.toCoord := by
  have heq : C.toCoord = fun x ↦ C.rotation.toContinuousLinearMap (x - C.center) := by
    ext x; simp [BoundaryGraphChart.toCoord_apply]
  rw [heq]
  exact (C.rotation.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)).of_le
    le_top

private lemma fromCoord_contDiff {n : ℕ} (C : BoundaryGraphChart n) :
    ContDiff ℝ 1 C.fromCoord := by
  have heq : C.fromCoord = fun y ↦ C.center + C.rotation.symm.toContinuousLinearMap y := by
    ext y; simp [BoundaryGraphChart.fromCoord_apply]
  rw [heq]
  exact (contDiff_const.add C.rotation.symm.toContinuousLinearMap.contDiff).of_le le_top

private lemma chartPhi_contDiff {n : ℕ} (hn : 0 < n) {C : BoundaryGraphChart n}
    (hcd : ContDiff ℝ 1 C.profile) : ContDiff ℝ 1 (chartPhi hn C) := by
  have h1 : ContDiff ℝ 1 (fun x ↦ verticalCoordCLM hn (C.toCoord x) -
      C.profile (tangentialCoordCLM n (C.toCoord x))) :=
    ((verticalCoordCLM hn).contDiff.of_le le_top |>.comp (toCoord_contDiff C)).sub
      (hcd.comp ((tangentialCoordCLM n).contDiff.of_le le_top |>.comp (toCoord_contDiff C)))
  have h2 : ContDiff ℝ 1 (fun x ↦ tangentialCoordCLM n (C.toCoord x)) :=
    (tangentialCoordCLM n).contDiff.of_le le_top |>.comp (toCoord_contDiff C)
  exact ((putHeadCLM hn).contDiff.of_le le_top |>.comp h1).add
    ((putTailCLM hn).contDiff.of_le le_top |>.comp h2)

private lemma chartPsi_contDiff {n : ℕ} (hn : 0 < n) {C : BoundaryGraphChart n}
    (hcd : ContDiff ℝ 1 C.profile) : ContDiff ℝ 1 (chartPsi hn C) := by
  have htail : ContDiff ℝ 1 (getTailCLM hn) := (getTailCLM hn).contDiff.of_le le_top
  have hhead : ContDiff ℝ 1 (getHeadCLM hn) := (getHeadCLM hn).contDiff.of_le le_top
  have hinner : ContDiff ℝ 1 fun y ↦ joinTangentialCLM hn (getTailCLM hn y) +
      joinVerticalCLM hn (getHeadCLM hn y + C.profile (getTailCLM hn y)) :=
    ((joinTangentialCLM hn).contDiff.of_le le_top |>.comp htail).add
      ((joinVerticalCLM hn).contDiff.of_le le_top |>.comp (hhead.add (hcd.comp htail)))
  exact (fromCoord_contDiff C).comp hinner

private lemma chart_iff_mem {n : ℕ} (hn : 0 < n) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {C : BoundaryGraphChart n} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hcent : C.center = x₀) (hmatch : C.MatchesCylinder r₀ M Ω)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ ball x₀ r₀) :
    w ∈ Ω ↔ 0 < chartPhi hn C w ⟨0, hn⟩ := by
  have hw_ball : w ∈ ball C.center r₀ := by rwa [hcent]
  have hcyl := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM hw_ball
  have heq := (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1
  have hmem : C.toCoord w ∈ C.toCoord '' Ω ∩ boundaryCylinder n r₀ M ↔
      C.toCoord w ∈ {z | z ∈ boundaryCylinder n r₀ M ∧
        C.profile (tangentialCoord z) < verticalCoord z} := by rw [heq]
  simp only [mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord, mem_ofPred_eq] at hmem
  rw [chartPhi_apply_zero hn C w, sub_pos]
  exact ⟨fun hwΩ ↦ (hmem.mp ⟨hwΩ, hcyl⟩).2, fun hlt ↦ (hmem.mpr ⟨hcyl, hlt⟩).1⟩

private lemma fderiv_chartPhi_zero_eq {n : ℕ} (hn : 0 < n) {C : BoundaryGraphChart n}
    (hcd : ContDiff ℝ 1 C.profile) (w : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x ↦ chartPhi hn C x ⟨0, hn⟩)
      ((verticalCoordCLM hn -
        (fderiv ℝ C.profile (tangentialCoord (C.toCoord w))).comp
          (tangentialCoordCLM n)).comp C.rotation.toContinuousLinearMap) w := by
  have hfun : (fun x ↦ chartPhi hn C x ⟨0, hn⟩) =
      fun x ↦ verticalCoordCLM hn (C.toCoord x) -
        C.profile (tangentialCoordCLM n (C.toCoord x)) := by
    ext x; exact chartPhi_apply_zero hn C x
  rw [hfun]
  have hto : HasFDerivAt C.toCoord C.rotation.toContinuousLinearMap w := by
    have heq : C.toCoord = fun x ↦ C.rotation.toContinuousLinearMap (x - C.center) := by
      ext x; simp [BoundaryGraphChart.toCoord_apply]
    rw [heq]
    exact (C.rotation.toContinuousLinearMap.hasFDerivAt.comp w
      ((hasFDerivAt_id w).sub_const C.center)).congr_fderiv
      (C.rotation.toContinuousLinearMap.comp_id)
  have h1 : HasFDerivAt (fun x ↦ verticalCoordCLM hn (C.toCoord x))
      ((verticalCoordCLM hn).comp C.rotation.toContinuousLinearMap) w :=
    (verticalCoordCLM hn).hasFDerivAt.comp w hto
  have h2 : HasFDerivAt (fun x ↦ C.profile (tangentialCoordCLM n (C.toCoord x)))
      (((fderiv ℝ C.profile (tangentialCoord (C.toCoord w))).comp
        (tangentialCoordCLM n)).comp C.rotation.toContinuousLinearMap) w :=
    ((hcd.differentiable one_ne_zero _).hasFDerivAt.comp _
      (tangentialCoordCLM n).hasFDerivAt).comp w hto
  refine (h1.sub h2).congr_fderiv ?_
  ext v; simp

private lemma one_le_norm_grad_chartPhi_zero {n : ℕ} (hn : 0 < n) {C : BoundaryGraphChart n}
    (hcd : ContDiff ℝ 1 C.profile) (w : EuclideanSpace ℝ (Fin n)) :
    1 ≤ ‖∇ (fun x ↦ chartPhi hn C x ⟨0, hn⟩) w‖ := by
  let eLast : EuclideanSpace ℝ (Fin n) := @euclideanSplitJoin n 0 1
  have heLast_norm : ‖eLast‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_euclideanSplitJoin hn, norm_zero]
    ring
  let v : EuclideanSpace ℝ (Fin n) := C.rotation.symm eLast
  have hv_norm : ‖v‖ = 1 := by simpa [v, C.rotation.symm.norm_map] using heLast_norm
  have hfd := fderiv_chartPhi_zero_eq hn hcd w
  have hinner : ⟪∇ (fun x ↦ chartPhi hn C x ⟨0, hn⟩) w, v⟫_ℝ = 1 := by
    rw [inner_gradient_left, hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, v,
      LinearIsometryEquiv.apply_symm_apply, verticalCoordCLM_apply, tangentialCoordCLM_apply,
      eLast, verticalCoord_euclideanSplitJoin hn, tangentialCoord_euclideanSplitJoin, map_zero,
      sub_zero]
  have hcs := abs_real_inner_le_norm (∇ (fun x ↦ chartPhi hn C x ⟨0, hn⟩) w) v
  rw [hinner, abs_one, hv_norm, mul_one] at hcs
  exact hcs

private lemma lipschitzOnWith_neg_normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) :
    LipschitzOnWith (2 / c).toNNReal (fun v : E ↦ -(‖v‖⁻¹ • v)) {v : E | c ≤ ‖v‖} := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have hu0 : 0 < ‖u‖ := lt_of_lt_of_le hc hu
  have hv0 : 0 < ‖v‖ := lt_of_lt_of_le hc hv
  rw [show -(‖u‖⁻¹ • u) - -(‖v‖⁻¹ • v) = ‖u‖⁻¹ • (v - u) + (‖v‖⁻¹ - ‖u‖⁻¹) • v by
    rw [neg_sub_neg, smul_sub, sub_smul]; abel]
  have h1 : ‖‖u‖⁻¹ • (v - u)‖ ≤ c⁻¹ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hu) (norm_nonneg _)
  have h2 : ‖(‖v‖⁻¹ - ‖u‖⁻¹) • v‖ ≤ c⁻¹ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖v‖⁻¹ - ‖u‖⁻¹ = (‖u‖ - ‖v‖) / (‖u‖ * ‖v‖) by
      field_simp [hu0.ne', hv0.ne'], abs_div, abs_of_pos (mul_pos hu0 hv0)]
    calc |‖u‖ - ‖v‖| / (‖u‖ * ‖v‖) * ‖v‖ = |‖u‖ - ‖v‖| * ‖u‖⁻¹ := by field_simp [hv0.ne']
      _ ≤ ‖u - v‖ * c⁻¹ := mul_le_mul (abs_norm_sub_norm_le u v) (inv_anti₀ hc hu)
          (inv_nonneg.mpr hu0.le) (norm_nonneg _)
      _ = c⁻¹ * ‖u - v‖ := mul_comm _ _
  calc _ ≤ c⁻¹ * ‖u - v‖ + c⁻¹ * ‖u - v‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = 2 / c * ‖u - v‖ := by ring

end ChartHelpers

section DomainAndNormalRegularity

/-- Every bounded `C^{k,γ}` domain (`k ≥ 1`) in `ℝⁿ` (`n ≥ 2`) is a `C¹` domain in the sense of
`TauCeti.PDE.IsC1Domain`. -/
theorem isC1Domain_of_isBoundedCkHolderDomain {n k : ℕ} {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain k γ Ω) :
    TauCeti.PDE.IsC1Domain (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  obtain ⟨_, hbdd, hne, r₀, M, hck⟩ :=
    TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ.isBoundedCkHolderDomain_one_zero
  rcases MeasureTheory.hasCkHolderBoundary_iff.mp hck with
    ⟨_, _, _, _, hr₀, hM, hopen, hcharts⟩
  refine (TauCeti.PDE.isC1Domain_iff hn Ω).mpr ⟨hopen, hbdd, hne, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨C, hcent, _, hcd, _, _, hmatch⟩ := hcharts x₀ hx₀
  let Φ := chartPhi hn C
  let Ψ := chartPsi hn C
  let U : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ r₀
  let V : Set (EuclideanSpace ℝ (Fin n)) := Ψ ⁻¹' U
  have hΨ_cont : Continuous Ψ := (chartPsi_contDiff hn hcd).continuous
  refine ⟨U, V, Φ, Ψ, isOpen_ball, isOpen_ball.preimage hΨ_cont, mem_ball_self hr₀,
    fun x hx ↦ ?_, fun _ hy ↦ hy, fun x _ ↦ chartPsi_chartPhi hn C x,
    fun y _ ↦ chartPhi_chartPsi hn C y, (chartPhi_contDiff hn hcd).contDiffOn,
    (chartPsi_contDiff hn hcd).contDiffOn,
    fun w hw ↦ chart_iff_mem hn hr₀ hM.le hcent hmatch hw⟩
  change Ψ (Φ x) ∈ U
  dsimp only [Ψ, Φ]
  rwa [chartPsi_chartPhi]

/-- On any bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ` (`α ≤ 1`), the canonical outward unit normal
`TauCeti.PDE.c1OutwardNormal hn Ω` is `α`-Hölder on `frontier Ω`. -/
theorem holderOnWith_c1OutwardNormal_of_isBoundedCkHolderDomain {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hα : (α : ℝ) ≤ 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ K : ℝ≥0, HolderOnWith K α
      (TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω)
      (frontier Ω) := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  by_cases hα0 : (α : ℝ) = 0
  · have hα_eq : α = 0 := NNReal.eq hα0
    subst hα_eq
    refine ⟨2, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm]
    simp only [NNReal.coe_zero, Real.rpow_zero, mul_one, NNReal.coe_ofNat]
    calc
      ‖TauCeti.PDE.c1OutwardNormal hn Ω x - TauCeti.PDE.c1OutwardNormal hn Ω y‖
        ≤ ‖TauCeti.PDE.c1OutwardNormal hn Ω x‖ + ‖TauCeti.PDE.c1OutwardNormal hn Ω y‖ :=
          norm_sub_le _ _
      _ = 2 := by
          rw [TauCeti.PDE.norm_c1OutwardNormal hC1 hx, TauCeti.PDE.norm_c1OutwardNormal hC1 hy]
          norm_num
  · have hα_pos : 0 < (α : ℝ) := lt_of_le_of_ne α.coe_nonneg (Ne.symm hα0)
    obtain ⟨_, _, _, r₀, M, hck⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ
    rcases MeasureTheory.hasCkHolderBoundary_iff.mp hck with
      ⟨_, _, _, _, hr₀, hM, hopen, hcharts⟩
    have hloc : ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, dist x y < r₀ / 2 →
        dist (TauCeti.PDE.c1OutwardNormal hn Ω x) (TauCeti.PDE.c1OutwardNormal hn Ω y) ≤
          (2 * M) * dist x y ^ (α : ℝ) := by
      intro x hx y hy hxy
      obtain ⟨C, hcent, _, hcd, _, hhol, hmatch⟩ := hcharts x hx
      let Φ := chartPhi hn C
      let Ψ := chartPsi hn C
      let U : Set (EuclideanSpace ℝ (Fin n)) := ball x r₀
      let V : Set (EuclideanSpace ℝ (Fin n)) := Ψ ⁻¹' U
      have hxU : x ∈ U := mem_ball_self hr₀
      have hyU : y ∈ U := mem_ball.mpr (by rw [dist_comm]; exact hxy.trans (half_lt_self hr₀))
      have hV : IsOpen V := isOpen_ball.preimage (chartPsi_contDiff hn hcd).continuous
      have hΦUV : MapsTo Φ U V := fun w hw ↦ by
        change Ψ (Φ w) ∈ U; dsimp only [Ψ, Φ]; rwa [chartPsi_chartPhi]
      have hchart : ∀ w ∈ U, w ∈ Ω ↔ 0 < Φ w ⟨0, hn⟩ := fun w hw ↦
        chart_iff_mem hn hr₀ hM.le hcent hmatch hw
      have hνx := TauCeti.PDE.c1OutwardNormal_eq_of_chart hopen isOpen_ball hV hΦUV (fun _ h ↦ h)
        (fun w _ ↦ chartPsi_chartPhi hn C w) (fun w _ ↦ chartPhi_chartPsi hn C w)
        (chartPhi_contDiff hn hcd).contDiffOn (chartPsi_contDiff hn hcd).contDiffOn hchart hxU hx
      have hνy := TauCeti.PDE.c1OutwardNormal_eq_of_chart hopen isOpen_ball hV hΦUV (fun _ h ↦ h)
        (fun w _ ↦ chartPsi_chartPhi hn C w) (fun w _ ↦ chartPhi_chartPsi hn C w)
        (chartPhi_contDiff hn hcd).contDiffOn (chartPsi_contDiff hn hcd).contDiffOn hchart hyU hy
      rw [hνx, hνy]
      let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun w ↦ ∇ (fun z ↦ Φ z ⟨0, hn⟩) w
      have hlip_norm := (lipschitzOnWith_neg_normalize (E := EuclideanSpace ℝ (Fin n))
        one_pos).dist_le_mul (g x) (one_le_norm_grad_chartPhi_zero hn hcd x)
        (g y) (one_le_norm_grad_chartPhi_zero hn hcd y)
      rw [Real.coe_toNNReal _ (by positivity)] at hlip_norm
      have hg_dist : dist (g x) (g y) ≤ M * dist x y ^ (α : ℝ) := by
        have hfdx := fderiv_chartPhi_zero_eq hn hcd x
        have hfdy := fderiv_chartPhi_zero_eq hn hcd y
        change dist ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          (fderiv ℝ (fun z ↦ Φ z ⟨0, hn⟩) x))
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          (fderiv ℝ (fun z ↦ Φ z ⟨0, hn⟩) y)) ≤ M * dist x y ^ (α : ℝ)
        rw [LinearIsometryEquiv.dist_map, hfdx.fderiv, hfdy.fderiv, dist_eq_norm]
        have hsub :
            (verticalCoordCLM hn -
              (fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp
                (tangentialCoordCLM n)).comp C.rotation.toContinuousLinearMap -
            (verticalCoordCLM hn -
              (fderiv ℝ C.profile (tangentialCoord (C.toCoord y))).comp
                (tangentialCoordCLM n)).comp C.rotation.toContinuousLinearMap =
            -((fderiv ℝ C.profile (tangentialCoord (C.toCoord x)) -
              fderiv ℝ C.profile (tangentialCoord (C.toCoord y))).comp
              ((tangentialCoordCLM n).comp C.rotation.toContinuousLinearMap)) := by
          ext v; simp
        rw [hsub, norm_neg]
        have hrot_norm : ‖(tangentialCoordCLM n).comp C.rotation.toContinuousLinearMap‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
          rw [one_mul, ContinuousLinearMap.comp_apply, tangentialCoordCLM_apply]
          exact (norm_tangentialCoord_le _).trans_eq (C.rotation.norm_map v)
        have hprof : ‖fderiv ℝ C.profile (tangentialCoord (C.toCoord x)) -
            fderiv ℝ C.profile (tangentialCoord (C.toCoord y))‖ ≤
            M * ‖tangentialCoord (C.toCoord x) - tangentialCoord (C.toCoord y)‖ ^ (α : ℝ) := by
          have h1 := hhol hα_pos (tangentialCoord (C.toCoord x)) (tangentialCoord (C.toCoord y))
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
          have hu : ‖(fderiv ℝ C.profile (tangentialCoord (C.toCoord x)) -
              fderiv ℝ C.profile (tangentialCoord (C.toCoord y))) u‖ =
              ‖(iteratedFDeriv ℝ 1 C.profile (tangentialCoord (C.toCoord x)) -
                iteratedFDeriv ℝ 1 C.profile (tangentialCoord (C.toCoord y)))
                (fun _ : Fin 1 ↦ u)‖ := by
            simp [iteratedFDeriv_one_apply]
          rw [hu]
          calc
            ‖(iteratedFDeriv ℝ 1 C.profile (tangentialCoord (C.toCoord x)) -
                iteratedFDeriv ℝ 1 C.profile (tangentialCoord (C.toCoord y)))
                (fun _ : Fin 1 ↦ u)‖
              ≤ ‖iteratedFDeriv ℝ 1 C.profile (tangentialCoord (C.toCoord x)) -
                  iteratedFDeriv ℝ 1 C.profile (tangentialCoord (C.toCoord y))‖ *
                  ∏ _ : Fin 1, ‖u‖ := ContinuousMultilinearMap.le_opNorm _ _
            _ = ‖iteratedFDeriv ℝ 1 C.profile (tangentialCoord (C.toCoord x)) -
                  iteratedFDeriv ℝ 1 C.profile (tangentialCoord (C.toCoord y))‖ * ‖u‖ := by simp
            _ ≤ (M * ‖tangentialCoord (C.toCoord x) - tangentialCoord (C.toCoord y)‖ ^
                  (α : ℝ)) * ‖u‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg u)
        have htan_dist : ‖tangentialCoord (C.toCoord x) - tangentialCoord (C.toCoord y)‖ ≤
            dist x y := by
          have hst : tangentialCoord (C.toCoord x) - tangentialCoord (C.toCoord y) =
              tangentialCoord (C.rotation (x - y)) := by
            rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply]
            ext i; simp [map_sub]
          rw [hst, dist_eq_norm]
          exact (norm_tangentialCoord_le _).trans_eq (C.rotation.norm_map _)
        calc
          ‖(fderiv ℝ C.profile (tangentialCoord (C.toCoord x)) -
              fderiv ℝ C.profile (tangentialCoord (C.toCoord y))).comp
              ((tangentialCoordCLM n).comp C.rotation.toContinuousLinearMap)‖
            ≤ ‖fderiv ℝ C.profile (tangentialCoord (C.toCoord x)) -
                fderiv ℝ C.profile (tangentialCoord (C.toCoord y))‖ *
                ‖(tangentialCoordCLM n).comp C.rotation.toContinuousLinearMap‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ C.profile (tangentialCoord (C.toCoord x)) -
                fderiv ℝ C.profile (tangentialCoord (C.toCoord y))‖ * 1 := by gcongr
          _ = ‖fderiv ℝ C.profile (tangentialCoord (C.toCoord x)) -
                fderiv ℝ C.profile (tangentialCoord (C.toCoord y))‖ := mul_one _
          _ ≤ M * ‖tangentialCoord (C.toCoord x) - tangentialCoord (C.toCoord y)‖ ^ (α : ℝ) :=
              hprof
          _ ≤ M * dist x y ^ (α : ℝ) := by
              gcongr
      refine hlip_norm.trans ?_
      have : (2 / (1 : ℝ)) * dist (g x) (g y) ≤ (2 * M) * dist x y ^ (α : ℝ) := by
        calc
          (2 / (1 : ℝ)) * dist (g x) (g y) = 2 * dist (g x) (g y) := by ring
          _ ≤ 2 * (M * dist x y ^ (α : ℝ)) := by gcongr
          _ = (2 * M) * dist x y ^ (α : ℝ) := by ring
      exact this
    have hD : ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
        dist (TauCeti.PDE.c1OutwardNormal hn Ω x) (TauCeti.PDE.c1OutwardNormal hn Ω y) ≤
          ((2 : ℝ≥0) : ℝ) := by
      intro x hx y hy
      rw [dist_eq_norm, NNReal.coe_ofNat]
      calc
        ‖TauCeti.PDE.c1OutwardNormal hn Ω x - TauCeti.PDE.c1OutwardNormal hn Ω y‖
          ≤ ‖TauCeti.PDE.c1OutwardNormal hn Ω x‖ + ‖TauCeti.PDE.c1OutwardNormal hn Ω y‖ :=
            norm_sub_le _ _
        _ = 2 := by
            rw [TauCeti.PDE.norm_c1OutwardNormal hC1 hx, TauCeti.PDE.norm_c1OutwardNormal hC1 hy]
            norm_num
    let δ : ℝ≥0 := ⟨r₀ / 2, by positivity⟩
    have hδ : 0 < δ := by change 0 < r₀ / 2; positivity
    exact ⟨_, HolderOnWith.of_dist_lt_of_dist_le (K := (2 * M).toNNReal) (D := 2) hδ
      (fun x hx y hy hxy ↦ by
        rw [Real.coe_toNNReal _ (by positivity)]
        exact hloc x hx y hy hxy) hD⟩

/-- The outward unit normal on `frontier Ω` packaged in `TauCeti.HolderSpace α (frontier Ω) ℝⁿ`.
-/
def c1OutwardNormalHolder {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hα : (α : ℝ) ≤ 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
  let hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  let hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  let bcf : BoundedContinuousFunction (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x : frontier Ω ↦ TauCeti.PDE.c1OutwardNormal hn Ω x.1,
        (TauCeti.PDE.continuousOn_c1OutwardNormal hC1).comp_continuous
          continuous_subtype_val fun x ↦ x.2⟩
      2 fun x y ↦ by
        change dist (TauCeti.PDE.c1OutwardNormal hn Ω x.1)
          (TauCeti.PDE.c1OutwardNormal hn Ω y.1) ≤ 2
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by
          rw [TauCeti.PDE.norm_c1OutwardNormal hC1 x.2, TauCeti.PDE.norm_c1OutwardNormal hC1 y.2]
          norm_num)
  have hmem : MemHolder α (bcf : frontier Ω → EuclideanSpace ℝ (Fin n)) := by
    obtain ⟨K, hK⟩ := holderOnWith_c1OutwardNormal_of_isBoundedCkHolderDomain hα hΩ
    have hK' : HolderWith K α (bcf : frontier Ω → EuclideanSpace ℝ (Fin n)) := by
      refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
      exact (holderOnWith_iff_dist_le.mp hK) x.1 x.2 y.1 y.2
    exact hK'.memHolder
  TauCeti.HolderSpace.ofBoundedContinuousFunction bcf hmem

@[simp] theorem c1OutwardNormalHolder_apply {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hα : (α : ℝ) ≤ 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (x : frontier Ω) :
    c1OutwardNormalHolder hα hΩ x =
      TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x.1 :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- The zero function has Fréchet derivative `innerSL ℝ (c1OutwardNormal hn Ω x)` within
`frontier Ω` at every `x ∈ frontier Ω` of a bounded `C^{1,α}` domain. -/
theorem hasFDerivWithinAt_const_inner_c1OutwardNormal {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    HasFDerivWithinAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
      (innerSL ℝ (TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x))
      (frontier Ω) x := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  obtain ⟨_, _, _, r₀, M, hck⟩ :=
    TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ.isBoundedCkHolderDomain_one_zero
  rcases MeasureTheory.hasCkHolderBoundary_iff.mp hck with
    ⟨_, _, _, _, hr₀, hM, hopen, hcharts⟩
  obtain ⟨C, hcent, _, hcd, _, _, hmatch⟩ := hcharts x hx
  let Φ := chartPhi hn C
  let Ψ := chartPsi hn C
  let U : Set (EuclideanSpace ℝ (Fin n)) := ball x r₀
  let V : Set (EuclideanSpace ℝ (Fin n)) := Ψ ⁻¹' U
  have hxU : x ∈ U := mem_ball_self hr₀
  have hV : IsOpen V := isOpen_ball.preimage (chartPsi_contDiff hn hcd).continuous
  have hΦUV : MapsTo Φ U V := fun w hw ↦ by
    change Ψ (Φ w) ∈ U; dsimp only [Ψ, Φ]; rwa [chartPsi_chartPhi]
  have hchart : ∀ w ∈ U, w ∈ Ω ↔ 0 < Φ w ⟨0, hn⟩ := fun w hw ↦
    chart_iff_mem hn hr₀ hM.le hcent hmatch hw
  have hν := TauCeti.PDE.c1OutwardNormal_eq_of_chart hopen isOpen_ball hV hΦUV (fun _ h ↦ h)
    (fun w _ ↦ chartPsi_chartPhi hn C w) (fun w _ ↦ chartPhi_chartPsi hn C w)
    (chartPhi_contDiff hn hcd).contDiffOn (chartPsi_contDiff hn hcd).contDiffOn hchart hxU hx
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ Φ w ⟨0, hn⟩
  have hfd : HasFDerivAt f (innerSL ℝ (∇ f x)) x := by
    have heq : innerSL ℝ (∇ f x) = fderiv ℝ f x := by
      ext v; rw [innerSL_apply_apply, inner_gradient_left]
    rw [heq]
    exact (fderiv_chartPhi_zero_eq hn hcd x).congr_fderiv
      ((fderiv_chartPhi_zero_eq hn hcd x).fderiv.symm)
  have hfr_zero : ∀ w ∈ ball x r₀ ∩ frontier Ω, f w = 0 := fun w ⟨hw_ball, hw_fr⟩ ↦ by
    have hw_ball' : w ∈ ball C.center r₀ := by rwa [hcent]
    have hinter := C.inter_ball_frontier_eq hmatch hr₀ hM.le
    have hmem : w ∈ {z | z ∈ ball C.center r₀ ∧
        verticalCoord (C.toCoord z) = C.profile (tangentialCoord (C.toCoord z))} := by
      rw [← hinter]; exact ⟨hw_ball', hw_fr⟩
    dsimp only [mem_ofPred_eq] at hmem
    dsimp only [f, Φ]
    rw [chartPhi_apply_zero, hmem.2, sub_self]
  let c : ℝ := -(‖∇ f x‖⁻¹)
  have hsc : HasFDerivAt (fun w ↦ c * f w) (c • innerSL ℝ (∇ f x)) x := hfd.const_smul c
  have hev : (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) =ᶠ[𝓝[frontier Ω] x]
      fun w ↦ c * f w := by
    filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxU))
      self_mem_nhdsWithin] with w ⟨hw_ball, hw_fr⟩
    rw [hfr_zero w ⟨hw_ball, hw_fr⟩, mul_zero]
  have h0_val : (0 : ℝ) = c * f x := by rw [hfr_zero x ⟨hxU, hx⟩, mul_zero]
  have hfderiv_eq : innerSL ℝ (TauCeti.PDE.c1OutwardNormal hn Ω x) = c • innerSL ℝ (∇ f x) := by
    rw [hν]
    ext v
    simp only [c, f, innerSL_apply_apply, smul_apply, smul_eq_mul, inner_neg_left,
      real_inner_smul_left]
    ring
  rw [hfderiv_eq]
  exact hsc.hasFDerivWithinAt.congr_of_eventuallyEq hev h0_val

end DomainAndNormalRegularity

end HolderPotential

end
