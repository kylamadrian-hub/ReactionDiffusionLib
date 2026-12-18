/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.LinearAlgebra.Trace

import PaperLib.Analysis.Calculus.FullSpaceDivergence
import PaperLib.Analysis.Holder.CkDomainNormal
import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryNormal
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.ProdHalfSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Normal-Chord Bounds, Divergence Identities, and Shifted-Epigraph Formula

This module provides reusable `C^{1,α}` normal-chord bounds, finite-sum and affine-isometry rules
for `MeasureTheory.fderivDivergence`, and the shifted-epigraph divergence formula under standard
Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.abs_inner_sub_c1OutwardNormal_le`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.abs_inner_sub_c1OutwardNormal_left_le`:
  normal-chord bounds
  `|⟪x - y, ν_Ω(y)⟫| ≤ C * ‖x - y‖^{1 + α}` and `|⟪x - y, ν_Ω(x)⟫| ≤ C * ‖x - y‖^{1 + α}`
  for `x, y ∈ ∂Ω`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.fderivDivergence_sum` and
  `fderivDivergence_eq_trace_comp_affineIsometryEquiv`:
  finite-sum additivity and affine-isometry trace invariance for
  `MeasureTheory.fderivDivergence`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.integral_epigraph_trace_fderiv_of_contDiffOn`:
  shifted-epigraph
  divergence identity obtained by applying `Real.smoothTransition` cutoffs at height `ε > 0`
  and passing `ε → 0⁺` via dominated convergence without requiring bounded `‖DF‖` up to the
  graph boundary.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapters 2–3.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapters 2 and 4.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal NNReal RealInnerProductSpace

section NormalChordBound

private lemma euclideanSplitJoin_inner_eq {n : ℕ} (hn : 0 < n)
    (a c : EuclideanSpace ℝ (Fin (n - 1))) (b d : ℝ) :
    ⟪@euclideanSplitJoin n a b, @euclideanSplitJoin n c d⟫_ℝ = ⟪a, c⟫_ℝ + b * d := by
  have he : TauCeti.PDE.euclideanSplitEquiv hn (@euclideanSplitJoin n a b) =
      WithLp.toLp 2 (b, a) :=
    WithLp.ofLp_injective 2 (Prod.ext
      (by simp [TauCeti.PDE.fst_euclideanSplitEquiv, verticalCoord_euclideanSplitJoin hn])
      (by simp [TauCeti.PDE.snd_euclideanSplitEquiv, tangentialCoord_euclideanSplitJoin]))
  have he' : TauCeti.PDE.euclideanSplitEquiv hn (@euclideanSplitJoin n c d) =
      WithLp.toLp 2 (d, c) :=
    WithLp.ofLp_injective 2 (Prod.ext
      (by simp [TauCeti.PDE.fst_euclideanSplitEquiv, verticalCoord_euclideanSplitJoin hn])
      (by simp [TauCeti.PDE.snd_euclideanSplitEquiv, tangentialCoord_euclideanSplitJoin]))
  rw [← (TauCeti.PDE.euclideanSplitEquiv hn).inner_map_map, he, he', WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- On any bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ`, `|⟪x - y, ν_Ω(y)⟫| ≤ C * ‖x - y‖^{1 + α}` for
all `x, y ∈ frontier Ω`. -/
theorem abs_inner_sub_c1OutwardNormal_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |⟪x - y, TauCeti.PDE.c1OutwardNormal
        (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω y⟫_ℝ| ≤
          C * ‖x - y‖ ^ (1 + (α : ℝ)) := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  have hC1 := HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ
  by_cases hα0 : (α : ℝ) = 0
  · refine ⟨1, zero_lt_one, fun x _ y hy ↦ ?_⟩
    have hexp : (1 : ℝ) + (α : ℝ) = 1 := by rw [hα0, add_zero]
    rw [hexp, Real.rpow_one, one_mul]
    calc
      |⟪x - y, TauCeti.PDE.c1OutwardNormal hn Ω y⟫_ℝ|
        ≤ ‖x - y‖ * ‖TauCeti.PDE.c1OutwardNormal hn Ω y‖ := abs_real_inner_le_norm _ _
      _ = ‖x - y‖ := by rw [TauCeti.PDE.norm_c1OutwardNormal hC1 hy, mul_one]
  · have hα_pos : 0 < (α : ℝ) := lt_of_le_of_ne α.coe_nonneg (Ne.symm hα0)
    obtain ⟨_, _, _, r₀, M, hck⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ
    rcases MeasureTheory.hasCkHolderBoundary_iff.mp hck with
      ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
    refine ⟨max M (r₀ ^ (-(α : ℝ))) + 1, by positivity, fun x hx y hy ↦ ?_⟩
    by_cases hxy : r₀ ≤ ‖x - y‖
    · have hnorm_le : |⟪x - y, TauCeti.PDE.c1OutwardNormal hn Ω y⟫_ℝ| ≤ ‖x - y‖ :=
        (abs_real_inner_le_norm _ _).trans_eq (by
          rw [TauCeti.PDE.norm_c1OutwardNormal hC1 hy, mul_one])
      have hratio : (1 : ℝ) ≤ (r₀ ^ (-(α : ℝ))) * ‖x - y‖ ^ (α : ℝ) := by
        rw [Real.rpow_neg hr₀.le, ← div_eq_inv_mul,
          one_le_div (Real.rpow_pos_of_pos hr₀ _)]
        exact Real.rpow_le_rpow hr₀.le hxy α.coe_nonneg
      have hpow : ‖x - y‖ ^ (1 + (α : ℝ)) = ‖x - y‖ * ‖x - y‖ ^ (α : ℝ) := by
        rw [Real.rpow_add (hr₀.trans_le hxy), Real.rpow_one]
      have hC_ge : r₀ ^ (-(α : ℝ)) ≤ max M (r₀ ^ (-(α : ℝ))) + 1 :=
        (le_max_right _ _).trans (by linarith)
      calc
        |⟪x - y, TauCeti.PDE.c1OutwardNormal hn Ω y⟫_ℝ|
          ≤ ‖x - y‖ := hnorm_le
        _ = ‖x - y‖ * 1 := (mul_one _).symm
        _ ≤ ‖x - y‖ * (r₀ ^ (-(α : ℝ)) * ‖x - y‖ ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
        _ = r₀ ^ (-(α : ℝ)) * ‖x - y‖ ^ (1 + (α : ℝ)) := by rw [hpow]; ring
        _ ≤ (max M (r₀ ^ (-(α : ℝ))) + 1) * ‖x - y‖ ^ (1 + (α : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg (norm_nonneg _) _)
    · push Not at hxy
      obtain ⟨C, hcent, h0, hcd, _, hhol, hmatch⟩ := hcharts y hy
      have hx_ball : x ∈ ball C.center r₀ ∩ frontier Ω :=
        ⟨by rw [hcent, mem_ball, dist_eq_norm]; exact hxy, hx⟩
      rw [C.inter_ball_frontier_eq hmatch hr₀ hM.le, mem_ofPred_eq] at hx_ball
      let y' : EuclideanSpace ℝ (Fin (n - 1)) := tangentialCoord (C.toCoord x)
      have hy'_norm : ‖y'‖ ≤ ‖x - y‖ := by
        calc
          ‖y'‖ ≤ ‖C.toCoord x‖ := norm_tangentialCoord_le (C.toCoord x)
          _ = ‖x - y‖ := by rw [BoundaryGraphChart.toCoord_apply, hcent, C.rotation.norm_map]
      have hcgp_y' : C.graphPoint y' = x := by
        rw [BoundaryGraphChart.graphPoint_apply, ← hx_ball.2,
          euclideanSplitJoin_tangentialCoord_verticalCoord, C.fromCoord_toCoord]
      have hcgp_0 : C.graphPoint 0 = y := by
        have hz0 : @euclideanSplitJoin n 0 0 = 0 := by
          ext i; by_cases hi : i.1 < n - 1 <;> simp [euclideanSplitJoin_apply, hi]
        rw [BoundaryGraphChart.graphPoint_apply, h0, hz0, BoundaryGraphChart.fromCoord_apply,
          map_zero, add_zero, hcent]
      have hy_ball : C.graphPoint 0 ∈ ball C.center r₀ := by
        rw [hcgp_0, hcent]; exact mem_ball_self hr₀
      have hν : TauCeti.PDE.c1OutwardNormal hn Ω y = C.unitOutwardNormal 0 := by
        rw [← hcgp_0]
        exact c1OutwardNormal_graphPoint_eq hΩ hr₀ hM.le hcd hmatch hy_ball
      have hsub_eq : x - y =
          C.rotation.symm (@euclideanSplitJoin n y' (C.profile y')) := by
        rw [← hcgp_y', ← hcgp_0, BoundaryGraphChart.graphPoint_apply,
          BoundaryGraphChart.graphPoint_apply, BoundaryGraphChart.fromCoord_apply,
          BoundaryGraphChart.fromCoord_apply, h0, add_sub_add_left_eq_sub, ← map_sub]
        congr 1
        ext i
        by_cases hi : i.1 < n - 1 <;> simp [euclideanSplitJoin_apply, hi]
      have hinner_inward : ⟪x - y, C.inwardNormal 0⟫_ℝ =
          C.profile y' - fderiv ℝ C.profile 0 y' := by
        rw [hsub_eq, BoundaryGraphChart.inwardNormal_apply, C.rotation.symm.inner_map_map,
          euclideanSplitJoin_inner_eq hn, mul_one, inner_neg_right,
          inner_gradient_right]
        simp only [conj_trivial]
        ring
      have hinner_outward :
          |⟪x - y, TauCeti.PDE.c1OutwardNormal hn Ω y⟫_ℝ| ≤
            |C.profile y' - fderiv ℝ C.profile 0 y'| := by
        rw [hν, BoundaryGraphChart.unitOutwardNormal_apply, inner_neg_right, real_inner_smul_right,
          abs_neg, abs_mul, abs_inv,
          abs_of_nonneg (norm_nonneg _), hinner_inward]
        have hge1 : 1 ≤ ‖C.inwardNormal 0‖ := C.one_le_norm_inwardNormal hn 0
        exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hge1)
      let ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
        fun z ↦ C.profile z - C.profile 0 - fderiv ℝ C.profile 0 z
      have hψ_0 : ψ 0 = 0 := by simp [ψ]
      have hψ_diff : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ‖y'‖,
          DifferentiableAt ℝ ψ z := fun z _ ↦
        ((hcd.differentiable one_ne_zero z).sub_const _).sub
          (fderiv ℝ C.profile 0).differentiableAt
      have hψ_fderiv : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) ‖y'‖,
          ‖fderiv ℝ ψ z‖ ≤ M * ‖y'‖ ^ (α : ℝ) := fun z hz ↦ by
        have hfd_z : HasFDerivAt ψ (fderiv ℝ C.profile z - fderiv ℝ C.profile 0) z :=
          ((hcd.differentiable one_ne_zero z).hasFDerivAt.sub_const _).sub
            (fderiv ℝ C.profile 0).hasFDerivAt
        rw [hfd_z.fderiv]
        have hit : ‖fderiv ℝ C.profile z - fderiv ℝ C.profile 0‖ ≤ M * ‖z - 0‖ ^ (α : ℝ) := by
          have hhol0 := hhol hα_pos z 0
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
          have hv : ‖(fderiv ℝ C.profile z - fderiv ℝ C.profile 0) v‖ =
              ‖(iteratedFDeriv ℝ 1 C.profile z - iteratedFDeriv ℝ 1 C.profile 0)
                (fun _ : Fin 1 ↦ v)‖ := by
            simp [iteratedFDeriv_one_apply]
          rw [hv]
          calc
            ‖(iteratedFDeriv ℝ 1 C.profile z - iteratedFDeriv ℝ 1 C.profile 0)
                (fun _ : Fin 1 ↦ v)‖
              ≤ ‖iteratedFDeriv ℝ 1 C.profile z - iteratedFDeriv ℝ 1 C.profile 0‖ *
                  ∏ _ : Fin 1, ‖v‖ := ContinuousMultilinearMap.le_opNorm _ _
            _ = ‖iteratedFDeriv ℝ 1 C.profile z - iteratedFDeriv ℝ 1 C.profile 0‖ * ‖v‖ := by
                  simp
            _ ≤ (M * ‖z - 0‖ ^ (α : ℝ)) * ‖v‖ :=
                mul_le_mul_of_nonneg_right hhol0 (norm_nonneg v)
        refine hit.trans ?_
        have hzn : ‖z - 0‖ ≤ ‖y'‖ := by simpa [mem_closedBall, dist_zero_right] using hz
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hzn α.coe_nonneg) hM.le
      have hmvt := (convex_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1)))
          ‖y'‖).norm_image_sub_le_of_norm_fderiv_le hψ_diff hψ_fderiv
        (mem_closedBall_self (norm_nonneg y')) (mem_closedBall_zero_iff.mpr le_rfl)
      rw [hψ_0, sub_zero, Real.norm_eq_abs, sub_zero, show ψ y' = C.profile y' -
          fderiv ℝ C.profile 0 y' by simp [ψ, h0]] at hmvt
      have hpow_y' : M * ‖y'‖ ^ (α : ℝ) * ‖y'‖ = M * ‖y'‖ ^ (1 + (α : ℝ)) := by
        by_cases hy0 : ‖y'‖ = 0
        · simp [hy0, Real.zero_rpow hα_pos.ne', Real.zero_rpow (by positivity : 1 + (α : ℝ) ≠ 0)]
        · have hy_pos : 0 < ‖y'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
          rw [Real.rpow_add hy_pos, Real.rpow_one]; ring
      have hpow_le : M * ‖y'‖ ^ (1 + (α : ℝ)) ≤
          (max M (r₀ ^ (-(α : ℝ))) + 1) * ‖x - y‖ ^ (1 + (α : ℝ)) := by
        have hM_le : M ≤ max M (r₀ ^ (-(α : ℝ))) + 1 :=
          (le_max_left _ _).trans (by linarith)
        exact mul_le_mul hM_le
          (Real.rpow_le_rpow (norm_nonneg _) hy'_norm (by positivity))
          (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
      exact hinner_outward.trans (hmvt.trans (hpow_y' ▸ hpow_le))

/-- Symmetric `C^{1,α}` normal-chord bound `|⟪x - y, ν_Ω(x)⟫| ≤ C * ‖x - y‖^{1 + α}` for
`x, y ∈ frontier Ω`. -/
theorem abs_inner_sub_c1OutwardNormal_left_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |⟪x - y, TauCeti.PDE.c1OutwardNormal
        (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x⟫_ℝ| ≤
          C * ‖x - y‖ ^ (1 + (α : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := abs_inner_sub_c1OutwardNormal_le hΩ
  refine ⟨C, hC, fun x hx y hy ↦ ?_⟩
  have h1 := hbd y hy x hx
  rw [← neg_sub x y, inner_neg_left, abs_neg, norm_neg] at h1
  exact h1

end NormalChordBound

section Divergence

variable {n : ℕ}

/-- Finite-sum additivity of `MeasureTheory.fderivDivergence`. -/
theorem fderivDivergence_sum {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    MeasureTheory.fderivDivergence (fun y ↦ ∑ i ∈ s, F i y) x =
      ∑ i ∈ s, MeasureTheory.fderivDivergence (F i) x := by
  rw [MeasureTheory.fderivDivergence_eq_trace (DifferentiableAt.fun_sum hF)]
  simp only [fderiv_fun_sum hF, ContinuousLinearMap.toLinearMap_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact (MeasureTheory.fderivDivergence_eq_trace (hF i hi)).symm

private theorem affineIsometryEquiv_eq_add {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) : e x = e.linearIsometryEquiv x + e 0 := by
  have h := e.toAffineEquiv.toAffineMap.map_vadd (0 : P) x
  simp only [vadd_eq_add, add_zero] at h
  exact h

private theorem affineIsometryEquiv_hasFDerivAt {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) :
    HasFDerivAt e e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap x := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const
    (e 0)

/-- Invariance of `MeasureTheory.fderivDivergence` under an affine isometry equivalence. -/
theorem fderivDivergence_eq_trace_comp_affineIsometryEquiv
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] Q)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) :
    MeasureTheory.fderivDivergence F x = LinearMap.trace ℝ Q
      (fderiv ℝ (fun z ↦ e.linear (F (e.symm z))) (e x)).toLinearMap := by
  let L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Q :=
    e.linearIsometryEquiv.toLinearEquiv
  have hsymm_fd : HasFDerivAt e.symm
      e.linearIsometryEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap (e x) :=
    affineIsometryEquiv_hasFDerivAt e.symm (e x)
  have hF_at : HasFDerivAt F (fderiv ℝ F x) (e.symm (e x)) := by
    simpa [e.symm_apply_apply] using hF.hasFDerivAt
  have hcomp : HasFDerivAt (fun z ↦ e.linear (F (e.symm z)))
      (e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ F x).comp
          e.linearIsometryEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)) (e x) :=
    e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp (e x)
      (hF_at.comp (e x) hsymm_fd)
  rw [MeasureTheory.fderivDivergence_eq_trace hF, hcomp.fderiv]
  change LinearMap.trace ℝ _ (fderiv ℝ F x).toLinearMap =
    LinearMap.trace ℝ _
      (L.toLinearMap.comp ((fderiv ℝ F x).toLinearMap.comp L.symm.toLinearMap))
  exact (LinearMap.trace_conj' (fderiv ℝ F x).toLinearMap L).symm

end Divergence

section ShiftedEpigraphGreen

private def prodEuclidBasis (m : ℕ) :
    OrthonormalBasis (Option (Fin m)) ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
  let v : Option (Fin m) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) := fun
    | none => WithLp.toLp 2 ((1 : ℝ), 0)
    | some j => WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)
  OrthonormalBasis.mkOfOrthogonalEqBot (v := v)
    (by
      rw [orthonormal_iff_ite]
      rintro (i | i) (j | j)
      · simp [v]
      · simp [v]
      · simp [v]
      · simp [v, EuclideanSpace.inner_single_left, PiLp.single_apply])
    (by
      rw [Submodule.eq_bot_iff]
      intro z hz
      rw [Submodule.mem_orthogonal] at hz
      have h1 : z.fst = 0 := by
        have h := hz (v none) (Submodule.subset_span ⟨none, rfl⟩)
        simpa [v, WithLp.prod_inner_apply] using h
      have h2 : z.snd = 0 := by
        ext j
        have h := hz (v (some j)) (Submodule.subset_span ⟨some j, rfl⟩)
        simpa [v, WithLp.prod_inner_apply, EuclideanSpace.inner_single_left] using h
      exact WithLp.ofLp_injective 2 (Prod.ext h1 h2))

private theorem trace_fderiv_prodEuclid {m : ℕ}
    {G : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))}
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))} (hG : DifferentiableAt ℝ G z) :
    LinearMap.trace ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
        (fderiv ℝ G z).toLinearMap =
      fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) +
      ∑ j : Fin m, fderiv ℝ (fun w ↦ (G w).snd j) z
        (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)) := by
  let b := prodEuclidBasis m
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    Fintype.sum_option]
  have hfst : ⟪b none, fderiv ℝ G z (b none)⟫_ℝ =
      fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) := by
    have hcomp : HasFDerivAt (fun w ↦ (G w).fst)
        ((WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp (fderiv ℝ G z)) z :=
      (WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).hasFDerivAt.comp z hG.hasFDerivAt
    rw [hcomp.fderiv]
    simp [b, prodEuclidBasis, WithLp.prod_inner_apply]
  rw [hfst]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp : HasFDerivAt (fun w ↦ (G w).snd j)
      (((EuclideanSpace.proj j).comp (WithLp.sndL 2 ℝ ℝ _)).comp (fderiv ℝ G z)) z :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp
      (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin m)))).hasFDerivAt.comp z hG.hasFDerivAt
  rw [hcomp.fderiv]
  simp [b, prodEuclidBasis, WithLp.prod_inner_apply, EuclideanSpace.inner_single_left]

private lemma measurePreserving_shear_epigraph {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {g : E → ℝ} (hg : Continuous g) :
    MeasurePreserving (fun p : ℝ × E ↦ WithLp.toLp 2 (p.1 + g p.2, p.2))
      ((volume : Measure ℝ).prod (volume : Measure E))
      (volume : Measure (WithLp 2 (ℝ × E))) := by
  have hskew : MeasurePreserving (fun q : E × ℝ ↦ (q.1, q.2 + g q.1))
      ((volume : Measure E).prod (volume : Measure ℝ))
      ((volume : Measure E).prod (volume : Measure ℝ)) :=
    MeasurePreserving.skew_product (MeasurePreserving.id (volume : Measure E))
      (measurable_snd.add (hg.measurable.comp measurable_fst))
      (Eventually.of_forall fun y ↦ (MeasureTheory.measurePreserving_add_right volume (g y)).map_eq)
  have hprod : MeasurePreserving (fun p : ℝ × E ↦ (p.1 + g p.2, p.2))
      ((volume : Measure ℝ).prod (volume : Measure E))
      ((volume : Measure ℝ).prod (volume : Measure E)) :=
    ((Measure.measurePreserving_swap (μ := (volume : Measure E))
      (ν := (volume : Measure ℝ))).comp hskew).comp
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure E)))
  exact (WithLp.volume_preserving_toLp ℝ E).comp hprod

private theorem setIntegral_shifted_epigraph_eq_integral_prod {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {g : E → ℝ} (hg : Continuous g) {ε : ℝ}
    {h : WithLp 2 (ℝ × E) → ℝ} (hInt : IntegrableOn h {z | g z.snd + ε < z.fst} volume) :
    ∫ z in {z : WithLp 2 (ℝ × E) | g z.snd + ε < z.fst}, h z =
      ∫ p : ℝ × E, h (WithLp.toLp 2 (p.1 + g p.2, p.2))
        ∂((volume.restrict (Ioi ε)).prod volume) := by
  have h_emb : MeasurableEmbedding (WithLp.toLp 2 : ℝ × E → WithLp 2 (ℝ × E)) :=
    (WithLp.homeomorphProd 2 ℝ E).symm.measurableEmbedding
  have hpre : ∫ z in {z : WithLp 2 (ℝ × E) | g z.snd + ε < z.fst}, h z =
      ∫ p in {p : ℝ × E | g p.2 + ε < p.1}, h (WithLp.toLp 2 p) := by
    rw [← (WithLp.volume_preserving_toLp ℝ E).setIntegral_preimage_emb h_emb h]
    rfl
  rw [hpre]
  have hopen_p : IsOpen {p : ℝ × E | g p.2 + ε < p.1} :=
    isOpen_lt ((hg.comp continuous_snd).add continuous_const) continuous_fst
  have hind_int : Integrable
      ({p : ℝ × E | g p.2 + ε < p.1}.indicator (fun p ↦ h (WithLp.toLp 2 p)))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hopen_p.measurableSet]
    exact (WithLp.volume_preserving_toLp ℝ E).integrableOn_comp_preimage h_emb |>.mpr hInt
  rw [← integral_indicator hopen_p.measurableSet, Measure.volume_eq_prod,
    integral_prod_symm _ hind_int]
  have hfiber : ∀ y : E,
      (∫ s : ℝ, {p : ℝ × E | g p.2 + ε < p.1}.indicator (fun p ↦ h (WithLp.toLp 2 p)) (s, y)) =
        ∫ t in Ioi ε, h (WithLp.toLp 2 (t + g y, y)) := by
    intro y
    have hset : ∀ s : ℝ,
        {p : ℝ × E | g p.2 + ε < p.1}.indicator (fun p ↦ h (WithLp.toLp 2 p)) (s, y) =
          (Ioi (g y + ε)).indicator (fun s ↦ h (WithLp.toLp 2 (s, y))) s := by
      intro s
      by_cases hs : g y + ε < s <;> simp [hs]
    simp_rw [hset]
    rw [← integral_indicator measurableSet_Ioi (f := fun t ↦ h (WithLp.toLp 2 (t + g y, y)))]
    rw [← integral_add_right_eq_self (fun t ↦ (Ioi ε).indicator
      (fun u ↦ h (WithLp.toLp 2 (u + g y, y))) t) (-g y)]
    congr 1
    funext s
    by_cases hs : g y + ε < s
    · have hs' : ε < s + -g y := by linarith
      simp [hs, hs', add_assoc]
    · have hs' : ¬ ε < s + -g y := by linarith
      simp [hs, hs']
  simp_rw [hfiber]
  let hshear_homeo : Homeomorph (ℝ × E) (WithLp 2 (ℝ × E)) :=
    { toFun := fun p ↦ WithLp.toLp 2 (p.1 + g p.2, p.2)
      invFun := fun z ↦ (z.fst - g z.snd, z.snd)
      left_inv := fun p ↦ by simp
      right_inv := fun z ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      continuous_toFun := (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        ((continuous_fst.add (hg.comp continuous_snd)).prodMk continuous_snd)
      continuous_invFun :=
        ((WithLp.continuous_fst 2 ℝ E).sub (hg.comp
          (WithLp.continuous_snd 2 ℝ E))).prodMk (WithLp.continuous_snd 2 ℝ E) }
  have hshear_mp : MeasurePreserving (fun p : ℝ × E ↦ hshear_homeo p)
      (volume.prod volume) volume :=
    measurePreserving_shear_epigraph hg
  have hprod_int : Integrable (fun p : ℝ × E ↦ h (WithLp.toLp 2 (p.1 + g p.2, p.2)))
      ((volume.restrict (Ioi ε)).prod volume) := by
    have hpre_eq : (fun p : ℝ × E ↦ hshear_homeo p) ⁻¹' {z | g z.snd + ε < z.fst} =
        Ioi ε ×ˢ univ := by
      ext ⟨t, y⟩
      simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioi, mem_univ, and_true]
      change g y + ε < t + g y ↔ ε < t
      constructor <;> intro ht <;> linarith
    have hmeas_eq : (volume.restrict (Ioi ε)).prod (volume : Measure E) =
        ((volume : Measure ℝ).prod (volume : Measure E)).restrict (Ioi ε ×ˢ univ) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure E)), Measure.prod_restrict,
        Measure.restrict_univ]
    rw [hmeas_eq, ← IntegrableOn, ← hpre_eq]
    exact (hshear_mp.integrableOn_comp_preimage hshear_homeo.measurableEmbedding).mpr hInt
  exact (integral_prod_symm _ hprod_int).symm

private theorem integral_shifted_epigraph_trace_fderiv {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ 1 g)
    {G : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))}
    (hG_cd : ContDiffOn ℝ 1 G {z | g z.snd < z.fst})
    {K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))} (hK : IsCompact K)
    (hG_zero : ∀ z, z ∉ K → G z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ z in {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) | g z.snd + ε < z.fst},
        LinearMap.trace ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
          (fderiv ℝ G z).toLinearMap =
      -(∫ y : EuclideanSpace ℝ (Fin m),
        ⟪G (WithLp.toLp 2 (ε + g y, y)), WithLp.toLp 2 ((1 : ℝ), -gradient g y)⟫_ℝ) := by
  let E := EuclideanSpace ℝ (Fin m)
  let S : Set (WithLp 2 (ℝ × E)) := {z | g z.snd < z.fst}
  let Sε : Set (WithLp 2 (ℝ × E)) := {z | g z.snd + ε < z.fst}
  let Sε_bar : Set (WithLp 2 (ℝ × E)) := {z | g z.snd + ε ≤ z.fst}
  have hS_open : IsOpen S :=
    isOpen_lt (hg.continuous.comp (WithLp.continuous_snd 2 ℝ E)) (WithLp.continuous_fst 2 ℝ E)
  have hSε_open : IsOpen Sε :=
    isOpen_lt ((hg.continuous.comp (WithLp.continuous_snd 2 ℝ E)).add continuous_const)
      (WithLp.continuous_fst 2 ℝ E)
  have hSε_bar_closed : IsClosed Sε_bar :=
    isClosed_le ((hg.continuous.comp (WithLp.continuous_snd 2 ℝ E)).add continuous_const)
      (WithLp.continuous_fst 2 ℝ E)
  have hSε_sub_bar : Sε ⊆ Sε_bar := fun _ hz ↦ (mem_ofPred_eq.mp hz).le
  have hSε_bar_sub : Sε_bar ⊆ S := fun _ hz ↦ by
    change g _ < _; change g _ + ε ≤ _ at hz; linarith
  have hSε_sub : Sε ⊆ S := hSε_sub_bar.trans hSε_bar_sub
  have hGd : ∀ z ∈ S, DifferentiableAt ℝ G z := fun z hz ↦
    (hG_cd.differentiableOn one_ne_zero).differentiableAt (hS_open.mem_nhds hz)
  have hKε_cpt : IsCompact (Sε_bar ∩ K) := hK.inter_left hSε_bar_closed
  have hfd_cont_S : ContinuousOn (fderiv ℝ G) S :=
    hG_cd.continuousOn_fderiv_of_isOpen hS_open le_rfl
  obtain ⟨Bε, hBε⟩ := hKε_cpt.exists_bound_of_continuousOn
    (hfd_cont_S.mono (inter_subset_left.trans hSε_bar_sub))
  let T : WithLp 2 (ℝ × E) ≃ₜ WithLp 2 (ℝ × E) :=
    { toFun := fun z ↦ WithLp.toLp 2 (z.fst + g z.snd, z.snd)
      invFun := fun z ↦ WithLp.toLp 2 (z.fst - g z.snd, z.snd)
      left_inv := fun z ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      right_inv := fun z ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      continuous_toFun := (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        (((WithLp.continuous_fst 2 ℝ E).add
          (hg.continuous.comp (WithLp.continuous_snd 2 ℝ E))).prodMk
            (WithLp.continuous_snd 2 ℝ E))
      continuous_invFun := (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
        (((WithLp.continuous_fst 2 ℝ E).sub
          (hg.continuous.comp (WithLp.continuous_snd 2 ℝ E))).prodMk
            (WithLp.continuous_snd 2 ℝ E)) }
  have hT_cd : ContDiff ℝ 1 (T : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.comp
      (((WithLp.fstL 2 ℝ ℝ E).contDiff.add (hg.comp (WithLp.sndL 2 ℝ ℝ E).contDiff)).prodMk
        (WithLp.sndL 2 ℝ ℝ E).contDiff)
  let ρ : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t / ε - 1)
  have hρ_cd : ContDiff ℝ 1 ρ :=
    (Real.smoothTransition.contDiff (n := 1)).comp
      (((contDiff_const.mul contDiff_id).div_const ε).sub contDiff_const)
  have hρ_zero : ∀ t, t ≤ ε / 3 → ρ t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, div_le_one hε]; linarith)
  have hρ_one : ∀ t, 2 * ε / 3 ≤ t → ρ t = 1 := fun t ht ↦
    Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hε]; linarith)
  let H : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun z ↦ ρ z.fst • G (T z)
  have hH_cd : ContDiff ℝ 1 H := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ε / 4 < z.fst
    · have hU1 : IsOpen {w : WithLp 2 (ℝ × E) | ε / 4 < w.fst} :=
        isOpen_lt continuous_const (WithLp.continuous_fst 2 ℝ E)
      have hGT : ContDiffOn ℝ 1 (fun w ↦ G (T w)) {w : WithLp 2 (ℝ × E) | ε / 4 < w.fst} :=
        hG_cd.comp hT_cd.contDiffOn fun w hw ↦ by
          change g (T w).snd < (T w).fst
          change ε / 4 < w.fst at hw
          have h1 : (T w).fst = w.fst + g w.snd := rfl
          have h2 : (T w).snd = w.snd := rfl
          rw [h1, h2]; linarith
      exact ((hρ_cd.comp (WithLp.fstL 2 ℝ ℝ E).contDiff).contDiffAt.smul
        (hGT.contDiffAt (hU1.mem_nhds hz)))
    · have hz' : z.fst < ε / 3 := by linarith
      have hU2 : IsOpen {w : WithLp 2 (ℝ × E) | w.fst < ε / 3} :=
        isOpen_lt (WithLp.continuous_fst 2 ℝ E) continuous_const
      have hev : H =ᶠ[𝓝 z] 0 := by
        filter_upwards [hU2.mem_nhds hz'] with w hw
        simp [H, hρ_zero w.fst (le_of_lt hw)]
      exact (contDiffAt_const (c := (0 : WithLp 2 (ℝ × E)))).congr_of_eventuallyEq hev
  have hH_cs : HasCompactSupport H := by
    refine HasCompactSupport.of_support_subset_isCompact (T.symm.isCompact_image.mpr hK) ?_
    intro z hz
    by_contra hnot
    have hTz : T z ∉ K := fun hK_mem ↦ hnot ⟨T z, hK_mem, T.symm_apply_apply z⟩
    simp [H, hG_zero _ hTz] at hz
  have hH_eq_GT : ∀ z : WithLp 2 (ℝ × E), 2 * ε / 3 < z.fst →
      H =ᶠ[𝓝 z] fun w ↦ G (T w) := fun z hz ↦ by
    have hU : IsOpen {w : WithLp 2 (ℝ × E) | 2 * ε / 3 < w.fst} :=
      isOpen_lt continuous_const (WithLp.continuous_fst 2 ℝ E)
    filter_upwards [hU.mem_nhds hz] with w hw
    simp [H, hρ_one w.fst (le_of_lt hw)]
  have hH1_cd : ContDiff ℝ 1 (fun w ↦ (H w).fst) := (WithLp.fstL 2 ℝ ℝ E).contDiff.comp hH_cd
  have hH1_cs : HasCompactSupport (fun w ↦ (H w).fst) :=
    hH_cs.comp_left (g := fun w : WithLp 2 (ℝ × E) ↦ w.fst) rfl
  have hH2_cd : ∀ j : Fin m, ContDiff ℝ 1 (fun w ↦ (H w).snd j) := fun j ↦
    ((EuclideanSpace.proj j).comp (WithLp.sndL 2 ℝ ℝ E)).contDiff.comp hH_cd
  have hH2_cs : ∀ j : Fin m, HasCompactSupport (fun w ↦ (H w).snd j) := fun j ↦
    hH_cs.comp_left (g := fun w : WithLp 2 (ℝ × E) ↦ w.snd j) rfl
  have hG1_cd : ContDiffOn ℝ 1 (fun w ↦ (G w).fst) S :=
    (WithLp.fstL 2 ℝ ℝ E).contDiff.comp_contDiffOn hG_cd
  have hG2_cd : ∀ j : Fin m, ContDiffOn ℝ 1 (fun w ↦ (G w).snd j) S := fun j ↦
    ((EuclideanSpace.proj j).comp (WithLp.sndL 2 ℝ ℝ E)).contDiff.comp_contDiffOn hG_cd
  have hG1_cont : ContinuousOn (fun z ↦
      fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0))) S :=
    (hG1_cd.continuousOn_fderiv_of_isOpen hS_open le_rfl).clm_apply continuousOn_const
  have hG2_cont : ∀ j : Fin m, ContinuousOn (fun z ↦
      fderiv ℝ (fun w ↦ (G w).snd j) z
        (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1))) S := fun j ↦
    ((hG2_cd j).continuousOn_fderiv_of_isOpen hS_open le_rfl).clm_apply continuousOn_const
  have hInt_G1_Sε : IntegrableOn
      (fun z ↦ fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0))) Sε := by
    have hmeas : AEStronglyMeasurable
        (fun z ↦ fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)))
        (volume.restrict Sε) :=
      (hG1_cont.mono hSε_sub).aestronglyMeasurable hSε_open.measurableSet
    have hbd : ∀ᵐ z ∂(volume.restrict Sε),
        ‖fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0))‖ ≤
          K.indicator (fun _ ↦ max Bε 0) z := by
      rw [ae_restrict_iff' hSε_open.measurableSet]
      refine Eventually.of_forall fun z hz ↦ ?_
      by_cases hzK : z ∈ K
      · rw [indicator_of_mem hzK]
        have hcomp : HasFDerivAt (fun q ↦ (G q).fst)
            ((WithLp.fstL 2 ℝ ℝ E).comp (fderiv ℝ G z)) z :=
          (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.comp z (hGd z (hSε_sub hz)).hasFDerivAt
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
        have hn1 : ‖WithLp.toLp 2 ((1 : ℝ), (0 : E))‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp
        have hnorm_fst : ‖((fderiv ℝ G z) (WithLp.toLp 2 ((1 : ℝ), (0 : E)))).fst‖ ≤
            ‖(fderiv ℝ G z) (WithLp.toLp 2 ((1 : ℝ), (0 : E)))‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
          exact le_add_of_nonneg_right (sq_nonneg _)
        exact (hnorm_fst.trans ((ContinuousLinearMap.le_opNorm _ _).trans
          (by rw [hn1, mul_one]; exact hBε z ⟨hSε_sub_bar hz, hzK⟩))).trans (le_max_left _ _)
      · rw [indicator_of_notMem hzK]
        have hcomp : fderiv ℝ (fun q ↦ (G q).fst) z = 0 := by
          have hev : (fun q ↦ (G q).fst) =ᶠ[𝓝 z] 0 := by
            filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
            simp [hG_zero w hw]
          simp [hev.fderiv_eq]
        simp [hcomp]
    exact ((integrableOn_const (C := max Bε 0)
      (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet |>.mono_measure
      Measure.restrict_le_self).mono' hmeas hbd
  have hInt_G2_Sε : ∀ j : Fin m, IntegrableOn
      (fun z ↦ fderiv ℝ (fun w ↦ (G w).snd j) z
        (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1))) Sε := fun j ↦ by
    have hmeas : AEStronglyMeasurable
        (fun z ↦ fderiv ℝ (fun w ↦ (G w).snd j) z
          (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)))
        (volume.restrict Sε) :=
      ((hG2_cont j).mono hSε_sub).aestronglyMeasurable hSε_open.measurableSet
    have hbd : ∀ᵐ z ∂(volume.restrict Sε),
        ‖fderiv ℝ (fun w ↦ (G w).snd j) z
          (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1))‖ ≤
          K.indicator (fun _ ↦ max Bε 0) z := by
      rw [ae_restrict_iff' hSε_open.measurableSet]
      refine Eventually.of_forall fun z hz ↦ ?_
      by_cases hzK : z ∈ K
      · rw [indicator_of_mem hzK]
        have hcomp : HasFDerivAt (fun q ↦ (G q).snd j)
            (((EuclideanSpace.proj j).comp (WithLp.sndL 2 ℝ ℝ E)).comp (fderiv ℝ G z)) z :=
          ((EuclideanSpace.proj j).comp (WithLp.sndL 2 ℝ ℝ E)).hasFDerivAt.comp z
            (hGd z (hSε_sub hz)).hasFDerivAt
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          WithLp.sndL_apply]
        have hn2 : ‖WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
          simp [PiLp.norm_single]
        have hnorm_snd : ‖((fderiv ℝ G z)
            (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)))).snd‖ ≤
            ‖(fderiv ℝ G z) (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)))‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
          exact le_add_of_nonneg_left (sq_nonneg _)
        exact ((PiLp.norm_apply_le _ j).trans (hnorm_snd.trans
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (by rw [hn2, mul_one]; exact hBε z ⟨hSε_sub_bar hz, hzK⟩)))).trans
          (le_max_left _ _)
      · rw [indicator_of_notMem hzK]
        have hcomp : fderiv ℝ (fun q ↦ (G q).snd j) z = 0 := by
          have hev : (fun q ↦ (G q).snd j) =ᶠ[𝓝 z] 0 := by
            filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
            simp [hG_zero w hw]
          simp [hev.fderiv_eq]
        simp [hcomp]
    exact ((integrableOn_const (C := max Bε 0)
      (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet |>.mono_measure
      Measure.restrict_le_self).mono' hmeas hbd
  have hgd : ∀ y, DifferentiableAt ℝ g y := hg.differentiable (by simp)
  have hT_fd : ∀ p : ℝ × E, HasFDerivAt (fun w : WithLp 2 (ℝ × E) ↦ T w)
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
        (((WithLp.fstL 2 ℝ ℝ E) +
          (fderiv ℝ g p.2).comp (WithLp.sndL 2 ℝ ℝ E)).prod (WithLp.sndL 2 ℝ ℝ E)))
      (WithLp.toLp 2 p) := fun p ↦ by
    have h1 : HasFDerivAt (fun w : WithLp 2 (ℝ × E) ↦ w.fst + g w.snd)
        ((WithLp.fstL 2 ℝ ℝ E) + (fderiv ℝ g p.2).comp (WithLp.sndL 2 ℝ ℝ E))
        (WithLp.toLp 2 p) :=
      (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.add
        ((hgd p.2).hasFDerivAt.comp (WithLp.toLp 2 p) (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp _
      (h1.prodMk (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt)
  have hnorm : ∫ z in Sε, fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) =
      -(∫ y : E, (G (WithLp.toLp 2 (ε + g y, y))).fst) := by
    rw [setIntegral_shifted_epigraph_eq_integral_prod hg.continuous hInt_G1_Sε]
    have hderiv_eq : ∀ p ∈ (Ioi ε) ×ˢ (univ : Set E),
        fderiv ℝ (fun w ↦ (G w).fst) (WithLp.toLp 2 (p.1 + g p.2, p.2))
          (WithLp.toLp 2 ((1 : ℝ), 0)) =
        fderiv ℝ (fun w ↦ (H w).fst) (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0)) := by
      rintro p ⟨hp_gt, _⟩
      have hp_mem : 2 * ε / 3 < (WithLp.toLp 2 p : WithLp 2 (ℝ × E)).fst := by
        change 2 * ε / 3 < p.1; rw [mem_Ioi] at hp_gt; linarith
      have hev1 : (fun w ↦ (H w).fst) =ᶠ[𝓝 (WithLp.toLp 2 p)] fun w ↦ (G (T w)).fst :=
        (hH_eq_GT _ hp_mem).fun_comp fun w ↦ w.fst
      have hTpS : T (WithLp.toLp 2 p) ∈ S := by
        change g p.2 < p.1 + g p.2; rw [mem_Ioi] at hp_gt; linarith
      have hG1_fd : HasFDerivAt (fun w ↦ (G w).fst)
          (fderiv ℝ (fun w ↦ (G w).fst) (T (WithLp.toLp 2 p))) (T (WithLp.toLp 2 p)) :=
        ((hG1_cd.differentiableOn one_ne_zero).differentiableAt
          (hS_open.mem_nhds hTpS)).hasFDerivAt
      have hGT_fd := hG1_fd.comp (WithLp.toLp 2 p) (hT_fd p)
      dsimp only [Function.comp_def] at hGT_fd
      rw [hev1.fderiv_eq, hGT_fd.fderiv]
      change _ = fderiv ℝ (fun w ↦ (G w).fst) (T (WithLp.toLp 2 p))
        (WithLp.toLp 2 ((1 : ℝ) + fderiv ℝ g p.2 0, (0 : E)))
      simp only [map_zero, add_zero]
      rfl
    have hmeas_prod : MeasurableSet ((Ioi ε) ×ˢ (univ : Set E)) :=
      measurableSet_Ioi.prod MeasurableSet.univ
    have heq_ae : (fun p : ℝ × E ↦ fderiv ℝ (fun w ↦ (G w).fst)
          (WithLp.toLp 2 (p.1 + g p.2, p.2)) (WithLp.toLp 2 ((1 : ℝ), 0))) =ᵐ[
          (volume.restrict (Ioi ε)).prod volume]
        fun p ↦ fderiv ℝ (fun w ↦ (H w).fst) (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0)) := by
      rw [Filter.EventuallyEq, ← Measure.restrict_univ (μ := (volume : Measure E)),
        Measure.prod_restrict, ae_restrict_iff' hmeas_prod]
      exact Eventually.of_forall hderiv_eq
    rw [integral_congr_ae heq_ae, TauCeti.integral_prod_fderiv_normal hH1_cd hH1_cs ε]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hρ1 : ρ ε = 1 := hρ_one ε (by linarith)
    change (ρ ε • G (WithLp.toLp 2 (ε + g y, y))).fst = _
    rw [hρ1, one_smul]
  have htang : ∀ j : Fin m,
      ∫ z in Sε, fderiv ℝ (fun w ↦ (G w).snd j) z
          (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)) =
        ∫ y : E, fderiv ℝ g y (EuclideanSpace.single j 1) *
          (G (WithLp.toLp 2 (ε + g y, y))).snd j := by
    intro j
    let vj : E := EuclideanSpace.single j 1
    rw [setIntegral_shifted_epigraph_eq_integral_prod hg.continuous (hInt_G2_Sε j)]
    have hchain : ∀ p ∈ (Ioi ε) ×ˢ (univ : Set E),
        fderiv ℝ (fun w ↦ (H w).snd j) (WithLp.toLp 2 p) (WithLp.toLp 2 ((0 : ℝ), vj)) =
          fderiv ℝ (fun w ↦ (G w).snd j) (WithLp.toLp 2 (p.1 + g p.2, p.2))
            (WithLp.toLp 2 ((0 : ℝ), vj)) +
          fderiv ℝ g p.2 vj *
            fderiv ℝ (fun w ↦ (H w).snd j) (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0)) := by
      rintro p ⟨hp_gt, _⟩
      have hp_mem : 2 * ε / 3 < (WithLp.toLp 2 p : WithLp 2 (ℝ × E)).fst := by
        change 2 * ε / 3 < p.1; rw [mem_Ioi] at hp_gt; linarith
      have hev : (fun w ↦ (H w).snd j) =ᶠ[𝓝 (WithLp.toLp 2 p)] fun w ↦ (G (T w)).snd j :=
        (hH_eq_GT _ hp_mem).fun_comp fun w ↦ w.snd j
      have hTpS : T (WithLp.toLp 2 p) ∈ S := by
        change g p.2 < p.1 + g p.2; rw [mem_Ioi] at hp_gt; linarith
      have hG2_fd : HasFDerivAt (fun w ↦ (G w).snd j)
          (fderiv ℝ (fun w ↦ (G w).snd j) (T (WithLp.toLp 2 p))) (T (WithLp.toLp 2 p)) :=
        (((hG2_cd j).differentiableOn one_ne_zero).differentiableAt
          (hS_open.mem_nhds hTpS)).hasFDerivAt
      have hGT_fd := hG2_fd.comp (WithLp.toLp 2 p) (hT_fd p)
      dsimp only [Function.comp_def] at hGT_fd
      rw [hev.fderiv_eq, hGT_fd.fderiv]
      let L := fderiv ℝ (fun w ↦ (G w).snd j) (T (WithLp.toLp 2 p))
      have hv_split : WithLp.toLp 2 (fderiv ℝ g p.2 vj, vj) =
          WithLp.toLp 2 ((0 : ℝ), vj) +
            fderiv ℝ g p.2 vj • WithLp.toLp 2 ((1 : ℝ), (0 : E)) :=
        WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      have hL_eq : L (WithLp.toLp 2 (fderiv ℝ g p.2 vj, vj)) =
          L (WithLp.toLp 2 ((0 : ℝ), vj)) +
            fderiv ℝ g p.2 vj * L (WithLp.toLp 2 ((1 : ℝ), (0 : E))) := by
        rw [hv_split, map_add, map_smul, smul_eq_mul]
      change L (WithLp.toLp 2 (0 + fderiv ℝ g p.2 vj, vj)) =
        fderiv ℝ (fun w ↦ (G w).snd j) (WithLp.toLp 2 (p.1 + g p.2, p.2))
          (WithLp.toLp 2 ((0 : ℝ), vj)) +
        fderiv ℝ g p.2 vj * L (WithLp.toLp 2 ((1 : ℝ) + fderiv ℝ g p.2 0, (0 : E)))
      simp only [zero_add, map_zero, add_zero]
      exact hL_eq
    have h0_tang : ∫ p : ℝ × E,
        fderiv ℝ (fun w ↦ (H w).snd j) (WithLp.toLp 2 p) (WithLp.toLp 2 ((0 : ℝ), vj))
          ∂((volume.restrict (Ioi ε)).prod volume) = 0 :=
      TauCeti.integral_prod_fderiv_tangent (hH2_cd j) (hH2_cs j) ε vj
    have hInt1 : Integrable (fun p : ℝ × E ↦
        fderiv ℝ (fun w ↦ (G w).snd j) (WithLp.toLp 2 (p.1 + g p.2, p.2))
          (WithLp.toLp 2 ((0 : ℝ), vj)))
        ((volume.restrict (Ioi ε)).prod volume) := by
      let hshear_homeo : Homeomorph (ℝ × E) (WithLp 2 (ℝ × E)) :=
        { toFun := fun p ↦ WithLp.toLp 2 (p.1 + g p.2, p.2)
          invFun := fun z ↦ (z.fst - g z.snd, z.snd)
          left_inv := fun p ↦ by simp
          right_inv := fun z ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
          continuous_toFun := (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
            ((continuous_fst.add (hg.continuous.comp continuous_snd)).prodMk continuous_snd)
          continuous_invFun :=
            ((WithLp.continuous_fst 2 ℝ E).sub (hg.continuous.comp
              (WithLp.continuous_snd 2 ℝ E))).prodMk (WithLp.continuous_snd 2 ℝ E) }
      have hshear_mp : MeasurePreserving (fun p : ℝ × E ↦ hshear_homeo p)
          (volume.prod volume) volume :=
        measurePreserving_shear_epigraph hg.continuous
      have hpre_eq : (fun p : ℝ × E ↦ hshear_homeo p) ⁻¹' Sε = Ioi ε ×ˢ univ := by
        ext ⟨t, y⟩
        simp only [mem_preimage, mem_prod, mem_Ioi, mem_univ, and_true]
        change g y + ε < t + g y ↔ ε < t
        constructor <;> intro ht <;> linarith
      have hmeas_eq : (volume.restrict (Ioi ε)).prod (volume : Measure E) =
          ((volume : Measure ℝ).prod (volume : Measure E)).restrict (Ioi ε ×ˢ univ) := by
        rw [← Measure.restrict_univ (μ := (volume : Measure E)), Measure.prod_restrict,
          Measure.restrict_univ]
      rw [hmeas_eq, ← IntegrableOn, ← hpre_eq]
      exact (hshear_mp.integrableOn_comp_preimage hshear_homeo.measurableEmbedding).mpr
        (hInt_G2_Sε j)
    have hInt2 : Integrable (fun p : ℝ × E ↦
        fderiv ℝ g p.2 vj *
          fderiv ℝ (fun w ↦ (H w).snd j) (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0)))
        ((volume.restrict (Ioi ε)).prod volume) := by
      have hc1 : Continuous (fun p : ℝ × E ↦ fderiv ℝ g p.2 vj) :=
        ((hg.continuous_fderiv (by simp)).comp continuous_snd).clm_apply continuous_const
      have hc2 : Continuous (fun p : ℝ × E ↦
          fderiv ℝ (fun w ↦ (H w).snd j) (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))) :=
        (((hH2_cd j).continuous_fderiv (by simp)).comp
          (WithLp.homeomorphProd 2 ℝ E).symm.continuous).clm_apply continuous_const
      have hcs2 : HasCompactSupport (fun p : ℝ × E ↦
          fderiv ℝ g p.2 vj *
            fderiv ℝ (fun w ↦ (H w).snd j) (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))) :=
        (((hH2_cs j).fderiv_apply ℝ _).comp_homeomorph
          (WithLp.homeomorphProd 2 ℝ E).symm).mul_left
      exact (hc1.mul hc2).integrable_of_hasCompactSupport hcs2 |>.mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hmeas_prod : MeasurableSet ((Ioi ε) ×ˢ (univ : Set E)) :=
      measurableSet_Ioi.prod MeasurableSet.univ
    have heq_ae : (fun p : ℝ × E ↦
          fderiv ℝ (fun w ↦ (H w).snd j) (WithLp.toLp 2 p) (WithLp.toLp 2 ((0 : ℝ), vj))) =ᵐ[
          (volume.restrict (Ioi ε)).prod volume]
        fun p ↦ fderiv ℝ (fun w ↦ (G w).snd j) (WithLp.toLp 2 (p.1 + g p.2, p.2))
            (WithLp.toLp 2 ((0 : ℝ), vj)) +
          fderiv ℝ g p.2 vj *
            fderiv ℝ (fun w ↦ (H w).snd j) (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0)) := by
      rw [Filter.EventuallyEq, ← Measure.restrict_univ (μ := (volume : Measure E)),
        Measure.prod_restrict, ae_restrict_iff' hmeas_prod]
      exact Eventually.of_forall hchain
    have hsum_zero :
        (∫ p : ℝ × E, fderiv ℝ (fun w ↦ (G w).snd j) (WithLp.toLp 2 (p.1 + g p.2, p.2))
            (WithLp.toLp 2 ((0 : ℝ), vj)) ∂((volume.restrict (Ioi ε)).prod volume)) +
        (∫ p : ℝ × E, fderiv ℝ g p.2 vj *
            fderiv ℝ (fun w ↦ (H w).snd j) (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))
            ∂((volume.restrict (Ioi ε)).prod volume)) = 0 := by
      rw [← integral_add hInt1 hInt2, ← integral_congr_ae heq_ae]; exact h0_tang
    have h2_val :
        ∫ p : ℝ × E, fderiv ℝ g p.2 vj *
            fderiv ℝ (fun w ↦ (H w).snd j) (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))
            ∂((volume.restrict (Ioi ε)).prod volume) =
          -(∫ y : E, fderiv ℝ g y vj * (G (WithLp.toLp 2 (ε + g y, y))).snd j) := by
      rw [integral_prod_symm _ hInt2, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [integral_const_mul]
      have he : Topology.IsClosedEmbedding (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
        (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
          (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
            (continuous_id.prodMk continuous_const) (fun _ _ h ↦ (Prod.mk.inj h).1)
            (fun C hC ↦ by
              have heq : (fun t : ℝ ↦ (t, y)) '' C =
                  {p : ℝ × E | p.2 = y} ∩ Prod.fst ⁻¹' C := by
                ext ⟨s, y'⟩; simp [and_comm, eq_comm]
              rw [heq]
              exact (isClosed_eq continuous_snd continuous_const).inter
                (hC.preimage continuous_fst)))
      have hline : ContDiff ℝ 1 (fun t : ℝ ↦ (H (WithLp.toLp 2 (t, y))).snd j) :=
        (hH2_cd j).comp (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).comp
          (contDiff_id.prodMk contDiff_const))
      have hftc := ((hH2_cs j).comp_isClosedEmbedding he).integral_Ioi_deriv_eq hline ε
      have hderiv_t : ∀ t : ℝ,
          fderiv ℝ (fun w ↦ (H w).snd j) (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 ((1 : ℝ), 0)) =
            deriv (fun s : ℝ ↦ (H (WithLp.toLp 2 (s, y))).snd j) t := fun t ↦
        (TauCeti.hasDerivAt_comp_toLp_fst
          ((hH2_cd j).differentiable (by simp) _)).deriv.symm
      simp_rw [hderiv_t]
      rw [hftc, mul_neg]
      congr 1
      have hρ1 : ρ ε = 1 := hρ_one ε (by linarith)
      change fderiv ℝ g y vj * (ρ ε • G (WithLp.toLp 2 (ε + g y, y))).snd j = _
      rw [hρ1, one_smul]
    linarith
  have htr : ∀ z ∈ Sε,
      LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G z).toLinearMap =
        fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) +
        ∑ j : Fin m, fderiv ℝ (fun w ↦ (G w).snd j) z
          (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)) := fun z hz ↦
    trace_fderiv_prodEuclid (hGd z (hSε_sub hz))
  rw [setIntegral_congr_fun hSε_open.measurableSet htr,
    integral_add hInt_G1_Sε (integrable_finsetSum _ fun j _ ↦ hInt_G2_Sε j),
    integral_finsetSum _ fun j _ ↦ hInt_G2_Sε j, hnorm,
    Finset.sum_congr rfl fun j _ ↦ htang j]
  have hG_bd_int : Integrable (fun y : E ↦ (G (WithLp.toLp 2 (ε + g y, y))).fst) := by
    have he : Topology.IsClosedEmbedding (fun y : E ↦ WithLp.toLp 2 (ε + g y, y)) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
        (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
          ((continuous_const.add hg.continuous).prodMk continuous_id)
          (fun _ _ h ↦ (Prod.mk.inj h).2) (fun C hC ↦ by
            have heq : (fun y : E ↦ (ε + g y, y)) '' C =
                {p : ℝ × E | p.1 = ε + g p.2} ∩ Prod.snd ⁻¹' C := by
              ext ⟨s, y⟩; simp only [mem_image, mem_inter_iff, mem_ofPred_eq, mem_preimage,
                Prod.mk.injEq]
              exact ⟨fun ⟨y', hy', h1, h2⟩ ↦ ⟨h2 ▸ h1.symm, h2 ▸ hy'⟩,
                fun ⟨h1, h2⟩ ↦ ⟨y, h2, h1.symm, rfl⟩⟩
            rw [heq]
            exact (isClosed_eq continuous_fst (continuous_const.add
              (hg.continuous.comp continuous_snd))).inter (hC.preimage continuous_snd)))
    have hcont : Continuous (fun y : E ↦ (G (WithLp.toLp 2 (ε + g y, y))).fst) :=
      ((WithLp.fstL 2 ℝ ℝ E).continuous.comp_continuousOn
        hG_cd.continuousOn).comp_continuous he.continuous fun y ↦ by
          change g y < ε + g y; linarith
    have hcs : HasCompactSupport (fun y : E ↦ (G (WithLp.toLp 2 (ε + g y, y))).fst) :=
      HasCompactSupport.of_support_subset_isCompact (he.isCompact_preimage hK) fun y hy ↦ by
        by_contra hnot; exact hy (by simp [hG_zero _ hnot])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hG_tang_int : ∀ j : Fin m, Integrable
      (fun y : E ↦ fderiv ℝ g y (EuclideanSpace.single j 1) *
        (G (WithLp.toLp 2 (ε + g y, y))).snd j) := fun j ↦ by
    have he : Topology.IsClosedEmbedding (fun y : E ↦ WithLp.toLp 2 (ε + g y, y)) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
        (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
          ((continuous_const.add hg.continuous).prodMk continuous_id)
          (fun _ _ h ↦ (Prod.mk.inj h).2) (fun C hC ↦ by
            have heq : (fun y : E ↦ (ε + g y, y)) '' C =
                {p : ℝ × E | p.1 = ε + g p.2} ∩ Prod.snd ⁻¹' C := by
              ext ⟨s, y⟩; simp only [mem_image, mem_inter_iff, mem_ofPred_eq, mem_preimage,
                Prod.mk.injEq]
              exact ⟨fun ⟨y', hy', h1, h2⟩ ↦ ⟨h2 ▸ h1.symm, h2 ▸ hy'⟩,
                fun ⟨h1, h2⟩ ↦ ⟨y, h2, h1.symm, rfl⟩⟩
            rw [heq]
            exact (isClosed_eq continuous_fst (continuous_const.add
              (hg.continuous.comp continuous_snd))).inter (hC.preimage continuous_snd)))
    have hc1 : Continuous (fun y : E ↦ fderiv ℝ g y (EuclideanSpace.single j 1)) :=
      (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    have hc2 : Continuous (fun y : E ↦ (G (WithLp.toLp 2 (ε + g y, y))).snd j) :=
      (((EuclideanSpace.proj j).comp (WithLp.sndL 2 ℝ ℝ E)).continuous.comp_continuousOn
        hG_cd.continuousOn).comp_continuous he.continuous fun y ↦ by
          change g y < ε + g y; linarith
    have hcs : HasCompactSupport (fun y : E ↦ fderiv ℝ g y (EuclideanSpace.single j 1) *
        (G (WithLp.toLp 2 (ε + g y, y))).snd j) :=
      HasCompactSupport.of_support_subset_isCompact (he.isCompact_preimage hK) fun y hy ↦ by
        by_contra hnot; exact hy (by simp [hG_zero _ hnot])
    exact (hc1.mul hc2).integrable_of_hasCompactSupport hcs
  rw [← integral_finsetSum _ fun j _ ↦ hG_tang_int j, neg_add_eq_sub, ← neg_sub,
    ← integral_sub hG_bd_int (integrable_finsetSum _ fun j _ ↦ hG_tang_int j)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [WithLp.prod_inner_apply]
  simp only [inner_neg_right, RCLike.inner_apply, conj_trivial]
  have hinner : ⟪(G (WithLp.toLp 2 (ε + g y, y))).snd, gradient g y⟫_ℝ =
      ∑ j : Fin m, fderiv ℝ g y (EuclideanSpace.single j 1) *
        (G (WithLp.toLp 2 (ε + g y, y))).snd j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj : gradient g y j = fderiv ℝ g y (EuclideanSpace.single j 1) := by
      have hfd := (hasGradientAt_iff_hasFDerivAt.mp (hgd y).hasGradientAt).fderiv
      have h1 : fderiv ℝ g y (EuclideanSpace.single j 1) =
          ⟪gradient g y, EuclideanSpace.single j 1⟫_ℝ := by
        rw [← InnerProductSpace.toDual_apply_apply]
        exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1)) hfd
      rw [h1, EuclideanSpace.inner_single_right]; simp
    simp only [star_trivial, hgj, mul_comm]
  change (G (WithLp.toLp 2 (ε + g y, y))).fst -
      ∑ i : Fin m, fderiv ℝ g y (EuclideanSpace.single i 1) *
        (G (WithLp.toLp 2 (ε + g y, y))).snd i =
    1 * (G (WithLp.toLp 2 (ε + g y, y))).fst + -⟪(G (WithLp.toLp 2 (ε +
      g y, y))).snd, gradient g y⟫_ℝ
  rw [hinner]; ring

/-- **Shifted-Epigraph Divergence Formula** for `C¹` vector fields on `{z | g z.snd < z.fst}`
that are compactly supported in `ball 0 r₁`, bounded, possess a `𝓝[>] 0` vertical boundary trace
`G_bdry`, and have bounded divergence `tr(DG)` on the epigraph (without requiring bounded `DG` up
to the graph). -/
theorem integral_epigraph_trace_fderiv_of_contDiffOn {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ} (hM : 0 ≤ M)
    (hgrad_bd : ∀ y, ‖gradient g y‖ ≤ M)
    {G : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))}
    {G_bdry : EuclideanSpace ℝ (Fin m) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))}
    (hG_cd : ContDiffOn ℝ 1 G
      {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) | g z.snd < z.fst})
    {K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))} (hK : IsCompact K)
    (hG_zero : ∀ z, z ∉ K → G z = 0)
    (hTr_bd : ∃ B : ℝ, ∀ z ∈ {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) | g z.snd < z.fst},
      |LinearMap.trace ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) (fderiv ℝ G z).toLinearMap| ≤ B)
    {r₁ : ℝ}
    (hK_sub : K ⊆ ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) r₁)
    (hG0_bd : ∃ B₀ : ℝ, ∀ z, ‖G z‖ ≤ B₀)
    (hG_bdry_zero : ∀ y, r₁ ≤ ‖y‖ → G_bdry y = 0)
    (hG_lim : ∀ y, ‖y‖ < r₁ →
      Tendsto (fun ε : ℝ ↦ G (WithLp.toLp 2 (ε + g y, y))) (𝓝[>] 0) (𝓝 (G_bdry y))) :
    IntegrableOn
      (fun z ↦ LinearMap.trace ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
        (fderiv ℝ G z).toLinearMap)
      {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) | g z.snd < z.fst} ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦
        ⟪G_bdry y, WithLp.toLp 2 ((1 : ℝ), -gradient g y)⟫_ℝ) ∧
      (∫ z in {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) | g z.snd < z.fst},
          LinearMap.trace ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
            (fderiv ℝ G z).toLinearMap) =
        -(∫ y : EuclideanSpace ℝ (Fin m),
          ⟪G_bdry y, WithLp.toLp 2 ((1 : ℝ), -gradient g y)⟫_ℝ) := by
  let E := EuclideanSpace ℝ (Fin m)
  let S : Set (WithLp 2 (ℝ × E)) := {z | g z.snd < z.fst}
  have hS_open : IsOpen S :=
    isOpen_lt (hg.continuous.comp (WithLp.continuous_snd 2 ℝ E)) (WithLp.continuous_fst 2 ℝ E)
  have hGd : ∀ z ∈ S, DifferentiableAt ℝ G z := fun z hz ↦
    (hG_cd.differentiableOn one_ne_zero).differentiableAt (hS_open.mem_nhds hz)
  have hG_trace_zero : ∀ z, z ∉ K →
      LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G z).toLinearMap = 0 := fun z hz ↦ by
    have hev : G =ᶠ[𝓝 z] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw; exact hG_zero w hw
    simp [hev.fderiv_eq]
  obtain ⟨B, hB⟩ := hTr_bd
  have hTr_cont : ContinuousOn (fun z ↦
      LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G z).toLinearMap) S := by
    have h1 : ContDiffOn ℝ 1 (fun w ↦ (G w).fst) S :=
      (WithLp.fstL 2 ℝ ℝ E).contDiff.comp_contDiffOn hG_cd
    have h2 : ∀ j : Fin m, ContDiffOn ℝ 1 (fun w ↦ (G w).snd j) S := fun j ↦
      ((EuclideanSpace.proj j).comp (WithLp.sndL 2 ℝ ℝ E)).contDiff.comp_contDiffOn hG_cd
    have hsum_cont : ∀ s : Finset (Fin m), ContinuousOn (fun w ↦ ∑ j ∈ s,
        fderiv ℝ (fun q ↦ (G q).snd j) w
          (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1))) S := fun s ↦ by
      classical
      refine Finset.induction_on s continuousOn_const fun j s _ hrec ↦ ?_
      simp_rw [Finset.sum_insert ‹j ∉ s›]
      exact (((h2 j).continuousOn_fderiv_of_isOpen hS_open le_rfl).clm_apply
        continuousOn_const).add hrec
    have hRHS_cont : ContinuousOn (fun w ↦
        fderiv ℝ (fun q ↦ (G q).fst) w (WithLp.toLp 2 ((1 : ℝ), 0)) +
          ∑ j : Fin m, fderiv ℝ (fun q ↦ (G q).snd j) w
            (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1))) S :=
      ((h1.continuousOn_fderiv_of_isOpen hS_open le_rfl).clm_apply continuousOn_const).add
        (hsum_cont Finset.univ)
    exact hRHS_cont.congr fun w hw ↦ trace_fderiv_prodEuclid (hGd w hw)
  have hInt_S : IntegrableOn
      (fun z ↦ LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G z).toLinearMap) S := by
    have hmeas : AEStronglyMeasurable
        (fun z ↦ LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G z).toLinearMap)
        (volume.restrict S) := hTr_cont.aestronglyMeasurable hS_open.measurableSet
    have hbd : ∀ᵐ z ∂(volume.restrict S),
        ‖LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G z).toLinearMap‖ ≤
          K.indicator (fun _ ↦ max B 0) z := by
      rw [ae_restrict_iff' hS_open.measurableSet]
      refine Eventually.of_forall fun z hz ↦ ?_
      by_cases hzK : z ∈ K
      · rw [indicator_of_mem hzK, Real.norm_eq_abs]; exact (hB z hz).trans (le_max_left _ _)
      · rw [indicator_of_notMem hzK, hG_trace_zero z hzK, norm_zero]
    exact ((integrableOn_const (C := max B 0)
      (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet |>.mono_measure
      Measure.restrict_le_self).mono' hmeas hbd
  let εk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hεk_pos : ∀ k, 0 < εk k := fun k ↦ by positivity
  have hεk_lim : Tendsto εk atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall hεk_pos⟩
  let trG : WithLp 2 (ℝ × E) → ℝ := fun z ↦
    LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G z).toLinearMap
  have hLHS_lim : Tendsto (fun k : ℕ ↦
      ∫ z in {z | g z.snd + εk k < z.fst}, trG z) atTop (𝓝 (∫ z in S, trG z)) := by
    let Fk : ℕ → WithLp 2 (ℝ × E) → ℝ := fun k ↦ {z | g z.snd + εk k < z.fst}.indicator trG
    have hFk_eq : ∀ k, ∫ z in {z | g z.snd + εk k < z.fst}, trG z = ∫ z, Fk k z := fun k ↦ by
      have hm : MeasurableSet {z : WithLp 2 (ℝ × E) | g z.snd + εk k < z.fst} :=
        (isOpen_lt ((hg.continuous.comp (WithLp.continuous_snd 2 ℝ E)).add continuous_const)
          (WithLp.continuous_fst 2 ℝ E)).measurableSet
      rw [integral_indicator hm]
    have hnorm_ind : (fun z ↦ S.indicator (fun z ↦ ‖trG z‖) z) =
        fun z ↦ ‖S.indicator trG z‖ := by
      funext z; by_cases hz : z ∈ S <;> simp [hz]
    have hbound_S : Integrable (fun z ↦ S.indicator (fun z ↦ ‖trG z‖) z) volume := by
      rw [hnorm_ind]
      exact (hInt_S.integrable_indicator hS_open.measurableSet).norm
    simp_rw [hFk_eq, ← integral_indicator hS_open.measurableSet]
    refine tendsto_integral_of_dominated_convergence (S.indicator (fun z ↦ ‖trG z‖))
      (fun k ↦ (hInt_S.mono_set (fun z hz ↦ by
        change g z.snd < z.fst; change g z.snd + εk k < z.fst at hz
        linarith [hεk_pos k])).integrable_indicator
        (isOpen_lt ((hg.continuous.comp (WithLp.continuous_snd 2 ℝ E)).add continuous_const)
          (WithLp.continuous_fst 2 ℝ E)).measurableSet |>.aestronglyMeasurable)
      hbound_S
      (fun k ↦ Eventually.of_forall fun z ↦ by
        dsimp only [Fk]
        by_cases hzk : g z.snd + εk k < z.fst
        · have hzS : z ∈ S := by change g z.snd < z.fst; linarith [hεk_pos k]
          have hzk_mem : z ∈ {w : WithLp 2 (ℝ × E) | g w.snd + εk k < w.fst} := hzk
          rw [indicator_of_mem hzk_mem, indicator_of_mem hzS]
        · have hzk_not : z ∉ {w : WithLp 2 (ℝ × E) | g w.snd + εk k < w.fst} := hzk
          rw [indicator_of_notMem hzk_not, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) z)
      (Eventually.of_forall fun z ↦ ?_)
    by_cases hzS : z ∈ S
    · rw [indicator_of_mem hzS]
      have hgt : 0 < z.fst - g z.snd := sub_pos.mpr hzS
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_nhdsWithin_iff.mp hεk_lim).1.eventually (gt_mem_nhds hgt)]
        with k hk
      have hzk_mem : z ∈ {w : WithLp 2 (ℝ × E) | g w.snd + εk k < w.fst} := by
        change g z.snd + εk k < z.fst; linarith
      dsimp only [Fk]
      rw [indicator_of_mem hzk_mem]
    · rw [indicator_of_notMem hzS]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
      have hnzk : z ∉ {w : WithLp 2 (ℝ × E) | g w.snd + εk k < w.fst} := fun h ↦
        hzS (by change g z.snd < z.fst; change g z.snd + εk k < z.fst at h; linarith [hεk_pos k])
      dsimp only [Fk]
      rw [indicator_of_notMem hnzk]
  obtain ⟨B₀, hB₀⟩ := hG0_bd
  let fRHS : ℕ → E → ℝ := fun k y ↦
    ⟪G (WithLp.toLp 2 (εk k + g y, y)), WithLp.toLp 2 ((1 : ℝ), -gradient g y)⟫_ℝ
  let fLim : E → ℝ := fun y ↦ ⟪G_bdry y, WithLp.toLp 2 ((1 : ℝ), -gradient g y)⟫_ℝ
  have hnorm_vec : ∀ y : E, ‖WithLp.toLp 2 ((1 : ℝ), -gradient g y)‖ ≤ 1 + M := fun y ↦ by
    have hsq : ‖WithLp.toLp 2 ((1 : ℝ), -gradient g y)‖ ^ 2 ≤ (1 + M) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(1 : ℝ)‖ ^ 2 + ‖-gradient g y‖ ^ 2 ≤ (1 + M) ^ 2
      simp only [norm_one, one_pow, norm_neg]
      nlinarith [norm_nonneg (gradient g y), hgrad_bd y, hM]
    exact le_of_sq_le_sq hsq (by positivity)
  have hfRHS_zero : ∀ k (y : E), r₁ ≤ ‖y‖ → fRHS k y = 0 := fun k y hy ↦ by
    have hnot : WithLp.toLp 2 (εk k + g y, y) ∉ K := fun hmem ↦ by
      have hlt := mem_ball_zero_iff.mp (hK_sub hmem)
      have hyn : ‖y‖ ≤ ‖WithLp.toLp 2 (εk k + g y, y)‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_left (sq_nonneg _)
      linarith
    simp [fRHS, hG_zero _ hnot]
  have hfLim_zero : ∀ y : E, r₁ ≤ ‖y‖ → fLim y = 0 := fun y hy ↦ by
    simp [fLim, hG_bdry_zero y hy]
  have hfRHS_meas : ∀ k, AEStronglyMeasurable (fRHS k) volume := fun k ↦ by
    have hcont : Continuous (fRHS k) := by
      have hGcont : Continuous (fun y : E ↦ G (WithLp.toLp 2 (εk k + g y, y))) :=
        (hG_cd.continuousOn).comp_continuous
          ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
            ((continuous_const.add hg.continuous).prodMk continuous_id))
          fun y ↦ by change g y < εk k + g y; linarith [hεk_pos k]
      have hNcont : Continuous (fun y : E ↦ WithLp.toLp 2 ((1 : ℝ), -gradient g y)) :=
        (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp
          (continuous_const.prodMk ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
            (hg.continuous_fderiv (by simp))).neg)
      exact hGcont.inner hNcont
    exact hcont.aestronglyMeasurable
  have hfRHS_lim_pt : ∀ y : E, Tendsto (fun k ↦ fRHS k y) atTop (𝓝 (fLim y)) := fun y ↦ by
    by_cases hy : ‖y‖ < r₁
    · exact ((hG_lim y hy).comp hεk_lim).inner tendsto_const_nhds
    · push Not at hy
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only
      rw [hfRHS_zero k y hy, hfLim_zero y hy]
  have hfRHS_lim : ∀ᵐ y ∂volume, Tendsto (fun k ↦ fRHS k y) atTop (𝓝 (fLim y)) :=
    Eventually.of_forall hfRHS_lim_pt
  let bound : E → ℝ := (ball (0 : E) r₁).indicator (fun _ ↦ max B₀ 0 * (1 + M))
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (C := max B₀ 0 * (1 + M))
      (hs := isBounded_ball.measure_lt_top.ne)).integrable_indicator isOpen_ball.measurableSet
  have hfRHS_bd_pt : ∀ k (y : E), ‖fRHS k y‖ ≤ bound y := fun k y ↦ by
    by_cases hy : ‖y‖ < r₁
    · have hyb : y ∈ ball (0 : E) r₁ := mem_ball_zero_iff.mpr hy
      dsimp only [bound]
      rw [indicator_of_mem hyb]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hB₀ _).trans (le_max_left _ _))
        (hnorm_vec y) (norm_nonneg _) (by positivity))
    · push Not at hy
      have hyb : y ∉ ball (0 : E) r₁ := fun h ↦ not_lt.mpr hy (mem_ball_zero_iff.mp h)
      dsimp only [bound]
      rw [hfRHS_zero k y hy, norm_zero, indicator_of_notMem hyb]
  have hfRHS_bd : ∀ k, ∀ᵐ y ∂volume, ‖fRHS k y‖ ≤ bound y := fun k ↦
    Eventually.of_forall (hfRHS_bd_pt k)
  have hfLim_meas : AEStronglyMeasurable fLim volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hfRHS_meas hfRHS_lim
  have hfLim_bd : ∀ᵐ y ∂volume, ‖fLim y‖ ≤ bound y :=
    Eventually.of_forall fun y ↦ le_of_tendsto (hfRHS_lim_pt y).norm
      (Eventually.of_forall fun k ↦ hfRHS_bd_pt k y)
  have hfLim_int : Integrable fLim volume := hbound_int.mono' hfLim_meas hfLim_bd
  have hRHS_lim : Tendsto (fun k ↦ -(∫ y : E, fRHS k y)) atTop (𝓝 (-(∫ y : E, fLim y))) :=
    (tendsto_integral_of_dominated_convergence bound hfRHS_meas hbound_int hfRHS_bd
      hfRHS_lim).neg
  have heq_k : ∀ k, (∫ z in {z | g z.snd + εk k < z.fst}, trG z) = -(∫ y : E, fRHS k y) :=
    fun k ↦ integral_shifted_epigraph_trace_fderiv hg hG_cd hK hG_zero (hεk_pos k)
  exact ⟨hInt_S, hfLim_int, tendsto_nhds_unique hLHS_lim
    (hRHS_lim.congr' (Eventually.of_forall fun k ↦ (heq_k k).symm))⟩

end ShiftedEpigraphGreen

section Witnesses

/- Non-degenerate witness on the 3D unit ball `ball 0 1` with Hölder exponent `1 / 2`: the
normal-chord bound holds with a positive constant, and `fderivDivergence_sum` evaluates the
divergence of a nontrivial two-term sum to `9`. -/
example (x : EuclideanSpace ℝ (Fin 3)) :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    (∃ C : ℝ, 0 < C ∧ ∀ p ∈ frontier B, ∀ q ∈ frontier B,
      |⟪p - q, TauCeti.PDE.c1OutwardNormal (by omega : 0 < 3) B q⟫_ℝ| ≤
        C * ‖p - q‖ ^ (1 + ((1 / 2 : ℝ≥0) : ℝ))) ∧
    MeasureTheory.fderivDivergence
        (fun y ↦ ∑ i : Fin 2, if i = 0 then y else (2 : ℝ) • y) x = 9 := by
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  have hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 ((1 / 2 : ℝ≥0) : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl (by norm_num) (by norm_num)
      one_pos 0
  have hdiff : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        if i = 0 then y else (2 : ℝ) • y) x := fun i _ ↦ by
    split_ifs
    · exact differentiableAt_id
    · exact differentiableAt_id.const_smul (2 : ℝ)
  refine ⟨abs_inner_sub_c1OutwardNormal_le hB, ?_⟩
  rw [fderivDivergence_sum Finset.univ hdiff]
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  rw [MeasureTheory.fderivDivergence_const_smul (2 : ℝ) (fun y ↦ y) x,
    MeasureTheory.fderivDivergence_id]
  norm_num

end Witnesses

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
