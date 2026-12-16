/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors
(PaperLib/Analysis/ParabolicEllipticSchauder/NeumannApprox.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryNormal
public import PaperLib.Analysis.ParabolicEllipticSchauder.HolderCalc
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Geometry of a `C^{2,θ}` boundary graph chart

For a boundary graph chart `C` (PaperLib's `MeasureTheory.BoundaryGraphChart`) with a `C²`
profile `ψ` whose derivatives of order `≤ 2` are bounded by `M` and whose second derivative is
`θ`-Hölder with constant `M`:

* the graph map `y' ↦ C.graphPoint y'` is `C²`, with bounded and `θ`-Hölder derivative;
* `y' ↦ ‖N_C(y')‖⁻¹` (`N_C = C.inwardNormal`) is globally `C^{1,θ}`;
* the chart coordinates `x ↦ (y'(x), t(x))` (`chartCoordMap`) are `C²` with bounded derivative
  and `θ`-Hölder second derivative on compact convex sets (`chart_geometry_bounds`).

The proofs follow the private lemma `chart_geometry_bounds` of PaperLib's `NeumannApprox.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap TauCeti.PDE
open scoped ContDiff Gradient InnerProductSpace

namespace ReactionDiffusionLib.ObliqueProblem.NormalLift


abbrev Amb (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Tang (n : ℕ) := EuclideanSpace ℝ (Fin (n - 1))


/-- Continuous linear map version of `tangentialCoord`. -/
@[expose] def tanCoordCLM (n : ℕ) : Amb n →L[ℝ] Tang n :=
  LinearMap.toContinuousLinearMap
    { toFun := @tangentialCoord n
      map_add' := tangentialCoord_add
      map_smul' := fun r x ↦ by ext i; simp }

/-- Continuous linear map version of `verticalCoord`. -/
@[expose] def vertCoordCLM (n : ℕ) : Amb n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := @verticalCoord n
      map_add' := verticalCoord_add
      map_smul' := fun r x ↦ by by_cases hn : 0 < n <;> simp [verticalCoord_def, hn] }

/-- Continuous linear map version of `euclideanSplitJoin`. -/
@[expose] def splitJoinCLM (n : ℕ) : (Tang n × ℝ) →L[ℝ] Amb n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ @euclideanSplitJoin n p.1 p.2
      map_add' := fun p q ↦ by
        ext i
        by_cases h : i.val < n - 1
        · simp [euclideanSplitJoin_apply, h]
        · simp [euclideanSplitJoin_apply, h]
      map_smul' := fun r p ↦ by
        ext i
        by_cases h : i.val < n - 1
        · simp [euclideanSplitJoin_apply, h]
        · simp [euclideanSplitJoin_apply, h] }


/-- Local chart coordinate map
$\Psi_C(x) = (\mathrm{tan}(C.\mathrm{toCoord}(x)), C.\mathrm{height}(x))$. -/
@[expose] def chartCoordMap {n : ℕ} (C : BoundaryGraphChart n) (x : Amb n) : Tang n × ℝ :=
  (tangentialCoord (C.toCoord x), C.height x)

/-- If `d ≥ 1` is globally `C^{1,θ}`, then so is `(√d)⁻¹`. -/
theorem isGlobalC1Holder_inv_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} {d : E → ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hd : IsGlobalC1Holder θ d)
    (hd1 : ∀ x, 1 ≤ d x) : IsGlobalC1Holder θ (fun x ↦ (√(d x))⁻¹) := by
  obtain ⟨hdc1, B, hB, hd0, hdf1, hdf2⟩ := isGlobalC1Holder_iff.mp hd
  set q : E → ℝ := fun x ↦ (√(d x))⁻¹ with hq_def
  have hs1 : ∀ x, 1 ≤ √(d x) := fun x ↦ Real.one_le_sqrt.2 (hd1 x)
  have hq0 : ∀ x, 0 ≤ q x := fun x ↦ inv_nonneg.2 (Real.sqrt_nonneg _)
  have hq1 : ∀ x, q x ≤ 1 := fun x ↦ inv_le_one_of_one_le₀ (hs1 x)
  have hfd : ∀ x, HasFDerivAt q ((-(1 / 2) * q x ^ 3) • fderiv ℝ d x) x := by
    intro x
    have hpos : 0 < d x := lt_of_lt_of_le zero_lt_one (hd1 x)
    have hsne : √(d x) ≠ 0 := (lt_of_lt_of_le zero_lt_one (hs1 x)).ne'
    have h1 := (hasDerivAt_inv hsne).comp_hasFDerivAt x
      ((hdc1.differentiable one_ne_zero x).hasFDerivAt.sqrt hpos.ne')
    convert h1 using 1
    · rfl
    rw [smul_smul]
    congr 1
    simp only [q]
    have hsq : √(d x) ^ 2 = d x := Real.sq_sqrt hpos.le
    field_simp
  have hc1 : ContDiff ℝ 1 q :=
    (hdc1.sqrt fun x ↦ (lt_of_lt_of_le zero_lt_one (hd1 x)).ne').inv fun x ↦
      (lt_of_lt_of_le zero_lt_one (hs1 x)).ne'
  have hDq : ∀ x, fderiv ℝ q x = (-(1 / 2) * q x ^ 3) • fderiv ℝ d x := fun x ↦ (hfd x).fderiv
  have hcoef : ∀ x, |-(1 / 2) * q x ^ 3| ≤ 1 := fun x ↦ by
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (pow_nonneg (hq0 x) 3)]
    nlinarith [pow_le_one₀ (hq0 x) (hq1 x) (n := 3), pow_nonneg (hq0 x) 3]
  have hDq_bd : ∀ x, ‖fderiv ℝ q x‖ ≤ B := fun x ↦ by
    rw [hDq, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hcoef x) (hdf1 x) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hq_lip : ∀ x y, ‖q x - q y‖ ≤ B * ‖x - y‖ := fun x y ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hfd z).differentiableAt) (fun z _ ↦ hDq_bd z) (mem_univ y) (mem_univ x)
  -- the cube `q³` is `3B`-Lipschitz and bounded by `1`
  have hc_lip : ∀ x y, ‖q x ^ 3 - q y ^ 3‖ ≤ (3 * B) * ‖x - y‖ := fun x y ↦ by
    have hfac : q x ^ 3 - q y ^ 3 = (q x - q y) * (q x ^ 2 + q x * q y + q y ^ 2) := by ring
    have hb : |q x ^ 2 + q x * q y + q y ^ 2| ≤ 3 := by
      rw [abs_of_nonneg (by positivity [hq0 x, hq0 y])]
      nlinarith [hq0 x, hq0 y, hq1 x, hq1 y, mul_le_mul (hq1 x) (hq1 y) (hq0 y) zero_le_one]
    rw [hfac, norm_mul, Real.norm_eq_abs (_ + _)]
    calc ‖q x - q y‖ * |q x ^ 2 + q x * q y + q y ^ 2| ≤ (B * ‖x - y‖) * 3 :=
          mul_le_mul (hq_lip x y) hb (abs_nonneg _) (by positivity)
      _ = (3 * B) * ‖x - y‖ := by ring
  have hc_hold := holder_of_bounded_and_lipschitz hθ0 hθ1 zero_le_one (by positivity)
    (fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hq0 x) 3)]
      exact pow_le_one₀ (hq0 x) (hq1 x)) hc_lip
  set Kc : ℝ := max (3 * B) (2 * 1)
  refine isGlobalC1Holder_iff.mpr ⟨hc1, max 1 (B * Kc + B),
    le_trans zero_le_one (le_max_left _ _), fun x ↦ ?_,
    fun x ↦ (hDq_bd x).trans ((le_add_of_nonneg_left (by positivity)).trans (le_max_right _ _)),
    fun x y ↦ ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (hq0 x)]
    exact (hq1 x).trans (le_max_left _ _)
  · rw [hDq, hDq]
    have hsplit : (-(1 / 2) * q x ^ 3) • fderiv ℝ d x - (-(1 / 2) * q y ^ 3) • fderiv ℝ d y =
        (-(1 / 2) * (q x ^ 3 - q y ^ 3)) • fderiv ℝ d x +
          (-(1 / 2) * q y ^ 3) • (fderiv ℝ d x - fderiv ℝ d y) := by
      rw [smul_sub, mul_sub, sub_smul]; abel
    rw [hsplit]
    have hpow := Real.rpow_nonneg (norm_nonneg (x - y)) θ
    have h1 : ‖(-(1 / 2) * (q x ^ 3 - q y ^ 3)) • fderiv ℝ d x‖ ≤ Kc * ‖x - y‖ ^ θ * B := by
      rw [norm_smul, norm_mul, norm_neg]
      have : ‖(1 / 2 : ℝ)‖ ≤ 1 := by norm_num
      calc ‖(1 / 2 : ℝ)‖ * ‖q x ^ 3 - q y ^ 3‖ * ‖fderiv ℝ d x‖
          ≤ 1 * (Kc * ‖x - y‖ ^ θ) * B :=
            mul_le_mul (mul_le_mul this (hc_hold x y) (norm_nonneg _) zero_le_one) (hdf1 x)
              (norm_nonneg _) (by positivity)
        _ = Kc * ‖x - y‖ ^ θ * B := by ring
    have h2 : ‖(-(1 / 2) * q y ^ 3) • (fderiv ℝ d x - fderiv ℝ d y)‖ ≤ B * ‖x - y‖ ^ θ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hcoef y) (hdf2 x y) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc _ ≤ Kc * ‖x - y‖ ^ θ * B + B * ‖x - y‖ ^ θ := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = (B * Kc + B) * ‖x - y‖ ^ θ := by ring
      _ ≤ max 1 (B * Kc + B) * ‖x - y‖ ^ θ := by gcongr; exact le_max_right _ _


/-- Regularity and uniform derivative bounds for the geometric maps associated to a single
$C^{2,\theta}$ boundary graph chart `C`. -/
theorem chart_geometry_bounds {n : ℕ} {θ M : ℝ} (hn : 0 < n) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hM : 0 ≤ M) (C : BoundaryGraphChart n) (hprof_c2 : ContDiff ℝ 2 C.profile)
    (hprof_bd : ∀ m ≤ 2, ∀ y' : Tang n, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M)
    (hprof_hold : ∀ a b : Tang n,
      ‖iteratedFDeriv ℝ 2 C.profile a - iteratedFDeriv ℝ 2 C.profile b‖ ≤
        M * ‖a - b‖ ^ θ) :
    ContDiff ℝ 2 C.graphPoint ∧
    (∃ Kg : ℝ, 0 ≤ Kg ∧
      (∀ y' : Tang n, ‖fderiv ℝ C.graphPoint y'‖ ≤ Kg) ∧
      (∀ a b : Tang n, ‖fderiv ℝ C.graphPoint a - fderiv ℝ C.graphPoint b‖ ≤
        Kg * ‖a - b‖ ^ θ)) ∧
    IsGlobalC1Holder θ (fun y' ↦ ‖C.inwardNormal y'‖⁻¹) ∧
    (∃ KΨ : ℝ, 0 ≤ KΨ ∧
      (∀ x : Amb n, ‖fderiv ℝ C.height x‖ ≤ KΨ) ∧
      (∀ x : Amb n, ‖fderiv ℝ (chartCoordMap C) x‖ ≤ KΨ)) ∧
    (∀ K : Set (Amb n), IsCompact K → Convex ℝ K →
      IsC2HolderOn θ K C.height ∧ IsC2HolderOn θ K (chartCoordMap C)) := by
  have hθ1_le : θ ≤ 1 := hθ1.le
  have hfd1_bd : ∀ y' : Tang n, ‖fderiv ℝ C.profile y'‖ ≤ M := fun y' ↦ by
    have h1 := hprof_bd 1 (by norm_num) y'
    rwa [norm_iteratedFDeriv_one] at h1
  have hfd2_bd : ∀ y' : Tang n, ‖fderiv ℝ (fderiv ℝ C.profile) y'‖ ≤ M := fun y' ↦
    (norm_fderiv_fderiv_le_iteratedFDeriv_two hprof_c2 y').trans (hprof_bd 2 le_rfl y')
  have hfd2_hold : ∀ a b : Tang n,
      ‖fderiv ℝ (fderiv ℝ C.profile) a - fderiv ℝ (fderiv ℝ C.profile) b‖ ≤
        M * ‖a - b‖ ^ θ := fun a b ↦
    (norm_fderiv_fderiv_sub_le_iteratedFDeriv_two hprof_c2 a b).trans (hprof_hold a b)
  -- 1. `C.graphPoint` regularity and derivative bounds
  let G_lin : (Tang n × ℝ) →L[ℝ] Amb n :=
    C.rotation.symm.toContinuousLinearMap.comp (splitJoinCLM n)
  have hgraph_eq : C.graphPoint = fun y' ↦ C.center + G_lin (y', C.profile y') := by
    funext y'
    rw [BoundaryGraphChart.graphPoint_apply, BoundaryGraphChart.fromCoord_apply]
    rfl
  have hgraph_c2 : ContDiff ℝ 2 C.graphPoint := by
    rw [hgraph_eq]
    exact contDiff_const.add (G_lin.contDiff.comp (contDiff_id.prodMk hprof_c2))
  have hgraph_fd : ∀ y' : Tang n,
      fderiv ℝ C.graphPoint y' =
        G_lin.comp ((ContinuousLinearMap.id ℝ (Tang n)).prod (fderiv ℝ C.profile y')) := by
    intro y'
    rw [hgraph_eq]
    have hpair : HasFDerivAt (fun z' : Tang n ↦ (z', C.profile z'))
        ((ContinuousLinearMap.id ℝ (Tang n)).prod (fderiv ℝ C.profile y')) y' :=
      (hasFDerivAt_id y').prodMk ((hprof_c2.differentiable (by norm_num) y').hasFDerivAt)
    exact ((G_lin.hasFDerivAt.comp y' hpair).const_add C.center).fderiv
  let Kg₀ : ℝ := ‖G_lin‖ * max 1 M
  let Kg : ℝ := max Kg₀ (‖G_lin‖ * max M (2 * M))
  have hKg_nn : 0 ≤ Kg := le_trans (by positivity) (le_max_left _ _)
  have hgraph_fd_bd : ∀ y' : Tang n, ‖fderiv ℝ C.graphPoint y'‖ ≤ Kg := fun y' ↦ by
    refine le_trans ?_ (le_max_left _ _)
    rw [hgraph_fd y']
    refine (opNorm_comp_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def, id_apply]
    exact max_le
      (by simpa [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 M) (norm_nonneg v))
      ((ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right ((hfd1_bd y').trans (le_max_right 1 M)) (norm_nonneg v)))
  have hfd1_c1 : ContDiff ℝ 1 (fderiv ℝ C.profile) :=
    hprof_c2.fderiv_right (m := 1) (by norm_num)
  have hgraph_fd_hold : ∀ a b : Tang n,
      ‖fderiv ℝ C.graphPoint a - fderiv ℝ C.graphPoint b‖ ≤ Kg * ‖a - b‖ ^ θ := by
    intro a b
    rw [hgraph_fd a, hgraph_fd b]
    have hsub : G_lin.comp ((ContinuousLinearMap.id ℝ (Tang n)).prod (fderiv ℝ C.profile a)) -
          G_lin.comp ((ContinuousLinearMap.id ℝ (Tang n)).prod (fderiv ℝ C.profile b)) =
        G_lin.comp ((0 : Tang n →L[ℝ] Tang n).prod
          (fderiv ℝ C.profile a - fderiv ℝ C.profile b)) :=
      ContinuousLinearMap.ext fun v ↦ by
        simp [ContinuousLinearMap.prod_apply, ← map_sub]
    rw [hsub]
    have hprod_le :
        ‖(0 : Tang n →L[ℝ] Tang n).prod
            (fderiv ℝ C.profile a - fderiv ℝ C.profile b)‖ ≤
          ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        rw [ContinuousLinearMap.prod_apply, Prod.norm_def, zero_apply, norm_zero,
          max_eq_right (norm_nonneg _)]
        exact ContinuousLinearMap.le_opNorm _ v
    have hfd1_hold : ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤
        max M (2 * M) * ‖a - b‖ ^ θ :=
      holder_of_bounded_and_lipschitz hθ0 hθ1_le hM hM hfd1_bd
        (fun x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hfd1_c1.differentiable one_ne_zero z) (fun z _ ↦ hfd2_bd z)
          (mem_univ y) (mem_univ x)) a b
    calc ‖G_lin.comp ((0 : Tang n →L[ℝ] Tang n).prod
            (fderiv ℝ C.profile a - fderiv ℝ C.profile b))‖
        ≤ ‖G_lin‖ * ‖(0 : Tang n →L[ℝ] Tang n).prod
            (fderiv ℝ C.profile a - fderiv ℝ C.profile b)‖ := opNorm_comp_le _ _
      _ ≤ ‖G_lin‖ * (max M (2 * M) * ‖a - b‖ ^ θ) :=
          mul_le_mul_of_nonneg_left (hprod_le.trans hfd1_hold) (norm_nonneg _)
      _ = (‖G_lin‖ * max M (2 * M)) * ‖a - b‖ ^ θ := by ring
      _ ≤ Kg * ‖a - b‖ ^ θ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) θ)
  -- 2. `chartDualNormal C` is globally $C^{1,\theta}$
  let dualSymm : (Tang n →L[ℝ] ℝ) →L[ℝ] Tang n :=
    (InnerProductSpace.toDual ℝ (Tang n)).symm.toContinuousLinearMap
  let L_inw : (Tang n →L[ℝ] ℝ) →L[ℝ] Amb n :=
    G_lin.comp ((ContinuousLinearMap.inl ℝ (Tang n) ℝ).comp (-dualSymm))
  let c_inw : Amb n := G_lin (0, 1)
  have hinw_eq : C.inwardNormal = fun y' ↦ L_inw (fderiv ℝ C.profile y') + c_inw := by
    funext y'
    rw [BoundaryGraphChart.inwardNormal_apply]
    have hsplit : (-gradient C.profile y', (1 : ℝ)) = (-gradient C.profile y', 0) + (0, 1) := by
      ext <;> simp
    change G_lin (-gradient C.profile y', 1) = L_inw (fderiv ℝ C.profile y') + c_inw
    rw [hsplit, map_add]
    congr 1
  have hinw_c1 : ContDiff ℝ 1 C.inwardNormal := by
    rw [hinw_eq]
    exact (L_inw.contDiff.comp hfd1_c1).add contDiff_const
  have hinw_fd : ∀ y' : Tang n,
      fderiv ℝ C.inwardNormal y' = L_inw.comp (fderiv ℝ (fderiv ℝ C.profile) y') := by
    intro y'
    rw [hinw_eq]
    exact ((L_inw.hasFDerivAt.comp y'
      (hfd1_c1.differentiable one_ne_zero y').hasFDerivAt).add_const c_inw).fderiv
  set B_inw : ℝ := ‖L_inw‖ * M + ‖c_inw‖
  have hB_inw_nn : 0 ≤ B_inw := by positivity
  have hinw_c1h : IsGlobalC1Holder θ C.inwardNormal := by
    refine isGlobalC1Holder_iff.mpr
      ⟨hinw_c1, B_inw, hB_inw_nn, fun y' ↦ ?_, fun y' ↦ ?_, fun a b ↦ ?_⟩
    · rw [hinw_eq]
      calc ‖L_inw (fderiv ℝ C.profile y') + c_inw‖
          ≤ ‖L_inw (fderiv ℝ C.profile y')‖ + ‖c_inw‖ := norm_add_le _ _
        _ ≤ ‖L_inw‖ * ‖fderiv ℝ C.profile y'‖ + ‖c_inw‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
        _ ≤ ‖L_inw‖ * M + ‖c_inw‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (hfd1_bd y') (norm_nonneg L_inw)) le_rfl
    · rw [hinw_fd y']
      calc ‖L_inw.comp (fderiv ℝ (fderiv ℝ C.profile) y')‖
          ≤ ‖L_inw‖ * ‖fderiv ℝ (fderiv ℝ C.profile) y'‖ := opNorm_comp_le _ _
        _ ≤ ‖L_inw‖ * M := mul_le_mul_of_nonneg_left (hfd2_bd y') (norm_nonneg L_inw)
        _ ≤ B_inw := le_add_of_nonneg_right (norm_nonneg _)
    · rw [hinw_fd a, hinw_fd b]
      have hsub : L_inw.comp (fderiv ℝ (fderiv ℝ C.profile) a) -
            L_inw.comp (fderiv ℝ (fderiv ℝ C.profile) b) =
          L_inw.comp (fderiv ℝ (fderiv ℝ C.profile) a - fderiv ℝ (fderiv ℝ C.profile) b) :=
        ContinuousLinearMap.ext fun v ↦ by simp
      rw [hsub]
      calc ‖L_inw.comp (fderiv ℝ (fderiv ℝ C.profile) a -
              fderiv ℝ (fderiv ℝ C.profile) b)‖
          ≤ ‖L_inw‖ * ‖fderiv ℝ (fderiv ℝ C.profile) a -
              fderiv ℝ (fderiv ℝ C.profile) b‖ := opNorm_comp_le _ _
        _ ≤ ‖L_inw‖ * (M * ‖a - b‖ ^ θ) :=
            mul_le_mul_of_nonneg_left (hfd2_hold a b) (norm_nonneg L_inw)
        _ = (‖L_inw‖ * M) * ‖a - b‖ ^ θ := by ring
        _ ≤ B_inw * ‖a - b‖ ^ θ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _))
              (Real.rpow_nonneg (norm_nonneg _) θ)
  have hd_c1h :
      IsGlobalC1Holder θ (fun y' : Tang n ↦ ⟪C.inwardNormal y', C.inwardNormal y'⟫_ℝ) :=
    hinw_c1h.bilinear hθ0 hθ1_le (innerSL ℝ) hinw_c1h
  have hd_ge1 : ∀ y' : Tang n, 1 ≤ ⟪C.inwardNormal y', C.inwardNormal y'⟫_ℝ := by
    intro y'
    rw [real_inner_self_eq_norm_sq]
    nlinarith [C.one_le_norm_inwardNormal hn y']
  have hq : IsGlobalC1Holder θ (fun y' ↦ ‖C.inwardNormal y'‖⁻¹) := by
    have h := isGlobalC1Holder_inv_sqrt hθ0 hθ1_le hd_c1h hd_ge1
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using h
  -- 3. Derivative bounds and `IsC2HolderOn` for `C.height` and `chartCoordMap C`
  let L_tan : Amb n →L[ℝ] Tang n := (tanCoordCLM n).comp C.rotation.toContinuousLinearMap
  let L_vert : Amb n →L[ℝ] ℝ := (vertCoordCLM n).comp C.rotation.toContinuousLinearMap
  have htan_eq : (fun x : Amb n ↦ tangentialCoord (C.toCoord x)) =
      fun x ↦ L_tan x - L_tan C.center := by
    funext x
    rw [BoundaryGraphChart.toCoord_apply, map_sub]
    change tanCoordCLM n (C.rotation x - C.rotation C.center) = _
    rw [map_sub]; rfl
  have hvert_eq : (fun x : Amb n ↦ verticalCoord (C.toCoord x)) =
      fun x ↦ L_vert x - L_vert C.center := by
    funext x
    rw [BoundaryGraphChart.toCoord_apply, map_sub]
    change vertCoordCLM n (C.rotation x - C.rotation C.center) = _
    rw [map_sub]; rfl
  have hheight_eq : C.height = fun y ↦
      verticalCoord (C.toCoord y) - (C.profile ∘ fun z ↦ tangentialCoord (C.toCoord z)) y :=
    funext fun y ↦ BoundaryGraphChart.height_apply C y
  have htan_hfd : ∀ x : Amb n, HasFDerivAt (fun y ↦ tangentialCoord (C.toCoord y)) L_tan x :=
    fun x ↦ by rw [htan_eq]; exact L_tan.hasFDerivAt.sub_const _
  have hvert_hfd : ∀ x : Amb n, HasFDerivAt (fun y ↦ verticalCoord (C.toCoord y)) L_vert x :=
    fun x ↦ by rw [hvert_eq]; exact L_vert.hasFDerivAt.sub_const _
  have hheight_hfd : ∀ x : Amb n,
      HasFDerivAt C.height
        (L_vert - (fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp L_tan) x := by
    intro x
    rw [hheight_eq]
    have hcomp := (hprof_c2.differentiable (by norm_num)
      (tangentialCoord (C.toCoord x))).hasFDerivAt.comp x (htan_hfd x)
    exact (hvert_hfd x).fun_sub hcomp
  let KΨ : ℝ := max ‖L_tan‖ (‖L_vert‖ + M * ‖L_tan‖)
  have hKΨ_nn : 0 ≤ KΨ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hheight_fd_bd : ∀ x : Amb n, ‖fderiv ℝ C.height x‖ ≤ ‖L_vert‖ + M * ‖L_tan‖ := by
    intro x
    rw [(hheight_hfd x).fderiv]
    calc ‖L_vert - (fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp L_tan‖
        ≤ ‖L_vert‖ +
            ‖(fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp L_tan‖ :=
          norm_sub_le _ _
      _ ≤ ‖L_vert‖ +
            ‖fderiv ℝ C.profile (tangentialCoord (C.toCoord x))‖ * ‖L_tan‖ :=
          add_le_add le_rfl (opNorm_comp_le _ _)
      _ ≤ ‖L_vert‖ + M * ‖L_tan‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (hfd1_bd _) (norm_nonneg _))
  have hcoord_fd_bd : ∀ x : Amb n, ‖fderiv ℝ (chartCoordMap C) x‖ ≤ KΨ := fun x ↦ by
    have hpair : HasFDerivAt (chartCoordMap C) (L_tan.prod (fderiv ℝ C.height x)) x :=
      (htan_hfd x).prodMk ((hheight_hfd x).differentiableAt.hasFDerivAt)
    rw [hpair.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hKΨ_nn fun v ↦ ?_
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
    exact max_le
      ((ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)))
      ((ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right ((hheight_fd_bd x).trans (le_max_right _ _)) (norm_nonneg v)))
  refine ⟨hgraph_c2, ⟨Kg, hKg_nn, hgraph_fd_bd, hgraph_fd_hold⟩, hq,
    ⟨KΨ, hKΨ_nn, fun x ↦ (hheight_fd_bd x).trans (le_max_right _ _), hcoord_fd_bd⟩, ?_⟩
  intro K hKc hKv
  have htan_c2h : IsC2HolderOn θ K (fun x : Amb n ↦ tangentialCoord (C.toCoord x)) := by
    rw [htan_eq]
    exact IsC2HolderOn.of_contDiff3 hθ0 hθ1_le hKc hKv (L_tan.contDiff.sub contDiff_const)
  have hvert_c2h : IsC2HolderOn θ K (fun x : Amb n ↦ verticalCoord (C.toCoord x)) := by
    rw [hvert_eq]
    exact IsC2HolderOn.of_contDiff3 hθ0 hθ1_le hKc hKv (L_vert.contDiff.sub contDiff_const)
  have hprof_comp :
      IsC2HolderOn θ K (C.profile ∘ fun x : Amb n ↦ tangentialCoord (C.toCoord x)) :=
    IsC2HolderOn.comp_global hθ0 hθ1_le hKc hKv hprof_c2 hM hfd2_bd hfd2_hold htan_c2h
  have hheight_c2h : IsC2HolderOn θ K C.height := by
    rw [hheight_eq]
    exact hvert_c2h.sub hprof_comp
  exact ⟨hheight_c2h, htan_c2h.prodMk hheight_c2h⟩

end ReactionDiffusionLib.ObliqueProblem.NormalLift

end
