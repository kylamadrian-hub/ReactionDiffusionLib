/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicEllipticSchauder.ConormalChart
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.Holder.Two

import PaperLib.Analysis.ParabolicEllipticSchauder.InteriorLift

/-!
# Chart-Piece $C^{2,\theta}$ Assembly Estimates

This module bridges global `TauCeti.C2HolderSpace` local representatives produced by interior and
boundary lifts (`InteriorLift`, `BoundaryLift`) with the domain-level `spatialHolderENorm` and
`spatialC2HolderENorm` norms from `NeumannSpaces`, proved unconditionally under standard Lean
axioms:

1. **Global-to-domain Hölder comparison** (`spatialHolderENorm_le_of_holderSpace`): bounds
   `spatialHolderENorm θ Ω f ≤ ENNReal.ofReal (2 * ‖F‖)` for any global `F : TauCeti.HolderSpace`.
2. **`C2HolderSpace` scalar coordinate bounds** (`c2HolderSpace_coord_bounds`): extracts uniform
   supremum and global `θ`-Hölder bounds (linear in `‖w‖`) for `w`, `∂_a w`, and
   `∂_b ∂_a w`.
3. **Interior & boundary chart pieces** (`c2Holder_chart_piece_interior`,
   `c2Holder_chart_piece_boundary`): multiplies a global `w : TauCeti.C2HolderSpace` (or its
   pullback `w ∘ χ.homeomorph.symm` on a `ConormalChart`) by a compactly supported smooth cutoff
   `ψ`, producing global `C²` smoothness and `TauCeti.HolderSpace` representatives of `v`,
   `∇ v · i`, and `spatialSecondPartial i j v` with norms bounded linearly in `‖w‖`.

## Main declarations

* `PaperLib.Analysis.ParabolicEllipticSchauder.spatialHolderENorm_le_of_holderSpace`
* `PaperLib.Analysis.ParabolicEllipticSchauder.c2HolderSpace_coord_bounds`
* `PaperLib.Analysis.ParabolicEllipticSchauder.c2Holder_chart_piece_interior`
* `PaperLib.Analysis.ParabolicEllipticSchauder.c2Holder_chart_piece_boundary`
-/

noncomputable section

open Metric Set Topology Filter
open scoped ContDiff ENNReal Gradient NNReal BoundedContinuousFunction

namespace PaperLib.Analysis.ParabolicEllipticSchauder

section ChartAssembly

private lemma euclideanSpace_eq_sum_single {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) :
    v = ∑ a : Fin (m + 1), (v a) • EuclideanSpace.single a (1 : ℝ) := by
  ext c
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single c]
  · simp [EuclideanSpace.single]
  · intro a _ hac
    simp [EuclideanSpace.single, hac.symm]
  · intro hc
    exact (hc (Finset.mem_univ c)).elim

/-- A function agreeing everywhere with a global `TauCeti.HolderSpace` element `F` satisfies
`TauCeti.PDE.spatialHolderENorm θ Ω f ≤ ENNReal.ofReal (2 * ‖F‖)` for every domain `Ω`. -/
public theorem spatialHolderENorm_le_of_holderSpace {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (F : TauCeti.HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin n)) ℝ) (hf : ∀ x, f x = F x) :
    TauCeti.PDE.spatialHolderENorm θ Ω f ≤ ENNReal.ofReal (2 * ‖F‖) := by
  rw [TauCeti.PDE.spatialHolderENorm_apply, TauCeti.PDE.spatialC0ENorm_apply]
  have h1 : (⨆ x ∈ closure Ω, ENNReal.ofReal |f x|) ≤ ENNReal.ofReal ‖F‖ := by
    refine iSup₂_le fun x _ ↦ ENNReal.ofReal_le_ofReal ?_
    rw [hf x]
    simpa only [Real.norm_eq_abs] using F.norm_apply_le x
  have h2 : (⨆ x ∈ closure Ω, ⨆ y ∈ closure Ω \ {x},
      ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ θ)) ≤ ENNReal.ofReal ‖F‖ := by
    refine iSup₂_le fun x _ ↦ iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    have hne : x ≠ y := Ne.symm hy.2
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hrpow : 0 < ‖x - y‖ ^ θ := Real.rpow_pos_of_pos hpos θ
    rw [div_le_iff₀ hrpow, hf x, hf y]
    have hd := F.holderWith_nnnorm.dist_le x y
    rw [Real.dist_eq, dist_eq_norm, coe_nnNorm, Real.coe_toNNReal θ hθ0.le] at hd
    exact hd
  calc (⨆ x ∈ closure Ω, ENNReal.ofReal |f x|) +
        (⨆ x ∈ closure Ω, ⨆ y ∈ closure Ω \ {x},
          ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ θ))
      ≤ ENNReal.ofReal ‖F‖ + ENNReal.ofReal ‖F‖ := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * ‖F‖) := by
        rw [← ENNReal.ofReal_add (norm_nonneg F) (norm_nonneg F), two_mul]

/-- Global supremum and `θ`-Hölder bounds (linear in `‖w‖`) for `w`, its coordinate first
partials `∂_a w`, and its second Fréchet derivative coordinates `w.secondFDeriv · eb ea`. -/
public theorem c2HolderSpace_coord_bounds {m : ℕ} {θ : ℝ} (hθ1 : θ < 1)
    (w : TauCeti.C2HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ) :
    let E := EuclideanSpace ℝ (Fin (m + 1))
    let θnn : ℝ≥0 := θ.toNNReal
    (∀ y : E, |w y| ≤ ‖w‖) ∧
    HolderWith (2 * ‖w‖₊) θnn (w : E → ℝ) ∧
    (∀ a : Fin (m + 1), ∀ y : E,
      |fderiv ℝ (w : E → ℝ) y (EuclideanSpace.single a 1)| ≤ ‖w‖) ∧
    (∀ a : Fin (m + 1), HolderWith (2 * ‖w‖₊) θnn
      (fun y : E ↦ fderiv ℝ (w : E → ℝ) y (EuclideanSpace.single a 1))) ∧
    (∀ a b : Fin (m + 1), ∀ y : E,
      |w.secondFDeriv y (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)| ≤ ‖w‖) ∧
    (∀ a b : Fin (m + 1), HolderWith ‖w‖₊ θnn
      (fun y : E ↦
        w.secondFDeriv y (EuclideanSpace.single b 1) (EuclideanSpace.single a 1))) := by
  intro E θnn
  have hθnn1 : θnn ≤ 1 := Real.toNNReal_le_one.mpr hθ1.le
  have hto : ‖w‖.toNNReal = ‖w‖₊ := by
    ext; exact Real.coe_toNNReal _ (norm_nonneg w)
  have hmax_eq : max ‖w‖₊ (2 * ‖w‖.toNNReal) = 2 * ‖w‖₊ := by
    rw [hto, max_eq_right]
    exact le_mul_of_one_le_left bot_le (by norm_num)
  have hw_bd : ∀ y : E, |w y| ≤ ‖w‖ := fun y ↦ by
    have h1 : |w y| ≤ ‖w.toBoundedContinuousFunction‖ := by
      rw [← w.toBoundedContinuousFunction_apply y]
      simpa only [Real.norm_eq_abs] using
        BoundedContinuousFunction.norm_coe_le_norm w.toBoundedContinuousFunction y
    exact h1.trans w.norm_toBoundedContinuousFunction_le
  have hw_fd_op : ∀ y : E, ‖fderiv ℝ (w : E → ℝ) y‖ ≤ ‖w‖ := fun y ↦ by
    rw [w.fderiv_eq y]
    exact (BoundedContinuousFunction.norm_coe_le_norm w.fderiv y).trans w.norm_fderiv_le
  have hw_lip : LipschitzWith ‖w‖₊ (w : E → ℝ) :=
    lipschitzWith_of_nnNorm_fderiv_le w.differentiable fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]; exact hw_fd_op y
  have hw_hold : HolderWith (2 * ‖w‖₊) θnn (w : E → ℝ) := by
    have h := TauCeti.PDE.holderWith_of_lipschitzWith_of_bound hθnn1 (norm_nonneg w) hw_lip
      (fun y ↦ by rw [Real.norm_eq_abs]; exact hw_bd y)
    rwa [hmax_eq] at h
  have hdw_bd : ∀ a : Fin (m + 1), ∀ y : E,
      |fderiv ℝ (w : E → ℝ) y (EuclideanSpace.single a 1)| ≤ ‖w‖ := fun a y ↦ by
    have h1 := (fderiv ℝ (w : E → ℝ) y).le_opNorm (EuclideanSpace.single a 1)
    have hea : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by simp
    rw [hea, mul_one, Real.norm_eq_abs] at h1
    exact h1.trans (hw_fd_op y)
  have hdw_hold : ∀ a : Fin (m + 1), HolderWith (2 * ‖w‖₊) θnn
      (fun y : E ↦ fderiv ℝ (w : E → ℝ) y (EuclideanSpace.single a 1)) := fun a ↦ by
    let ea := EuclideanSpace.single a (1 : ℝ)
    let La : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ea
    have hLa : ‖La‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      have hea : ‖ea‖ = 1 := by simp [ea]
      simpa [La, hea] using L.le_opNorm ea
    have hdiff : Differentiable ℝ (fun y : E ↦ fderiv ℝ (w : E → ℝ) y ea) := fun y ↦ by
      have hfd : HasFDerivAt (fun z : E ↦ fderiv ℝ (w : E → ℝ) z ea)
          (La.comp (w.secondFDeriv y)) y := by
        have h1 := La.hasFDerivAt.comp y (w.hasFDerivAt_fderiv y)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
          simp [La, w.fderiv_eq z])
      exact hfd.differentiableAt
    have hlip : LipschitzWith ‖w‖₊ (fun y : E ↦ fderiv ℝ (w : E → ℝ) y ea) :=
      lipschitzWith_of_nnNorm_fderiv_le hdiff fun y ↦ by
        have hfd : HasFDerivAt (fun z : E ↦ fderiv ℝ (w : E → ℝ) z ea)
            (La.comp (w.secondFDeriv y)) y := by
          have h1 := La.hasFDerivAt.comp y (w.hasFDerivAt_fderiv y)
          exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
            simp [La, w.fderiv_eq z])
        rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, hfd.fderiv]
        calc ‖La.comp (w.secondFDeriv y)‖
            ≤ ‖La‖ * ‖w.secondFDeriv y‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * ‖w.secondFDeriv‖ :=
              mul_le_mul hLa (w.secondFDeriv.norm_apply_le y) (norm_nonneg _) zero_le_one
          _ ≤ ‖w‖ := by rw [one_mul]; exact w.norm_secondFDeriv_le
    have h := TauCeti.PDE.holderWith_of_lipschitzWith_of_bound hθnn1 (norm_nonneg w) hlip
      (fun y ↦ by rw [Real.norm_eq_abs]; exact hdw_bd a y)
    rwa [hmax_eq] at h
  have hd2_bd : ∀ a b : Fin (m + 1), ∀ y : E,
      |w.secondFDeriv y (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)| ≤ ‖w‖ :=
    fun a b y ↦ by
      have hea : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by simp
      have heb : ‖EuclideanSpace.single b (1 : ℝ)‖ = 1 := by simp
      calc |w.secondFDeriv y (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)|
          = ‖w.secondFDeriv y (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖w.secondFDeriv y (EuclideanSpace.single b 1)‖ *
              ‖EuclideanSpace.single a (1 : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖w.secondFDeriv y‖ * ‖EuclideanSpace.single b (1 : ℝ)‖) * 1 := by
            rw [hea]
            exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) zero_le_one
        _ = ‖w.secondFDeriv y‖ := by rw [heb, mul_one, mul_one]
        _ ≤ ‖w.secondFDeriv‖ := w.secondFDeriv.norm_apply_le y
        _ ≤ ‖w‖ := w.norm_secondFDeriv_le
  have hd2_hold : ∀ a b : Fin (m + 1), HolderWith ‖w‖₊ θnn
      (fun y : E ↦
        w.secondFDeriv y (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)) := fun a b ↦ by
    let ea := EuclideanSpace.single a (1 : ℝ)
    let eb := EuclideanSpace.single b (1 : ℝ)
    have hea : ‖ea‖ = 1 := by simp [ea]
    have heb : ‖eb‖ = 1 := by simp [eb]
    have h : HolderOnWith ‖w‖.toNNReal θnn
        (fun y : E ↦ w.secondFDeriv y eb ea) univ :=
      TauCeti.PDE.holderOnWith_of_norm_sub_le (norm_nonneg w) fun x _ y _ ↦ by
        have hsub : w.secondFDeriv x eb ea - w.secondFDeriv y eb ea =
            (w.secondFDeriv x - w.secondFDeriv y) eb ea := by simp
        rw [hsub]
        calc ‖(w.secondFDeriv x - w.secondFDeriv y) eb ea‖
            ≤ ‖(w.secondFDeriv x - w.secondFDeriv y) eb‖ * ‖ea‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖w.secondFDeriv x - w.secondFDeriv y‖ * ‖eb‖) * 1 := by
              rw [hea]
              exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) zero_le_one
          _ = ‖w.secondFDeriv x - w.secondFDeriv y‖ := by rw [heb, mul_one, mul_one]
          _ ≤ ‖w.secondFDeriv‖ * ‖x - y‖ ^ (θnn : ℝ) := by
              simpa only [dist_eq_norm, coe_nnNorm] using
                w.secondFDeriv.holderWith_nnnorm.dist_le x y
          _ ≤ ‖w‖ * ‖x - y‖ ^ (θnn : ℝ) :=
              mul_le_mul_of_nonneg_right w.norm_secondFDeriv_le
                (Real.rpow_nonneg (norm_nonneg _) _)
    rw [hto] at h
    exact fun x y ↦ h x trivial y trivial
  exact ⟨hw_bd, hw_hold, hdw_bd, hdw_hold, hd2_bd, hd2_hold⟩

/-- Compactly supported smooth multiplication of a global `w : TauCeti.C2HolderSpace` on an
interior chart: produces global `C²` regularity and `TauCeti.HolderSpace` representatives of
`v = ψ * w`, `∇ v · i`, and `TauCeti.PDE.spatialSecondPartial i j v` with norms uniformly bounded
linearly in `‖w‖`. -/
public theorem c2Holder_chart_piece_interior {m : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ) :
    ∃ C_ψ : ℝ, 0 ≤ C_ψ ∧
      ∀ w : TauCeti.C2HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
        let v := fun x ↦ ψ x * w x
        ContDiff ℝ 2 v ∧
        (∃ F0 : TauCeti.HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
          (∀ x, v x = F0 x) ∧ ‖F0‖ ≤ C_ψ * ‖w‖) ∧
        (∀ i : Fin (m + 1),
          ∃ F1 : TauCeti.HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
            (∀ x, gradient v x i = F1 x) ∧ ‖F1‖ ≤ C_ψ * ‖w‖) ∧
        (∀ i j : Fin (m + 1),
          ∃ F2 : TauCeti.HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
            (∀ x, TauCeti.PDE.spatialSecondPartial i j v x = F2 x) ∧ ‖F2‖ ≤ C_ψ * ‖w‖) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let θnn : ℝ≥0 := θ.toNNReal
  have hθnn0 : (0 : ℝ≥0) < θnn := Real.toNNReal_pos.mpr hθ0
  have hθnn1 : θnn ≤ 1 := Real.toNNReal_le_one.mpr hθ1.le
  obtain ⟨M0, K0, hM0_nn, hM0_bd, hK0⟩ :=
    TauCeti.PDE.holderWith_of_contDiff_hasCompactSupport hθnn1 (hψ_cd.of_le (by simp)) hψ_cpt
  have hψ1_ex : ∀ i : Fin (m + 1),
      ∃ (M1 : ℝ) (K1 : ℝ≥0), 0 ≤ M1 ∧
        (∀ x, |fderiv ℝ ψ x (EuclideanSpace.single i 1)| ≤ M1) ∧
        HolderWith K1 θnn (fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single i 1)) := by
    intro i
    let ei := EuclideanSpace.single i (1 : ℝ)
    have hcd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ ψ x ei) :=
      (ContinuousLinearMap.apply ℝ ℝ ei).contDiff.comp (hψ_cd.fderiv_right (m := 1) (by simp))
    have hcpt : HasCompactSupport (fun x ↦ fderiv ℝ ψ x ei) :=
      HasCompactSupport.of_support_subset_isCompact hψ_cpt fun x hx ↦ by
        by_contra hnot
        have hev : ψ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        exact hx (by simp [hev.fderiv_eq])
    exact TauCeti.PDE.holderWith_of_contDiff_hasCompactSupport hθnn1 hcd hcpt
  choose M1 K1 hM1_nn hM1_bd hK1 using hψ1_ex
  have hψ2_ex : ∀ i j : Fin (m + 1),
      ∃ (M2 : ℝ) (K2 : ℝ≥0), 0 ≤ M2 ∧
        (∀ x, |fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)| ≤ M2) ∧
        HolderWith K2 θnn (fun x ↦ fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) := by
    intro i j
    let ei := EuclideanSpace.single i (1 : ℝ)
    let ej := EuclideanSpace.single j (1 : ℝ)
    have hcd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ (fderiv ℝ ψ) x ei ej) :=
      (ContinuousLinearMap.apply ℝ ℝ ej).contDiff.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ei).contDiff.comp
          ((hψ_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := 1) (by simp)))
    have hcpt : HasCompactSupport (fun x ↦ fderiv ℝ (fderiv ℝ ψ) x ei ej) :=
      HasCompactSupport.of_support_subset_isCompact hψ_cpt fun x hx ↦ by
        by_contra hnot
        have hev : fderiv ℝ ψ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with z hz
          have hev2 : ψ =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with q hq
            exact image_eq_zero_of_notMem_tsupport hq
          simp [hev2.fderiv_eq]
        exact hx (by simp [hev.fderiv_eq])
    exact TauCeti.PDE.holderWith_of_contDiff_hasCompactSupport hθnn1 hcd hcpt
  choose M2 K2 hM2_nn hM2_bd hK2 using hψ2_ex
  let C0 : ℝ := 3 * M0 + (K0 : ℝ)
  let C1 : ℝ := ∑ i : Fin (m + 1), (3 * M1 i + (K1 i : ℝ))
  let C2 : ℝ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (3 * M2 i j + (K2 i j : ℝ))
  let C_ψ : ℝ := C0 + 2 * C1 + C2
  have hC0_nn : 0 ≤ C0 := add_nonneg (mul_nonneg (by norm_num) hM0_nn) K0.coe_nonneg
  have hC1_nn : 0 ≤ C1 := Finset.sum_nonneg fun i _ ↦
    add_nonneg (mul_nonneg (by norm_num) (hM1_nn i)) (K1 i).coe_nonneg
  have hC2_nn : 0 ≤ C2 := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    add_nonneg (mul_nonneg (by norm_num) (hM2_nn i j)) (K2 i j).coe_nonneg
  have hCψ_nn : 0 ≤ C_ψ :=
    add_nonneg (add_nonneg hC0_nn (mul_nonneg (by norm_num) hC1_nn)) hC2_nn
  have hC1_le : ∀ i, 3 * M1 i + (K1 i : ℝ) ≤ C1 := fun i ↦
    Finset.single_le_sum (f := fun k ↦ 3 * M1 k + (K1 k : ℝ))
      (fun k _ ↦ add_nonneg (mul_nonneg (by norm_num) (hM1_nn k)) (K1 k).coe_nonneg)
      (Finset.mem_univ i)
  have hC2_le : ∀ i j, 3 * M2 i j + (K2 i j : ℝ) ≤ C2 := fun i j ↦
    (Finset.single_le_sum (f := fun k ↦ 3 * M2 i k + (K2 i k : ℝ))
      (fun k _ ↦ add_nonneg (mul_nonneg (by norm_num) (hM2_nn i k)) (K2 i k).coe_nonneg)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a ↦ ∑ k : Fin (m + 1), (3 * M2 a k + (K2 a k : ℝ)))
      (fun a _ ↦ Finset.sum_nonneg fun k _ ↦
        add_nonneg (mul_nonneg (by norm_num) (hM2_nn a k)) (K2 a k).coe_nonneg)
      (Finset.mem_univ i))
  refine ⟨C_ψ, hCψ_nn, fun w ↦ ?_⟩
  let v : E → ℝ := fun x ↦ ψ x * w x
  have hv_cd2 : ContDiff ℝ 2 v := (hψ_cd.of_le (by simp)).mul w.contDiff_two
  obtain ⟨hw_bd, hw_hold, hdw_bd, hdw_hold, hd2_bd, hd2_hold⟩ :=
    c2HolderSpace_coord_bounds hθ1 w
  -- 0th order
  obtain ⟨F0, hF0_eq, hF0_norm⟩ :=
    TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 hM0_nn (norm_nonneg w)
      hM0_bd hK0 (s := univ) (fun _ h ↦ (h trivial).elim)
      (fun y _ ↦ hw_bd y) (fun x _ y _ ↦ hw_hold x y)
  have hF0_bd : ‖F0‖ ≤ C_ψ * ‖w‖ := by
    have h1 : ‖F0‖ ≤ C0 * ‖w‖ := hF0_norm.trans (by
      simp only [C0, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]; linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_ψ]; linarith) (norm_nonneg w))
  -- 1st order
  have hgrad_eq : ∀ j : Fin (m + 1), ∀ x : E,
      gradient v x j = fderiv ℝ ψ x (EuclideanSpace.single j 1) * w x +
        ψ x * fderiv ℝ (w : E → ℝ) x (EuclideanSpace.single j 1) := fun j x ↦ by
    rw [TauCeti.PDE.gradient_apply_eq_fderiv]
    have hd : HasFDerivAt v
        (ψ x • fderiv ℝ (w : E → ℝ) x + w x • fderiv ℝ ψ x) x :=
      (hψ_cd.differentiable (by simp) x).hasFDerivAt.mul
        (w.differentiable x).hasFDerivAt
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hF1_ex : ∀ i : Fin (m + 1),
      ∃ F1 : TauCeti.HolderSpace θnn E ℝ,
        (∀ x, gradient v x i = F1 x) ∧ ‖F1‖ ≤ C_ψ * ‖w‖ := by
    intro i
    obtain ⟨A1, hA1_eq, hA1_norm⟩ :=
      TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 (hM1_nn i) (norm_nonneg w)
        (hM1_bd i) (hK1 i) (s := univ) (fun _ h ↦ (h trivial).elim)
        (fun y _ ↦ hw_bd y) (fun x _ y _ ↦ hw_hold x y)
    obtain ⟨B1, hB1_eq, hB1_norm⟩ :=
      TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 hM0_nn (norm_nonneg w)
        hM0_bd hK0 (s := univ) (fun _ h ↦ (h trivial).elim)
        (fun y _ ↦ hdw_bd i y) (fun x _ y _ ↦ hdw_hold i x y)
    refine ⟨A1 + B1, fun x ↦ by
      rw [TauCeti.HolderSpace.add_apply, hA1_eq, hB1_eq, hgrad_eq i x], ?_⟩
    have hA : ‖A1‖ ≤ (3 * M1 i + (K1 i : ℝ)) * ‖w‖ := hA1_norm.trans (by
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]; linarith)
    have hB : ‖B1‖ ≤ C0 * ‖w‖ := hB1_norm.trans (by
      simp only [C0, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]; linarith)
    calc ‖A1 + B1‖ ≤ ‖A1‖ + ‖B1‖ := norm_add_le _ _
      _ ≤ (3 * M1 i + (K1 i : ℝ)) * ‖w‖ + C0 * ‖w‖ := add_le_add hA hB
      _ ≤ C1 * ‖w‖ + C0 * ‖w‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hC1_le i) (norm_nonneg w)) le_rfl
      _ ≤ C_ψ * ‖w‖ := by
          have : C1 + C0 ≤ C_ψ := by dsimp only [C_ψ]; linarith
          nlinarith [norm_nonneg w]
  -- 2nd order
  have hF2_ex : ∀ i j : Fin (m + 1),
      ∃ F2 : TauCeti.HolderSpace θnn E ℝ,
        (∀ x, TauCeti.PDE.spatialSecondPartial i j v x = F2 x) ∧ ‖F2‖ ≤ C_ψ * ‖w‖ := by
    intro i j
    let ei := EuclideanSpace.single i (1 : ℝ)
    let ej := EuclideanSpace.single j (1 : ℝ)
    have hsec_eq : ∀ x : E, TauCeti.PDE.spatialSecondPartial i j v x =
        fderiv ℝ (fderiv ℝ ψ) x ei ej * w x +
        fderiv ℝ ψ x ej * fderiv ℝ (w : E → ℝ) x ei +
        fderiv ℝ ψ x ei * fderiv ℝ (w : E → ℝ) x ej +
        ψ x * w.secondFDeriv x ei ej := fun x ↦ by
      rw [TauCeti.PDE.spatialSecondPartial_apply]
      have hfun : (fun y ↦ gradient v y j) =
          fun y ↦ fderiv ℝ ψ y ej * w y + ψ y * fderiv ℝ (w : E → ℝ) y ej :=
        funext (hgrad_eq j)
      rw [hfun]
      let L_ej : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ej
      have hdψj : HasFDerivAt (fun y ↦ fderiv ℝ ψ y ej)
          (L_ej.comp (fderiv ℝ (fderiv ℝ ψ) x)) x :=
        L_ej.hasFDerivAt.comp x
          (((hψ_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt)
      have hdwj : HasFDerivAt (fun y ↦ fderiv ℝ (w : E → ℝ) y ej)
          (L_ej.comp (w.secondFDeriv x)) x :=
        (L_ej.hasFDerivAt.comp x (w.hasFDerivAt_fderiv x)).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by simp [L_ej, w.fderiv_eq z])
      have hd1 := hdψj.mul (w.differentiable x).hasFDerivAt
      have hd2 := (hψ_cd.differentiable (by simp) x).hasFDerivAt.mul hdwj
      have hdtot : HasFDerivAt
          (fun y ↦ fderiv ℝ ψ y ej * w y + ψ y * fderiv ℝ (w : E → ℝ) y ej) _ x :=
        hd1.add hd2
      rw [hdtot.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, L_ej, smul_eq_mul]
      ring
    obtain ⟨T1, hT1_eq, hT1_norm⟩ :=
      TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 (hM2_nn i j) (norm_nonneg w)
        (hM2_bd i j) (hK2 i j) (s := univ) (fun _ h ↦ (h trivial).elim)
        (fun y _ ↦ hw_bd y) (fun x _ y _ ↦ hw_hold x y)
    obtain ⟨T2, hT2_eq, hT2_norm⟩ :=
      TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 (hM1_nn j) (norm_nonneg w)
        (hM1_bd j) (hK1 j) (s := univ) (fun _ h ↦ (h trivial).elim)
        (fun y _ ↦ hdw_bd i y) (fun x _ y _ ↦ hdw_hold i x y)
    obtain ⟨T3, hT3_eq, hT3_norm⟩ :=
      TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 (hM1_nn i) (norm_nonneg w)
        (hM1_bd i) (hK1 i) (s := univ) (fun _ h ↦ (h trivial).elim)
        (fun y _ ↦ hdw_bd j y) (fun x _ y _ ↦ hdw_hold j x y)
    obtain ⟨T4, hT4_eq, hT4_norm⟩ :=
      TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 hM0_nn (norm_nonneg w)
        hM0_bd hK0 (s := univ) (fun _ h ↦ (h trivial).elim)
        (fun y _ ↦ hd2_bd j i y) (fun x _ y _ ↦ hd2_hold j i x y)
    refine ⟨T1 + T2 + T3 + T4, fun x ↦ ?_, ?_⟩
    · simp only [TauCeti.HolderSpace.add_apply, hT1_eq, hT2_eq, hT3_eq, hT4_eq, hsec_eq x, ei, ej]
    · have h1 : ‖T1‖ ≤ (3 * M2 i j + (K2 i j : ℝ)) * ‖w‖ := hT1_norm.trans (by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]; linarith)
      have h2 : ‖T2‖ ≤ (3 * M1 j + (K1 j : ℝ)) * ‖w‖ := hT2_norm.trans (by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]; linarith)
      have h3 : ‖T3‖ ≤ (3 * M1 i + (K1 i : ℝ)) * ‖w‖ := hT3_norm.trans (by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]; linarith)
      have h4 : ‖T4‖ ≤ C0 * ‖w‖ := hT4_norm.trans (by
        simp only [C0, coe_nnNorm]; nlinarith [hM0_nn, norm_nonneg w])
      have htri : ‖T1 + T2 + T3 + T4‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ + ‖T4‖ := by
        linarith [norm_add_le (T1 + T2 + T3) T4, norm_add_le (T1 + T2) T3, norm_add_le T1 T2]
      have hle1 : (3 * M2 i j + (K2 i j : ℝ)) * ‖w‖ ≤ C2 * ‖w‖ :=
        mul_le_mul_of_nonneg_right (hC2_le i j) (norm_nonneg w)
      have hle2 : (3 * M1 j + (K1 j : ℝ)) * ‖w‖ ≤ C1 * ‖w‖ :=
        mul_le_mul_of_nonneg_right (hC1_le j) (norm_nonneg w)
      have hle3 : (3 * M1 i + (K1 i : ℝ)) * ‖w‖ ≤ C1 * ‖w‖ :=
        mul_le_mul_of_nonneg_right (hC1_le i) (norm_nonneg w)
      dsimp only [C_ψ]; linarith
  exact ⟨hv_cd2, ⟨F0, fun x ↦ (hF0_eq x).symm, hF0_bd⟩, hF1_ex, hF2_ex⟩

/-- Second-order partial derivative `TauCeti.HolderSpace` representation for
`v x = ψ x * w (Ψ x)` on an arbitrary subset `U ⊆ χ.homeomorph.target` of a boundary
`ConormalChart`, factored out to keep elaboration fast and modular. -/
private lemma boundary_chart_second_partial {m : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {z : EuclideanSpace ℝ (Fin (m + 1))}
    (χ : TauCeti.PDE.ConormalChart m θ Ω z)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_tsupp : tsupport ψ ⊆ U)
    (hU_sub_tgt : U ⊆ χ.homeomorph.target)
    {LΨ : ℝ≥0} (hLΨ : LipschitzOnWith LΨ χ.homeomorph.symm U)
    (hfdΨ_cd1 : ContDiffOn ℝ 1 (fderiv ℝ χ.homeomorph.symm) χ.homeomorph.target)
    {Mψ2 : Fin (m + 1) → Fin (m + 1) → ℝ} {Kψ2 : Fin (m + 1) → Fin (m + 1) → ℝ≥0}
    (hMψ2_nn : ∀ i j, 0 ≤ Mψ2 i j)
    (hMψ2_bd : ∀ i j x,
      |fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)| ≤ Mψ2 i j)
    (hKψ2 : ∀ i j, HolderWith (Kψ2 i j) θ.toNNReal
      (fun x ↦ fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)))
    (hψ_zero_U : ∀ x ∉ U, ψ x = 0)
    (hψ1_zero_U : ∀ i : Fin (m + 1),
      ∀ x ∉ U, fderiv ℝ ψ x (EuclideanSpace.single i 1) = 0)
    (hψ2_zero_U : ∀ i j : Fin (m + 1),
      ∀ x ∉ U, fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = 0)
    {cB1_hs cB2_hs : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) →
      TauCeti.HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ}
    {cD_hs : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Fin (m + 1) →
      TauCeti.HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ}
    (hcB1_eq : ∀ i j a x, cB1_hs i j a x =
      fderiv ℝ ψ x (EuclideanSpace.single j 1) *
        fderiv ℝ χ.homeomorph.symm x (EuclideanSpace.single i 1) a)
    (hcB1_zero : ∀ i j a, ∀ x ∉ U, cB1_hs i j a x = 0)
    (hcB2_eq : ∀ i j a x, cB2_hs i j a x =
      ψ x * fderiv ℝ (fderiv ℝ χ.homeomorph.symm) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) a)
    (hcB2_zero : ∀ i j a, ∀ x ∉ U, cB2_hs i j a x = 0)
    (hcD_eq : ∀ i j a b x, cD_hs i j a b x =
      ψ x * fderiv ℝ χ.homeomorph.symm x (EuclideanSpace.single j 1) a *
        fderiv ℝ χ.homeomorph.symm x (EuclideanSpace.single i 1) b)
    (hcD_zero : ∀ i j a b, ∀ x ∉ U, cD_hs i j a b x = 0)
    (w : TauCeti.C2HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ)
    (hgrad_eq : ∀ j : Fin (m + 1), ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
      gradient (fun y ↦ ψ y * w (χ.homeomorph.symm y)) x j =
        fderiv ℝ ψ x (EuclideanSpace.single j 1) * w (χ.homeomorph.symm x) +
        ∑ a : Fin (m + 1),
          (ψ x * fderiv ℝ χ.homeomorph.symm x (EuclideanSpace.single j 1) a) *
            fderiv ℝ (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (χ.homeomorph.symm x)
              (EuclideanSpace.single a 1))
    (i j : Fin (m + 1)) :
    let E := EuclideanSpace ℝ (Fin (m + 1))
    let θnn : ℝ≥0 := θ.toNNReal
    let Lpow : ℝ := (LΨ : ℝ) ^ (θnn : ℝ)
    let fac : ℝ := 2 + 2 * Lpow
    ∃ F2 : TauCeti.HolderSpace θnn E ℝ,
      (∀ x, TauCeti.PDE.spatialSecondPartial i j
        (fun y ↦ ψ y * w (χ.homeomorph.symm y)) x = F2 x) ∧
      ‖F2‖ ≤ ((Mψ2 i j + (Kψ2 i j : ℝ) + 2 * Mψ2 i j * Lpow) +
        (∑ a : Fin (m + 1), fac * ‖cB1_hs i j a‖) +
        (∑ a : Fin (m + 1), fac * ‖cB1_hs j i a‖) +
        (∑ a : Fin (m + 1), fac * ‖cB2_hs i j a‖) +
        (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), fac * ‖cD_hs i j a b‖)) * ‖w‖ := by
  intro E θnn Lpow fac
  have hθnn0 : (0 : ℝ≥0) < θnn := Real.toNNReal_pos.mpr hθ0
  let Ψ : E → E := χ.homeomorph.symm
  let v : E → ℝ := fun y ↦ ψ y * w (Ψ y)
  obtain ⟨hw_bd, hw_hold, hdw_bd, hdw_hold, hd2_bd, hd2_hold⟩ :=
    c2HolderSpace_coord_bounds hθ1 w
  have hwΨ_hold : HolderOnWith (2 * ‖w‖₊ * LΨ ^ (θnn : ℝ)) θnn (fun x ↦ w (Ψ x)) U := by
    have h := hw_hold.comp_holderOnWith hLΨ.holderOnWith
    rwa [mul_one] at h
  have hmul_pull : ∀ (c : TauCeti.HolderSpace θnn E ℝ) (f : E → ℝ),
      (∀ x ∉ U, c x = 0) → (∀ y, |f y| ≤ ‖w‖) →
      HolderWith (2 * ‖w‖₊) θnn f →
      ∃ H : TauCeti.HolderSpace θnn E ℝ,
        (∀ x, H x = c x * f (Ψ x)) ∧ ‖H‖ ≤ fac * ‖c‖ * ‖w‖ := by
    intro c f hc0 hf_bd hf_hold
    have hcomp : HolderOnWith (2 * ‖w‖₊ * LΨ ^ (θnn : ℝ)) θnn (f ∘ Ψ) U := by
      simpa only [mul_one] using hf_hold.comp_holderOnWith hLΨ.holderOnWith
    obtain ⟨H, hH_eq, hH_norm⟩ :=
      TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 (norm_nonneg c) (norm_nonneg w)
        (fun x ↦ by simpa only [Real.norm_eq_abs] using c.norm_apply_le x)
        c.holderWith_nnnorm hc0 (fun x _ ↦ hf_bd (Ψ x)) hcomp
    refine ⟨H, hH_eq, hH_norm.trans ?_⟩
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_rpow, coe_nnNorm, fac, Lpow]
    linarith
  let ei := EuclideanSpace.single i (1 : ℝ)
  let ej := EuclideanSpace.single j (1 : ℝ)
  have hsec_eq : ∀ x : E, TauCeti.PDE.spatialSecondPartial i j v x =
      fderiv ℝ (fderiv ℝ ψ) x ei ej * w (Ψ x) +
      (∑ a : Fin (m + 1),
        (fderiv ℝ ψ x ej * fderiv ℝ Ψ x ei a) *
          fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1)) +
      (∑ a : Fin (m + 1),
        (fderiv ℝ ψ x ei * fderiv ℝ Ψ x ej a) *
          fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1)) +
      (∑ a : Fin (m + 1),
        (ψ x * fderiv ℝ (fderiv ℝ Ψ) x ei ej a) *
          fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1)) +
      (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        (ψ x * fderiv ℝ Ψ x ej a * fderiv ℝ Ψ x ei b) *
          w.secondFDeriv (Ψ x) (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)) := by
    intro x
    rw [TauCeti.PDE.spatialSecondPartial_apply]
    change fderiv ℝ (fun y ↦ gradient v y j) x ei = _
    by_cases hx : x ∈ U
    · have hΨ_at : ContDiffAt ℝ 2 Ψ x :=
        χ.contDiffOn_symm.contDiffAt (χ.homeomorph.open_target.mem_nhds (hU_sub_tgt hx))
      have hdΨ : HasFDerivAt Ψ (fderiv ℝ Ψ x) x :=
        (hΨ_at.differentiableAt (by norm_num)).hasFDerivAt
      have hd2Ψ : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) x) x :=
        ((hfdΨ_cd1.contDiffAt (χ.homeomorph.open_target.mem_nhds
          (hU_sub_tgt hx))).differentiableAt one_ne_zero).hasFDerivAt
      have hdwΨ : HasFDerivAt (fun y ↦ w (Ψ y))
          ((fderiv ℝ (w : E → ℝ) (Ψ x)).comp (fderiv ℝ Ψ x)) x :=
        (w.differentiable (Ψ x)).hasFDerivAt.comp x hdΨ
      let L_ej : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ej
      have hdψj : HasFDerivAt (fun y ↦ fderiv ℝ ψ y ej)
          (L_ej.comp (fderiv ℝ (fderiv ℝ ψ) x)) x :=
        L_ej.hasFDerivAt.comp x
          (((hψ_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt)
      have hd_term0 : HasFDerivAt (fun y ↦ fderiv ℝ ψ y ej * w (Ψ y))
          (fderiv ℝ ψ x ej • ((fderiv ℝ (w : E → ℝ) (Ψ x)).comp (fderiv ℝ Ψ x)) +
            w (Ψ x) • (L_ej.comp (fderiv ℝ (fderiv ℝ ψ) x))) x := hdψj.mul hdwΨ
      have hd_termA : ∀ a : Fin (m + 1),
          HasFDerivAt
            (fun y ↦ (ψ y * fderiv ℝ Ψ y ej a) *
              fderiv ℝ (w : E → ℝ) (Ψ y) (EuclideanSpace.single a 1))
            ((ψ x * fderiv ℝ Ψ x ej a) •
                (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)).comp
                  (w.secondFDeriv (Ψ x))).comp (fderiv ℝ Ψ x)) +
              fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1) •
                (ψ x • (((EuclideanSpace.proj a).comp
                    (ContinuousLinearMap.apply ℝ E ej)).comp (fderiv ℝ (fderiv ℝ Ψ) x)) +
                  fderiv ℝ Ψ x ej a • fderiv ℝ ψ x)) x := fun a ↦ by
        let Mja : (E →L[ℝ] E) →L[ℝ] ℝ :=
          (EuclideanSpace.proj a).comp (ContinuousLinearMap.apply ℝ E ej)
        have hdJja : HasFDerivAt (fun y ↦ fderiv ℝ Ψ y ej a)
            (Mja.comp (fderiv ℝ (fderiv ℝ Ψ) x)) x :=
          Mja.hasFDerivAt.comp x hd2Ψ
        have hd_coeff : HasFDerivAt (fun y ↦ ψ y * fderiv ℝ Ψ y ej a)
            (ψ x • (Mja.comp (fderiv ℝ (fderiv ℝ Ψ) x)) +
              fderiv ℝ Ψ x ej a • fderiv ℝ ψ x) x :=
          (hψ_cd.differentiable (by simp) x).hasFDerivAt.mul hdJja
        let La : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)
        have hd_dwa : HasFDerivAt
            (fun y ↦ fderiv ℝ (w : E → ℝ) (Ψ y) (EuclideanSpace.single a 1))
            ((La.comp (w.secondFDeriv (Ψ x))).comp (fderiv ℝ Ψ x)) x :=
          ((La.hasFDerivAt.comp (Ψ x) (w.hasFDerivAt_fderiv (Ψ x))).comp
            x hdΨ).congr_of_eventuallyEq
            (Eventually.of_forall fun y ↦ by simp [La, w.fderiv_eq (Ψ y)])
        exact hd_coeff.mul hd_dwa
      have hd_sum := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hd_termA a
      have hd_all : HasFDerivAt (fun y ↦ gradient v y j) _ x :=
        (hd_term0.fun_add hd_sum).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ hgrad_eq j y)
      rw [hd_all.fderiv]
      simp only [add_apply, smul_apply, sum_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        EuclideanSpace.proj, PiLp.proj_apply, L_ej, smul_eq_mul]
      have hexp0 : fderiv ℝ (w : E → ℝ) (Ψ x) (fderiv ℝ Ψ x ei) =
          ∑ a : Fin (m + 1), fderiv ℝ Ψ x ei a *
            fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1) := by
        conv_lhs => rw [euclideanSpace_eq_sum_single (fderiv ℝ Ψ x ei)]
        rw [map_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul]
      have hexp2 : ∀ a : Fin (m + 1),
          w.secondFDeriv (Ψ x) (fderiv ℝ Ψ x ei) (EuclideanSpace.single a 1) =
          ∑ b : Fin (m + 1), fderiv ℝ Ψ x ei b *
            w.secondFDeriv (Ψ x) (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
        intro a
        conv_lhs => rw [euclideanSpace_eq_sum_single (fderiv ℝ Ψ x ei)]
        rw [map_sum, sum_apply]
        exact Finset.sum_congr rfl fun b _ ↦ by
          rw [map_smul, smul_apply, smul_eq_mul]
      rw [hexp0, Finset.mul_sum]
      simp_rw [hexp2, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      have hmul0 : (∑ a : Fin (m + 1), fderiv ℝ ψ x ej *
          (fderiv ℝ Ψ x ei a *
            fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1))) =
          ∑ a : Fin (m + 1), (fderiv ℝ ψ x ej * fderiv ℝ Ψ x ei a) *
            fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1) :=
        Finset.sum_congr rfl fun a _ ↦ by ring
      have hmul1 : (∑ a : Fin (m + 1),
          fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1) *
            (fderiv ℝ Ψ x ej a * fderiv ℝ ψ x ei)) =
          ∑ a : Fin (m + 1), (fderiv ℝ ψ x ei * fderiv ℝ Ψ x ej a) *
            fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1) :=
        Finset.sum_congr rfl fun a _ ↦ by ring
      have hmul2 : (∑ a : Fin (m + 1),
          fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1) *
            (ψ x * fderiv ℝ (fderiv ℝ Ψ) x ei ej a)) =
          ∑ a : Fin (m + 1), (ψ x * fderiv ℝ (fderiv ℝ Ψ) x ei ej a) *
            fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1) :=
        Finset.sum_congr rfl fun a _ ↦ by ring
      have hmul3 : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          ψ x * fderiv ℝ Ψ x ej a * (fderiv ℝ Ψ x ei b *
            w.secondFDeriv (Ψ x) (EuclideanSpace.single b 1) (EuclideanSpace.single a 1))) =
          ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            (ψ x * fderiv ℝ Ψ x ej a * fderiv ℝ Ψ x ei b) *
              w.secondFDeriv (Ψ x) (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hmul0, hmul1, hmul2, hmul3]; ring
    · have hnot : x ∉ tsupport ψ := fun hm ↦ hx (hψ_tsupp hm)
      have hev : (fun y ↦ gradient v y j) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with q hq
        have hev2 : v =ᶠ[𝓝 q] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hq] with z hz
          simp [v, image_eq_zero_of_notMem_tsupport hz]
        rw [TauCeti.PDE.gradient_apply_eq_fderiv, hev2.fderiv_eq]; simp
      rw [hev.fderiv_eq, hψ_zero_U x hx, hψ1_zero_U i x hx, hψ1_zero_U j x hx,
        hψ2_zero_U i j x hx]
      simp
  obtain ⟨S0, hS0_eq, hS0_norm0⟩ := TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 (hMψ2_nn i j)
    (norm_nonneg w) (hMψ2_bd i j) (hKψ2 i j) (hψ2_zero_U i j)
    (fun x _ ↦ hw_bd (Ψ x)) hwΨ_hold
  have hS1_ex : ∀ a : Fin (m + 1), ∃ H : TauCeti.HolderSpace θnn E ℝ,
      (∀ x, H x = (fderiv ℝ ψ x ej * fderiv ℝ Ψ x ei a) *
        fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1)) ∧
      ‖H‖ ≤ fac * ‖cB1_hs i j a‖ * ‖w‖ := fun a ↦ by
    obtain ⟨H, hH_eq, hH_n⟩ := hmul_pull (cB1_hs i j a)
      (fun y ↦ fderiv ℝ (w : E → ℝ) y (EuclideanSpace.single a 1))
      (hcB1_zero i j a) (hdw_bd a) (hdw_hold a)
    exact ⟨H, fun x ↦ by rw [hH_eq x, hcB1_eq i j a x], hH_n⟩
  choose S1 hS1_eq hS1_norm using hS1_ex
  have hS2_ex : ∀ a : Fin (m + 1), ∃ H : TauCeti.HolderSpace θnn E ℝ,
      (∀ x, H x = (fderiv ℝ ψ x ei * fderiv ℝ Ψ x ej a) *
        fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1)) ∧
      ‖H‖ ≤ fac * ‖cB1_hs j i a‖ * ‖w‖ := fun a ↦ by
    obtain ⟨H, hH_eq, hH_n⟩ := hmul_pull (cB1_hs j i a)
      (fun y ↦ fderiv ℝ (w : E → ℝ) y (EuclideanSpace.single a 1))
      (hcB1_zero j i a) (hdw_bd a) (hdw_hold a)
    exact ⟨H, fun x ↦ by rw [hH_eq x, hcB1_eq j i a x], hH_n⟩
  choose S2 hS2_eq hS2_norm using hS2_ex
  have hS3_ex : ∀ a : Fin (m + 1), ∃ H : TauCeti.HolderSpace θnn E ℝ,
      (∀ x, H x = (ψ x * fderiv ℝ (fderiv ℝ Ψ) x ei ej a) *
        fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1)) ∧
      ‖H‖ ≤ fac * ‖cB2_hs i j a‖ * ‖w‖ := fun a ↦ by
    obtain ⟨H, hH_eq, hH_n⟩ := hmul_pull (cB2_hs i j a)
      (fun y ↦ fderiv ℝ (w : E → ℝ) y (EuclideanSpace.single a 1))
      (hcB2_zero i j a) (hdw_bd a) (hdw_hold a)
    exact ⟨H, fun x ↦ by rw [hH_eq x, hcB2_eq i j a x], hH_n⟩
  choose S3 hS3_eq hS3_norm using hS3_ex
  have hS4_ex : ∀ a b : Fin (m + 1), ∃ H : TauCeti.HolderSpace θnn E ℝ,
      (∀ x, H x = (ψ x * fderiv ℝ Ψ x ej a * fderiv ℝ Ψ x ei b) *
        w.secondFDeriv (Ψ x) (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)) ∧
      ‖H‖ ≤ fac * ‖cD_hs i j a b‖ * ‖w‖ := fun a b ↦ by
    have hd2_2 : HolderWith (2 * ‖w‖₊) θnn
        (fun y ↦ w.secondFDeriv y (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)) :=
      fun x y ↦ (hd2_hold a b x y).trans (mul_le_mul_of_nonneg_right
        (ENNReal.coe_le_coe.mpr (le_mul_of_one_le_left bot_le (by norm_num))) bot_le)
    obtain ⟨H, hH_eq, hH_n⟩ := hmul_pull (cD_hs i j a b)
      (fun y ↦ w.secondFDeriv y (EuclideanSpace.single b 1) (EuclideanSpace.single a 1))
      (hcD_zero i j a b) (hd2_bd a b) hd2_2
    exact ⟨H, fun x ↦ by rw [hH_eq x, hcD_eq i j a b x], hH_n⟩
  choose S4 hS4_eq hS4_norm using hS4_ex
  refine ⟨S0 + (∑ a, S1 a) + (∑ a, S2 a) + (∑ a, S3 a) + ∑ a, ∑ b, S4 a b,
    fun x ↦ ?_, ?_⟩
  · change TauCeti.PDE.spatialSecondPartial i j v x = _
    rw [hsec_eq x]
    simp only [TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.sum_apply,
      hS0_eq, hS1_eq, hS2_eq, hS3_eq, hS4_eq, ei, ej]
  · have h0 : ‖S0‖ ≤ (Mψ2 i j + (Kψ2 i j : ℝ) + 2 * Mψ2 i j * Lpow) * ‖w‖ :=
      hS0_norm0.trans (by
        simp only [Lpow, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_rpow, coe_nnNorm]
        linarith)
    have h1 : ‖∑ a, S1 a‖ ≤ (∑ a, fac * ‖cB1_hs i j a‖) * ‖w‖ :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun a _ ↦ hS1_norm a).trans <| by
        rw [← Finset.sum_mul]
    have h2 : ‖∑ a, S2 a‖ ≤ (∑ a, fac * ‖cB1_hs j i a‖) * ‖w‖ :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun a _ ↦ hS2_norm a).trans <| by
        rw [← Finset.sum_mul]
    have h3 : ‖∑ a, S3 a‖ ≤ (∑ a, fac * ‖cB2_hs i j a‖) * ‖w‖ :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun a _ ↦ hS3_norm a).trans <| by
        rw [← Finset.sum_mul]
    have h4 : ‖∑ a, ∑ b, S4 a b‖ ≤ (∑ a, ∑ b, fac * ‖cD_hs i j a b‖) * ‖w‖ :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hS4_norm a b).trans <| by
          simp_rw [← Finset.sum_mul]; exact le_rfl
    have htri : ‖S0 + (∑ a, S1 a) + (∑ a, S2 a) + (∑ a, S3 a) + ∑ a, ∑ b, S4 a b‖ ≤
        ‖S0‖ + ‖∑ a, S1 a‖ + ‖∑ a, S2 a‖ + ‖∑ a, S3 a‖ +
        ‖∑ a, ∑ b, S4 a b‖ := by
      linarith [
        norm_add_le (S0 + (∑ a, S1 a) + (∑ a, S2 a) + ∑ a, S3 a) (∑ a, ∑ b, S4 a b),
        norm_add_le (S0 + (∑ a, S1 a) + ∑ a, S2 a) (∑ a, S3 a),
        norm_add_le (S0 + ∑ a, S1 a) (∑ a, S2 a),
        norm_add_le S0 (∑ a, S1 a)]
    linarith

/-- Compactly supported smooth multiplication of a pulled-back global `w : TauCeti.C2HolderSpace`
on a boundary `ConormalChart`: produces global `C²` regularity and `TauCeti.HolderSpace`
representatives of `v x = ψ x * w (χ.homeomorph.symm x)`, `∇ v · i`, and
`TauCeti.PDE.spatialSecondPartial i j v` with norms uniformly bounded linearly in `‖w‖`. -/
public theorem c2Holder_chart_piece_boundary {m : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {z : EuclideanSpace ℝ (Fin (m + 1))}
    (χ : TauCeti.PDE.ConormalChart m θ Ω z)
    {ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_tsupp : tsupport ψ ⊆
      χ.homeomorph '' closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) :
    ∃ C_ψ : ℝ, 0 ≤ C_ψ ∧
      ∀ w : TauCeti.C2HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
        let v := fun x ↦ ψ x * w (χ.homeomorph.symm x)
        ContDiff ℝ 2 v ∧
        (∃ F0 : TauCeti.HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
          (∀ x, v x = F0 x) ∧ ‖F0‖ ≤ C_ψ * ‖w‖) ∧
        (∀ i : Fin (m + 1),
          ∃ F1 : TauCeti.HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
            (∀ x, gradient v x i = F1 x) ∧ ‖F1‖ ≤ C_ψ * ‖w‖) ∧
        (∀ i j : Fin (m + 1),
          ∃ F2 : TauCeti.HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
            (∀ x, TauCeti.PDE.spatialSecondPartial i j v x = F2 x) ∧ ‖F2‖ ≤ C_ψ * ‖w‖) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let θnn : ℝ≥0 := θ.toNNReal
  have hθnn0 : (0 : ℝ≥0) < θnn := Real.toNNReal_pos.mpr hθ0
  have hθnn1 : θnn ≤ 1 := Real.toNNReal_le_one.mpr hθ1.le
  let Ψ : E → E := χ.homeomorph.symm
  let K : Set E := χ.homeomorph '' closedBall (0 : E) χ.radius
  have hK_sub_tgt : K ⊆ χ.homeomorph.target := by
    rintro x ⟨y, hy, rfl⟩
    exact χ.homeomorph.map_source (χ.closedBall_subset_source hy)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) χ.radius).image_of_continuousOn
      (χ.homeomorph.continuousOn.mono χ.closedBall_subset_source)
  have hψ_cpt : HasCompactSupport ψ :=
    hK_comp.of_isClosed_subset (isClosed_tsupport ψ) hψ_tsupp
  have hψ_zero_K : ∀ x ∉ K, ψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hψ_tsupp hm))
  have hψ1_zero_K : ∀ i : Fin (m + 1), ∀ x ∉ K,
      fderiv ℝ ψ x (EuclideanSpace.single i 1) = 0 := fun i x hx ↦ by
    have hev : ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds
        (fun hm ↦ hx (hψ_tsupp hm))] with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    simp [hev.fderiv_eq]
  have hψ2_zero_K : ∀ i j : Fin (m + 1), ∀ x ∉ K,
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 :=
    fun i j x hx ↦ by
      have hev : fderiv ℝ ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds
          (fun hm ↦ hx (hψ_tsupp hm))] with q hq
        have hev2 : ψ =ᶠ[𝓝 q] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hq] with s hs
          exact image_eq_zero_of_notMem_tsupport hs
        simp [hev2.fderiv_eq]
      simp [hev.fderiv_eq]
  -- Lipschitz & `C^{2,θ}` bounds for `Ψ = χ.homeomorph.symm` on `K`.
  obtain ⟨LΨ, hLΨ⟩ := TauCeti.PDE.exists_lipschitzOnWith_of_contDiffOn_isCompact
    (χ.contDiffOn_symm.of_le one_le_two) χ.homeomorph.open_target hK_comp hK_sub_tgt
  have hfdΨ_cd1 : ContDiffOn ℝ 1 (fderiv ℝ Ψ) χ.homeomorph.target :=
    χ.contDiffOn_symm.fderiv_of_isOpen χ.homeomorph.open_target (by norm_num)
  obtain ⟨LfdΨ, hLfdΨ_K⟩ := TauCeti.PDE.exists_lipschitzOnWith_of_contDiffOn_isCompact
    hfdΨ_cd1 χ.homeomorph.open_target hK_comp hK_sub_tgt
  obtain ⟨CfdΨ, hCfdΨ_K⟩ := TauCeti.PDE.holderOnWith_of_lipschitzOnWith hLfdΨ_K hK_comp.isBounded
    (by exact_mod_cast hθnn1)
  obtain ⟨MfdΨ0, hMfdΨ0⟩ := hK_comp.exists_bound_of_continuousOn
    (hfdΨ_cd1.continuousOn.mono hK_sub_tgt)
  obtain ⟨C2Ψ, hC2Ψ_K⟩ := χ.holderOnWith_fderiv_fderiv_symm hθ0.le hθ1.le
  obtain ⟨M2Ψ0, hM2Ψ0⟩ := hK_comp.exists_bound_of_continuousOn
    (hC2Ψ_K.continuousOn hθnn0)
  let MfdΨ : ℝ := max 0 MfdΨ0
  let M2Ψ : ℝ := max 0 M2Ψ0
  have hMfdΨ_nn : 0 ≤ MfdΨ := le_max_left _ _
  have hM2Ψ_nn : 0 ≤ M2Ψ := le_max_left _ _
  have hJ1_bd : ∀ j a : Fin (m + 1), ∀ x ∈ K,
      |fderiv ℝ Ψ x (EuclideanSpace.single j 1) a| ≤ MfdΨ := fun j a x hx ↦ by
    have hej : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    have h1 : |fderiv ℝ Ψ x (EuclideanSpace.single j 1) a| ≤
        ‖fderiv ℝ Ψ x (EuclideanSpace.single j 1)‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (fderiv ℝ Ψ x (EuclideanSpace.single j 1)) a
    have h2 : ‖fderiv ℝ Ψ x (EuclideanSpace.single j 1)‖ ≤ ‖fderiv ℝ Ψ x‖ := by
      simpa [hej] using (fderiv ℝ Ψ x).le_opNorm (EuclideanSpace.single j 1)
    exact (h1.trans h2).trans ((hMfdΨ0 x hx).trans (le_max_right _ _))
  have hJ1_hold : ∀ j a : Fin (m + 1), HolderOnWith CfdΨ θnn
      (fun x ↦ fderiv ℝ Ψ x (EuclideanSpace.single j 1) a) K := fun j a ↦ by
    let L : (E →L[ℝ] E) →L[ℝ] ℝ :=
      (EuclideanSpace.proj a).comp (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1))
    have hL : ‖L‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
      have hej : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
      calc ‖L T‖ = |T (EuclideanSpace.single j 1) a| := Real.norm_eq_abs _
        _ ≤ ‖T (EuclideanSpace.single j 1)‖ := by
            simpa only [Real.norm_eq_abs] using
              PiLp.norm_apply_le (T (EuclideanSpace.single j 1)) a
        _ ≤ ‖T‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := T.le_opNorm _
        _ = 1 * ‖T‖ := by rw [hej, mul_one, one_mul]
    have hc := TauCeti.PDE.holderOnWith_clm_comp L hCfdΨ_K
    exact fun x hx y hy ↦ (hc x hx y hy).trans (mul_le_mul_of_nonneg_right
      (ENNReal.coe_le_coe.mpr (mul_le_of_le_one_left bot_le hL)) bot_le)
  have hJ2_bd : ∀ i j a : Fin (m + 1), ∀ x ∈ K,
      |fderiv ℝ (fderiv ℝ Ψ) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) a| ≤ M2Ψ := fun i j a x hx ↦ by
    have hei : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    have hej : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    have h1 : |fderiv ℝ (fderiv ℝ Ψ) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) a| ≤
        ‖fderiv ℝ (fderiv ℝ Ψ) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le
          (fderiv ℝ (fderiv ℝ Ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) a
    have h2 : ‖fderiv ℝ (fderiv ℝ Ψ) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)‖ ≤
        ‖fderiv ℝ (fderiv ℝ Ψ) x (EuclideanSpace.single i 1)‖ := by
      simpa [hej] using
        (fderiv ℝ (fderiv ℝ Ψ) x (EuclideanSpace.single i 1)).le_opNorm
          (EuclideanSpace.single j 1)
    have h3 : ‖fderiv ℝ (fderiv ℝ Ψ) x (EuclideanSpace.single i 1)‖ ≤
        ‖fderiv ℝ (fderiv ℝ Ψ) x‖ := by
      simpa [hei] using (fderiv ℝ (fderiv ℝ Ψ) x).le_opNorm (EuclideanSpace.single i 1)
    exact ((h1.trans h2).trans h3).trans ((hM2Ψ0 x hx).trans (le_max_right _ _))
  have hJ2_hold : ∀ i j a : Fin (m + 1), HolderOnWith C2Ψ θnn
      (fun x ↦ fderiv ℝ (fderiv ℝ Ψ) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) a) K := fun i j a ↦ by
    let L : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] ℝ :=
      ((EuclideanSpace.proj a).comp
        (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1))).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (EuclideanSpace.single i 1))
    have hL : ‖L‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
      have hei : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      have hej : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
      calc ‖L T‖
          = |T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) a| := Real.norm_eq_abs _
        _ ≤ ‖T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ := by
            simpa only [Real.norm_eq_abs] using
              PiLp.norm_apply_le (T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) a
        _ ≤ ‖T (EuclideanSpace.single i 1)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
            (T (EuclideanSpace.single i 1)).le_opNorm _
        _ ≤ (‖T‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) * 1 := by
            rw [hej]
            exact mul_le_mul_of_nonneg_right (T.le_opNorm _) zero_le_one
        _ = 1 * ‖T‖ := by rw [hei, mul_one, mul_one, one_mul]
    have hc := TauCeti.PDE.holderOnWith_clm_comp L hC2Ψ_K
    exact fun x hx y hy ↦ (hc x hx y hy).trans (mul_le_mul_of_nonneg_right
      (ENNReal.coe_le_coe.mpr (mul_le_of_le_one_left bot_le hL)) bot_le)
  -- Smooth cutoff bounds for `ψ`, `∂_i ψ`, `∂_i ∂_j ψ`.
  obtain ⟨Mψ, Kψ, hMψ_nn, hMψ_bd, hKψ⟩ :=
    TauCeti.PDE.holderWith_of_contDiff_hasCompactSupport hθnn1 (hψ_cd.of_le (by simp)) hψ_cpt
  have hψ1_ex : ∀ i : Fin (m + 1),
      ∃ (M1 : ℝ) (K1 : ℝ≥0), 0 ≤ M1 ∧
        (∀ x, |fderiv ℝ ψ x (EuclideanSpace.single i 1)| ≤ M1) ∧
        HolderWith K1 θnn (fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single i 1)) := by
    intro i
    let ei := EuclideanSpace.single i (1 : ℝ)
    have hcd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ ψ x ei) :=
      (ContinuousLinearMap.apply ℝ ℝ ei).contDiff.comp (hψ_cd.fderiv_right (m := 1) (by simp))
    have hcpt : HasCompactSupport (fun x ↦ fderiv ℝ ψ x ei) :=
      HasCompactSupport.of_support_subset_isCompact hψ_cpt fun x hx ↦ by
        by_contra hnot
        have hev : ψ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with q hq
          exact image_eq_zero_of_notMem_tsupport hq
        exact hx (by simp [hev.fderiv_eq])
    exact TauCeti.PDE.holderWith_of_contDiff_hasCompactSupport hθnn1 hcd hcpt
  choose Mψ1 Kψ1 hMψ1_nn hMψ1_bd hKψ1 using hψ1_ex
  have hψ2_ex : ∀ i j : Fin (m + 1),
      ∃ (M2 : ℝ) (K2 : ℝ≥0), 0 ≤ M2 ∧
        (∀ x, |fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)| ≤ M2) ∧
        HolderWith K2 θnn (fun x ↦ fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) := by
    intro i j
    let ei := EuclideanSpace.single i (1 : ℝ)
    let ej := EuclideanSpace.single j (1 : ℝ)
    have hcd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ (fderiv ℝ ψ) x ei ej) :=
      (ContinuousLinearMap.apply ℝ ℝ ej).contDiff.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ei).contDiff.comp
          ((hψ_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := 1) (by simp)))
    have hcpt : HasCompactSupport (fun x ↦ fderiv ℝ (fderiv ℝ ψ) x ei ej) :=
      HasCompactSupport.of_support_subset_isCompact hψ_cpt fun x hx ↦ by
        by_contra hnot
        have hev : fderiv ℝ ψ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with q hq
          have hev2 : ψ =ᶠ[𝓝 q] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hq] with s hs
            exact image_eq_zero_of_notMem_tsupport hs
          simp [hev2.fderiv_eq]
        exact hx (by simp [hev.fderiv_eq])
    exact TauCeti.PDE.holderWith_of_contDiff_hasCompactSupport hθnn1 hcd hcpt
  choose Mψ2 Kψ2 hMψ2_nn hMψ2_bd hKψ2 using hψ2_ex
  -- Pre-package coefficient multipliers in `TauCeti.HolderSpace θnn E ℝ`, vanishing off `K`.
  have hA_ex : ∀ j a : Fin (m + 1),
      ∃ c : TauCeti.HolderSpace θnn E ℝ,
        (∀ x, c x = ψ x * fderiv ℝ Ψ x (EuclideanSpace.single j 1) a) ∧
        (∀ x ∉ K, c x = 0) := fun j a ↦ by
    obtain ⟨c, hc_eq, _⟩ := TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 hMψ_nn hMfdΨ_nn
      hMψ_bd hKψ hψ_zero_K (hJ1_bd j a) (hJ1_hold j a)
    exact ⟨c, hc_eq, fun x hx ↦ by rw [hc_eq x, hψ_zero_K x hx, zero_mul]⟩
  choose cA_hs hcA_eq hcA_zero using hA_ex
  have hB1_ex : ∀ i j a : Fin (m + 1),
      ∃ c : TauCeti.HolderSpace θnn E ℝ,
        (∀ x, c x = fderiv ℝ ψ x (EuclideanSpace.single j 1) *
          fderiv ℝ Ψ x (EuclideanSpace.single i 1) a) ∧
        (∀ x ∉ K, c x = 0) := fun i j a ↦ by
    obtain ⟨c, hc_eq, _⟩ := TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 (hMψ1_nn j) hMfdΨ_nn
      (hMψ1_bd j) (hKψ1 j) (hψ1_zero_K j) (hJ1_bd i a) (hJ1_hold i a)
    exact ⟨c, hc_eq, fun x hx ↦ by rw [hc_eq x, hψ1_zero_K j x hx, zero_mul]⟩
  choose cB1_hs hcB1_eq hcB1_zero using hB1_ex
  have hB2_ex : ∀ i j a : Fin (m + 1),
      ∃ c : TauCeti.HolderSpace θnn E ℝ,
        (∀ x, c x = ψ x * fderiv ℝ (fderiv ℝ Ψ) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) a) ∧
        (∀ x ∉ K, c x = 0) := fun i j a ↦ by
    obtain ⟨c, hc_eq, _⟩ := TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 hMψ_nn hM2Ψ_nn
      hMψ_bd hKψ hψ_zero_K (hJ2_bd i j a) (hJ2_hold i j a)
    exact ⟨c, hc_eq, fun x hx ↦ by rw [hc_eq x, hψ_zero_K x hx, zero_mul]⟩
  choose cB2_hs hcB2_eq hcB2_zero using hB2_ex
  have hD_ex : ∀ i j a b : Fin (m + 1),
      ∃ c : TauCeti.HolderSpace θnn E ℝ,
        (∀ x, c x = ψ x * fderiv ℝ Ψ x (EuclideanSpace.single j 1) a *
          fderiv ℝ Ψ x (EuclideanSpace.single i 1) b) ∧
        (∀ x ∉ K, c x = 0) := fun i j a b ↦ by
    obtain ⟨c, hc_eq, _⟩ :=
      TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 (norm_nonneg (cA_hs j a)) hMfdΨ_nn
        (fun x ↦ by simpa only [Real.norm_eq_abs] using (cA_hs j a).norm_apply_le x)
        (cA_hs j a).holderWith_nnnorm (hcA_zero j a) (hJ1_bd i b) (hJ1_hold i b)
    exact ⟨c, fun x ↦ by rw [hc_eq x, hcA_eq j a x],
      fun x hx ↦ by rw [hc_eq x, hcA_zero j a x hx, zero_mul]⟩
  choose cD_hs hcD_eq hcD_zero using hD_ex
  -- Uniform linear constant `C_ψ` depending only on `χ, ψ, θ`.
  let Lpow : ℝ := (LΨ : ℝ) ^ (θnn : ℝ)
  have hLpow_nn : 0 ≤ Lpow := Real.rpow_nonneg LΨ.coe_nonneg _
  let fac : ℝ := 2 + 2 * Lpow
  have hfac_nn : 0 ≤ fac := add_nonneg (by norm_num) (mul_nonneg (by norm_num) hLpow_nn)
  let B0 : ℝ := Mψ + (Kψ : ℝ) + 2 * Mψ * Lpow
  let B1 : ℝ := ∑ i : Fin (m + 1), (Mψ1 i + (Kψ1 i : ℝ) + 2 * Mψ1 i * Lpow)
  let B2 : ℝ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    (Mψ2 i j + (Kψ2 i j : ℝ) + 2 * Mψ2 i j * Lpow)
  let BA : ℝ := ∑ j : Fin (m + 1), ∑ a : Fin (m + 1), fac * ‖cA_hs j a‖
  let BB1 : ℝ :=
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ a : Fin (m + 1), fac * ‖cB1_hs i j a‖
  let BB2 : ℝ :=
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ a : Fin (m + 1), fac * ‖cB2_hs i j a‖
  let BD : ℝ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ a : Fin (m + 1),
    ∑ b : Fin (m + 1), fac * ‖cD_hs i j a b‖
  let C_ψ : ℝ := B0 + B1 + B2 + BA + 2 * BB1 + BB2 + BD
  have hB0_nn : 0 ≤ B0 :=
    add_nonneg (add_nonneg hMψ_nn Kψ.coe_nonneg)
      (mul_nonneg (mul_nonneg (by norm_num) hMψ_nn) hLpow_nn)
  have hB1_nn : 0 ≤ B1 := Finset.sum_nonneg fun i _ ↦
    add_nonneg (add_nonneg (hMψ1_nn i) (Kψ1 i).coe_nonneg)
      (mul_nonneg (mul_nonneg (by norm_num) (hMψ1_nn i)) hLpow_nn)
  have hB2_nn : 0 ≤ B2 := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    add_nonneg (add_nonneg (hMψ2_nn i j) (Kψ2 i j).coe_nonneg)
      (mul_nonneg (mul_nonneg (by norm_num) (hMψ2_nn i j)) hLpow_nn)
  have hBA_nn : 0 ≤ BA := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg hfac_nn (norm_nonneg _)
  have hBB1_nn : 0 ≤ BB1 := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg hfac_nn (norm_nonneg _)
  have hBB2_nn : 0 ≤ BB2 := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg hfac_nn (norm_nonneg _)
  have hBD_nn : 0 ≤ BD := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg hfac_nn (norm_nonneg _)
  have hCψ_nn : 0 ≤ C_ψ := by dsimp only [C_ψ]; linarith
  refine ⟨C_ψ, hCψ_nn, fun w ↦ ?_⟩
  let v : E → ℝ := fun x ↦ ψ x * w (Ψ x)
  obtain ⟨hw_bd, hw_hold, hdw_bd, hdw_hold, _, _⟩ :=
    c2HolderSpace_coord_bounds hθ1 w
  -- Helper: pull back bounded `HolderWith (2 * ‖w‖₊)` along `Ψ` and multiply by `c` off `K`.
  have hmul_pull : ∀ (c : TauCeti.HolderSpace θnn E ℝ) (f : E → ℝ),
      (∀ x ∉ K, c x = 0) → (∀ y, |f y| ≤ ‖w‖) →
      HolderWith (2 * ‖w‖₊) θnn f →
      ∃ H : TauCeti.HolderSpace θnn E ℝ,
        (∀ x, H x = c x * f (Ψ x)) ∧ ‖H‖ ≤ fac * ‖c‖ * ‖w‖ := by
    intro c f hc0 hf_bd hf_hold
    have hcomp : HolderOnWith (2 * ‖w‖₊ * LΨ ^ (θnn : ℝ)) θnn (f ∘ Ψ) K := by
      simpa only [mul_one] using hf_hold.comp_holderOnWith hLΨ.holderOnWith
    obtain ⟨H, hH_eq, hH_norm⟩ :=
      TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 (norm_nonneg c) (norm_nonneg w)
        (fun x ↦ by simpa only [Real.norm_eq_abs] using c.norm_apply_le x)
        c.holderWith_nnnorm hc0 (fun x _ ↦ hf_bd (Ψ x)) hcomp
    refine ⟨H, hH_eq, hH_norm.trans ?_⟩
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_rpow, coe_nnNorm, fac, Lpow]
    linarith
  -- Global `C²` smoothness of `v`.
  have hv_cd2 : ContDiff ℝ 2 v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ K
    · have hΨ_at : ContDiffAt ℝ 2 Ψ x :=
        χ.contDiffOn_symm.contDiffAt (χ.homeomorph.open_target.mem_nhds (hK_sub_tgt hx))
      exact ((hψ_cd.of_le (by simp)).contDiffAt).mul (w.contDiff_two.contDiffAt.comp x hΨ_at)
    · have hnot : x ∉ tsupport ψ := fun hm ↦ hx (hψ_tsupp hm)
      have hev : v =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with q hq
        simp [v, image_eq_zero_of_notMem_tsupport hq]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- 0th order
  have hwΨ_hold : HolderOnWith (2 * ‖w‖₊ * LΨ ^ (θnn : ℝ)) θnn (fun x ↦ w (Ψ x)) K := by
    have h := hw_hold.comp_holderOnWith hLΨ.holderOnWith
    rwa [mul_one] at h
  obtain ⟨F0, hF0_eq, hF0_norm0⟩ :=
    TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 hMψ_nn (norm_nonneg w)
      hMψ_bd hKψ hψ_zero_K (fun x _ ↦ hw_bd (Ψ x)) hwΨ_hold
  have hF0_bd : ‖F0‖ ≤ C_ψ * ‖w‖ := by
    have h1 : ‖F0‖ ≤ B0 * ‖w‖ := hF0_norm0.trans (by
      simp only [B0, Lpow, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_rpow, coe_nnNorm]
      linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_ψ]; linarith) (norm_nonneg w))
  -- Exact global 1st partial formula for `gradient v x j`.
  have hgrad_eq : ∀ j : Fin (m + 1), ∀ x : E,
      gradient v x j =
        fderiv ℝ ψ x (EuclideanSpace.single j 1) * w (Ψ x) +
        ∑ a : Fin (m + 1),
          (ψ x * fderiv ℝ Ψ x (EuclideanSpace.single j 1) a) *
            fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1) := by
    intro j x
    rw [TauCeti.PDE.gradient_apply_eq_fderiv]
    by_cases hx : x ∈ K
    · have hΨ_at : ContDiffAt ℝ 2 Ψ x :=
        χ.contDiffOn_symm.contDiffAt (χ.homeomorph.open_target.mem_nhds (hK_sub_tgt hx))
      have hdΨ : HasFDerivAt Ψ (fderiv ℝ Ψ x) x :=
        (hΨ_at.differentiableAt (by norm_num)).hasFDerivAt
      have hdwΨ : HasFDerivAt (fun y ↦ w (Ψ y))
          ((fderiv ℝ (w : E → ℝ) (Ψ x)).comp (fderiv ℝ Ψ x)) x :=
        (w.differentiable (Ψ x)).hasFDerivAt.comp x hdΨ
      have hdv : HasFDerivAt v
          (ψ x • ((fderiv ℝ (w : E → ℝ) (Ψ x)).comp (fderiv ℝ Ψ x)) +
            w (Ψ x) • fderiv ℝ ψ x) x :=
        (hψ_cd.differentiable (by simp) x).hasFDerivAt.mul hdwΨ
      rw [hdv.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      have hexp : fderiv ℝ (w : E → ℝ) (Ψ x) (fderiv ℝ Ψ x (EuclideanSpace.single j 1)) =
          ∑ a : Fin (m + 1), fderiv ℝ Ψ x (EuclideanSpace.single j 1) a *
            fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1) := by
        conv_lhs => rw [euclideanSpace_eq_sum_single (fderiv ℝ Ψ x (EuclideanSpace.single j 1))]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul]
      rw [hexp, Finset.mul_sum]
      have hre : (∑ a : Fin (m + 1), ψ x *
          (fderiv ℝ Ψ x (EuclideanSpace.single j 1) a *
            fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1))) =
          ∑ a : Fin (m + 1), (ψ x * fderiv ℝ Ψ x (EuclideanSpace.single j 1) a) *
            fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1) :=
        Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hre]; ring
    · have hnot : x ∉ tsupport ψ := fun hm ↦ hx (hψ_tsupp hm)
      have hev : v =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with q hq
        simp [v, image_eq_zero_of_notMem_tsupport hq]
      rw [hev.fderiv_eq, hψ_zero_K x hx, hψ1_zero_K j x hx]
      simp
  -- 1st order `TauCeti.HolderSpace` packaging
  have hF1_ex : ∀ j : Fin (m + 1),
      ∃ F1 : TauCeti.HolderSpace θnn E ℝ,
        (∀ x, gradient v x j = F1 x) ∧ ‖F1‖ ≤ C_ψ * ‖w‖ := by
    intro j
    obtain ⟨T0, hT0_eq, hT0_norm0⟩ :=
      TauCeti.PDE.holderSpace_mul_of_eq_zero hθnn0 (hMψ1_nn j) (norm_nonneg w)
        (hMψ1_bd j) (hKψ1 j) (hψ1_zero_K j) (fun x _ ↦ hw_bd (Ψ x)) hwΨ_hold
    have hTa_ex : ∀ a : Fin (m + 1), ∃ Ta : TauCeti.HolderSpace θnn E ℝ,
        (∀ x, Ta x = (ψ x * fderiv ℝ Ψ x (EuclideanSpace.single j 1) a) *
          fderiv ℝ (w : E → ℝ) (Ψ x) (EuclideanSpace.single a 1)) ∧
        ‖Ta‖ ≤ fac * ‖cA_hs j a‖ * ‖w‖ := fun a ↦ by
      obtain ⟨Ta, hTa_eq, hTa_n⟩ := hmul_pull (cA_hs j a)
        (fun y ↦ fderiv ℝ (w : E → ℝ) y (EuclideanSpace.single a 1))
        (hcA_zero j a) (hdw_bd a) (hdw_hold a)
      exact ⟨Ta, fun x ↦ by rw [hTa_eq x, hcA_eq j a x], hTa_n⟩
    choose Ta hTa_eq hTa_norm using hTa_ex
    refine ⟨T0 + ∑ a : Fin (m + 1), Ta a, fun x ↦ ?_, ?_⟩
    · simp only [TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.sum_apply,
        hT0_eq, hTa_eq, hgrad_eq j x]
    · have h0 : ‖T0‖ ≤ (Mψ1 j + (Kψ1 j : ℝ) + 2 * Mψ1 j * Lpow) * ‖w‖ :=
        hT0_norm0.trans (by
          simp only [Lpow, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_rpow, coe_nnNorm]
          linarith)
      have h0' : ‖T0‖ ≤ B1 * ‖w‖ := h0.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun k ↦ Mψ1 k + (Kψ1 k : ℝ) + 2 * Mψ1 k * Lpow)
          (fun k _ ↦ add_nonneg (add_nonneg (hMψ1_nn k) (Kψ1 k).coe_nonneg)
            (mul_nonneg (mul_nonneg (by norm_num) (hMψ1_nn k)) hLpow_nn))
          (Finset.mem_univ j)) (norm_nonneg w))
      have hS : ‖∑ a : Fin (m + 1), Ta a‖ ≤ BA * ‖w‖ :=
        (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun a _ ↦ hTa_norm a).trans <| by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun k ↦ ∑ a : Fin (m + 1), fac * ‖cA_hs k a‖)
              (fun k _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg hfac_nn (norm_nonneg _))
              (Finset.mem_univ j)) (norm_nonneg w)
      have hC1 : B1 + BA ≤ C_ψ := by dsimp only [C_ψ]; linarith
      calc ‖T0 + ∑ a : Fin (m + 1), Ta a‖
          ≤ ‖T0‖ + ‖∑ a : Fin (m + 1), Ta a‖ := norm_add_le _ _
        _ ≤ B1 * ‖w‖ + BA * ‖w‖ := add_le_add h0' hS
        _ = (B1 + BA) * ‖w‖ := (add_mul B1 BA ‖w‖).symm
        _ ≤ C_ψ * ‖w‖ := mul_le_mul_of_nonneg_right hC1 (norm_nonneg w)
  -- 2nd order `TauCeti.HolderSpace` packaging via `boundary_chart_second_partial`.
  have hF2_ex : ∀ i j : Fin (m + 1),
      ∃ F2 : TauCeti.HolderSpace θnn E ℝ,
        (∀ x, TauCeti.PDE.spatialSecondPartial i j v x = F2 x) ∧ ‖F2‖ ≤ C_ψ * ‖w‖ := by
    intro i j
    obtain ⟨F2, hF2_eq, hF2_row⟩ := boundary_chart_second_partial hθ0 hθ1 χ hψ_cd hψ_tsupp
      hK_sub_tgt hLΨ hfdΨ_cd1 hMψ2_nn hMψ2_bd hKψ2 hψ_zero_K hψ1_zero_K hψ2_zero_K
      hcB1_eq hcB1_zero hcB2_eq hcB2_zero hcD_eq hcD_zero w hgrad_eq i j
    have h0 : Mψ2 i j + (Kψ2 i j : ℝ) + 2 * Mψ2 i j * Lpow ≤ B2 :=
      (Finset.single_le_sum (f := fun k ↦ Mψ2 i k + (Kψ2 i k : ℝ) + 2 * Mψ2 i k * Lpow)
        (fun k _ ↦ add_nonneg (add_nonneg (hMψ2_nn i k) (Kψ2 i k).coe_nonneg)
          (mul_nonneg (mul_nonneg (by norm_num) (hMψ2_nn i k)) hLpow_nn))
        (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (f := fun p ↦ ∑ k, (Mψ2 p k + (Kψ2 p k : ℝ) + 2 * Mψ2 p k * Lpow))
        (fun p _ ↦ Finset.sum_nonneg fun k _ ↦
          add_nonneg (add_nonneg (hMψ2_nn p k) (Kψ2 p k).coe_nonneg)
            (mul_nonneg (mul_nonneg (by norm_num) (hMψ2_nn p k)) hLpow_nn))
        (Finset.mem_univ i))
    have h1 : ∑ a, fac * ‖cB1_hs i j a‖ ≤ BB1 :=
      (Finset.single_le_sum (f := fun k ↦ ∑ a, fac * ‖cB1_hs i k a‖)
        (fun k _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg hfac_nn (norm_nonneg _))
        (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun p ↦ ∑ k, ∑ a, fac * ‖cB1_hs p k a‖)
        (fun p _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun a _ ↦
          mul_nonneg hfac_nn (norm_nonneg _)) (Finset.mem_univ i))
    have h2 : ∑ a, fac * ‖cB1_hs j i a‖ ≤ BB1 :=
      (Finset.single_le_sum (f := fun k ↦ ∑ a, fac * ‖cB1_hs j k a‖)
        (fun k _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg hfac_nn (norm_nonneg _))
        (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun p ↦ ∑ k, ∑ a, fac * ‖cB1_hs p k a‖)
        (fun p _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun a _ ↦
          mul_nonneg hfac_nn (norm_nonneg _)) (Finset.mem_univ j))
    have h3 : ∑ a, fac * ‖cB2_hs i j a‖ ≤ BB2 :=
      (Finset.single_le_sum (f := fun k ↦ ∑ a, fac * ‖cB2_hs i k a‖)
        (fun k _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg hfac_nn (norm_nonneg _))
        (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun p ↦ ∑ k, ∑ a, fac * ‖cB2_hs p k a‖)
        (fun p _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun a _ ↦
          mul_nonneg hfac_nn (norm_nonneg _)) (Finset.mem_univ i))
    have h4 : ∑ a, ∑ b, fac * ‖cD_hs i j a b‖ ≤ BD :=
      (Finset.single_le_sum (f := fun k ↦ ∑ a, ∑ b, fac * ‖cD_hs i k a b‖)
        (fun k _ ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          mul_nonneg hfac_nn (norm_nonneg _)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun p ↦ ∑ k, ∑ a, ∑ b, fac * ‖cD_hs p k a b‖)
        (fun p _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ mul_nonneg hfac_nn (norm_nonneg _))
        (Finset.mem_univ i))
    have hcoeff : (Mψ2 i j + (Kψ2 i j : ℝ) + 2 * Mψ2 i j * Lpow) +
        (∑ a, fac * ‖cB1_hs i j a‖) + (∑ a, fac * ‖cB1_hs j i a‖) +
        (∑ a, fac * ‖cB2_hs i j a‖) + (∑ a, ∑ b, fac * ‖cD_hs i j a b‖) ≤ C_ψ := by
      dsimp only [C_ψ]; linarith
    exact ⟨F2, hF2_eq, hF2_row.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg w))⟩
  exact ⟨hv_cd2, ⟨F0, fun x ↦ (hF0_eq x).symm, hF0_bd⟩, hF1_ex, hF2_ex⟩

end ChartAssembly

end PaperLib.Analysis.ParabolicEllipticSchauder
