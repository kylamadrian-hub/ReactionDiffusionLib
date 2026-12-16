/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors: the proof of
`exists_hasCkHolderBoundary_two_of_definingBoundary` is that of
`HasCkHolderDefiningBoundary.exists_hasCkHolderBoundary_two` in
`PaperLib.Analysis.PDE.SemilinearNeumannProof.DefiningCharts` (stated there for `C³` defining
functions), with the `C^{2,δ}` perturbation `exists_defining_perturb_holder` in place of the
`C³` one; `euclideanSplitJoin_eq_injTan_add_smul'` is a private helper of the same file.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.PDE.SemilinearNeumannProof.DefiningCharts
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Perturb
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Graph charts from `C^{2,δ}` defining functions

A domain with a uniform `C^{2,δ}` defining-function boundary
(`TauCeti.PDE.HasCkHolderDefiningBoundary 2 δ r₀ M Ω`, `0 < δ ≤ 1`) has a uniform `C^{2,δ}`
graph-chart boundary (`MeasureTheory.HasCkHolderBoundary 2 δ r₀' M' Ω`): at each boundary point
the boundary is, after a rotation, the graph of a single global `C²` profile with bounded
derivatives and `δ`-Hölder second derivative, matching `Ω` and `∂Ω` on a uniform cylinder.

The profile is the last coordinate of the global inverse of the perturbation of the identity of
`exists_defining_perturb_holder` (PaperLib's `TauCeti.PDE.globalPerturbInv`), restricted to the
tangential hyperplane.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.exists_hasCkHolderBoundary_two_of_definingBoundary`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Filter Topology Metric MeasureTheory TauCeti.PDE PaperLib.PDE
open scoped ContDiff InnerProductSpace

variable {d : ℕ}

theorem euclideanSplitJoin_eq_injTan_add_smul' {d : ℕ} (hd : 0 < d)
    (y' : EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) :
    @euclideanSplitJoin d y' t = injTanCLM hd y' + t • verticalBasisVec hd := by
  rw [← euclideanSplitJoin_tangentialCoord_verticalCoord
    (injTanCLM hd y' + t • verticalBasisVec hd)]
  have ht : tangentialCoord (injTanCLM hd y' + t • verticalBasisVec hd) = y' := by
    rw [← tanProjCLM_apply, map_add, map_smul, tanProjCLM_apply, tanProjCLM_apply,
      injTanCLM_apply, tangentialCoord_euclideanSplitJoin,
      tangentialCoord_verticalBasisVec, smul_zero, add_zero]
  have hv : verticalCoord (injTanCLM hd y' + t • verticalBasisVec hd) = t := by
    rw [← vertProjCLM_apply hd, map_add, map_smul, vertProjCLM_apply hd, vertProjCLM_apply hd,
      injTanCLM_apply, verticalCoord_euclideanSplitJoin hd,
      verticalCoord_verticalBasisVec hd, smul_eq_mul, mul_one, zero_add]
  rw [ht, hv]

/-- **Graph charts from defining functions.** A uniform `C^{2,δ}` defining-function boundary
(`0 < δ ≤ 1`) gives a uniform `C^{2,δ}` graph-chart boundary. -/
theorem exists_hasCkHolderBoundary_two_of_definingBoundary
    {δ r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 δ r₀ M Ω) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ r₀' M' : ℝ, HasCkHolderBoundary 2 δ r₀' M' Ω := by
  obtain ⟨hd, _, _, hr₀, hM, hopen, hdef⟩ := hasCkHolderDefiningBoundary_iff.mp hΩ
  have hd_pos : 0 < d := hd
  let B := radialBumpConst d
  have hB1 : 1 ≤ B := one_le_radialBumpConst d
  let ρ : ℝ := min (min 1 (r₀ / 4)) (1 / (8 * (B + 1) * (M + 1) ^ 2))
  have hρ_pos : 0 < ρ := lt_min (lt_min one_pos (by linarith)) (by positivity)
  have hρ_le1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_ler₀ : ρ ≤ r₀ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_small : 8 * (B + 1) * (M + 1) ^ 2 * ρ ≤ 1 := by
    have hle : ρ ≤ 1 / (8 * (B + 1) * (M + 1) ^ 2) := min_le_right _ _
    have hpos : 0 < 8 * (B + 1) * (M + 1) ^ 2 := by positivity
    calc 8 * (B + 1) * (M + 1) ^ 2 * ρ
        ≤ 8 * (B + 1) * (M + 1) ^ 2 * (1 / (8 * (B + 1) * (M + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hle hpos.le
      _ = 1 := by field_simp
  let K₂ : ℝ := (6 * B + 1) * M
  let K_δ : ℝ := (26 * B + 2) * M * ρ⁻¹
  let K₂_inv : ℝ := 8 * K₂
  let K_δ_inv : ℝ := 12 * K₂ * (8 * K₂ + 4) + 16 * K_δ
  let M' : ℝ := max 2 (max K₂_inv K_δ_inv)
  let r₀' : ℝ := ρ / (8 * (M' + 2))
  have hK₂_nn : 0 ≤ K₂ := by positivity
  have hKδ_nn : 0 ≤ K_δ := by positivity
  have hM'_pos : 0 < M' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr₀'_pos : 0 < r₀' := by positivity
  refine ⟨r₀', M', hasCkHolderBoundary_iff.mpr
    ⟨hd_pos, by norm_num, hδ₀.le, hδ₁, hr₀'_pos, hM'_pos, hopen, fun z₀ hz₀ ↦ ?_⟩⟩
  obtain ⟨φ, hφ, hφz₀, hgrad1, hbd, hhold, hΩ_eq, hfr_eq⟩ := hdef z₀ hz₀
  obtain ⟨Q, R, hΦ_cd, hR_cd, hR_lip, hR_c2, hR_hold, hR0, htan_G, hR_out, hR_in, hΦ_vert⟩ :=
    exists_defining_perturb_holder hd_pos hδ₀ hδ₁ hr₀ hM hφ hφz₀ hgrad1 hbd (hhold hδ₀)
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ φ (z₀ + Q.symm y)
  let g₀ : ℝ := ‖gradient φ z₀‖
  have hg₀_pos : 0 < g₀ := lt_of_lt_of_le zero_lt_one hgrad1
  have hmem_ball : ∀ y, ‖y‖ < r₀ → z₀ + Q.symm y ∈ ball z₀ r₀ := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Q.symm.norm_map]; exact hy
  -- Construct global inverse `Ginv` and graph profile `ψ`
  let Ginv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := globalPerturbInv R
  have hGinv_cd : ContDiff ℝ 2 Ginv := contDiff_two_globalPerturbInv hR_cd hR_lip
  have hGinv_fd : ∀ w, ‖fderiv ℝ Ginv w‖ ≤ 2 := norm_fderiv_globalPerturbInv_le hR_cd hR_lip
  have hGinv_c2 : ∀ w, ‖fderiv ℝ (fderiv ℝ Ginv) w‖ ≤ K₂_inv :=
    norm_fderiv_fderiv_globalPerturbInv_le hR_cd hR_lip hK₂_nn hR_c2
  have hGinv_hold : ∀ a b, ‖fderiv ℝ (fderiv ℝ Ginv) a - fderiv ℝ (fderiv ℝ Ginv) b‖ ≤
      K_δ_inv * ‖a - b‖ ^ δ :=
    norm_fderiv_fderiv_globalPerturbInv_sub_le hR_cd hR_lip hδ₀.le hδ₁ hK₂_nn hKδ_nn hR_c2
      hR_hold
  have hGinv0 : Ginv 0 = 0 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) + R 0 = 0 := by rw [zero_add, hR0]
    simpa [Ginv, h0] using globalPerturbInv_left hR_cd hR_lip 0
  have htan_Ginv : ∀ w, tangentialCoord (Ginv w) = tangentialCoord w := fun w ↦ by
    have h1 := congrArg tangentialCoord (globalPerturbInv_right hR_cd hR_lip w)
    rw [htan_G] at h1; exact h1
  let ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
    fun y' ↦ vertProjCLM hd_pos (Ginv (injTanCLM hd_pos y'))
  have hψ_0 : ψ 0 = 0 := by simp [ψ, hGinv0]
  have hψ_cd : ContDiff ℝ 2 ψ :=
    (vertProjCLM hd_pos).contDiff.comp (hGinv_cd.comp (injTanCLM hd_pos).contDiff)
  have hψ_val : ∀ y', |ψ y'| ≤ 2 := fun y' ↦ by
    by_cases hy' : ‖y'‖ < ρ
    · have hnorm_in : ‖injTanCLM hd_pos y'‖ = ‖y'‖ := by
        rw [injTanCLM_apply]
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclideanSplitJoin hd_pos]
        simp
      have hG_le : ‖Ginv (injTanCLM hd_pos y')‖ ≤ 2 * ‖y'‖ := by
        have h1 := norm_globalPerturbInv_sub_le hR_cd hR_lip (injTanCLM hd_pos y') 0
        simpa [Ginv, hGinv0, hnorm_in] using h1
      calc |ψ y'| = ‖vertProjCLM hd_pos (Ginv (injTanCLM hd_pos y'))‖ := rfl
        _ ≤ ‖vertProjCLM hd_pos‖ * ‖Ginv (injTanCLM hd_pos y')‖ :=
            (vertProjCLM hd_pos).le_opNorm _
        _ ≤ 1 * (2 * ‖y'‖) :=
            mul_le_mul (opNorm_vertProjCLM_le hd_pos) hG_le (norm_nonneg _) zero_le_one
        _ ≤ 2 * ρ := by linarith
        _ ≤ 2 := by linarith
    · push Not at hy'
      have hnorm_in : ρ ≤ ‖injTanCLM hd_pos y'‖ := by
        have : ‖injTanCLM hd_pos y'‖ = ‖y'‖ := by
          rw [injTanCLM_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
            norm_sq_euclideanSplitJoin hd_pos]; simp
        linarith
      have hR_zero : R (injTanCLM hd_pos y') = 0 := hR_out _ hnorm_in
      have hG_fix : Ginv (injTanCLM hd_pos y') = injTanCLM hd_pos y' := by
        have h1 : injTanCLM hd_pos y' + R (injTanCLM hd_pos y') = injTanCLM hd_pos y' := by
          rw [hR_zero, add_zero]
        simpa [Ginv, h1] using globalPerturbInv_left hR_cd hR_lip (injTanCLM hd_pos y')
      have hψ0 : ψ y' = 0 := by
        dsimp only [ψ]
        rw [hG_fix, vertProjCLM_apply, injTanCLM_apply, verticalCoord_euclideanSplitJoin hd_pos]
      rw [hψ0, abs_zero]; norm_num
  have hψ_fd : ∀ y', fderiv ℝ ψ y' =
      ((vertProjCLM hd_pos).comp (fderiv ℝ Ginv (injTanCLM hd_pos y'))).comp
        (injTanCLM hd_pos) := fun y' ↦
    fderiv_clm_comp_clm (vertProjCLM hd_pos) (injTanCLM hd_pos) hGinv_cd y'
  have hψ_d1 : ∀ y', ‖fderiv ℝ ψ y'‖ ≤ 2 := fun y' ↦ by
    rw [hψ_fd y']
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (opNorm_injTanCLM_le hd_pos)).trans ?_
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (opNorm_vertProjCLM_le hd_pos)).trans (hGinv_fd _))
  have hψ_d2 : ∀ y', ‖fderiv ℝ (fderiv ℝ ψ) y'‖ ≤ K₂_inv := fun y' ↦ by
    exact (norm_fderiv_fderiv_clm_comp_clm_le (opNorm_vertProjCLM_le hd_pos)
      (opNorm_injTanCLM_le hd_pos) hGinv_cd y').trans (hGinv_c2 _)
  have hψ_hold : ∀ a b, ‖iteratedFDeriv ℝ 2 ψ a - iteratedFDeriv ℝ 2 ψ b‖ ≤ M' * ‖a - b‖ ^ δ := by
    intro a b
    rw [← TauCeti.norm_fderiv_fderiv_sub]
    refine (norm_fderiv_fderiv_clm_comp_clm_sub_le (opNorm_vertProjCLM_le hd_pos)
      (opNorm_injTanCLM_le hd_pos) hGinv_cd a b).trans ?_
    refine (hGinv_hold _ _).trans ?_
    have hnorm_sub : ‖injTanCLM hd_pos a - injTanCLM hd_pos b‖ = ‖a - b‖ := by
      rw [← map_sub, injTanCLM_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        norm_sq_euclideanSplitJoin hd_pos]; simp
    rw [hnorm_sub]
    exact mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) _)
  -- Assemble the `BoundaryGraphChart` and verify `MatchesCylinder`
  let C : BoundaryGraphChart d := ⟨z₀, Q, ψ⟩
  refine ⟨C, rfl, hψ_0, hψ_cd, fun m hm x ↦ ?_, fun _ a b ↦ hψ_hold a b, ?_⟩
  · interval_cases m
    · rw [norm_iteratedFDeriv_zero]
      exact (hψ_val x).trans (le_max_left _ _)
    · rw [norm_iteratedFDeriv_one]
      exact (hψ_d1 x).trans (le_max_left _ _)
    · rw [← norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two]
      exact (hψ_d2 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · -- Verify `C.MatchesCylinder r₀' M' Ω`
    have hball_of_cyl : ∀ y ∈ boundaryCylinder d r₀' M', ‖y‖ < ρ / 2 := fun y hy ↦ by
      rw [mem_boundaryCylinder] at hy
      have hdecomp : ‖y‖ ^ 2 = ‖tangentialCoord y‖ ^ 2 + |verticalCoord y| ^ 2 := by
        have h1 := norm_sq_euclideanSplitJoin hd_pos (tangentialCoord y) (verticalCoord y)
        rw [euclideanSplitJoin_tangentialCoord_verticalCoord, ← sq_abs (verticalCoord y)] at h1
        exact h1
      have hnorm_le : ‖y‖ ≤ ‖tangentialCoord y‖ + |verticalCoord y| := by
        nlinarith [norm_nonneg y, norm_nonneg (tangentialCoord y), abs_nonneg (verticalCoord y)]
      have hsum : r₀' + (2 * M' + 2) * r₀' < ρ / 2 := by
        have hpos : 0 < 8 * (M' + 2) := by positivity
        have h1 : (2 * M' + 3) * r₀' = (2 * M' + 3) / (8 * (M' + 2)) * ρ := by
          dsimp only [r₀']; ring
        have hfrac : (2 * M' + 3) / (8 * (M' + 2)) < 1 / 2 := by
          rw [div_lt_div_iff₀ hpos two_pos]; linarith
        nlinarith
      linarith
    have hΦ_graph : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖y'‖ < r₀' →
        Φ (@euclideanSplitJoin d y' (ψ y')) = 0 := fun y' hy' ↦ by
      let w0 := injTanCLM hd_pos y'
      let ystar := Ginv w0
      have hw0_norm : ‖w0‖ = ‖y'‖ := by
        dsimp only [w0]
        rw [injTanCLM_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          norm_sq_euclideanSplitJoin hd_pos]; simp
      have hystar_norm : ‖ystar‖ < ρ / 2 := by
        have h1 : ‖Ginv w0 - Ginv 0‖ ≤ 2 * ‖w0 - 0‖ :=
          norm_globalPerturbInv_sub_le hR_cd hR_lip w0 0
        rw [hGinv0, sub_zero, sub_zero, hw0_norm] at h1
        have hr0_lt : 2 * r₀' < ρ / 2 := by
          have : 2 * r₀' = ρ / (4 * (M' + 2)) := by dsimp only [r₀']; field_simp; ring
          rw [this]
          have h4 : 4 * (M' + 2) > 2 := by linarith
          exact div_lt_div_of_pos_left hρ_pos two_pos h4
        linarith
      have hright := globalPerturbInv_right hR_cd hR_lip w0
      have hv_eq := congrArg verticalCoord hright
      rw [verticalCoord_add, hR_in ystar hystar_norm.le] at hv_eq
      have hvw0 : verticalCoord w0 = 0 := by
        dsimp only [w0]; rw [injTanCLM_apply]; exact verticalCoord_euclideanSplitJoin hd_pos y' 0
      rw [hvw0] at hv_eq
      have hΦy : Φ ystar = 0 := (mul_eq_zero.mp hv_eq).resolve_left (inv_ne_zero hg₀_pos.ne')
      have hystar_eq : ystar = @euclideanSplitJoin d y' (ψ y') := by
        have ht : tangentialCoord ystar = y' := by
          rw [htan_Ginv]; dsimp only [w0]; rw [injTanCLM_apply]
          exact tangentialCoord_euclideanSplitJoin y' 0
        have hv : verticalCoord ystar = ψ y' := by
          dsimp only [ψ, ystar]; rw [vertProjCLM_apply]
        rw [← euclideanSplitJoin_tangentialCoord_verticalCoord ystar, ht, hv]
      rwa [← hystar_eq]
    have hΦ_deriv_pos : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖y'‖ < r₀' →
        ∀ s : ℝ, |s| < ρ / 2 →
          0 < deriv (fun t : ℝ ↦ Φ (@euclideanSplitJoin d y' t)) s := fun y' hy' s hs ↦ by
      let y := @euclideanSplitJoin d y' s
      have hy_ρ : ‖y‖ ≤ ρ := by
        have hdecomp : ‖y‖ ^ 2 = ‖y'‖ ^ 2 + s ^ 2 := norm_sq_euclideanSplitJoin hd_pos y' s
        have hnorm_le : ‖y‖ ≤ ‖y'‖ + |s| := by
          have : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
          nlinarith [norm_nonneg y, norm_nonneg y', abs_nonneg s]
        have hr_lt : r₀' < ρ / 2 := div_lt_div_of_pos_left hρ_pos two_pos (by linarith)
        linarith
      have hy_r₀ : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀ :=
        mem_ball_zero_iff.mpr (by linarith)
      have hray : HasDerivAt (fun t : ℝ ↦ @euclideanSplitJoin d y' t)
          (verticalBasisVec hd_pos) s := by
        have heq : (fun t : ℝ ↦ @euclideanSplitJoin d y' t) =
            fun t ↦ injTanCLM hd_pos y' + t • verticalBasisVec hd_pos :=
          funext (euclideanSplitJoin_eq_injTan_add_smul' hd_pos y')
        rw [heq]
        simpa using ((hasDerivAt_id s).smul_const (verticalBasisVec hd_pos)).const_add
          (injTanCLM hd_pos y')
      have hcomp : HasDerivAt (fun t : ℝ ↦ Φ (@euclideanSplitJoin d y' t))
          (fderiv ℝ Φ y (verticalBasisVec hd_pos)) s :=
        (hΦ_cd.differentiable (by norm_num) y).hasFDerivAt.comp_hasDerivAt s hray
      rw [hcomp.deriv]
      have hfnorm : |g₀⁻¹ * fderiv ℝ Φ y (verticalBasisVec hd_pos) - 1| ≤ 1 / 2 := by
        have hMle : M ≤ (B + 1) * (M + 1) ^ 2 := by
          have h1 : M ≤ (M + 1) ^ 2 := by nlinarith
          nlinarith [hB1]
        calc |g₀⁻¹ * fderiv ℝ Φ y (verticalBasisVec hd_pos) - 1|
            ≤ M * ‖y‖ := hΦ_vert y hy_r₀
          _ ≤ M * ρ := mul_le_mul_of_nonneg_left hy_ρ hM.le
          _ ≤ (B + 1) * (M + 1) ^ 2 * ρ := mul_le_mul_of_nonneg_right hMle hρ_pos.le
          _ ≤ 1 / 2 := by linarith [hρ_small]
      have hge : (1 / 2 : ℝ) ≤ g₀⁻¹ * fderiv ℝ Φ y (verticalBasisVec hd_pos) := by
        linarith [(abs_le.mp hfnorm).1]
      have hmul := mul_le_mul_of_nonneg_left hge hg₀_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hg₀_pos.ne', one_mul] at hmul
      linarith
    have hΦ_sign : ∀ y ∈ boundaryCylinder d r₀' M',
        (0 < Φ y ↔ ψ (tangentialCoord y) < verticalCoord y) ∧
        (Φ y = 0 ↔ verticalCoord y = ψ (tangentialCoord y)) := fun y hy ↦ by
      have hy_cyl := mem_boundaryCylinder.mp hy
      set y' := tangentialCoord y
      set yn := verticalCoord y
      let γ : ℝ → ℝ := fun t ↦ Φ (@euclideanSplitJoin d y' t)
      have hγ_cd : ContDiff ℝ 1 γ := by
        have hray_eq : (euclideanSplitJoin y' : ℝ → EuclideanSpace ℝ (Fin d)) =
            fun t ↦ injTanCLM hd_pos y' + t • verticalBasisVec hd_pos :=
          funext (euclideanSplitJoin_eq_injTan_add_smul' hd_pos y')
        exact (hΦ_cd.of_le (by norm_num)).comp
          (hray_eq ▸ contDiff_const.add (contDiff_id.smul contDiff_const))
      have hγ_yn : γ yn = Φ y := by
        simp [γ, y', yn, euclideanSplitJoin_tangentialCoord_verticalCoord]
      have hγ_ψ : γ (ψ y') = 0 := hΦ_graph y' hy_cyl.1
      have hψ_lt : |ψ y'| < ρ / 2 := by
        have h1 : ‖Ginv (injTanCLM hd_pos y') - Ginv 0‖ ≤ 2 * ‖injTanCLM hd_pos y' - 0‖ :=
          norm_globalPerturbInv_sub_le hR_cd hR_lip (injTanCLM hd_pos y') 0
        have hn : ‖injTanCLM hd_pos y'‖ = ‖y'‖ := by
          rw [injTanCLM_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
            norm_sq_euclideanSplitJoin hd_pos]; simp
        rw [hGinv0, sub_zero, sub_zero, hn] at h1
        have h2 : |ψ y'| ≤ 2 * ‖y'‖ := by
          calc |ψ y'| = ‖vertProjCLM hd_pos (Ginv (injTanCLM hd_pos y'))‖ := rfl
            _ ≤ 1 * ‖Ginv (injTanCLM hd_pos y')‖ :=
                (vertProjCLM hd_pos).le_opNorm _ |>.trans
                  (mul_le_mul_of_nonneg_right (opNorm_vertProjCLM_le hd_pos) (norm_nonneg _))
            _ ≤ 2 * ‖y'‖ := by linarith
        have hr0_lt : 2 * r₀' < ρ / 2 := by
          have : 2 * r₀' = ρ / (4 * (M' + 2)) := by dsimp only [r₀']; field_simp; ring
          rw [this]; exact div_lt_div_of_pos_left hρ_pos two_pos (by linarith)
        linarith [hy_cyl.1]
      have hyn_lt : |yn| < ρ / 2 := by
        have h1 : |yn| ≤ ‖y‖ := by
          have hdecomp : ‖y‖ ^ 2 = ‖y'‖ ^ 2 + |yn| ^ 2 := by
            have := norm_sq_euclideanSplitJoin hd_pos y' yn
            rw [euclideanSplitJoin_tangentialCoord_verticalCoord, ← sq_abs yn] at this
            exact this
          nlinarith [norm_nonneg y, norm_nonneg y', abs_nonneg yn]
        exact h1.trans_lt (hball_of_cyl y hy)
      have hstrict : StrictMonoOn γ (Set.Ioo (-(ρ / 2)) (ρ / 2)) :=
        strictMonoOn_of_deriv_pos (convex_Ioo _ _) hγ_cd.continuous.continuousOn fun s hs ↦ by
          rw [interior_Ioo] at hs
          exact hΦ_deriv_pos y' hy_cyl.1 s (abs_lt.mpr hs)
      have hψ_mem : ψ y' ∈ Set.Ioo (-(ρ / 2)) (ρ / 2) := abs_lt.mp hψ_lt
      have hyn_mem : yn ∈ Set.Ioo (-(ρ / 2)) (ρ / 2) := abs_lt.mp hyn_lt
      rw [← hγ_yn, ← hγ_ψ]
      exact ⟨hstrict.lt_iff_lt hψ_mem hyn_mem, (hstrict.injOn.eq_iff hyn_mem hψ_mem)⟩
    have hφ_from : ∀ y, φ (C.fromCoord y) = Φ y := fun y ↦ by
      rw [BoundaryGraphChart.fromCoord_apply]
    rw [BoundaryGraphChart.matchesCylinder_iff]
    constructor
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
      constructor
      · rintro ⟨hmem, hcyl⟩
        have hball : C.fromCoord y ∈ ball z₀ r₀ := by
          rw [BoundaryGraphChart.fromCoord_apply]
          exact hmem_ball y ((hball_of_cyl y hcyl).trans (by linarith))
        have hm : C.fromCoord y ∈ Ω ∩ ball z₀ r₀ := ⟨hmem, hball⟩
        rw [hΩ_eq, mem_ofPred_eq, hφ_from] at hm
        exact ⟨hcyl, (hΦ_sign y hcyl).1.mp hm.2⟩
      · rintro ⟨hcyl, hlt⟩
        have hball : C.fromCoord y ∈ ball z₀ r₀ := by
          rw [BoundaryGraphChart.fromCoord_apply]
          exact hmem_ball y ((hball_of_cyl y hcyl).trans (by linarith))
        have hpos : 0 < φ (C.fromCoord y) := by
          rw [hφ_from]; exact (hΦ_sign y hcyl).1.mpr hlt
        have hm : C.fromCoord y ∈ {x ∈ ball z₀ r₀ | 0 < φ x} := ⟨hball, hpos⟩
        rw [← hΩ_eq] at hm
        exact ⟨hm.1, hcyl⟩
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
      constructor
      · rintro ⟨hmem, hcyl⟩
        have hball : C.fromCoord y ∈ ball z₀ r₀ := by
          rw [BoundaryGraphChart.fromCoord_apply]
          exact hmem_ball y ((hball_of_cyl y hcyl).trans (by linarith))
        have hm : C.fromCoord y ∈ frontier Ω ∩ ball z₀ r₀ := ⟨hmem, hball⟩
        rw [hfr_eq, mem_ofPred_eq, hφ_from] at hm
        exact ⟨hcyl, (hΦ_sign y hcyl).2.mp hm.2⟩
      · rintro ⟨hcyl, heq⟩
        have hball : C.fromCoord y ∈ ball z₀ r₀ := by
          rw [BoundaryGraphChart.fromCoord_apply]
          exact hmem_ball y ((hball_of_cyl y hcyl).trans (by linarith))
        have hzero : φ (C.fromCoord y) = 0 := by
          rw [hφ_from]; exact (hΦ_sign y hcyl).2.mpr heq
        have hm : C.fromCoord y ∈ {x ∈ ball z₀ r₀ | φ x = 0} := ⟨hball, hzero⟩
        rw [← hfr_eq] at hm
        exact ⟨hm.1, hcyl⟩

end ReactionDiffusionLib.ObliqueProblem
