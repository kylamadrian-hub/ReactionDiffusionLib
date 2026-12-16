/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors: `affine_isometry_comp_bounds` and
`exists_defining_perturb_holder` follow the private helpers `fderiv_comp_affine_isometry` and
`exists_defining_perturb` of `PaperLib.Analysis.PDE.SemilinearNeumannProof.DefiningCharts`,
adapted from `C³` to `C^{2,δ}` defining functions.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.PDE.SemilinearNeumannProof.DefiningCharts
public import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.CutoffHolder
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The perturbation of the identity attached to a `C^{2,δ}` defining function

Let `φ` be a `C²` function with `φ(z₀) = 0`, `‖∇φ(z₀)‖ ≥ 1`, derivatives of order `≤ 2` bounded by
`M` and `δ`-Hölder second derivative (constant `M`) on `B(z₀, r₀)`. Rotate by a Householder
isometry `Q` taking `∇φ(z₀)/‖∇φ(z₀)‖` to the last basis vector and put `Φ(y) = φ(z₀ + Q⁻¹ y)`,
`g₀ = ‖∇φ(z₀)‖`. The map `R = (χ f) e_n`, with `f(y) = g₀⁻¹ Φ(y) - y_n` and `χ` a radial cutoff
at a small scale `ρ`, is a global `C^{2,δ}` perturbation with `‖DR‖ ≤ 1/2`, which leaves the
tangential coordinates unchanged and satisfies `y_n + R(y)_n = g₀⁻¹ Φ(y)` on `B(0, ρ/2)`
(`exists_defining_perturb_holder`). This is the `C^{2,δ}` version of PaperLib's private
`exists_defining_perturb` (which assumes a `C³` defining function).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Filter Topology Metric MeasureTheory TauCeti.PDE PaperLib.PDE
open scoped ContDiff InnerProductSpace

/-- Derivatives of `φ` composed with the affine isometry `y ↦ z₀ + Q⁻¹ y`. -/
theorem affine_isometry_comp_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (z₀ : E) (Q : E ≃ₗᵢ[ℝ] E) :
    ContDiff ℝ 2 (fun y ↦ φ (z₀ + Q.symm y)) ∧
    (∀ y, fderiv ℝ (fun y ↦ φ (z₀ + Q.symm y)) y = (fderiv ℝ φ (z₀ + Q.symm y)).comp
      Q.symm.toLinearIsometry.toContinuousLinearMap) ∧
    (∀ m ≤ 2, ∀ y, ‖iteratedFDeriv ℝ m (fun y ↦ φ (z₀ + Q.symm y)) y‖ =
      ‖iteratedFDeriv ℝ m φ (z₀ + Q.symm y)‖) ∧
    (∀ a b, ‖iteratedFDeriv ℝ 2 (fun y ↦ φ (z₀ + Q.symm y)) a -
        iteratedFDeriv ℝ 2 (fun y ↦ φ (z₀ + Q.symm y)) b‖ ≤
      ‖iteratedFDeriv ℝ 2 φ (z₀ + Q.symm a) - iteratedFDeriv ℝ 2 φ (z₀ + Q.symm b)‖) := by
  set Φ : E → ℝ := fun y ↦ φ (z₀ + Q.symm y)
  let A : E → E := fun y ↦ z₀ + Q.symm y
  set g : E →L[ℝ] E := Q.symm.toLinearIsometry.toContinuousLinearMap
  have hA_cd : ContDiff ℝ ∞ A := contDiff_const.add g.contDiff
  have hΦ_cd : ContDiff ℝ 2 Φ := hφ.comp (hA_cd.of_le (by simp))
  have hcomp : Φ = (fun w ↦ φ (z₀ + w)) ∘ g := rfl
  have hshift_cd : ContDiff ℝ 2 (fun w ↦ φ (z₀ + w)) := hφ.comp (contDiff_const.add contDiff_id)
  have hrep : ∀ m ≤ 2, ∀ y, iteratedFDeriv ℝ m Φ y =
      (iteratedFDeriv ℝ m φ (z₀ + Q.symm y)).compContinuousLinearMap (fun _ ↦ g) := by
    intro m hm y
    rw [hcomp, g.iteratedFDeriv_comp_right hshift_cd y (i := m) (by exact_mod_cast hm)]
    congr 1
    exact iteratedFDeriv_comp_add_left m z₀ (Q.symm y)
  have hg1 : ‖g‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp [g]
  refine ⟨hΦ_cd, fun y ↦ ?_, fun m hm y ↦ ?_, fun a b ↦ ?_⟩
  · have hA_fd : HasFDerivAt A g y := by
      have := (hasFDerivAt_const z₀ y).fun_add g.hasFDerivAt
      rw [zero_add] at this
      exact this
    exact ((hφ.differentiable (by norm_num) (A y)).hasFDerivAt.comp y hA_fd).fderiv
  · rw [hrep m hm y]
    refine le_antisymm ?_ ?_
    · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      refine ((iteratedFDeriv ℝ m φ (z₀ + Q.symm y)).le_opNorm _).trans_eq ?_
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ Q.symm.norm_map (v i)
    · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
      have heq : iteratedFDeriv ℝ m φ (z₀ + Q.symm y) v =
          (iteratedFDeriv ℝ m φ (z₀ + Q.symm y)).compContinuousLinearMap
            (fun _ ↦ g) (fun i ↦ Q (v i)) := by
        simp [g]
      rw [heq]
      refine (((iteratedFDeriv ℝ m φ (z₀ + Q.symm y)).compContinuousLinearMap
        (fun _ ↦ g)).le_opNorm _).trans_eq ?_
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ Q.norm_map (v i)
  · rw [hrep 2 le_rfl a, hrep 2 le_rfl b]
    have hsub : (iteratedFDeriv ℝ 2 φ (z₀ + Q.symm a)).compContinuousLinearMap (fun _ ↦ g) -
        (iteratedFDeriv ℝ 2 φ (z₀ + Q.symm b)).compContinuousLinearMap (fun _ ↦ g) =
        (iteratedFDeriv ℝ 2 φ (z₀ + Q.symm a) -
          iteratedFDeriv ℝ 2 φ (z₀ + Q.symm b)).compContinuousLinearMap (fun _ ↦ g) := by
      ext v; simp
    rw [hsub]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hg1

/-- **The perturbation attached to a `C^{2,δ}` defining function.** See the module docstring. -/
theorem exists_defining_perturb_holder {d : ℕ} (hd_pos : 0 < d) {δ r₀ M : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hr₀ : 0 < r₀) (hM : 0 < M)
    {z₀ : EuclideanSpace ℝ (Fin d)} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφz₀ : φ z₀ = 0) (hgrad1 : 1 ≤ ‖gradient φ z₀‖)
    (hbd : ∀ m ≤ 2, ∀ x ∈ ball z₀ r₀, ‖iteratedFDeriv ℝ m φ x‖ ≤ M)
    (hhold : ∀ x ∈ ball z₀ r₀, ∀ y ∈ ball z₀ r₀,
      ‖iteratedFDeriv ℝ 2 φ x - iteratedFDeriv ℝ 2 φ y‖ ≤ M * ‖x - y‖ ^ δ) :
    let B := radialBumpConst d
    let ρ : ℝ := min (min 1 (r₀ / 4)) (1 / (8 * (B + 1) * (M + 1) ^ 2))
    let K₂ : ℝ := (6 * B + 1) * M
    let K_δ : ℝ := (26 * B + 2) * M * ρ⁻¹
    ∃ (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ φ (z₀ + Q.symm y)
      let g₀ : ℝ := ‖gradient φ z₀‖
      ContDiff ℝ 2 Φ ∧
      ContDiff ℝ 2 R ∧
      (∀ y, ‖fderiv ℝ R y‖ ≤ 1 / 2) ∧
      (∀ y, ‖fderiv ℝ (fderiv ℝ R) y‖ ≤ K₂) ∧
      (∀ a b, ‖fderiv ℝ (fderiv ℝ R) a - fderiv ℝ (fderiv ℝ R) b‖ ≤ K_δ * ‖a - b‖ ^ δ) ∧
      R 0 = 0 ∧
      (∀ y, tangentialCoord (y + R y) = tangentialCoord y) ∧
      (∀ y, ρ ≤ ‖y‖ → R y = 0) ∧
      (∀ y, ‖y‖ ≤ ρ / 2 → verticalCoord y + verticalCoord (R y) = g₀⁻¹ * Φ y) ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
        |g₀⁻¹ * fderiv ℝ Φ y (verticalBasisVec hd_pos) - 1| ≤ M * ‖y‖) := by
  intro B ρ K₂ K_δ
  have hB1 : 1 ≤ B := one_le_radialBumpConst d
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
  let g₀ : ℝ := ‖gradient φ z₀‖
  have hg₀_ge1 : 1 ≤ g₀ := hgrad1
  have hg₀_pos : 0 < g₀ := lt_of_lt_of_le zero_lt_one hg₀_ge1
  have hg₀_inv_le1 : g₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg₀_ge1
  let ν₀ : EuclideanSpace ℝ (Fin d) := g₀⁻¹ • gradient φ z₀
  have hν₀_norm : ‖ν₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg₀_pos.le), inv_mul_cancel₀ hg₀_pos.ne']
  have he_norm : ‖verticalBasisVec hd_pos‖ = 1 := by
    have hsq := norm_sq_euclideanSplitJoin hd_pos (tangentialCoord (verticalBasisVec hd_pos))
      (verticalCoord (verticalBasisVec hd_pos))
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord, tangentialCoord_verticalBasisVec,
      verticalCoord_verticalBasisVec, norm_zero] at hsq
    nlinarith [norm_nonneg (verticalBasisVec hd_pos)]
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    householderIso hν₀_norm he_norm
  have hQν : Q ν₀ = verticalBasisVec hd_pos := householderIso_apply_self hν₀_norm he_norm
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ φ (z₀ + Q.symm y)
  obtain ⟨hΦ_cd, hΦ_fd, hΦ_iter, hΦ_sub⟩ := affine_isometry_comp_bounds hφ z₀ Q
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hφz₀]
  have hΦ_fd0 : fderiv ℝ Φ 0 = g₀ • vertProjCLM hd_pos := by
    rw [hΦ_fd 0]
    ext v
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, map_zero, add_zero, smul_apply,
      vertProjCLM_apply, smul_eq_mul]
    rw [← inner_gradient_left, ← Q.inner_map_map (gradient φ z₀) (Q.symm v),
      LinearIsometryEquiv.apply_symm_apply]
    have hQg : Q (gradient φ z₀) = g₀ • verticalBasisVec hd_pos := by
      have : gradient φ z₀ = g₀ • ν₀ := by
        simp [ν₀, smul_smul, mul_inv_cancel₀ hg₀_pos.ne']
      rw [this, map_smul, hQν]
    rw [hQg, real_inner_smul_left]
    congr 1
    have hplus := norm_sq_euclideanSplitJoin hd_pos
      (tangentialCoord (verticalBasisVec hd_pos + v))
      (verticalCoord (verticalBasisVec hd_pos + v))
    have hminus := norm_sq_euclideanSplitJoin hd_pos
      (tangentialCoord (verticalBasisVec hd_pos - v))
      (verticalCoord (verticalBasisVec hd_pos - v))
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hplus hminus
    have htp : tangentialCoord (verticalBasisVec hd_pos + v) = tangentialCoord v := by
      rw [← tanProjCLM_apply, map_add, tanProjCLM_apply, tanProjCLM_apply,
        tangentialCoord_verticalBasisVec, zero_add]
    have htm : tangentialCoord (verticalBasisVec hd_pos - v) = -tangentialCoord v := by
      rw [← tanProjCLM_apply, map_sub, tanProjCLM_apply, tanProjCLM_apply,
        tangentialCoord_verticalBasisVec, zero_sub]
    have hvp : verticalCoord (verticalBasisVec hd_pos + v) = 1 + verticalCoord v := by
      rw [← vertProjCLM_apply hd_pos, map_add, vertProjCLM_apply hd_pos, vertProjCLM_apply hd_pos,
        verticalCoord_verticalBasisVec hd_pos]
    have hvm : verticalCoord (verticalBasisVec hd_pos - v) = 1 - verticalCoord v := by
      rw [← vertProjCLM_apply hd_pos, map_sub, vertProjCLM_apply hd_pos, vertProjCLM_apply hd_pos,
        verticalCoord_verticalBasisVec hd_pos]
    rw [htp, hvp] at hplus
    rw [htm, hvm, norm_neg] at hminus
    have hpol : ‖verticalBasisVec hd_pos + v‖ ^ 2 - ‖verticalBasisVec hd_pos - v‖ ^ 2 =
        4 * ⟪verticalBasisVec hd_pos, v⟫_ℝ := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    linarith
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ g₀⁻¹ * Φ y - vertProjCLM hd_pos y
  have hf_cd : ContDiff ℝ 2 f :=
    (contDiff_const.mul hΦ_cd).sub (vertProjCLM hd_pos).contDiff
  have hf0 : f 0 = 0 := by simp [f, hΦ0]
  have hf_fd : ∀ y, fderiv ℝ f y = g₀⁻¹ • fderiv ℝ Φ y - vertProjCLM hd_pos := fun y ↦ by
    have h1 : HasFDerivAt (fun w ↦ g₀⁻¹ * Φ w) (g₀⁻¹ • fderiv ℝ Φ y) y :=
      (hΦ_cd.differentiable (by norm_num) y).hasFDerivAt.const_mul g₀⁻¹
    exact (h1.sub (vertProjCLM hd_pos).hasFDerivAt).fderiv
  have hf_fd0 : fderiv ℝ f 0 = 0 := by
    rw [hf_fd 0, hΦ_fd0, smul_smul, inv_mul_cancel₀ hg₀_pos.ne', one_smul, sub_self]
  have hf_d2 : ∀ y, fderiv ℝ (fderiv ℝ f) y = g₀⁻¹ • fderiv ℝ (fderiv ℝ Φ) y := fun y ↦ by
    have hfun : fderiv ℝ f = fun w ↦ g₀⁻¹ • fderiv ℝ Φ w - vertProjCLM hd_pos := funext hf_fd
    rw [hfun]
    have hΦ1 : ContDiff ℝ 1 (fderiv ℝ Φ) :=
      hΦ_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have h1 : HasFDerivAt (fun w ↦ g₀⁻¹ • fderiv ℝ Φ w) (g₀⁻¹ • fderiv ℝ (fderiv ℝ Φ) y) y :=
      (hΦ1.differentiable one_ne_zero y).hasFDerivAt.const_smul g₀⁻¹
    simpa using (h1.fun_sub (hasFDerivAt_const (vertProjCLM hd_pos) y)).fderiv
  have hmem_ball : ∀ y, ‖y‖ < r₀ → z₀ + Q.symm y ∈ ball z₀ r₀ := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Q.symm.norm_map]; exact hy
  have hf_d2_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy
    rw [hf_d2 y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg₀_pos.le),
      norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two, hΦ_iter 2 (by norm_num) y]
    exact (mul_le_of_le_one_left (norm_nonneg _) hg₀_inv_le1).trans
      (hbd 2 (by norm_num) _ (hmem_ball y hy))
  have hf_hold : ∀ a ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      ∀ b ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      ‖fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) b‖ ≤ M * ‖a - b‖ ^ δ := by
    intro a ha b hb
    rw [mem_ball_zero_iff] at ha hb
    rw [hf_d2 a, hf_d2 b, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hg₀_pos.le)]
    refine (mul_le_of_le_one_left (norm_nonneg _) hg₀_inv_le1).trans ?_
    refine ((pns_nfdf_sub_le_iter2 Φ a b).trans (hΦ_sub a b)).trans ?_
    refine (hhold _ (hmem_ball a ha) _ (hmem_ball b hb)).trans (le_of_eq ?_)
    rw [add_sub_add_left_eq_sub, ← map_sub, Q.symm.norm_map]
  have hf_d1_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      ‖fderiv ℝ f y‖ ≤ M * ‖y‖ := fun y hy ↦ by
    have hf1_diff : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
        DifferentiableAt ℝ (fderiv ℝ f) w := fun w _ ↦
      (hf_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
        one_ne_zero w
    have hmv := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) r₀).norm_image_sub_le_of_norm_fderiv_le
      hf1_diff hf_d2_bd (mem_ball_self hr₀) hy
    simpa [hf_fd0] using hmv
  have hf_val_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (2 * ρ),
      |f y| ≤ 4 * M * ρ ^ 2 := fun y hy ↦ by
    have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) (2 * ρ) ⊆ ball 0 r₀ :=
      ball_subset_ball (by linarith)
    have hmv :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin d)) (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hf_cd.differentiable (by norm_num) w)
      (fun w hw ↦ (hf_d1_bd w (hsub hw)).trans
        (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le hM.le))
      (mem_ball_self (by positivity)) hy
    rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
    have hy_le : ‖y‖ ≤ 2 * ρ := (mem_ball_zero_iff.mp hy).le
    calc |f y| ≤ M * (2 * ρ) * ‖y‖ := hmv
      _ ≤ M * (2 * ρ) * (2 * ρ) := mul_le_mul_of_nonneg_left hy_le (by positivity)
      _ = 4 * M * ρ ^ 2 := by ring
  let χ : EuclideanSpace ℝ (Fin d) → ℝ := pnsRadCut d ρ
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ y * f y
  let eCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (verticalBasisVec hd_pos)
  have heCLM_le : ‖eCLM‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, he_norm, mul_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
  let R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ eCLM (h y)
  obtain ⟨hh_cd, hh_d1_bd, hh_d2_bd, hh_hold⟩ :=
    cutoff_mul_holder_bounds hρ_pos hρ_le1 hρ_ler₀ hM hδ₀ hδ₁ hρ_small hf_cd hf_val_bd
      hf_d1_bd hf_d2_bd hf_hold
  have hR_cd : ContDiff ℝ 2 R := eCLM.contDiff.comp hh_cd
  have hR_fd : ∀ y, fderiv ℝ R y = eCLM.comp (fderiv ℝ h y) := fun y ↦
    (eCLM.hasFDerivAt.comp y (hh_cd.differentiable (by norm_num) y).hasFDerivAt).fderiv
  have hR_d2 : ∀ y, fderiv ℝ (fderiv ℝ R) y =
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ℝ (EuclideanSpace ℝ (Fin d)))
        eCLM).comp (fderiv ℝ (fderiv ℝ h) y) := fun y ↦ by
    have hfun : fderiv ℝ R = fun w ↦
        (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ℝ (EuclideanSpace ℝ (Fin d)) eCLM)
          (fderiv ℝ h w) := funext hR_fd
    rw [hfun]
    have h1 : ContDiff ℝ 1 (fderiv ℝ h) :=
      hh_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact ((ContinuousLinearMap.compL ℝ _ _ _ eCLM).hasFDerivAt.comp y
      (h1.differentiable one_ne_zero y).hasFDerivAt).fderiv
  have hcomp_eCLM_le :
      ‖ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ℝ (EuclideanSpace ℝ (Fin d))
        eCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦
      (ContinuousLinearMap.opNorm_comp_le eCLM L).trans
        ((mul_le_mul_of_nonneg_right heCLM_le (norm_nonneg L)).trans (by rw [one_mul]))
  have hR_lip : ∀ y, ‖fderiv ℝ R y‖ ≤ 1 / 2 := fun y ↦ by
    rw [hR_fd y]
    exact (ContinuousLinearMap.opNorm_comp_le eCLM (fderiv ℝ h y)).trans
      ((mul_le_mul heCLM_le (hh_d1_bd y) (norm_nonneg _) zero_le_one).trans (by norm_num))
  have hR_c2 : ∀ y, ‖fderiv ℝ (fderiv ℝ R) y‖ ≤ K₂ := fun y ↦ by
    rw [hR_d2 y]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hcomp_eCLM_le (hh_d2_bd y) (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  have hR_hold : ∀ a b, ‖fderiv ℝ (fderiv ℝ R) a - fderiv ℝ (fderiv ℝ R) b‖ ≤
      K_δ * ‖a - b‖ ^ δ := fun a b ↦ by
    rw [hR_d2 a, hR_d2 b, ← ContinuousLinearMap.comp_sub]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hcomp_eCLM_le).trans ?_
    exact hh_hold a b
  refine ⟨Q, R, hΦ_cd, hR_cd, hR_lip, hR_c2, hR_hold, by simp [R, h, hf0], fun y ↦ ?_,
    fun y hy ↦ by simp [R, h, χ, pnsRadCut_eq_zero_le_norm hρ_pos hy], fun y hy ↦ ?_,
    fun y hy ↦ ?_⟩
  · rw [tangentialCoord_add]
    have hRt : tangentialCoord (R y) = 0 := by
      rw [← tanProjCLM_apply d]
      change tanProjCLM d (h y • verticalBasisVec hd_pos) = 0
      rw [map_smul, tanProjCLM_apply, tangentialCoord_verticalBasisVec hd_pos, smul_zero]
    rw [hRt, add_zero]
  · have hchi1 : χ y = 1 := pnsRadCut_eq_one_norm_le hρ_pos hy
    have hvR : verticalCoord (R y) = h y := by
      rw [← vertProjCLM_apply hd_pos]
      change vertProjCLM hd_pos (h y • verticalBasisVec hd_pos) = h y
      rw [map_smul, vertProjCLM_apply, verticalCoord_verticalBasisVec hd_pos, smul_eq_mul, mul_one]
    rw [hvR]
    simp [h, hchi1, f, vertProjCLM_apply hd_pos, g₀, Φ]
  · have hval : fderiv ℝ f y (verticalBasisVec hd_pos) =
        g₀⁻¹ * fderiv ℝ Φ y (verticalBasisVec hd_pos) - 1 := by
      rw [hf_fd y, sub_apply, smul_apply, vertProjCLM_apply hd_pos,
        verticalCoord_verticalBasisVec hd_pos, smul_eq_mul]
    rw [← hval]
    have hle := (fderiv ℝ f y).le_opNorm (verticalBasisVec hd_pos)
    rw [he_norm, mul_one] at hle
    exact hle.trans (hf_d1_bd y hy)

end ReactionDiffusionLib.ObliqueProblem
