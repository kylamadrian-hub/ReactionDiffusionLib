module

public import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryStraightening

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Neumann-Flat Straightened Boundary Cutoffs

Constructs the product radial cutoff $\chi^{\mathrm{rect}}_r(w) = \chi_r(w')\,\chi_r(w_n)$
(constant in the vertical coordinate $w_n$ near $\{w_n = 0\}$) and its pullback
$\zeta(x) = \chi^{\mathrm{rect}}_r(\Phi^{-1}(x))$ through a global normal-preserving
$C^{2,\delta}$ boundary straightening chart $\Phi$. Proves uniform $C^{2,\delta}$ bounds and the
homogeneous Neumann boundary condition $\langle \nabla \zeta, \nu \rangle = 0$ on $\partial\Omega$.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace

namespace TauCeti.PDE

section StraightenedCutoff

variable {n : ℕ}

/-- Continuous linear map embedding the vertical coordinate into `EuclideanSpace ℝ (Fin 1)`. -/
def vertToFin1CLM (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (vertProjCLM hn).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

theorem opNorm_vertToFin1CLM_le (hn : 0 < n) : ‖vertToFin1CLM hn‖ ≤ 1 := by
  rw [vertToFin1CLM, ContinuousLinearMap.norm_smulRight_apply, PiLp.norm_single]
  simpa using opNorm_vertProjCLM_le hn

@[simp]
theorem norm_vertToFin1CLM_apply (hn : 0 < n) (w : EuclideanSpace ℝ (Fin n)) :
    ‖vertToFin1CLM hn w‖ = |verticalCoord w| := by
  rw [vertToFin1CLM, ContinuousLinearMap.smulRight_apply, vertProjCLM_apply, norm_smul,
    PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]

/-- Product radial cutoff $\chi^{\mathrm{rect}}_r(w) = \chi_r(w') \chi_r(w_n)$ on $\mathbb{R}^n$,
constant in $w_n$ near $\{w_n = 0\}$. -/
def rectCutoff (hn : 0 < n) (r : ℝ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  pnsRadCut (n - 1) r (tanProjCLM n w) * pnsRadCut 1 r (vertToFin1CLM hn w)

theorem contDiff_rectCutoff (hn : 0 < n) (r : ℝ) : ContDiff ℝ ∞ (rectCutoff hn r) :=
  ((pns_cd_radCut (n - 1) r).comp (tanProjCLM n).contDiff).mul
    ((pns_cd_radCut 1 r).comp (vertToFin1CLM hn).contDiff)

theorem rectCutoff_nonneg (hn : 0 < n) (r : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    0 ≤ rectCutoff hn r w :=
  mul_nonneg (pnsRadCut_nonneg _ _ _) (pnsRadCut_nonneg _ _ _)

theorem rectCutoff_le_one (hn : 0 < n) (r : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    rectCutoff hn r w ≤ 1 := by
  calc rectCutoff hn r w ≤ 1 * 1 :=
        mul_le_mul (pnsRadCut_le_one _ _ _) (pnsRadCut_le_one _ _ _)
          (pnsRadCut_nonneg _ _ _) zero_le_one
    _ = 1 := one_mul 1

theorem rectCutoff_eq_one_of_norm_le (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ ≤ r / 2) :
    rectCutoff hn r w = 1 := by
  have h1 : ‖tanProjCLM n w‖ ≤ r / 2 := by
    rw [tanProjCLM_apply]; exact (norm_tangentialCoord_le w).trans hw
  have h2 : ‖vertToFin1CLM hn w‖ ≤ r / 2 := by
    calc ‖vertToFin1CLM hn w‖ ≤ ‖vertToFin1CLM hn‖ * ‖w‖ := (vertToFin1CLM hn).le_opNorm w
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (opNorm_vertToFin1CLM_le hn) (norm_nonneg w)
      _ = ‖w‖ := one_mul _
      _ ≤ r / 2 := hw
  rw [rectCutoff, pnsRadCut_eq_one_norm_le hr h1, pnsRadCut_eq_one_norm_le hr h2,
    one_mul]

theorem rectCutoff_eq_zero_of_sqrt_two_mul_le (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin n)} (hw : Real.sqrt 2 * r ≤ ‖w‖) :
    rectCutoff hn r w = 0 := by
  have hsq : 2 * r ^ 2 ≤ ‖w‖ ^ 2 := by
    have h1 := sq_le_sq' (by nlinarith [Real.sqrt_nonneg 2]) hw
    rwa [mul_pow, Real.sq_sqrt (by norm_num)] at h1
  have hdecomp : ‖w‖ ^ 2 = ‖tangentialCoord w‖ ^ 2 + |verticalCoord w| ^ 2 := by
    have h := norm_sq_euclideanSplitJoin hn (tangentialCoord w) (verticalCoord w)
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at h
    rw [sq_abs]; exact h
  rw [hdecomp] at hsq
  by_cases htan : r ≤ ‖tangentialCoord w‖
  · rw [rectCutoff, tanProjCLM_apply, pnsRadCut_eq_zero_le_norm hr htan, zero_mul]
  · push Not at htan
    have htan_sq : ‖tangentialCoord w‖ ^ 2 < r ^ 2 := by
      nlinarith [norm_nonneg (tangentialCoord w)]
    have hvert_sq : r ^ 2 ≤ |verticalCoord w| ^ 2 := by linarith
    have hvert : r ≤ |verticalCoord w| := by
      nlinarith [abs_nonneg (verticalCoord w)]
    have hv0 : pnsRadCut 1 r (vertToFin1CLM hn w) = 0 :=
      pnsRadCut_eq_zero_le_norm hr (by rwa [norm_vertToFin1CLM_apply hn w])
    rw [rectCutoff, hv0, mul_zero]

theorem fderiv_rectCutoff_verticalBasisVec_eq_zero (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin n)} (hw0 : verticalCoord w = 0) :
    fderiv ℝ (rectCutoff hn r) w (verticalBasisVec hn) = 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ w + s • verticalBasisVec hn
  have hγ : HasDerivAt γ (verticalBasisVec hn) 0 := by
    simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const (verticalBasisVec hn) |>.const_add w
  have hf : HasFDerivAt (rectCutoff hn r) (fderiv ℝ (rectCutoff hn r) w) (γ 0) := by
    simpa [γ] using ((contDiff_rectCutoff hn r).differentiable (by simp) w).hasFDerivAt
  have hcomp : HasDerivAt (rectCutoff hn r ∘ γ)
      (fderiv ℝ (rectCutoff hn r) w (verticalBasisVec hn)) 0 := hf.comp_hasDerivAt 0 hγ
  have hconst : (rectCutoff hn r ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ rectCutoff hn r w := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℝ) (r / 2), ball_mem_nhds 0 (half_pos hr), fun s hs ↦ ?_⟩
    rw [mem_ball, Real.dist_eq, sub_zero] at hs
    have htan : tanProjCLM n (γ s) = tanProjCLM n w := by
      simp [γ, map_add, map_smul, tanProjCLM_apply, tangentialCoord_verticalBasisVec hn]
    have hvert : ‖vertToFin1CLM hn (γ s)‖ ≤ r / 2 := by
      rw [norm_vertToFin1CLM_apply hn]
      have hvc : verticalCoord (γ s) = s := by
        rw [← vertProjCLM_apply hn, map_add, map_smul, vertProjCLM_apply hn, vertProjCLM_apply hn,
          hw0, verticalCoord_verticalBasisVec hn, smul_eq_mul, mul_one, zero_add]
      rw [hvc]; exact hs.le
    have hvert0 : ‖vertToFin1CLM hn w‖ ≤ r / 2 := by
      rw [norm_vertToFin1CLM_apply hn, hw0, abs_zero]; linarith
    simp only [Function.comp_apply, rectCutoff, htan,
      pnsRadCut_eq_one_norm_le hr hvert, pnsRadCut_eq_one_norm_le hr hvert0]
  have hzero : HasDerivAt (rectCutoff hn r ∘ γ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (rectCutoff hn r w)).congr_of_eventuallyEq hconst
  exact hcomp.unique hzero

private lemma rectCutoff_deriv_bounds (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    let B := max (radialBumpConst (n - 1)) (radialBumpConst 1)
    (∀ w, ‖fderiv ℝ (rectCutoff hn r) w‖ ≤ 2 * B * r⁻¹) ∧
    (∀ w, ‖fderiv ℝ (fderiv ℝ (rectCutoff hn r)) w‖ ≤ 4 * B ^ 2 * r⁻¹ ^ 2) ∧
    (∀ a b, ‖fderiv ℝ (fderiv ℝ (rectCutoff hn r)) a -
        fderiv ℝ (fderiv ℝ (rectCutoff hn r)) b‖ ≤ 8 * B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖) := by
  intro B
  have hB1 : 1 ≤ B := (one_le_radialBumpConst 1).trans (le_max_right _ _)
  have hBn : radialBumpConst (n - 1) ≤ B := le_max_left _ _
  have hB_1 : radialBumpConst 1 ≤ B := le_max_right _ _
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ pnsRadCut (n - 1) r (tanProjCLM n w)
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ pnsRadCut 1 r (vertToFin1CLM hn w)
  have hφ_cd : ContDiff ℝ 2 φ :=
    ((pns_cd_radCut (n - 1) r).of_le (by simp)).comp (tanProjCLM n).contDiff
  have hψ_cd : ContDiff ℝ 2 ψ :=
    ((pns_cd_radCut 1 r).of_le (by simp)).comp (vertToFin1CLM hn).contDiff
  have hφ_abs : ∀ w, |φ w| ≤ 1 := fun w ↦ abs_radialCutoff_le_one _ _ _
  have hψ_abs : ∀ w, |ψ w| ≤ 1 := fun w ↦ abs_radialCutoff_le_one _ _ _
  have hφ_d1 : ∀ w, ‖fderiv ℝ φ w‖ ≤ B * r⁻¹ := fun w ↦ by
    have h := norm_fderiv_clm_comp_clm_le (L₁ := ContinuousLinearMap.id ℝ ℝ)
      (L₂ := tanProjCLM n) (by simp) (opNorm_tanProjCLM_le n)
      ((pns_cd_radCut (n - 1) r).of_le (by simp)) w
    exact h.trans ((norm_fderiv_radialCutoff_le hr _).trans
      (mul_le_mul_of_nonneg_right hBn (inv_nonneg.mpr hr.le)))
  have hψ_d1 : ∀ w, ‖fderiv ℝ ψ w‖ ≤ B * r⁻¹ := fun w ↦ by
    have h := norm_fderiv_clm_comp_clm_le (L₁ := ContinuousLinearMap.id ℝ ℝ)
      (L₂ := vertToFin1CLM hn) (by simp) (opNorm_vertToFin1CLM_le hn)
      ((pns_cd_radCut 1 r).of_le (by simp)) w
    exact h.trans ((norm_fderiv_radialCutoff_le hr _).trans
      (mul_le_mul_of_nonneg_right hB_1 (inv_nonneg.mpr hr.le)))
  have hφ_d2 : ∀ w, ‖fderiv ℝ (fderiv ℝ φ) w‖ ≤ B * r⁻¹ ^ 2 := fun w ↦ by
    have h := norm_fderiv_fderiv_clm_comp_clm_le (L₁ := ContinuousLinearMap.id ℝ ℝ)
      (L₂ := tanProjCLM n) (by simp) (opNorm_tanProjCLM_le n)
      ((pns_cd_radCut (n - 1) r).of_le (by simp)) w
    exact h.trans ((norm_fderiv_fderiv_radialCutoff_le r _).trans
      (mul_le_mul_of_nonneg_right hBn (sq_nonneg _)))
  have hψ_d2 : ∀ w, ‖fderiv ℝ (fderiv ℝ ψ) w‖ ≤ B * r⁻¹ ^ 2 := fun w ↦ by
    have h := norm_fderiv_fderiv_clm_comp_clm_le (L₁ := ContinuousLinearMap.id ℝ ℝ)
      (L₂ := vertToFin1CLM hn) (by simp) (opNorm_vertToFin1CLM_le hn)
      ((pns_cd_radCut 1 r).of_le (by simp)) w
    exact h.trans ((norm_fderiv_fderiv_radialCutoff_le r _).trans
      (mul_le_mul_of_nonneg_right hB_1 (sq_nonneg _)))
  have hφ_d2_lip : ∀ a b, ‖fderiv ℝ (fderiv ℝ φ) a - fderiv ℝ (fderiv ℝ φ) b‖ ≤
      B * r⁻¹ ^ 3 * ‖a - b‖ := fun a b ↦ by
    have h := norm_fderiv_fderiv_clm_comp_clm_sub_le (L₁ := ContinuousLinearMap.id ℝ ℝ)
      (L₂ := tanProjCLM n) (by simp) (opNorm_tanProjCLM_le n)
      ((pns_cd_radCut (n - 1) r).of_le (by simp)) a b
    have hsub : ‖tanProjCLM n a - tanProjCLM n b‖ ≤ ‖a - b‖ := by
      rw [← map_sub]
      exact ((tanProjCLM n).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (opNorm_tanProjCLM_le n))
    exact h.trans ((norm_fderiv_fderiv_radialCutoff_sub_le hr _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hBn (by positivity)) hsub (norm_nonneg _)
        (by positivity)))
  have hψ_d2_lip : ∀ a b, ‖fderiv ℝ (fderiv ℝ ψ) a - fderiv ℝ (fderiv ℝ ψ) b‖ ≤
      B * r⁻¹ ^ 3 * ‖a - b‖ := fun a b ↦ by
    have h := norm_fderiv_fderiv_clm_comp_clm_sub_le (L₁ := ContinuousLinearMap.id ℝ ℝ)
      (L₂ := vertToFin1CLM hn) (by simp) (opNorm_vertToFin1CLM_le hn)
      ((pns_cd_radCut 1 r).of_le (by simp)) a b
    have hsub : ‖vertToFin1CLM hn a - vertToFin1CLM hn b‖ ≤ ‖a - b‖ := by
      rw [← map_sub]
      exact ((vertToFin1CLM hn).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (opNorm_vertToFin1CLM_le hn))
    exact h.trans ((norm_fderiv_fderiv_radialCutoff_sub_le hr _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hB_1 (by positivity)) hsub (norm_nonneg _)
        (by positivity)))
  have hφ_lip : ∀ a b, |φ a - φ b| ≤ B * r⁻¹ * ‖a - b‖ := fun a b ↦ by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hφ_cd.differentiable (by norm_num) x) (fun x _ ↦ hφ_d1 x) (mem_univ b) (mem_univ a)
  have hψ_lip : ∀ a b, |ψ a - ψ b| ≤ B * r⁻¹ * ‖a - b‖ := fun a b ↦ by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hψ_cd.differentiable (by norm_num) x) (fun x _ ↦ hψ_d1 x) (mem_univ b) (mem_univ a)
  have hφ_d1_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ B * r⁻¹ ^ 2 * ‖a - b‖ := fun a b ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hφ_cd.fderiv_right (by norm_num)).differentiable one_ne_zero x)
      (fun x _ ↦ hφ_d2 x) (mem_univ b) (mem_univ a)
  have hψ_d1_lip : ∀ a b, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ B * r⁻¹ ^ 2 * ‖a - b‖ := fun a b ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hψ_cd.fderiv_right (by norm_num)).differentiable one_ne_zero x)
      (fun x _ ↦ hψ_d2 x) (mem_univ b) (mem_univ a)
  have hrect_eq : rectCutoff hn r = fun w ↦ φ w * ψ w := rfl
  refine ⟨fun w ↦ ?_, fun w ↦ ?_, fun a b ↦ ?_⟩
  · rw [hrect_eq, fderiv_mul_real_eq hφ_cd hψ_cd w]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [hφ_abs w, hψ_abs w, hφ_d1 w, hψ_d1 w, norm_nonneg (fderiv ℝ φ w),
      norm_nonneg (fderiv ℝ ψ w)]
  · rw [hrect_eq, fderiv_fderiv_mul_real_eq hφ_cd hψ_cd w]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]
    have hB_sq : B ≤ B ^ 2 := by nlinarith
    have h1 : |φ w| * ‖fderiv ℝ (fderiv ℝ ψ) w‖ ≤ B ^ 2 * r⁻¹ ^ 2 := by
      have : |φ w| * ‖fderiv ℝ (fderiv ℝ ψ) w‖ ≤ 1 * (B * r⁻¹ ^ 2) :=
        mul_le_mul (hφ_abs w) (hψ_d2 w) (norm_nonneg _) zero_le_one
      nlinarith [sq_nonneg r⁻¹]
    have h2 : |ψ w| * ‖fderiv ℝ (fderiv ℝ φ) w‖ ≤ B ^ 2 * r⁻¹ ^ 2 := by
      have : |ψ w| * ‖fderiv ℝ (fderiv ℝ φ) w‖ ≤ 1 * (B * r⁻¹ ^ 2) :=
        mul_le_mul (hψ_abs w) (hφ_d2 w) (norm_nonneg _) zero_le_one
      nlinarith [sq_nonneg r⁻¹]
    have h3 : ‖fderiv ℝ φ w‖ * ‖fderiv ℝ ψ w‖ ≤ B ^ 2 * r⁻¹ ^ 2 := by
      calc ‖fderiv ℝ φ w‖ * ‖fderiv ℝ ψ w‖
          ≤ (B * r⁻¹) * (B * r⁻¹) :=
            mul_le_mul (hφ_d1 w) (hψ_d1 w) (norm_nonneg _) (by positivity)
        _ = B ^ 2 * r⁻¹ ^ 2 := by ring
    linarith
  · rw [hrect_eq]
    have hB_sq : B ≤ B ^ 2 := by nlinarith
    have hsplit : fderiv ℝ (fderiv ℝ (fun z ↦ φ z * ψ z)) a -
        fderiv ℝ (fderiv ℝ (fun z ↦ φ z * ψ z)) b =
        (φ a • fderiv ℝ (fderiv ℝ ψ) a - φ b • fderiv ℝ (fderiv ℝ ψ) b) +
        ((fderiv ℝ φ a).smulRight (fderiv ℝ ψ a) - (fderiv ℝ φ b).smulRight (fderiv ℝ ψ b)) +
        (ψ a • fderiv ℝ (fderiv ℝ φ) a - ψ b • fderiv ℝ (fderiv ℝ φ) b) +
        ((fderiv ℝ ψ a).smulRight (fderiv ℝ φ a) - (fderiv ℝ ψ b).smulRight (fderiv ℝ φ b)) := by
      rw [fderiv_fderiv_mul_real_eq hφ_cd hψ_cd a, fderiv_fderiv_mul_real_eq hφ_cd hψ_cd b]; abel
    rw [hsplit]
    have hsmul_sub : ∀ (u₁ u₂ : ℝ) (T₁ T₂ : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        ‖u₁ • T₁ - u₂ • T₂‖ ≤ |u₁| * ‖T₁ - T₂‖ + |u₁ - u₂| * ‖T₂‖ := fun u₁ u₂ T₁ T₂ ↦ by
      have hrew : u₁ • T₁ - u₂ • T₂ = u₁ • (T₁ - T₂) + (u₁ - u₂) • T₂ := by
        rw [smul_sub, sub_smul]; abel
      rw [hrew]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsr_sub : ∀ (L₁ L₂ M₁ M₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        ‖L₁.smulRight M₁ - L₂.smulRight M₂‖ ≤ ‖L₁‖ * ‖M₁ - M₂‖ + ‖L₁ - L₂‖ * ‖M₂‖ :=
      fun L₁ L₂ M₁ M₂ ↦ by
        have hrew : L₁.smulRight M₁ - L₂.smulRight M₂ =
            L₁.smulRight (M₁ - M₂) + (L₁ - L₂).smulRight M₂ := by
          ext u v
          simp only [sub_apply, add_apply, ContinuousLinearMap.smulRight_apply, sub_smul, smul_sub]
          abel
        rw [hrew]
        refine (norm_add_le _ _).trans ?_
        rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]
    have hT1 : ‖φ a • fderiv ℝ (fderiv ℝ ψ) a - φ b • fderiv ℝ (fderiv ℝ ψ) b‖ ≤
        2 * B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by
      refine (hsmul_sub _ _ _ _).trans ?_
      have p1 : |φ a| * ‖fderiv ℝ (fderiv ℝ ψ) a - fderiv ℝ (fderiv ℝ ψ) b‖ ≤
          B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by
        calc |φ a| * ‖fderiv ℝ (fderiv ℝ ψ) a - fderiv ℝ (fderiv ℝ ψ) b‖
            ≤ 1 * (B * r⁻¹ ^ 3 * ‖a - b‖) :=
              mul_le_mul (hφ_abs a) (hψ_d2_lip a b) (norm_nonneg _) zero_le_one
          _ ≤ B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by
              have : 0 ≤ r⁻¹ ^ 3 * ‖a - b‖ := by positivity
              nlinarith
      have p2 : |φ a - φ b| * ‖fderiv ℝ (fderiv ℝ ψ) b‖ ≤ B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by
        calc |φ a - φ b| * ‖fderiv ℝ (fderiv ℝ ψ) b‖
            ≤ (B * r⁻¹ * ‖a - b‖) * (B * r⁻¹ ^ 2) :=
              mul_le_mul (hφ_lip a b) (hψ_d2 b) (norm_nonneg _) (by positivity)
          _ = B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by ring
      linarith
    have hT2 : ‖(fderiv ℝ φ a).smulRight (fderiv ℝ ψ a) -
        (fderiv ℝ φ b).smulRight (fderiv ℝ ψ b)‖ ≤ 2 * B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by
      refine (hsr_sub _ _ _ _).trans ?_
      have p1 : ‖fderiv ℝ φ a‖ * ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤
          B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by
        calc ‖fderiv ℝ φ a‖ * ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖
            ≤ (B * r⁻¹) * (B * r⁻¹ ^ 2 * ‖a - b‖) :=
              mul_le_mul (hφ_d1 a) (hψ_d1_lip a b) (norm_nonneg _) (by positivity)
          _ = B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by ring
      have p2 : ‖fderiv ℝ φ a - fderiv ℝ φ b‖ * ‖fderiv ℝ ψ b‖ ≤
          B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by
        calc ‖fderiv ℝ φ a - fderiv ℝ φ b‖ * ‖fderiv ℝ ψ b‖
            ≤ (B * r⁻¹ ^ 2 * ‖a - b‖) * (B * r⁻¹) :=
              mul_le_mul (hφ_d1_lip a b) (hψ_d1 b) (norm_nonneg _) (by positivity)
          _ = B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by ring
      linarith
    have hT3 : ‖ψ a • fderiv ℝ (fderiv ℝ φ) a - ψ b • fderiv ℝ (fderiv ℝ φ) b‖ ≤
        2 * B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by
      refine (hsmul_sub _ _ _ _).trans ?_
      have p1 : |ψ a| * ‖fderiv ℝ (fderiv ℝ φ) a - fderiv ℝ (fderiv ℝ φ) b‖ ≤
          B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by
        calc |ψ a| * ‖fderiv ℝ (fderiv ℝ φ) a - fderiv ℝ (fderiv ℝ φ) b‖
            ≤ 1 * (B * r⁻¹ ^ 3 * ‖a - b‖) :=
              mul_le_mul (hψ_abs a) (hφ_d2_lip a b) (norm_nonneg _) zero_le_one
          _ ≤ B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by
              have : 0 ≤ r⁻¹ ^ 3 * ‖a - b‖ := by positivity
              nlinarith
      have p2 : |ψ a - ψ b| * ‖fderiv ℝ (fderiv ℝ φ) b‖ ≤ B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by
        calc |ψ a - ψ b| * ‖fderiv ℝ (fderiv ℝ φ) b‖
            ≤ (B * r⁻¹ * ‖a - b‖) * (B * r⁻¹ ^ 2) :=
              mul_le_mul (hψ_lip a b) (hφ_d2 b) (norm_nonneg _) (by positivity)
          _ = B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by ring
      linarith
    have hT4 : ‖(fderiv ℝ ψ a).smulRight (fderiv ℝ φ a) -
        (fderiv ℝ ψ b).smulRight (fderiv ℝ φ b)‖ ≤ 2 * B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by
      refine (hsr_sub _ _ _ _).trans ?_
      have p1 : ‖fderiv ℝ ψ a‖ * ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤
          B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by
        calc ‖fderiv ℝ ψ a‖ * ‖fderiv ℝ φ a - fderiv ℝ φ b‖
            ≤ (B * r⁻¹) * (B * r⁻¹ ^ 2 * ‖a - b‖) :=
              mul_le_mul (hψ_d1 a) (hφ_d1_lip a b) (norm_nonneg _) (by positivity)
          _ = B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by ring
      have p2 : ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ * ‖fderiv ℝ φ b‖ ≤
          B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by
        calc ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ * ‖fderiv ℝ φ b‖
            ≤ (B * r⁻¹ ^ 2 * ‖a - b‖) * (B * r⁻¹) :=
              mul_le_mul (hψ_d1_lip a b) (hφ_d1 b) (norm_nonneg _) (by positivity)
          _ = B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by ring
      linarith
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans
      ?_
    linarith

/-- Neumann-flat straightened boundary cutoff $\zeta(x) = \chi^{\mathrm{rect}}_r(\Phi^{-1}(x))$. -/
def straightenedCutoff {δ : ℝ} {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (Φ : StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  rectCutoff hn r (Φ.invFun x)

/-- Unfolding lemma for `straightenedCutoff`. -/
theorem straightenedCutoff_apply {δ : ℝ} {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (Φ : StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    straightenedCutoff hn Φ r x = rectCutoff hn r (Φ.invFun x) := by
  rfl

theorem contDiff_straightenedCutoff {δ : ℝ} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (Φ : StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) (r : ℝ) :
    ContDiff ℝ 2 (straightenedCutoff hn Φ r) :=
  ((contDiff_rectCutoff hn r).of_le (by simp)).comp Φ.contDiff_invFun

theorem straightenedCutoff_nonneg {δ : ℝ} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (Φ : StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ straightenedCutoff hn Φ r x :=
  rectCutoff_nonneg hn r _

theorem straightenedCutoff_le_one {δ : ℝ} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (Φ : StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    straightenedCutoff hn Φ r x ≤ 1 :=
  rectCutoff_le_one hn r _

theorem straightenedCutoff_eq_one_of_norm_inv_le {δ : ℝ} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (hr : 0 < r) (Φ : StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖Φ.invFun x‖ ≤ r / 2) :
    straightenedCutoff hn Φ r x = 1 :=
  rectCutoff_eq_one_of_norm_le hn hr hx

theorem straightenedCutoff_eq_zero_of_sqrt_two_mul_le {δ : ℝ} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (hr : 0 < r) (Φ : StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : Real.sqrt 2 * r ≤ ‖Φ.invFun x‖) :
    straightenedCutoff hn Φ r x = 0 :=
  rectCutoff_eq_zero_of_sqrt_two_mul_le hn hr hx

private lemma fderiv_comp_c2 {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} (hg : ContDiff ℝ 2 g) (hf : ContDiff ℝ 2 f) (x : E) :
    fderiv ℝ (fun y ↦ g (f y)) x = (fderiv ℝ g (f x)).comp (fderiv ℝ f x) :=
  ((hg.differentiable (by norm_num) (f x)).hasFDerivAt.comp x
    (hf.differentiable (by norm_num) x).hasFDerivAt).fderiv

private lemma fderiv_fderiv_comp_c2_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} (hg : ContDiff ℝ 2 g) (hf : ContDiff ℝ 2 f) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ g (f y))) x u v =
      fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) +
        fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x u v) := by
  have hfeq : fderiv ℝ (fun y ↦ g (f y)) = fun y ↦ (fderiv ℝ g (f y)).comp (fderiv ℝ f y) :=
    funext fun y ↦ fderiv_comp_c2 hg hf y
  rw [hfeq]
  have hdg : HasFDerivAt (fun y ↦ fderiv ℝ g (f y))
      ((fderiv ℝ (fderiv ℝ g) (f x)).comp (fderiv ℝ f x)) x :=
    (((hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
      (f x)).hasFDerivAt).comp x (hf.differentiable (by norm_num) x).hasFDerivAt
  have hdf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero x)
      |>.hasFDerivAt
  have hcomp := (ContinuousLinearMap.compL ℝ E F G).hasFDerivAt_of_bilinear hdg hdf
  change ((fderiv ℝ (fun y ↦
    (ContinuousLinearMap.compL ℝ E F G) (fderiv ℝ g (f y)) (fderiv ℝ f y)) x) u) v = _
  rw [hcomp.fderiv]
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
  abel

/-- Uniform $C^{2,\delta}$ derivative bounds for `straightenedCutoff hn Φ r`. -/
theorem straightenedCutoff_c2_bounds {δ : ℝ} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv)
    (Φ : StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) :
    let B := max (radialBumpConst (n - 1)) (radialBumpConst 1)
    let C := 64 * B ^ 2 * r⁻¹ ^ 3 * (1 + K₂_inv + K_δ_inv)
    (∀ x, ‖fderiv ℝ (straightenedCutoff hn Φ r) x‖ ≤ C) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ (straightenedCutoff hn Φ r)) x‖ ≤ C) ∧
    (∀ a b, ‖fderiv ℝ (fderiv ℝ (straightenedCutoff hn Φ r)) a -
        fderiv ℝ (fderiv ℝ (straightenedCutoff hn Φ r)) b‖ ≤ C * ‖a - b‖ ^ δ) := by
  intro B C
  have hB1 : 1 ≤ B := (one_le_radialBumpConst 1).trans (le_max_right _ _)
  have hr_inv_ge : 1 ≤ r⁻¹ := one_le_inv₀ hr |>.mpr hr₁
  have hr_inv_sq : r⁻¹ ≤ r⁻¹ ^ 2 := by nlinarith
  have hr_inv_cu : r⁻¹ ^ 2 ≤ r⁻¹ ^ 3 := by nlinarith
  obtain ⟨hg1, hg2, hg2_lip⟩ := rectCutoff_deriv_bounds hn hr
  have hg_cd : ContDiff ℝ 2 (rectCutoff hn r) := (contDiff_rectCutoff hn r).of_le (by simp)
  have hf_cd : ContDiff ℝ 2 Φ.invFun := Φ.contDiff_invFun
  have hD1 : ∀ x, ‖fderiv ℝ (straightenedCutoff hn Φ r) x‖ ≤ 4 * B * r⁻¹ := fun x ↦ by
    change ‖fderiv ℝ (fun y ↦ rectCutoff hn r (Φ.invFun y)) x‖ ≤ _
    rw [fderiv_comp_c2 hg_cd hf_cd x]
    calc ‖(fderiv ℝ (rectCutoff hn r) (Φ.invFun x)).comp (fderiv ℝ Φ.invFun x)‖
        ≤ ‖fderiv ℝ (rectCutoff hn r) (Φ.invFun x)‖ * ‖fderiv ℝ Φ.invFun x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 * B * r⁻¹) * 2 :=
          mul_le_mul (hg1 _) (Φ.norm_fderiv_invFun x) (norm_nonneg _) (by positivity)
      _ = 4 * B * r⁻¹ := by ring
  have hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ (straightenedCutoff hn Φ r)) x‖ ≤
      16 * B ^ 2 * r⁻¹ ^ 2 + 2 * B * r⁻¹ * K₂_inv := fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖fderiv ℝ (fderiv ℝ (fun y ↦ rectCutoff hn r (Φ.invFun y))) x u v‖ ≤ _
    rw [fderiv_fderiv_comp_c2_apply hg_cd hf_cd x u v]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖fderiv ℝ (fderiv ℝ (rectCutoff hn r)) (Φ.invFun x)
        (fderiv ℝ Φ.invFun x u) (fderiv ℝ Φ.invFun x v)‖ ≤
        16 * B ^ 2 * r⁻¹ ^ 2 * ‖u‖ * ‖v‖ := by
      have hu : ‖fderiv ℝ Φ.invFun x u‖ ≤ 2 * ‖u‖ :=
        ((fderiv ℝ Φ.invFun x).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (Φ.norm_fderiv_invFun x) (norm_nonneg u))
      have hv : ‖fderiv ℝ Φ.invFun x v‖ ≤ 2 * ‖v‖ :=
        ((fderiv ℝ Φ.invFun x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (Φ.norm_fderiv_invFun x) (norm_nonneg v))
      calc ‖fderiv ℝ (fderiv ℝ (rectCutoff hn r)) (Φ.invFun x)
            (fderiv ℝ Φ.invFun x u) (fderiv ℝ Φ.invFun x v)‖
          ≤ ‖fderiv ℝ (fderiv ℝ (rectCutoff hn r)) (Φ.invFun x)‖ *
              ‖fderiv ℝ Φ.invFun x u‖ * ‖fderiv ℝ Φ.invFun x v‖ := by
            exact ((fderiv ℝ (fderiv ℝ (rectCutoff hn r)) (Φ.invFun x)
              (fderiv ℝ Φ.invFun x u)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right
                ((fderiv ℝ (fderiv ℝ (rectCutoff hn r)) (Φ.invFun x)).le_opNorm _)
                (norm_nonneg _))
        _ ≤ (4 * B ^ 2 * r⁻¹ ^ 2) * (2 * ‖u‖) * (2 * ‖v‖) :=
            mul_le_mul (mul_le_mul (hg2 _) hu (norm_nonneg _) (by positivity)) hv
              (norm_nonneg _) (by positivity)
        _ = 16 * B ^ 2 * r⁻¹ ^ 2 * ‖u‖ * ‖v‖ := by ring
    have h2 : ‖fderiv ℝ (rectCutoff hn r) (Φ.invFun x) (fderiv ℝ (fderiv ℝ Φ.invFun) x u v)‖ ≤
        2 * B * r⁻¹ * K₂_inv * ‖u‖ * ‖v‖ := by
      calc ‖fderiv ℝ (rectCutoff hn r) (Φ.invFun x) (fderiv ℝ (fderiv ℝ Φ.invFun) x u v)‖
          ≤ ‖fderiv ℝ (rectCutoff hn r) (Φ.invFun x)‖ *
              ‖fderiv ℝ (fderiv ℝ Φ.invFun) x u v‖ :=
            (fderiv ℝ (rectCutoff hn r) (Φ.invFun x)).le_opNorm _
        _ ≤ (2 * B * r⁻¹) * (K₂_inv * ‖u‖ * ‖v‖) := by
            refine mul_le_mul (hg1 _) ?_ (norm_nonneg _) (by positivity)
            exact ((fderiv ℝ (fderiv ℝ Φ.invFun) x u).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right
                (((fderiv ℝ (fderiv ℝ Φ.invFun) x).le_opNorm u).trans
                  (mul_le_mul_of_nonneg_right (Φ.norm_fderiv2_invFun x) (norm_nonneg u)))
                (norm_nonneg v))
        _ = 2 * B * r⁻¹ * K₂_inv * ‖u‖ * ‖v‖ := by ring
    nlinarith
  have hD2_le_C : ∀ x, ‖fderiv ℝ (fderiv ℝ (straightenedCutoff hn Φ r)) x‖ ≤ C / 2 := fun x ↦ by
    have h := hD2 x
    have hB_sq : B ≤ B ^ 2 := by nlinarith
    have hr1 : r⁻¹ ≤ r⁻¹ ^ 3 := hr_inv_sq.trans hr_inv_cu
    have hr2 : r⁻¹ ^ 2 ≤ r⁻¹ ^ 3 := hr_inv_cu
    have h1 : 16 * B ^ 2 * r⁻¹ ^ 2 ≤ 32 * B ^ 2 * r⁻¹ ^ 3 := by nlinarith
    have h2 : 2 * B * r⁻¹ * K₂_inv ≤ 32 * B ^ 2 * r⁻¹ ^ 3 * K₂_inv := by
      have : 2 * B * r⁻¹ ≤ 32 * B ^ 2 * r⁻¹ ^ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hK₂i
    have h3 : 0 ≤ 32 * B ^ 2 * r⁻¹ ^ 3 * K_δ_inv := by positivity
    dsimp only [C]
    linarith
  have hD1_le_C : ∀ x, ‖fderiv ℝ (straightenedCutoff hn Φ r) x‖ ≤ C := fun x ↦ by
    have h := hD1 x
    have hB_sq : B ≤ B ^ 2 := by nlinarith
    have hr1 : r⁻¹ ≤ r⁻¹ ^ 3 := hr_inv_sq.trans hr_inv_cu
    have hnn : 0 ≤ 64 * B ^ 2 * r⁻¹ ^ 3 * (K₂_inv + K_δ_inv) := by positivity
    dsimp only [C]
    nlinarith
  refine ⟨hD1_le_C, fun x ↦ (hD2_le_C x).trans (half_le_self (by dsimp only [C]; positivity)),
    fun a b ↦ ?_⟩
  rcases le_or_gt 1 ‖a - b‖ with hge | hlt
  · have hpow : 1 ≤ ‖a - b‖ ^ δ := Real.one_le_rpow hge hδ₀.le
    calc ‖fderiv ℝ (fderiv ℝ (straightenedCutoff hn Φ r)) a -
          fderiv ℝ (fderiv ℝ (straightenedCutoff hn Φ r)) b‖
        ≤ ‖fderiv ℝ (fderiv ℝ (straightenedCutoff hn Φ r)) a‖ +
          ‖fderiv ℝ (fderiv ℝ (straightenedCutoff hn Φ r)) b‖ := norm_sub_le _ _
      _ ≤ C / 2 + C / 2 := add_le_add (hD2_le_C a) (hD2_le_C b)
      _ = C * 1 := by ring
      _ ≤ C * ‖a - b‖ ^ δ := mul_le_mul_of_nonneg_left hpow (by dsimp only [C]; positivity)
  · have hab_le : ‖a - b‖ ≤ ‖a - b‖ ^ δ := by
      rcases eq_or_lt_of_le (norm_nonneg (a - b)) with h0 | hpos
      · rw [← h0, Real.zero_rpow hδ₀.ne']
      · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hlt.le hδ₁
    have hDf_lip : ‖fderiv ℝ Φ.invFun a - fderiv ℝ Φ.invFun b‖ ≤ K₂_inv * ‖a - b‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ (hf_cd.fderiv_right (by norm_num)).differentiable one_ne_zero x)
        (fun x _ ↦ Φ.norm_fderiv2_invFun x) (mem_univ b) (mem_univ a)
    have hg1_lip : ‖fderiv ℝ (rectCutoff hn r) (Φ.invFun a) -
        fderiv ℝ (rectCutoff hn r) (Φ.invFun b)‖ ≤ 8 * B ^ 2 * r⁻¹ ^ 2 * ‖a - b‖ := by
      have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ (hg_cd.fderiv_right (by norm_num)).differentiable one_ne_zero x)
        (fun x _ ↦ hg2 x) (mem_univ (Φ.invFun b)) (mem_univ (Φ.invFun a))
      calc ‖fderiv ℝ (rectCutoff hn r) (Φ.invFun a) -
            fderiv ℝ (rectCutoff hn r) (Φ.invFun b)‖
          ≤ 4 * B ^ 2 * r⁻¹ ^ 2 * ‖Φ.invFun a - Φ.invFun b‖ := hmv
        _ ≤ 4 * B ^ 2 * r⁻¹ ^ 2 * (2 * ‖a - b‖) :=
            mul_le_mul_of_nonneg_left (Φ.lip_invFun a b) (by positivity)
        _ = 8 * B ^ 2 * r⁻¹ ^ 2 * ‖a - b‖ := by ring
    refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [C]; positivity) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [C]; positivity) fun v ↦ ?_
    let Da := fderiv ℝ Φ.invFun a
    let Db := fderiv ℝ Φ.invFun b
    let Ha := fderiv ℝ (fderiv ℝ (rectCutoff hn r)) (Φ.invFun a)
    let Hb := fderiv ℝ (fderiv ℝ (rectCutoff hn r)) (Φ.invFun b)
    let Ga := fderiv ℝ (rectCutoff hn r) (Φ.invFun a)
    let Gb := fderiv ℝ (rectCutoff hn r) (Φ.invFun b)
    let Ka := fderiv ℝ (fderiv ℝ Φ.invFun) a
    let Kb := fderiv ℝ (fderiv ℝ Φ.invFun) b
    have hsplit : (fderiv ℝ (fderiv ℝ (straightenedCutoff hn Φ r)) a -
        fderiv ℝ (fderiv ℝ (straightenedCutoff hn Φ r)) b) u v =
        ((Ha - Hb) (Da u) (Da v) + Hb ((Da - Db) u) (Da v) + Hb (Db u) ((Da - Db) v)) +
        ((Ga - Gb) (Ka u v) + Gb ((Ka - Kb) u v)) := by
      simp only [sub_apply]
      change fderiv ℝ (fderiv ℝ (fun y ↦ rectCutoff hn r (Φ.invFun y))) a u v -
          fderiv ℝ (fderiv ℝ (fun y ↦ rectCutoff hn r (Φ.invFun y))) b u v = _
      rw [fderiv_fderiv_comp_c2_apply hg_cd hf_cd a u v,
        fderiv_fderiv_comp_c2_apply hg_cd hf_cd b u v]
      simp only [Ha, Hb, Da, Db, Ga, Gb, Ka, Kb, sub_apply, map_sub]
      ring
    rw [hsplit]
    have hDa_u : ‖Da u‖ ≤ 2 * ‖u‖ :=
      (Da.le_opNorm u).trans (mul_le_mul_of_nonneg_right (Φ.norm_fderiv_invFun a) (norm_nonneg u))
    have hDa_v : ‖Da v‖ ≤ 2 * ‖v‖ :=
      (Da.le_opNorm v).trans (mul_le_mul_of_nonneg_right (Φ.norm_fderiv_invFun a) (norm_nonneg v))
    have hDb_u : ‖Db u‖ ≤ 2 * ‖u‖ :=
      (Db.le_opNorm u).trans (mul_le_mul_of_nonneg_right (Φ.norm_fderiv_invFun b) (norm_nonneg u))
    have hDab_u : ‖(Da - Db) u‖ ≤ K₂_inv * ‖a - b‖ * ‖u‖ :=
      ((Da - Db).le_opNorm u).trans (mul_le_mul_of_nonneg_right hDf_lip (norm_nonneg u))
    have hDab_v : ‖(Da - Db) v‖ ≤ K₂_inv * ‖a - b‖ * ‖v‖ :=
      ((Da - Db).le_opNorm v).trans (mul_le_mul_of_nonneg_right hDf_lip (norm_nonneg v))
    have hHa_Hb : ‖Ha - Hb‖ ≤ 16 * B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by
      calc ‖Ha - Hb‖ ≤ 8 * B ^ 2 * r⁻¹ ^ 3 * ‖Φ.invFun a - Φ.invFun b‖ := hg2_lip _ _
        _ ≤ 8 * B ^ 2 * r⁻¹ ^ 3 * (2 * ‖a - b‖) :=
            mul_le_mul_of_nonneg_left (Φ.lip_invFun a b) (by positivity)
        _ = 16 * B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ := by ring
    have hb1 : ‖(Ha - Hb) (Da u) (Da v)‖ ≤ 64 * B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ * ‖u‖ * ‖v‖ := by
      calc ‖(Ha - Hb) (Da u) (Da v)‖
          ≤ ‖Ha - Hb‖ * ‖Da u‖ * ‖Da v‖ :=
            (((Ha - Hb) (Da u)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right ((Ha - Hb).le_opNorm _) (norm_nonneg _))
        _ ≤ (16 * B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖) * (2 * ‖u‖) * (2 * ‖v‖) :=
            mul_le_mul (mul_le_mul hHa_Hb hDa_u (norm_nonneg _) (by positivity)) hDa_v
              (norm_nonneg _) (by positivity)
        _ = 64 * B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ * ‖u‖ * ‖v‖ := by ring
    have hb2 : ‖Hb ((Da - Db) u) (Da v)‖ ≤
        8 * B ^ 2 * r⁻¹ ^ 2 * K₂_inv * ‖a - b‖ * ‖u‖ * ‖v‖ := by
      calc ‖Hb ((Da - Db) u) (Da v)‖
          ≤ ‖Hb‖ * ‖(Da - Db) u‖ * ‖Da v‖ :=
            ((Hb ((Da - Db) u)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (Hb.le_opNorm _) (norm_nonneg _))
        _ ≤ (4 * B ^ 2 * r⁻¹ ^ 2) * (K₂_inv * ‖a - b‖ * ‖u‖) * (2 * ‖v‖) :=
            mul_le_mul (mul_le_mul (hg2 _) hDab_u (norm_nonneg _) (by positivity)) hDa_v
              (norm_nonneg _) (by positivity)
        _ = 8 * B ^ 2 * r⁻¹ ^ 2 * K₂_inv * ‖a - b‖ * ‖u‖ * ‖v‖ := by ring
    have hb3 : ‖Hb (Db u) ((Da - Db) v)‖ ≤
        8 * B ^ 2 * r⁻¹ ^ 2 * K₂_inv * ‖a - b‖ * ‖u‖ * ‖v‖ := by
      calc ‖Hb (Db u) ((Da - Db) v)‖
          ≤ ‖Hb‖ * ‖Db u‖ * ‖(Da - Db) v‖ :=
            ((Hb (Db u)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (Hb.le_opNorm _) (norm_nonneg _))
        _ ≤ (4 * B ^ 2 * r⁻¹ ^ 2) * (2 * ‖u‖) * (K₂_inv * ‖a - b‖ * ‖v‖) :=
            mul_le_mul (mul_le_mul (hg2 _) hDb_u (norm_nonneg _) (by positivity)) hDab_v
              (norm_nonneg _) (by positivity)
        _ = 8 * B ^ 2 * r⁻¹ ^ 2 * K₂_inv * ‖a - b‖ * ‖u‖ * ‖v‖ := by ring
    have hb4 : ‖(Ga - Gb) (Ka u v)‖ ≤ 8 * B ^ 2 * r⁻¹ ^ 2 * K₂_inv * ‖a - b‖ * ‖u‖ * ‖v‖ := by
      have hKa : ‖Ka u v‖ ≤ K₂_inv * ‖u‖ * ‖v‖ :=
        ((Ka u).le_opNorm v).trans (mul_le_mul_of_nonneg_right
          ((Ka.le_opNorm u).trans (mul_le_mul_of_nonneg_right (Φ.norm_fderiv2_invFun a)
            (norm_nonneg u))) (norm_nonneg v))
      calc ‖(Ga - Gb) (Ka u v)‖
          ≤ ‖Ga - Gb‖ * ‖Ka u v‖ := (Ga - Gb).le_opNorm _
        _ ≤ (8 * B ^ 2 * r⁻¹ ^ 2 * ‖a - b‖) * (K₂_inv * ‖u‖ * ‖v‖) :=
            mul_le_mul hg1_lip hKa (norm_nonneg _) (by positivity)
        _ = 8 * B ^ 2 * r⁻¹ ^ 2 * K₂_inv * ‖a - b‖ * ‖u‖ * ‖v‖ := by ring
    have hb5 : ‖Gb ((Ka - Kb) u v)‖ ≤ 2 * B * r⁻¹ * K_δ_inv * ‖a - b‖ ^ δ * ‖u‖ * ‖v‖ := by
      have hKab : ‖(Ka - Kb) u v‖ ≤ K_δ_inv * ‖a - b‖ ^ δ * ‖u‖ * ‖v‖ :=
        (((Ka - Kb) u).le_opNorm v).trans (mul_le_mul_of_nonneg_right
          (((Ka - Kb).le_opNorm u).trans (mul_le_mul_of_nonneg_right (Φ.hold_fderiv2_invFun a b)
            (norm_nonneg u))) (norm_nonneg v))
      calc ‖Gb ((Ka - Kb) u v)‖
          ≤ ‖Gb‖ * ‖(Ka - Kb) u v‖ := Gb.le_opNorm _
        _ ≤ (2 * B * r⁻¹) * (K_δ_inv * ‖a - b‖ ^ δ * ‖u‖ * ‖v‖) :=
            mul_le_mul (hg1 _) hKab (norm_nonneg _) (by positivity)
        _ = 2 * B * r⁻¹ * K_δ_inv * ‖a - b‖ ^ δ * ‖u‖ * ‖v‖ := by ring
    have hB_sq : B ≤ B ^ 2 := by
      have h0 : 0 ≤ B := zero_le_one.trans hB1
      simpa [sq] using mul_le_mul_of_nonneg_right hB1 h0
    have hr1 : r⁻¹ ≤ r⁻¹ ^ 3 := hr_inv_sq.trans hr_inv_cu
    have hnn_ab : 0 ≤ ‖a - b‖ ^ δ := Real.rpow_nonneg (norm_nonneg _) _
    have hp1 : 64 * B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ ≤ 64 * B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ ^ δ :=
      mul_le_mul_of_nonneg_left hab_le (by positivity)
    have h24_le : 24 * B ^ 2 * r⁻¹ ^ 2 ≤ 64 * B ^ 2 * r⁻¹ ^ 3 :=
      mul_le_mul (by
        have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
        exact mul_le_mul_of_nonneg_right (by norm_num) hB2)
        hr_inv_cu (by positivity) (by positivity)
    have hp2 : 24 * B ^ 2 * r⁻¹ ^ 2 * K₂_inv * ‖a - b‖ ≤
        64 * B ^ 2 * r⁻¹ ^ 3 * K₂_inv * ‖a - b‖ ^ δ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h24_le hK₂i) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hab_le (by positivity))
    have h2_le : 2 * B * r⁻¹ ≤ 64 * B ^ 2 * r⁻¹ ^ 3 :=
      mul_le_mul
        (mul_le_mul (by norm_num) hB_sq (zero_le_one.trans hB1) (by norm_num))
        hr1 (inv_nonneg.mpr hr.le) (by positivity)
    have hp3 : 2 * B * r⁻¹ * K_δ_inv * ‖a - b‖ ^ δ ≤
        64 * B ^ 2 * r⁻¹ ^ 3 * K_δ_inv * ‖a - b‖ ^ δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le hKδi) hnn_ab
    have hsum_coeff : 64 * B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ +
        24 * B ^ 2 * r⁻¹ ^ 2 * K₂_inv * ‖a - b‖ +
        2 * B * r⁻¹ * K_δ_inv * ‖a - b‖ ^ δ ≤ C * ‖a - b‖ ^ δ := by
      have h123 := add_le_add (add_le_add hp1 hp2) hp3
      refine h123.trans_eq ?_
      dsimp only [C]; ring
    calc ‖((Ha - Hb) (Da u) (Da v) + Hb ((Da - Db) u) (Da v) + Hb (Db u) ((Da - Db) v)) +
            ((Ga - Gb) (Ka u v) + Gb ((Ka - Kb) u v))‖
        ≤ (‖(Ha - Hb) (Da u) (Da v)‖ + ‖Hb ((Da - Db) u) (Da v)‖ +
            ‖Hb (Db u) ((Da - Db) v)‖) +
          (‖(Ga - Gb) (Ka u v)‖ + ‖Gb ((Ka - Kb) u v)‖) :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
            (norm_add_le _ _))
      _ ≤ (64 * B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ * ‖u‖ * ‖v‖ +
            8 * B ^ 2 * r⁻¹ ^ 2 * K₂_inv * ‖a - b‖ * ‖u‖ * ‖v‖ +
            8 * B ^ 2 * r⁻¹ ^ 2 * K₂_inv * ‖a - b‖ * ‖u‖ * ‖v‖) +
          (8 * B ^ 2 * r⁻¹ ^ 2 * K₂_inv * ‖a - b‖ * ‖u‖ * ‖v‖ +
            2 * B * r⁻¹ * K_δ_inv * ‖a - b‖ ^ δ * ‖u‖ * ‖v‖) :=
          add_le_add (add_le_add (add_le_add hb1 hb2) hb3) (add_le_add hb4 hb5)
      _ = (64 * B ^ 2 * r⁻¹ ^ 3 * ‖a - b‖ +
            24 * B ^ 2 * r⁻¹ ^ 2 * K₂_inv * ‖a - b‖ +
            2 * B * r⁻¹ * K_δ_inv * ‖a - b‖ ^ δ) * (‖u‖ * ‖v‖) := by ring
      _ ≤ (C * ‖a - b‖ ^ δ) * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_right hsum_coeff (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      _ = C * ‖a - b‖ ^ δ * ‖u‖ * ‖v‖ := by ring

/-- Homogeneous Neumann boundary condition for `straightenedCutoff hn Φ r` on $\partial\Omega$. -/
theorem straightenedCutoff_neumann {δ : ℝ} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (hr : 0 < r) (h2r : 2 * r ≤ ρ₁)
    (Φ : StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D.boundarySet) :
    ⟪gradient (straightenedCutoff hn Φ r) x, D.outwardNormal x⟫_ℝ = 0 := by
  have hζ_cd : ContDiff ℝ 2 (straightenedCutoff hn Φ r) := contDiff_straightenedCutoff hn Φ r
  by_cases hlt : ‖Φ.invFun x‖ < 2 * r
  · set w := Φ.invFun x
    have hw_lt : ‖w‖ < ρ₁ := lt_of_lt_of_le hlt h2r
    have hΦw : Φ.toFun w = x := Φ.right_inv x
    have hw0 : verticalCoord w = 0 :=
      (Φ.mem_boundary_iff w hw_lt).mp (by rwa [hΦw])
    have hdiff : DifferentiableAt ℝ (straightenedCutoff hn Φ r) (Φ.toFun w) :=
      hζ_cd.differentiable (by norm_num) _
    rw [← hΦw, Φ.neumann_iff hn w hw_lt hw0 _ hdiff]
    have hcomp : straightenedCutoff hn Φ r ∘ Φ.toFun = rectCutoff hn r :=
      funext fun u ↦ by simp [straightenedCutoff, Φ.left_inv]
    rw [hcomp]
    exact fderiv_rectCutoff_verticalBasisVec_eq_zero hn hr hw0
  · push Not at hlt
    have hsq2 : Real.sqrt 2 * r < 2 * r := by
      have : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | Real.sqrt 2 * r < ‖Φ.invFun y‖} :=
      isOpen_lt continuous_const (Φ.contDiff_invFun.continuous.norm)
    have hmem : x ∈ {y : EuclideanSpace ℝ (Fin n) | Real.sqrt 2 * r < ‖Φ.invFun y‖} :=
      lt_of_lt_of_le hsq2 hlt
    have hev : straightenedCutoff hn Φ r =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hmem] with y hy
      exact rectCutoff_eq_zero_of_sqrt_two_mul_le hn hr (le_of_lt hy)
    rw [inner_gradient_eq_fderiv, hev.fderiv_eq]
    simp only [fderiv_zero, Pi.zero_apply, zero_apply]

end StraightenedCutoff

end TauCeti.PDE
