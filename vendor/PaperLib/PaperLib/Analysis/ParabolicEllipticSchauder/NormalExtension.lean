module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Regularized Normal Extension for $C^{2,\theta}$ Boundary Straightening

This module constructs and analyzes the Stein--Lieberman--LSU regularized normal extension
$H(g)(z', t) = t \int_{\mathbb{R}^m} \rho_0(w)\, g(z' - t w)\, dw$ associated with a fixed
normalized smooth mollifier $\rho_0 \in C_c^\infty(\overline{B(0, 1)})$.

Using integration by parts in the mollifier variable $w$, both the tangential and normal first
derivatives of $H(g)$ admit global smooth-kernel representations valid everywhere on
$\mathbb{R}^m \times \mathbb{R}$ including $t = 0$. Differentiating under the integral sign yields
global $C^2$ regularity and uniform $C^1$, $C^2$, and $C^{2,\theta}$ estimates in terms of the
$C^0$, $C^1$, and $C^{1,\theta}$ bounds of $g$, together with $H(g)(z', 0) = 0$ and
$DH(g)(z', 0)(\eta, s) = s \cdot g(z')$.

## Main declarations

* `TauCeti.PDE.stdMollifier`: fixed normalized smooth bump supported in $\overline{B(0, 1)}$.
* `TauCeti.PDE.normalKernelIntegral`: kernel-weighted scaling integral
  $\Phi_K(g)(z', t) = \int K(w)\, g(z' - t w)\, dw$.
* `TauCeti.PDE.normalExtensionMap`: regularized normal extension
  $H(g)(z', t) = t \int \rho_0(w)\, g(z' - t w)\, dw$.
* `TauCeti.PDE.fderiv_normalExtensionMap_eq`, `TauCeti.PDE.fderiv_normalExtensionMap_zero`,
  `TauCeti.PDE.contDiff_two_normalExtensionMap`: exact first jet, boundary derivative, and
  global $C^2$ regularity.
* `TauCeti.PDE.norm_fderiv_normalExtensionMap_le`,
  `TauCeti.PDE.norm_fderiv_fderiv_normalExtensionMap_le`,
  `TauCeti.PDE.norm_fderiv_fderiv_normalExtensionMap_sub_le`: uniform $C^1$, $C^2$, and
  $C^{2,\theta}$ bounds.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace TauCeti.PDE

variable {m : ℕ}

/-- Fixed normalized smooth bump on $\mathbb{R}^m$ supported in $\overline{B(0, 1)}$ with
unit Lebesgue integral. -/
def stdMollifierBump (m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Normalized smooth mollifier $\rho_0 \in C_c^\infty(\mathbb{R}^m)$ supported in
$\overline{B(0, 1)}$ with $\rho_0 \ge 0$ and $\int \rho_0 = 1$. -/
def stdMollifier (m : ℕ) : EuclideanSpace ℝ (Fin m) → ℝ :=
  (stdMollifierBump m).normed volume

theorem contDiff_stdMollifier (m : ℕ) : ContDiff ℝ ∞ (stdMollifier m) :=
  (stdMollifierBump m).contDiff_normed

theorem hasCompactSupport_stdMollifier (m : ℕ) : HasCompactSupport (stdMollifier m) :=
  (stdMollifierBump m).hasCompactSupport_normed

theorem tsupport_stdMollifier_subset (m : ℕ) :
    tsupport (stdMollifier m) ⊆ closedBall 0 1 := by
  rw [stdMollifier, (stdMollifierBump m).tsupport_normed_eq]
  exact subset_rfl

theorem integral_stdMollifier (m : ℕ) : ∫ w, stdMollifier m w = 1 :=
  (stdMollifierBump m).integral_normed

theorem stdMollifier_nonneg (m : ℕ) (w : EuclideanSpace ℝ (Fin m)) : 0 ≤ stdMollifier m w :=
  (stdMollifierBump m).nonneg_normed w

/-- Kernel-weighted scaling integral $\Phi_K(g)(z', t) = \int K(w)\, g(z' - t w)\, dw$. -/
def normalKernelIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → F)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) : F :=
  ∫ w, K w • g (p.1 - p.2 • w)

/-- Linear evaluation map `(η, s) ↦ η - s • w` used in differentiating `normalKernelIntegral`. -/
def evalSubCLM (w : EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ -
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).smulRight w

@[simp] theorem evalSubCLM_apply (w : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m) × ℝ) :
    evalSubCLM w v = v.1 - v.2 • w := by
  simp [evalSubCLM]

theorem norm_evalSubCLM_le (w : EuclideanSpace ℝ (Fin m)) :
    ‖evalSubCLM w‖ ≤ 1 + ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [evalSubCLM_apply]
  calc ‖v.1 - v.2 • w‖ ≤ ‖v.1‖ + ‖v.2 • w‖ := norm_sub_le _ _
    _ = ‖v.1‖ + ‖v.2‖ * ‖w‖ := by rw [norm_smul]
    _ ≤ ‖v‖ + ‖v‖ * ‖w‖ := add_le_add (norm_fst_le v)
        (mul_le_mul_of_nonneg_right (norm_snd_le v) (norm_nonneg w))
    _ = (1 + ‖w‖) * ‖v‖ := by ring

private lemma continuous_evalSubCLM (m : ℕ) : Continuous (evalSubCLM (m := m)) := by
  let E := EuclideanSpace ℝ (Fin m)
  have h : (evalSubCLM (m := m)) = fun w ↦
      ContinuousLinearMap.fst ℝ E ℝ -
        ContinuousLinearMap.smulRightL ℝ (E × ℝ) E (ContinuousLinearMap.snd ℝ E ℝ) w :=
    funext fun _ ↦ rfl
  rw [h]
  exact continuous_const.sub
    (ContinuousLinearMap.smulRightL ℝ (E × ℝ) E (ContinuousLinearMap.snd ℝ E ℝ)).continuous

/-- Explicit Fréchet derivative of `normalKernelIntegral K g` at `p = (z', t)`, as a Bochner
integral of continuous linear maps. -/
def normalKernelIntegralDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin m) → F)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] F :=
  ∫ w, K w • (fderiv ℝ g (p.1 - p.2 • w)).comp (evalSubCLM w)

/-- Pointwise bound on `normalKernelIntegral K g`. -/
theorem norm_normalKernelIntegral_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_cont : Continuous K) (hK_cs : HasCompactSupport K)
    {g : EuclideanSpace ℝ (Fin m) → F} {M₀ : ℝ} (hg : ∀ x, ‖g x‖ ≤ M₀)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    ‖normalKernelIntegral K g p‖ ≤ (∫ w, |K w|) * M₀ := by
  have hint : Integrable (fun w ↦ |K w| * M₀) :=
    (hK_cont.abs.integrable_of_hasCompactSupport hK_cs.abs).mul_const M₀
  calc ‖normalKernelIntegral K g p‖
      ≤ ∫ w, |K w| * M₀ := by
        refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun w ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)
    _ = (∫ w, |K w|) * M₀ := integral_mul_const M₀ _

private lemma integrable_kernel_smul_g {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_cont : Continuous K) (hK_cs : HasCompactSupport K)
    {g : EuclideanSpace ℝ (Fin m) → F} (hg : Continuous g)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    Integrable (fun w ↦ K w • g (p.1 - p.2 • w)) := by
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦ K w • g (p.1 - p.2 • w)) := by
    fun_prop
  exact hcont.integrable_of_hasCompactSupport hK_cs.smul_right

private lemma integrable_kernel_deriv_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_cont : Continuous K) (hK_cs : HasCompactSupport K)
    {g : EuclideanSpace ℝ (Fin m) → F} (hg : ContDiff ℝ 1 g)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    Integrable (fun w ↦ K w • (fderiv ℝ g (p.1 - p.2 • w)).comp (evalSubCLM w)) := by
  have hcont_fd : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦ fderiv ℝ g (p.1 - p.2 • w)) :=
    (hg.continuous_fderiv one_ne_zero).comp (by fun_prop)
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦
      K w • (fderiv ℝ g (p.1 - p.2 • w)).comp (evalSubCLM w)) :=
    hK_cont.smul (hcont_fd.clm_comp (continuous_evalSubCLM m))
  exact hcont.integrable_of_hasCompactSupport hK_cs.smul_right

/-- Differentiation under the integral sign for `normalKernelIntegral K g`. -/
theorem hasFDerivAt_normalKernelIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_cont : Continuous K) (hK_cs : HasCompactSupport K)
    (hK_supp : tsupport K ⊆ closedBall 0 1)
    {g : EuclideanSpace ℝ (Fin m) → F} (hg : ContDiff ℝ 1 g)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    HasFDerivAt (normalKernelIntegral K g) (normalKernelIntegralDeriv K g p) p := by
  let E := EuclideanSpace ℝ (Fin m)
  let F_int : (E × ℝ) → E → F := fun q w ↦ K w • g (q.1 - q.2 • w)
  let F'_int : (E × ℝ) → E → ((E × ℝ) →L[ℝ] F) := fun q w ↦
    K w • (fderiv ℝ g (q.1 - q.2 • w)).comp (evalSubCLM w)
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have h_img_cont : Continuous (fun t : (E × ℝ) × E ↦ ‖fderiv ℝ g (t.1.1 - t.1.2 • t.2)‖) :=
    ((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).norm
  have h_prod_cpt : IsCompact (closedBall p 1 ×ˢ closedBall (0 : E) 1) :=
    (isCompact_closedBall p 1).prod (isCompact_closedBall (0 : E) 1)
  obtain ⟨B, hB⟩ := (h_prod_cpt.image h_img_cont).bddAbove
  set M_loc : ℝ := max B 0
  have hM_loc : 0 ≤ M_loc := le_max_right _ _
  have h_fderiv_loc : ∀ q ∈ ball p 1, ∀ w,
      HasFDerivAt (fun x ↦ F_int x w) (F'_int q w) q := by
    intro q _ w
    have hlin : HasFDerivAt (fun x : E × ℝ ↦ x.1 - x.2 • w) (evalSubCLM w) q :=
      hasFDerivAt_fst.fun_sub (hasFDerivAt_snd.smul_const w)
    exact ((hgd (q.1 - q.2 • w)).hasFDerivAt.comp q hlin).const_smul (K w)
  have h_bound : ∀ q ∈ ball p 1, ∀ w, ‖F'_int q w‖ ≤ |K w| * (2 * M_loc) := by
    intro q hq w
    by_cases hw : w ∈ tsupport K
    · have hw1 : ‖w‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hK_supp hw
      have hfd_le : ‖fderiv ℝ g (q.1 - q.2 • w)‖ ≤ M_loc :=
        (hB ⟨(q, w), ⟨ball_subset_closedBall hq, hK_supp hw⟩, rfl⟩).trans (le_max_left _ _)
      dsimp only [F'_int]
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc ‖(fderiv ℝ g (q.1 - q.2 • w)).comp (evalSubCLM w)‖
          ≤ ‖fderiv ℝ g (q.1 - q.2 • w)‖ * ‖evalSubCLM w‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M_loc * (1 + ‖w‖) := mul_le_mul hfd_le (norm_evalSubCLM_le w) (norm_nonneg _) hM_loc
        _ ≤ 2 * M_loc := by nlinarith
    · have hK0 : K w = 0 := image_eq_zero_of_notMem_tsupport hw
      simp [F'_int, hK0]
  have h_meas_F : ∀ᶠ q in 𝓝 p, AEStronglyMeasurable (F_int q) volume :=
    Eventually.of_forall fun q ↦
      (integrable_kernel_smul_g hK_cont hK_cs hg.continuous q).aestronglyMeasurable
  have h_int_F : Integrable (F_int p) volume :=
    integrable_kernel_smul_g hK_cont hK_cs hg.continuous p
  have h_meas_F' : AEStronglyMeasurable (F'_int p) volume :=
    (integrable_kernel_deriv_clm hK_cont hK_cs hg p).aestronglyMeasurable
  have h_int_bound : Integrable (fun w ↦ |K w| * (2 * M_loc)) volume :=
    (hK_cont.abs.integrable_of_hasCompactSupport hK_cs.abs).mul_const _
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds p zero_lt_one)
    h_meas_F h_int_F h_meas_F'
    (Eventually.of_forall fun w q hq ↦ h_bound q hq w) h_int_bound
    (Eventually.of_forall fun w q hq ↦ h_fderiv_loc q hq w)

/-- `normalKernelIntegral K g` is globally $C^1$ when `K` is continuous with support in
$\overline{B(0, 1)}$ and `g` is $C^1$. -/
theorem contDiff_one_normalKernelIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_cont : Continuous K) (hK_cs : HasCompactSupport K)
    (hK_supp : tsupport K ⊆ closedBall 0 1)
    {g : EuclideanSpace ℝ (Fin m) → F} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (normalKernelIntegral K g) := by
  let E := EuclideanSpace ℝ (Fin m)
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p ↦ (hasFDerivAt_normalKernelIntegral hK_cont hK_cs hK_supp hg p).differentiableAt,
    ?_⟩
  have hfeq : fderiv ℝ (normalKernelIntegral K g) = normalKernelIntegralDeriv K g :=
    funext fun p ↦ (hasFDerivAt_normalKernelIntegral hK_cont hK_cs hK_supp hg p).fderiv
  rw [hfeq, continuous_iff_continuousAt]
  intro p
  have h_prod_cpt : IsCompact (closedBall p 1 ×ˢ closedBall (0 : E) 1) :=
    (isCompact_closedBall p 1).prod (isCompact_closedBall (0 : E) 1)
  have h_img_cont : Continuous (fun t : (E × ℝ) × E ↦ ‖fderiv ℝ g (t.1.1 - t.1.2 • t.2)‖) :=
    ((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).norm
  obtain ⟨B, hB⟩ := (h_prod_cpt.image h_img_cont).bddAbove
  set M_loc : ℝ := max B 0
  have hM_loc : 0 ≤ M_loc := le_max_right _ _
  refine continuousAt_of_dominated
    (bound := fun w ↦ |K w| * (2 * M_loc)) ?_ ?_
    ((hK_cont.abs.integrable_of_hasCompactSupport hK_cs.abs).mul_const _) ?_
  · exact Eventually.of_forall fun q ↦
      (integrable_kernel_deriv_clm hK_cont hK_cs hg q).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds p zero_lt_one] with q hq
    refine Eventually.of_forall fun w ↦ ?_
    by_cases hw : w ∈ tsupport K
    · have hw1 : ‖w‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hK_supp hw
      have hfd_le : ‖fderiv ℝ g (q.1 - q.2 • w)‖ ≤ M_loc :=
        (hB ⟨(q, w), ⟨ball_subset_closedBall hq, hK_supp hw⟩, rfl⟩).trans (le_max_left _ _)
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc ‖(fderiv ℝ g (q.1 - q.2 • w)).comp (evalSubCLM w)‖
          ≤ ‖fderiv ℝ g (q.1 - q.2 • w)‖ * ‖evalSubCLM w‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M_loc * (1 + ‖w‖) := mul_le_mul hfd_le (norm_evalSubCLM_le w) (norm_nonneg _) hM_loc
        _ ≤ 2 * M_loc := by nlinarith
    · simp [image_eq_zero_of_notMem_tsupport hw]
  · refine Eventually.of_forall fun w ↦ ?_
    have h1 : Continuous (fun q : E × ℝ ↦ fderiv ℝ g (q.1 - q.2 • w)) :=
      (hg.continuous_fderiv one_ne_zero).comp (by fun_prop)
    have h2 : Continuous (fun q : E × ℝ ↦
        K w • (fderiv ℝ g (q.1 - q.2 • w)).comp (evalSubCLM w)) :=
      (h1.clm_comp continuous_const).const_smul (K w)
    exact h2.continuousAt

/-- Uniform $C^1$ bound on `normalKernelIntegral K g`. -/
theorem norm_fderiv_normalKernelIntegral_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_cont : Continuous K) (hK_cs : HasCompactSupport K)
    (hK_supp : tsupport K ⊆ closedBall 0 1)
    {g : EuclideanSpace ℝ (Fin m) → F} (hg : ContDiff ℝ 1 g)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hg₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M₁)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    ‖fderiv ℝ (normalKernelIntegral K g) p‖ ≤ 2 * (∫ w, |K w|) * M₁ := by
  rw [(hasFDerivAt_normalKernelIntegral hK_cont hK_cs hK_supp hg p).fderiv,
    normalKernelIntegralDeriv]
  have hint : Integrable (fun w ↦ |K w| * (2 * M₁)) :=
    (hK_cont.abs.integrable_of_hasCompactSupport hK_cs.abs).mul_const _
  calc ‖∫ w, K w • (fderiv ℝ g (p.1 - p.2 • w)).comp (evalSubCLM w)‖
      ≤ ∫ w, |K w| * (2 * M₁) := by
        refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun w ↦ ?_)
        by_cases hw : w ∈ tsupport K
        · have hw1 : ‖w‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hK_supp hw
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ‖(fderiv ℝ g (p.1 - p.2 • w)).comp (evalSubCLM w)‖
              ≤ ‖fderiv ℝ g (p.1 - p.2 • w)‖ * ‖evalSubCLM w‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ M₁ * (1 + ‖w‖) := mul_le_mul (hg₁ _) (norm_evalSubCLM_le w) (norm_nonneg _) hM₁
            _ ≤ 2 * M₁ := by nlinarith
        · simp [image_eq_zero_of_notMem_tsupport hw]
    _ = 2 * (∫ w, |K w|) * M₁ := by rw [integral_mul_const]; ring

/-- Uniform Hölder bound on `fderiv ℝ (normalKernelIntegral K g)`. -/
theorem norm_fderiv_normalKernelIntegral_sub_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_cont : Continuous K) (hK_cs : HasCompactSupport K)
    (hK_supp : tsupport K ⊆ closedBall 0 1)
    {g : EuclideanSpace ℝ (Fin m) → F} (hg : ContDiff ℝ 1 g)
    {θ M_θ : ℝ} (hθ : 0 ≤ θ) (hM_θ : 0 ≤ M_θ)
    (hg_hold : ∀ a b, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ M_θ * ‖a - b‖ ^ θ)
    (p q : EuclideanSpace ℝ (Fin m) × ℝ) :
    ‖fderiv ℝ (normalKernelIntegral K g) p - fderiv ℝ (normalKernelIntegral K g) q‖ ≤
      (2 : ℝ) ^ (1 + θ) * (∫ w, |K w|) * M_θ * ‖p - q‖ ^ θ := by
  rw [(hasFDerivAt_normalKernelIntegral hK_cont hK_cs hK_supp hg p).fderiv,
    (hasFDerivAt_normalKernelIntegral hK_cont hK_cs hK_supp hg q).fderiv,
    normalKernelIntegralDeriv, normalKernelIntegralDeriv]
  rw [← integral_sub (integrable_kernel_deriv_clm hK_cont hK_cs hg p)
    (integrable_kernel_deriv_clm hK_cont hK_cs hg q)]
  have hint_b : Integrable (fun w ↦ |K w| * ((2 : ℝ) ^ (1 + θ) * M_θ * ‖p - q‖ ^ θ)) :=
    (hK_cont.abs.integrable_of_hasCompactSupport hK_cs.abs).mul_const _
  calc ‖∫ w, (K w • (fderiv ℝ g (p.1 - p.2 • w)).comp (evalSubCLM w) -
          K w • (fderiv ℝ g (q.1 - q.2 • w)).comp (evalSubCLM w))‖
      ≤ ∫ w, |K w| * ((2 : ℝ) ^ (1 + θ) * M_θ * ‖p - q‖ ^ θ) := by
        refine norm_integral_le_of_norm_le hint_b (Eventually.of_forall fun w ↦ ?_)
        rw [← smul_sub, ← ContinuousLinearMap.sub_comp]
        by_cases hw : w ∈ tsupport K
        · have hw1 : ‖w‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hK_supp hw
          have harg : ‖(p.1 - p.2 • w) - (q.1 - q.2 • w)‖ ≤ 2 * ‖p - q‖ := by
            have heq : (p.1 - p.2 • w) - (q.1 - q.2 • w) = (p.1 - q.1) - (p.2 - q.2) • w := by
              rw [sub_smul]; abel
            rw [heq]
            calc ‖(p.1 - q.1) - (p.2 - q.2) • w‖
                ≤ ‖p.1 - q.1‖ + ‖(p.2 - q.2) • w‖ := norm_sub_le _ _
              _ = ‖(p - q).1‖ + ‖(p - q).2‖ * ‖w‖ := by rw [norm_smul]; rfl
              _ ≤ ‖p - q‖ + ‖p - q‖ * 1 :=
                  add_le_add (norm_fst_le (p - q))
                    (mul_le_mul (norm_snd_le (p - q)) hw1 (norm_nonneg w) (norm_nonneg _))
              _ = 2 * ‖p - q‖ := by ring
          have hrpow : ‖(p.1 - p.2 • w) - (q.1 - q.2 • w)‖ ^ θ ≤ (2 : ℝ) ^ θ * ‖p - q‖ ^ θ := by
            calc ‖(p.1 - p.2 • w) - (q.1 - q.2 • w)‖ ^ θ
                ≤ (2 * ‖p - q‖) ^ θ := Real.rpow_le_rpow (norm_nonneg _) harg hθ
              _ = (2 : ℝ) ^ θ * ‖p - q‖ ^ θ := Real.mul_rpow (by norm_num) (norm_nonneg _)
          have h2pow : (2 : ℝ) * (2 : ℝ) ^ θ = (2 : ℝ) ^ (1 + θ) := by
            rw [Real.rpow_add two_pos, Real.rpow_one]
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ‖(fderiv ℝ g (p.1 - p.2 • w) - fderiv ℝ g (q.1 - q.2 • w)).comp (evalSubCLM w)‖
              ≤ ‖fderiv ℝ g (p.1 - p.2 • w) - fderiv ℝ g (q.1 - q.2 • w)‖ * ‖evalSubCLM w‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (M_θ * ((2 : ℝ) ^ θ * ‖p - q‖ ^ θ)) * 2 :=
                mul_le_mul ((hg_hold _ _).trans (mul_le_mul_of_nonneg_left hrpow hM_θ))
                  ((norm_evalSubCLM_le w).trans (by linarith)) (norm_nonneg _)
                  (mul_nonneg hM_θ (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                    (Real.rpow_nonneg (norm_nonneg _) _)))
            _ = (2 : ℝ) ^ (1 + θ) * M_θ * ‖p - q‖ ^ θ := by rw [← h2pow]; ring
        · simp [image_eq_zero_of_notMem_tsupport hw]
    _ = (2 : ℝ) ^ (1 + θ) * (∫ w, |K w|) * M_θ * ‖p - q‖ ^ θ := by
        rw [integral_mul_const]; ring

/-- Regularized normal extension $H(z', t) = t \int_{\mathbb{R}^m} \rho_0(w)\, g(z' - t w)\, dw$.
-/
def normalExtensionMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin m) → F) (p : EuclideanSpace ℝ (Fin m) × ℝ) : F :=
  p.2 • normalKernelIntegral (stdMollifier m) g p

theorem normalExtensionMap_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin m) → F) (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    normalExtensionMap g p = p.2 • normalKernelIntegral (stdMollifier m) g p := by rfl

@[simp] theorem normalExtensionMap_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin m) → F) (z' : EuclideanSpace ℝ (Fin m)) :
    normalExtensionMap g (z', 0) = 0 := by
  simp [normalExtensionMap]

/-- Tangential derivative kernel $K_{\mathrm{tan}, i}(w) = \partial_i \rho_0(w)$. -/
def normalExtTanKernel (m : ℕ) (i : Fin m) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  fderiv ℝ (stdMollifier m) w (EuclideanSpace.single i 1)

/-- Normal derivative kernel $K_{\mathrm{norm}}(w) = (1 - m)\rho_0(w) - D\rho_0(w)[w]$. -/
def normalExtNormKernel (m : ℕ) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ((1 : ℝ) - m) * stdMollifier m w - fderiv ℝ (stdMollifier m) w w

private lemma contDiff_normalExtTanKernel (m : ℕ) (i : Fin m) :
    ContDiff ℝ ∞ (normalExtTanKernel m i) :=
  ((contDiff_stdMollifier m).fderiv_right le_rfl).clm_apply contDiff_const

private lemma hasCompactSupport_normalExtTanKernel (m : ℕ) (i : Fin m) :
    HasCompactSupport (normalExtTanKernel m i) :=
  (hasCompactSupport_stdMollifier m).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)

private lemma tsupport_normalExtTanKernel_subset (m : ℕ) (i : Fin m) :
    tsupport (normalExtTanKernel m i) ⊆ closedBall 0 1 := by
  refine closure_minimal (fun w hw ↦ ?_) isClosed_closedBall
  by_contra hnot
  have hnot_m : w ∉ tsupport (stdMollifier m) := fun hm ↦ hnot (tsupport_stdMollifier_subset m hm)
  have hev : stdMollifier m =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_m
  exact hw (by simp [normalExtTanKernel, hev.fderiv_eq])

private lemma contDiff_normalExtNormKernel (m : ℕ) :
    ContDiff ℝ ∞ (normalExtNormKernel m) :=
  (contDiff_const.mul (contDiff_stdMollifier m)).sub
    (((contDiff_stdMollifier m).fderiv_right le_rfl).clm_apply contDiff_id)

private lemma hasCompactSupport_normalExtNormKernel (m : ℕ) :
    HasCompactSupport (normalExtNormKernel m) := by
  have h1 : HasCompactSupport (fun w ↦ ((1 : ℝ) - m) * stdMollifier m w) :=
    (hasCompactSupport_stdMollifier m).mul_left
  have h2 : HasCompactSupport (fun w ↦ fderiv ℝ (stdMollifier m) w w) := by
    refine ((hasCompactSupport_stdMollifier m).fderiv ℝ).mono fun w hw ↦ ?_
    simp only [Function.mem_support] at hw ⊢
    intro h0; exact hw (by simp [h0])
  exact h1.sub h2

private lemma tsupport_normalExtNormKernel_subset (m : ℕ) :
    tsupport (normalExtNormKernel m) ⊆ closedBall 0 1 := by
  refine closure_minimal (fun w hw ↦ ?_) isClosed_closedBall
  by_contra hnot
  have hnot_m : w ∉ tsupport (stdMollifier m) := fun hm ↦ hnot (tsupport_stdMollifier_subset m hm)
  have hev : stdMollifier m =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_m
  exact hw (by simp [normalExtNormKernel, hev.self_of_nhds, hev.fderiv_eq])

private lemma integral_normalExtTanKernel (m : ℕ) (i : Fin m) :
    ∫ w, normalExtTanKernel m i w = 0 :=
  TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    ((contDiff_stdMollifier m).of_le (by simp)) (hasCompactSupport_stdMollifier m)
    (EuclideanSpace.single i 1)

private lemma euclidean_eq_sum_single (w : EuclideanSpace ℝ (Fin m)) :
    w = ∑ i : Fin m, w i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma integral_normalExtNormKernel (m : ℕ) :
    ∫ w, normalExtNormKernel m w = 1 := by
  have h_ibp : ∀ i : Fin m,
      ∫ w : EuclideanSpace ℝ (Fin m),
        (stdMollifier m w + w i * fderiv ℝ (stdMollifier m) w (EuclideanSpace.single i 1)) = 0 := by
    intro i
    let u : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦ w i * stdMollifier m w
    have hu_cd : ContDiff ℝ 1 u :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul ((contDiff_stdMollifier m).of_le (by simp))
    have hu_cs : HasCompactSupport u := (hasCompactSupport_stdMollifier m).mul_left
    have hdu : ∀ w, fderiv ℝ u w (EuclideanSpace.single i 1) =
        stdMollifier m w + w i * fderiv ℝ (stdMollifier m) w (EuclideanSpace.single i 1) := by
      intro w
      have hd1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ x i)
          (EuclideanSpace.proj (𝕜 := ℝ) i) w :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      have hd2 : HasFDerivAt (stdMollifier m) (fderiv ℝ (stdMollifier m) w) w :=
        ((contDiff_stdMollifier m).differentiable (by simp) w).hasFDerivAt
      rw [(hd1.fun_mul hd2).fderiv]
      simp [EuclideanSpace.proj, EuclideanSpace.single, add_comm]
    simp_rw [← hdu]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hu_cd hu_cs
      (EuclideanSpace.single i 1)
  have hint1 : Integrable (stdMollifier m) :=
    (contDiff_stdMollifier m).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_stdMollifier m)
  have hint_term : ∀ i : Fin m, Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦
      w i * fderiv ℝ (stdMollifier m) w (EuclideanSpace.single i 1)) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      (contDiff_normalExtTanKernel m i).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_normalExtTanKernel m i).mul_left
  have hsum_zero : ∫ w : EuclideanSpace ℝ (Fin m),
      ((m : ℝ) * stdMollifier m w + fderiv ℝ (stdMollifier m) w w) = 0 := by
    have hpt : ∀ w : EuclideanSpace ℝ (Fin m),
        (m : ℝ) * stdMollifier m w + fderiv ℝ (stdMollifier m) w w =
          ∑ i : Fin m, (stdMollifier m w +
            w i * fderiv ℝ (stdMollifier m) w (EuclideanSpace.single i 1)) := by
      intro w
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      congr 1
      conv_lhs => arg 2; rw [euclidean_eq_sum_single w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    simp_rw [hpt]
    have hint_sum : ∀ i : Fin m, Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦
        stdMollifier m w + w i * fderiv ℝ (stdMollifier m) w (EuclideanSpace.single i 1)) :=
      fun i ↦ hint1.add (hint_term i)
    rw [integral_finsetSum _ fun i _ ↦ hint_sum i]
    exact Finset.sum_eq_zero fun i _ ↦ h_ibp i
  have hint_fdw : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦
      fderiv ℝ (stdMollifier m) w w) := by
    have hcd : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin m) ↦ fderiv ℝ (stdMollifier m) w w) :=
      ((contDiff_stdMollifier m).fderiv_right
        (by simp : (1 : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).clm_apply contDiff_id
    have hcs : HasCompactSupport (fun w : EuclideanSpace ℝ (Fin m) ↦
        fderiv ℝ (stdMollifier m) w w) := by
      refine ((hasCompactSupport_stdMollifier m).fderiv ℝ).mono fun w hw ↦ ?_
      simp only [Function.mem_support] at hw ⊢
      intro h0; exact hw (by simp [h0])
    exact hcd.continuous.integrable_of_hasCompactSupport hcs
  have hsum_eq : (m : ℝ) * (∫ w, stdMollifier m w) + ∫ w, fderiv ℝ (stdMollifier m) w w = 0 := by
    rw [← integral_const_mul, ← integral_add (hint1.const_mul _) hint_fdw]
    exact hsum_zero
  rw [integral_stdMollifier] at hsum_eq
  have hnorm_eq : ∫ w, normalExtNormKernel m w =
      ((1 : ℝ) - m) * (∫ w, stdMollifier m w) - ∫ w, fderiv ℝ (stdMollifier m) w w := by
    rw [← integral_const_mul, ← integral_sub (hint1.const_mul _) hint_fdw]; rfl
  rw [hnorm_eq, integral_stdMollifier]
  linarith

private lemma ibp_tan_normalExt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin m) → F} (hg : ContDiff ℝ 1 g)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    p.2 • (∫ w, stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) ξ) =
      ∫ w, (fderiv ℝ (stdMollifier m) w ξ) • g (p.1 - p.2 • w) := by
  let E := EuclideanSpace ℝ (Fin m)
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  let u : E → F := fun w ↦ stdMollifier m w • g (p.1 - p.2 • w)
  have hu_cd : ContDiff ℝ 1 u :=
    ((contDiff_stdMollifier m).of_le (by simp)).smul
      (hg.comp (contDiff_const.sub (contDiff_id.const_smul p.2)))
  have hu_cs : HasCompactSupport u := (hasCompactSupport_stdMollifier m).smul_right
  have hdu : ∀ w, fderiv ℝ u w ξ =
      (fderiv ℝ (stdMollifier m) w ξ) • g (p.1 - p.2 • w) -
        p.2 • (stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) ξ) := by
    intro w
    have hd1 : HasFDerivAt (stdMollifier m) (fderiv ℝ (stdMollifier m) w) w :=
      ((contDiff_stdMollifier m).differentiable (by simp) w).hasFDerivAt
    have harg : HasFDerivAt (fun y : E ↦ p.1 - p.2 • y)
        ((-p.2) • ContinuousLinearMap.id ℝ E) w := by
      simpa [neg_smul] using (hasFDerivAt_const p.1 w).fun_sub
        ((hasFDerivAt_id w).const_smul p.2)
    have hd2 : HasFDerivAt (fun y : E ↦ g (p.1 - p.2 • y))
        ((fderiv ℝ g (p.1 - p.2 • w)).comp ((-p.2) • ContinuousLinearMap.id ℝ E)) w :=
      (hgd (p.1 - p.2 • w)).hasFDerivAt.comp w harg
    rw [(hd1.fun_smul hd2).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul]
    rw [neg_smul, smul_neg, smul_comm p.2 (stdMollifier m w), add_comm, ← sub_eq_add_neg]
  have h0 : ∫ w : E, fderiv ℝ u w ξ = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hu_cd hu_cs ξ
  simp_rw [hdu] at h0
  have hint_a : Integrable (fun w ↦ (fderiv ℝ (stdMollifier m) w ξ) • g (p.1 - p.2 • w)) := by
    have hcont : Continuous (fun w : E ↦ (fderiv ℝ (stdMollifier m) w ξ) • g (p.1 - p.2 • w)) :=
      (((contDiff_stdMollifier m).continuous_fderiv (by simp)).clm_apply continuous_const).smul
        (hg.continuous.comp (by fun_prop))
    exact hcont.integrable_of_hasCompactSupport
      ((hasCompactSupport_stdMollifier m).fderiv_apply (𝕜 := ℝ) ξ).smul_right
  have hint_b : Integrable (fun w ↦
      p.2 • (stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) ξ)) := by
    have hcont : Continuous (fun w : E ↦ stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) ξ) :=
      (contDiff_stdMollifier m).continuous.smul
        (((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const)
    exact (hcont.integrable_of_hasCompactSupport
      (hasCompactSupport_stdMollifier m).smul_right).smul _
  rw [integral_sub hint_a hint_b, integral_smul] at h0
  exact (sub_eq_zero.mp h0).symm

private lemma ibp_rad_normalExt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin m) → F} (hg : ContDiff ℝ 1 g)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    p.2 • (∫ w, stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) w) =
      ∫ w, ((m : ℝ) * stdMollifier m w + fderiv ℝ (stdMollifier m) w w) •
        g (p.1 - p.2 • w) := by
  let E := EuclideanSpace ℝ (Fin m)
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hstep : ∀ i : Fin m,
      ∫ w : E, ((stdMollifier m w + w i * fderiv ℝ (stdMollifier m) w
        (EuclideanSpace.single i 1)) • g (p.1 - p.2 • w) -
        p.2 • (w i • (stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w)
          (EuclideanSpace.single i 1)))) = 0 := by
    intro i
    let u : E → F := fun w ↦ (w i * stdMollifier m w) • g (p.1 - p.2 • w)
    have hsc_cd : ContDiff ℝ 1 (fun w : E ↦ w i * stdMollifier m w) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul ((contDiff_stdMollifier m).of_le (by simp))
    have hu_cd : ContDiff ℝ 1 u :=
      hsc_cd.smul (hg.comp (contDiff_const.sub (contDiff_id.const_smul p.2)))
    have hu_cs : HasCompactSupport u := ((hasCompactSupport_stdMollifier m).mul_left).smul_right
    have hdu : ∀ w, fderiv ℝ u w (EuclideanSpace.single i 1) =
        (stdMollifier m w + w i * fderiv ℝ (stdMollifier m) w (EuclideanSpace.single i 1)) •
          g (p.1 - p.2 • w) -
        p.2 • (w i • (stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w)
          (EuclideanSpace.single i 1))) := by
      intro w
      have hd_sc : HasFDerivAt (fun y : E ↦ y i * stdMollifier m y)
          (w i • fderiv ℝ (stdMollifier m) w +
            stdMollifier m w • EuclideanSpace.proj (𝕜 := ℝ) i) w :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fun_mul
          (((contDiff_stdMollifier m).differentiable (by simp) w).hasFDerivAt)
      have harg : HasFDerivAt (fun y : E ↦ p.1 - p.2 • y)
          ((-p.2) • ContinuousLinearMap.id ℝ E) w := by
        simpa [neg_smul] using (hasFDerivAt_const p.1 w).fun_sub
          ((hasFDerivAt_id w).const_smul p.2)
      have hd_g : HasFDerivAt (fun y : E ↦ g (p.1 - p.2 • y))
          ((fderiv ℝ g (p.1 - p.2 • w)).comp ((-p.2) • ContinuousLinearMap.id ℝ E)) w :=
        (hgd (p.1 - p.2 • w)).hasFDerivAt.comp w harg
      rw [(hd_sc.fun_smul hd_g).fderiv]
      have hproj1 : (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single i (1 : ℝ)) = 1 := by
        simp [EuclideanSpace.proj, EuclideanSpace.single]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hproj1,
        smul_eq_mul, mul_one, map_smul, mul_smul]
      rw [neg_smul, smul_neg, smul_neg, smul_comm p.2 (w i), smul_comm p.2 (stdMollifier m w),
        add_comm (w i * _), add_comm, ← sub_eq_add_neg]
    simp_rw [← hdu]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hu_cd hu_cs
      (EuclideanSpace.single i 1)
  have hint_part1 : ∀ i : Fin m, Integrable (fun w : E ↦
      (stdMollifier m w + w i * fderiv ℝ (stdMollifier m) w (EuclideanSpace.single i 1)) •
        g (p.1 - p.2 • w)) := fun i ↦ by
    have hcont : Continuous (fun w : E ↦
        (stdMollifier m w + w i * fderiv ℝ (stdMollifier m) w (EuclideanSpace.single i 1)) •
          g (p.1 - p.2 • w)) :=
      ((contDiff_stdMollifier m).continuous.add ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (contDiff_normalExtTanKernel m i).continuous)).smul (hg.continuous.comp (by fun_prop))
    exact hcont.integrable_of_hasCompactSupport
      ((hasCompactSupport_stdMollifier m).add
        (hasCompactSupport_normalExtTanKernel m i).mul_left).smul_right
  have hint_part2 : ∀ i : Fin m, Integrable (fun w : E ↦
      p.2 • (w i • (stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w)
        (EuclideanSpace.single i 1)))) := fun i ↦ by
    have hcont : Continuous (fun w : E ↦
        w i • (stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) (EuclideanSpace.single i 1))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.smul ((contDiff_stdMollifier m).continuous.smul
        (((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const))
    exact (hcont.integrable_of_hasCompactSupport
      ((hasCompactSupport_stdMollifier m).smul_right).smul_left).smul p.2
  have hsum0 : ∑ i : Fin m, ∫ w : E,
      ((stdMollifier m w + w i * fderiv ℝ (stdMollifier m) w (EuclideanSpace.single i 1)) •
        g (p.1 - p.2 • w) -
        p.2 • (w i • (stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w)
          (EuclideanSpace.single i 1)))) = 0 := Finset.sum_eq_zero fun i _ ↦ hstep i
  have hint_diff : ∀ i : Fin m, Integrable (fun w : E ↦
      (stdMollifier m w + w i * fderiv ℝ (stdMollifier m) w (EuclideanSpace.single i 1)) •
        g (p.1 - p.2 • w) -
        p.2 • (w i • (stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w)
          (EuclideanSpace.single i 1)))) := fun i ↦ (hint_part1 i).sub (hint_part2 i)
  rw [← integral_finsetSum _ fun i _ ↦ hint_diff i] at hsum0
  have hpt_sum : ∀ w : E,
      ∑ i : Fin m, ((stdMollifier m w +
          w i * fderiv ℝ (stdMollifier m) w (EuclideanSpace.single i 1)) • g (p.1 - p.2 • w) -
        p.2 • (w i • (stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w)
          (EuclideanSpace.single i 1)))) =
      ((m : ℝ) * stdMollifier m w + fderiv ℝ (stdMollifier m) w w) • g (p.1 - p.2 • w) -
        p.2 • (stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) w) := by
    intro w
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
    congr 1
    · congr 1
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      congr 1
      conv_rhs => arg 2; rw [euclidean_eq_sum_single w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, smul_eq_mul]
    · rw [← Finset.smul_sum]
      congr 1
      conv_rhs => arg 2; arg 2; rw [euclidean_eq_sum_single w]
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_comm (w i) (stdMollifier m w)]
  simp_rw [hpt_sum] at hsum0
  have hint_L : Integrable (fun w : E ↦
      ((m : ℝ) * stdMollifier m w + fderiv ℝ (stdMollifier m) w w) • g (p.1 - p.2 • w)) := by
    have hcont : Continuous (fun w : E ↦
        ((m : ℝ) * stdMollifier m w + fderiv ℝ (stdMollifier m) w w) • g (p.1 - p.2 • w)) :=
      ((continuous_const.mul (contDiff_stdMollifier m).continuous).add
        (((contDiff_stdMollifier m).continuous_fderiv (by simp)).clm_apply continuous_id)).smul
        (hg.continuous.comp (by fun_prop))
    have hcs : HasCompactSupport (fun w : E ↦
        (m : ℝ) * stdMollifier m w + fderiv ℝ (stdMollifier m) w w) :=
      ((hasCompactSupport_stdMollifier m).mul_left).add
        (((hasCompactSupport_stdMollifier m).fderiv ℝ).mono fun w hw ↦ by
          simp only [Function.mem_support] at hw ⊢; intro h0; exact hw (by simp [h0]))
    exact hcont.integrable_of_hasCompactSupport hcs.smul_right
  have hint_R : Integrable (fun w : E ↦
      p.2 • (stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) w)) := by
    have hcont : Continuous (fun w : E ↦ stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) w) :=
      (contDiff_stdMollifier m).continuous.smul
        (((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_id)
    exact (hcont.integrable_of_hasCompactSupport
      (hasCompactSupport_stdMollifier m).smul_right).smul p.2
  rw [integral_sub hint_L hint_R, integral_smul] at hsum0
  exact (sub_eq_zero.mp hsum0).symm

/-- Explicit kernel representation of the Fréchet derivative of `normalExtensionMap g`:
for all $p = (z', t) \in \mathbb{R}^m \times \mathbb{R}$,
$DH(p) = \sum_i (dz'_i) \otimes \Phi_{K_{\mathrm{tan}, i}}(g)(p) + dt \otimes
\Phi_{K_{\mathrm{norm}}}(g)(p)$. -/
theorem fderiv_normalExtensionMap_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin m) → F} (hg : ContDiff ℝ 1 g)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    fderiv ℝ (normalExtensionMap g) p =
      (∑ i : Fin m,
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ)).smulRight
          (normalKernelIntegral (normalExtTanKernel m i) g p)) +
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).smulRight
        (normalKernelIntegral (normalExtNormKernel m) g p) := by
  let E := EuclideanSpace ℝ (Fin m)
  have hΦ := hasFDerivAt_normalKernelIntegral (contDiff_stdMollifier m).continuous
    (hasCompactSupport_stdMollifier m) (tsupport_stdMollifier_subset m) hg p
  have hH : HasFDerivAt (normalExtensionMap g)
      (p.2 • normalKernelIntegralDeriv (stdMollifier m) g p +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight (normalKernelIntegral (stdMollifier m) g p)) p :=
    hasFDerivAt_snd.fun_smul hΦ
  rw [hH.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hint_deriv := integrable_kernel_deriv_clm (contDiff_stdMollifier m).continuous
    (hasCompactSupport_stdMollifier m) hg p
  have happly : normalKernelIntegralDeriv (stdMollifier m) g p v =
      ∫ w, stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) (v.1 - v.2 • w) := by
    rw [normalKernelIntegralDeriv, ContinuousLinearMap.integral_apply hint_deriv]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ by simp)
  rw [happly]
  have hint_t1 : Integrable (fun w : E ↦
      stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) v.1) := by
    have hcont : Continuous (fun w : E ↦ stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) v.1) :=
      (contDiff_stdMollifier m).continuous.smul
        (((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const)
    exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_stdMollifier m).smul_right
  have hint_t2 : Integrable (fun w : E ↦
      stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) w) := by
    have hcont : Continuous (fun w : E ↦ stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) w) :=
      (contDiff_stdMollifier m).continuous.smul
        (((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_id)
    exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_stdMollifier m).smul_right
  have hsplit : ∫ w, stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) (v.1 - v.2 • w) =
      (∫ w, stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) v.1) -
        v.2 • (∫ w, stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) w) := by
    have hpt : ∀ w, stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) (v.1 - v.2 • w) =
        stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) v.1 -
          v.2 • (stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) w) := fun w ↦ by
      rw [map_sub, map_smul, smul_sub, smul_comm (stdMollifier m w) v.2]
    simp_rw [hpt]
    have hint_t2s : Integrable (fun w : E ↦
        v.2 • (stdMollifier m w • fderiv ℝ g (p.1 - p.2 • w) w)) := hint_t2.smul v.2
    rw [integral_sub hint_t1 hint_t2s, integral_smul]
  rw [hsplit, smul_sub, smul_comm p.2 v.2, ibp_tan_normalExt hg p v.1, ibp_rad_normalExt hg p]
  have htan_expand : ∫ w, (fderiv ℝ (stdMollifier m) w v.1) • g (p.1 - p.2 • w) =
      ∑ i : Fin m, v.1 i • normalKernelIntegral (normalExtTanKernel m i) g p := by
    have hpt : ∀ w, (fderiv ℝ (stdMollifier m) w v.1) • g (p.1 - p.2 • w) =
        ∑ i : Fin m, v.1 i • (normalExtTanKernel m i w • g (p.1 - p.2 • w)) := by
      intro w
      conv_lhs => arg 1; arg 2; rw [euclidean_eq_sum_single v.1]
      rw [map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_smul]; rfl
    simp_rw [hpt]
    have hint_tan : ∀ i : Fin m, Integrable (fun w : E ↦
        v.1 i • (normalExtTanKernel m i w • g (p.1 - p.2 • w))) := fun i ↦
      (integrable_kernel_smul_g (contDiff_normalExtTanKernel m i).continuous
        (hasCompactSupport_normalExtTanKernel m i) hg.continuous p).smul (v.1 i)
    rw [integral_finsetSum _ fun i _ ↦ hint_tan i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul]; rfl
  have hnorm_combine :
      -(v.2 • ∫ w, ((m : ℝ) * stdMollifier m w + fderiv ℝ (stdMollifier m) w w) •
          g (p.1 - p.2 • w)) +
        v.2 • normalKernelIntegral (stdMollifier m) g p =
      v.2 • normalKernelIntegral (normalExtNormKernel m) g p := by
    rw [← smul_neg, ← smul_add]
    congr 1
    have hint_m := integrable_kernel_smul_g (contDiff_stdMollifier m).continuous
      (hasCompactSupport_stdMollifier m) hg.continuous p
    have hint_L : Integrable (fun w : E ↦
        ((m : ℝ) * stdMollifier m w + fderiv ℝ (stdMollifier m) w w) • g (p.1 - p.2 • w)) := by
      have hcont : Continuous (fun w : E ↦
          ((m : ℝ) * stdMollifier m w + fderiv ℝ (stdMollifier m) w w) • g (p.1 - p.2 • w)) :=
        ((continuous_const.mul (contDiff_stdMollifier m).continuous).add
          (((contDiff_stdMollifier m).continuous_fderiv (by simp)).clm_apply continuous_id)).smul
          (hg.continuous.comp (by fun_prop))
      have hcs : HasCompactSupport (fun w : E ↦
          (m : ℝ) * stdMollifier m w + fderiv ℝ (stdMollifier m) w w) :=
        ((hasCompactSupport_stdMollifier m).mul_left).add
          (((hasCompactSupport_stdMollifier m).fderiv ℝ).mono fun w hw ↦ by
            simp only [Function.mem_support] at hw ⊢; intro h0; exact hw (by simp [h0]))
      exact hcont.integrable_of_hasCompactSupport hcs.smul_right
    have hint_Lneg : Integrable (fun w : E ↦
        -(((m : ℝ) * stdMollifier m w + fderiv ℝ (stdMollifier m) w w) •
          g (p.1 - p.2 • w))) := hint_L.neg
    rw [normalKernelIntegral, ← integral_neg, ← integral_add hint_Lneg hint_m]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only [normalExtNormKernel]
    rw [← neg_smul, ← add_smul]
    congr 1; ring
  rw [htan_expand, sub_eq_add_neg, add_assoc, hnorm_combine]
  rfl

/-- At `t = 0`, the derivative of `normalExtensionMap g` vanishes in tangential directions and
equals `g z'` in the normal direction. -/
theorem fderiv_normalExtensionMap_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : EuclideanSpace ℝ (Fin m) → F} (hg : ContDiff ℝ 1 g)
    (z' : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m) × ℝ) :
    fderiv ℝ (normalExtensionMap g) (z', 0) v = v.2 • g z' := by
  rw [fderiv_normalExtensionMap_eq hg]
  simp only [add_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have htan : ∀ i : Fin m, normalKernelIntegral (normalExtTanKernel m i) g (z', 0) = 0 := by
    intro i
    simp only [normalKernelIntegral, zero_smul, sub_zero, integral_smul_const,
      integral_normalExtTanKernel, zero_smul]
  have hnorm : normalKernelIntegral (normalExtNormKernel m) g (z', 0) = g z' := by
    simp only [normalKernelIntegral, zero_smul, sub_zero, integral_smul_const,
      integral_normalExtNormKernel, one_smul]
  simp [htan, hnorm]

/-- `normalExtensionMap g` is globally $C^2(\mathbb{R}^m \times \mathbb{R}, F)$ for every
$g \in C^1(\mathbb{R}^m, F)$. -/
theorem contDiff_two_normalExtensionMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin m) → F} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 2 (normalExtensionMap g) := by
  let E := EuclideanSpace ℝ (Fin m)
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun p ↦ ?_, by simp, ?_⟩
  · have hΦ := hasFDerivAt_normalKernelIntegral (contDiff_stdMollifier m).continuous
      (hasCompactSupport_stdMollifier m) (tsupport_stdMollifier_subset m) hg p
    exact (hasFDerivAt_snd.fun_smul hΦ).differentiableAt
  · have hfeq : fderiv ℝ (normalExtensionMap g) = fun p ↦
        (∑ i : Fin m,
          ContinuousLinearMap.smulRightL ℝ (E × ℝ) F
            ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ E ℝ))
            (normalKernelIntegral (normalExtTanKernel m i) g p)) +
        ContinuousLinearMap.smulRightL ℝ (E × ℝ) F
          (ContinuousLinearMap.snd ℝ E ℝ)
          (normalKernelIntegral (normalExtNormKernel m) g p) :=
      funext fun p ↦ fderiv_normalExtensionMap_eq hg p
    rw [hfeq]
    refine (ContDiff.sum fun i _ ↦ ?_).add ?_
    · exact (ContinuousLinearMap.smulRightL ℝ (E × ℝ) F _).contDiff.comp
        (contDiff_one_normalKernelIntegral (contDiff_normalExtTanKernel m i).continuous
          (hasCompactSupport_normalExtTanKernel m i)
          (tsupport_normalExtTanKernel_subset m i) hg)
    · exact (ContinuousLinearMap.smulRightL ℝ (E × ℝ) F _).contDiff.comp
        (contDiff_one_normalKernelIntegral (contDiff_normalExtNormKernel m).continuous
          (hasCompactSupport_normalExtNormKernel m)
          (tsupport_normalExtNormKernel_subset m) hg)

/-- Dimensional constant bounding the kernel $L^1$ norms of `normalExtTanKernel` and
`normalExtNormKernel`. -/
def normalExtKernelL1 (m : ℕ) : ℝ :=
  (∑ i : Fin m, ∫ w, |normalExtTanKernel m i w|) + ∫ w, |normalExtNormKernel m w|

theorem normalExtKernelL1_nonneg (m : ℕ) : 0 ≤ normalExtKernelL1 m :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    (integral_nonneg fun _ ↦ abs_nonneg _)

private lemma opNorm_proj_comp_fst_le (m : ℕ) (i : Fin m) :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ)‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa using PiLp.norm_apply_le x i
  have h2 : ‖ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa using norm_fst_le x
  nlinarith [norm_nonneg (EuclideanSpace.proj (𝕜 := ℝ) i),
    norm_nonneg (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ)]

private lemma opNorm_snd_le (m : ℕ) :
    ‖ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simpa using norm_snd_le x

private lemma opNorm_smulRightL_le_one {E₁ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : E₁ →L[ℝ] ℝ} (hc : ‖c‖ ≤ 1) :
    ‖ContinuousLinearMap.smulRightL ℝ E₁ F c‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    change ‖c.smulRight y‖ ≤ 1 * ‖y‖
    rw [ContinuousLinearMap.norm_smulRight_apply, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg y) hc

/-- Uniform $C^1$ bound on `normalExtensionMap g` in terms of the $C^0$ bound of `g`. -/
theorem norm_fderiv_normalExtensionMap_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin m) → F} (hg : ContDiff ℝ 1 g)
    {M₀ : ℝ} (hg₀ : ∀ x, ‖g x‖ ≤ M₀)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    ‖fderiv ℝ (normalExtensionMap g) p‖ ≤ normalExtKernelL1 m * M₀ := by
  let E := EuclideanSpace ℝ (Fin m)
  rw [fderiv_normalExtensionMap_eq hg]
  calc ‖(∑ i : Fin m, ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
            (ContinuousLinearMap.fst ℝ E ℝ)).smulRight
            (normalKernelIntegral (normalExtTanKernel m i) g p)) +
          (ContinuousLinearMap.snd ℝ E ℝ).smulRight
            (normalKernelIntegral (normalExtNormKernel m) g p)‖
      ≤ (∑ i : Fin m, ‖((EuclideanSpace.proj (𝕜 := ℝ) i).comp
            (ContinuousLinearMap.fst ℝ E ℝ)).smulRight
            (normalKernelIntegral (normalExtTanKernel m i) g p)‖) +
          ‖(ContinuousLinearMap.snd ℝ E ℝ).smulRight
            (normalKernelIntegral (normalExtNormKernel m) g p)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    _ ≤ (∑ i : Fin m, (∫ w, |normalExtTanKernel m i w|) * M₀) +
          (∫ w, |normalExtNormKernel m w|) * M₀ := by
        refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
        · rw [ContinuousLinearMap.norm_smulRight_apply]
          exact (mul_le_mul (opNorm_proj_comp_fst_le m i) (norm_normalKernelIntegral_le
            (contDiff_normalExtTanKernel m i).continuous
            (hasCompactSupport_normalExtTanKernel m i) hg₀ p)
            (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
        · rw [ContinuousLinearMap.norm_smulRight_apply]
          exact (mul_le_mul (opNorm_snd_le m) (norm_normalKernelIntegral_le
            (contDiff_normalExtNormKernel m).continuous
            (hasCompactSupport_normalExtNormKernel m) hg₀ p)
            (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    _ = normalExtKernelL1 m * M₀ := by rw [← Finset.sum_mul, ← add_mul]; rfl

private def normalExtTanCLM (m : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin m) : F →L[ℝ] ((EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] F) :=
  ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin m) × ℝ) F
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ))

private def normalExtNormCLM (m : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F →L[ℝ] ((EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] F) :=
  ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin m) × ℝ) F
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ)

private lemma fderiv_fderiv_normalExtensionMap_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin m) → F} (hg : ContDiff ℝ 1 g)
    (r : EuclideanSpace ℝ (Fin m) × ℝ) :
    fderiv ℝ (fderiv ℝ (normalExtensionMap g)) r =
      (∑ i : Fin m, (normalExtTanCLM m F i).comp
          (fderiv ℝ (normalKernelIntegral (normalExtTanKernel m i) g) r)) +
        (normalExtNormCLM m F).comp
          (fderiv ℝ (normalKernelIntegral (normalExtNormKernel m) g) r) := by
  have hfeq : fderiv ℝ (normalExtensionMap g) = fun q ↦
      (∑ i : Fin m, normalExtTanCLM m F i (normalKernelIntegral (normalExtTanKernel m i) g q)) +
      normalExtNormCLM m F (normalKernelIntegral (normalExtNormKernel m) g q) :=
    funext fun q ↦ fderiv_normalExtensionMap_eq hg q
  have hder_tan : ∀ i : Fin m, HasFDerivAt
      (fun q ↦ normalExtTanCLM m F i (normalKernelIntegral (normalExtTanKernel m i) g q))
      ((normalExtTanCLM m F i).comp
        (fderiv ℝ (normalKernelIntegral (normalExtTanKernel m i) g) r)) r :=
    fun i ↦ (normalExtTanCLM m F i).hasFDerivAt.comp r
      (((contDiff_one_normalKernelIntegral (contDiff_normalExtTanKernel m i).continuous
        (hasCompactSupport_normalExtTanKernel m i)
        (tsupport_normalExtTanKernel_subset m i) hg).differentiable one_ne_zero r).hasFDerivAt)
  have hder_norm : HasFDerivAt
      (fun q ↦ normalExtNormCLM m F (normalKernelIntegral (normalExtNormKernel m) g q))
      ((normalExtNormCLM m F).comp
        (fderiv ℝ (normalKernelIntegral (normalExtNormKernel m) g) r)) r :=
    (normalExtNormCLM m F).hasFDerivAt.comp r
      (((contDiff_one_normalKernelIntegral (contDiff_normalExtNormKernel m).continuous
        (hasCompactSupport_normalExtNormKernel m)
        (tsupport_normalExtNormKernel_subset m) hg).differentiable one_ne_zero r).hasFDerivAt)
  have hder : HasFDerivAt (fderiv ℝ (normalExtensionMap g))
      ((∑ i : Fin m, (normalExtTanCLM m F i).comp
          (fderiv ℝ (normalKernelIntegral (normalExtTanKernel m i) g) r)) +
        (normalExtNormCLM m F).comp
          (fderiv ℝ (normalKernelIntegral (normalExtNormKernel m) g) r)) r := by
    rw [hfeq]
    exact (HasFDerivAt.fun_sum fun i _ ↦ hder_tan i).fun_add hder_norm
  exact hder.fderiv

/-- Uniform $C^2$ bound on `normalExtensionMap g` in terms of the $C^1$ bound of `g`. -/
theorem norm_fderiv_fderiv_normalExtensionMap_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin m) → F} (hg : ContDiff ℝ 1 g)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hg₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M₁)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    ‖fderiv ℝ (fderiv ℝ (normalExtensionMap g)) p‖ ≤ 2 * normalExtKernelL1 m * M₁ := by
  rw [fderiv_fderiv_normalExtensionMap_eq hg p]
  calc ‖(∑ i : Fin m, (normalExtTanCLM m F i).comp
            (fderiv ℝ (normalKernelIntegral (normalExtTanKernel m i) g) p)) +
          (normalExtNormCLM m F).comp
            (fderiv ℝ (normalKernelIntegral (normalExtNormKernel m) g) p)‖
      ≤ (∑ i : Fin m, ‖(normalExtTanCLM m F i).comp
            (fderiv ℝ (normalKernelIntegral (normalExtTanKernel m i) g) p)‖) +
          ‖(normalExtNormCLM m F).comp
            (fderiv ℝ (normalKernelIntegral (normalExtNormKernel m) g) p)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    _ ≤ (∑ i : Fin m, 2 * (∫ w, |normalExtTanKernel m i w|) * M₁) +
          2 * (∫ w, |normalExtNormKernel m w|) * M₁ := by
        refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
            (mul_le_mul (opNorm_smulRightL_le_one (opNorm_proj_comp_fst_le m i))
              (norm_fderiv_normalKernelIntegral_le (contDiff_normalExtTanKernel m i).continuous
                (hasCompactSupport_normalExtTanKernel m i)
                (tsupport_normalExtTanKernel_subset m i) hg hM₁ hg₁ p)
              (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
            (mul_le_mul (opNorm_smulRightL_le_one (opNorm_snd_le m))
              (norm_fderiv_normalKernelIntegral_le (contDiff_normalExtNormKernel m).continuous
                (hasCompactSupport_normalExtNormKernel m)
                (tsupport_normalExtNormKernel_subset m) hg hM₁ hg₁ p)
              (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    _ = 2 * normalExtKernelL1 m * M₁ := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, normalExtKernelL1]; ring

/-- Uniform $C^{2,\theta}$ Hölder bound on the second derivative of `normalExtensionMap g`. -/
theorem norm_fderiv_fderiv_normalExtensionMap_sub_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin m) → F} (hg : ContDiff ℝ 1 g)
    {θ M_θ : ℝ} (hθ : 0 ≤ θ) (hM_θ : 0 ≤ M_θ)
    (hg_hold : ∀ a b, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ M_θ * ‖a - b‖ ^ θ)
    (p q : EuclideanSpace ℝ (Fin m) × ℝ) :
    ‖fderiv ℝ (fderiv ℝ (normalExtensionMap g)) p -
        fderiv ℝ (fderiv ℝ (normalExtensionMap g)) q‖ ≤
      (2 : ℝ) ^ (1 + θ) * normalExtKernelL1 m * M_θ * ‖p - q‖ ^ θ := by
  rw [fderiv_fderiv_normalExtensionMap_eq hg p, fderiv_fderiv_normalExtensionMap_eq hg q]
  have hdiff_eq :
      ((∑ i : Fin m, (normalExtTanCLM m F i).comp
            (fderiv ℝ (normalKernelIntegral (normalExtTanKernel m i) g) p)) +
          (normalExtNormCLM m F).comp
            (fderiv ℝ (normalKernelIntegral (normalExtNormKernel m) g) p)) -
      ((∑ i : Fin m, (normalExtTanCLM m F i).comp
            (fderiv ℝ (normalKernelIntegral (normalExtTanKernel m i) g) q)) +
          (normalExtNormCLM m F).comp
            (fderiv ℝ (normalKernelIntegral (normalExtNormKernel m) g) q)) =
      (∑ i : Fin m, (normalExtTanCLM m F i).comp
          (fderiv ℝ (normalKernelIntegral (normalExtTanKernel m i) g) p -
            fderiv ℝ (normalKernelIntegral (normalExtTanKernel m i) g) q)) +
        (normalExtNormCLM m F).comp
          (fderiv ℝ (normalKernelIntegral (normalExtNormKernel m) g) p -
            fderiv ℝ (normalKernelIntegral (normalExtNormKernel m) g) q) := by
    simp only [ContinuousLinearMap.comp_sub, Finset.sum_sub_distrib]; abel
  rw [hdiff_eq]
  calc ‖(∑ i : Fin m, (normalExtTanCLM m F i).comp
            (fderiv ℝ (normalKernelIntegral (normalExtTanKernel m i) g) p -
              fderiv ℝ (normalKernelIntegral (normalExtTanKernel m i) g) q)) +
          (normalExtNormCLM m F).comp
            (fderiv ℝ (normalKernelIntegral (normalExtNormKernel m) g) p -
              fderiv ℝ (normalKernelIntegral (normalExtNormKernel m) g) q)‖
      ≤ (∑ i : Fin m, ‖(normalExtTanCLM m F i).comp
            (fderiv ℝ (normalKernelIntegral (normalExtTanKernel m i) g) p -
              fderiv ℝ (normalKernelIntegral (normalExtTanKernel m i) g) q)‖) +
          ‖(normalExtNormCLM m F).comp
            (fderiv ℝ (normalKernelIntegral (normalExtNormKernel m) g) p -
              fderiv ℝ (normalKernelIntegral (normalExtNormKernel m) g) q)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    _ ≤ (∑ i : Fin m, (2 : ℝ) ^ (1 + θ) * (∫ w, |normalExtTanKernel m i w|) *
            M_θ * ‖p - q‖ ^ θ) +
          (2 : ℝ) ^ (1 + θ) * (∫ w, |normalExtNormKernel m w|) * M_θ * ‖p - q‖ ^ θ := by
        refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
            (mul_le_mul (opNorm_smulRightL_le_one (opNorm_proj_comp_fst_le m i))
              (norm_fderiv_normalKernelIntegral_sub_le (contDiff_normalExtTanKernel m i).continuous
                (hasCompactSupport_normalExtTanKernel m i)
                (tsupport_normalExtTanKernel_subset m i) hg hθ hM_θ hg_hold p q)
              (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
            (mul_le_mul (opNorm_smulRightL_le_one (opNorm_snd_le m))
              (norm_fderiv_normalKernelIntegral_sub_le (contDiff_normalExtNormKernel m).continuous
                (hasCompactSupport_normalExtNormKernel m)
                (tsupport_normalExtNormKernel_subset m) hg hθ hM_θ hg_hold p q)
              (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    _ = (2 : ℝ) ^ (1 + θ) * normalExtKernelL1 m * M_θ * ‖p - q‖ ^ θ := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, normalExtKernelL1]; ring

end TauCeti.PDE

end
