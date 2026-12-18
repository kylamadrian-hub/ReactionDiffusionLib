module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannNormal
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Radial Cutoffs, Orthogonal Detilting Isometry, and Localized Graph Profiles

Provides the analytic and geometric building blocks for normal-preserving $C^{2,\delta}$ boundary
straightening charts:

1. A scaled smooth radial cutoff `pnsRadCut` on $\mathbb{R}^m$ with explicit $C^1$, $C^2$, and
   $C^3$ derivative bounds.
2. Reusable chain-rule, product-rule, and gradient derivative lemmas.
3. The exact orthogonal detilting isometry `detiltOrthogonal` $Q_0 = J_0 \circ S_0^{-1} \in
   \mathrm{O}(n)$ mapping the half-space $\{w_n > 0\}$ onto the tilted tangent half-space
   $\{y_n > \langle v, y' \rangle\}$ and the vertical axis $e_n$ onto the inward normal.
4. The detilted and radially localized height profile `localizedProfile` with uniform $C^1$, $C^2$,
   and $C^{2,\delta}$ estimates.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### Smooth Radial Cutoff and Derivative Helpers -/

section RadialCutoff

/-- Standard smooth radial bump on $\mathbb{R}^m$ equal to $1$ on $\overline{B(0, 1/2)}$ and
vanishing outside $B(0, 1)$. -/
def stdRadialBump (m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private lemma exists_radialBumpConst (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ x : EuclideanSpace ℝ (Fin m), ‖fderiv ℝ (stdRadialBump m) x‖ ≤ B) ∧
      (∀ x : EuclideanSpace ℝ (Fin m), ‖fderiv ℝ (fderiv ℝ (stdRadialBump m)) x‖ ≤ B) ∧
      (∀ x : EuclideanSpace ℝ (Fin m),
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (stdRadialBump m))) x‖ ≤ B) := by
  let β := stdRadialBump m
  have hcs : HasCompactSupport β := β.hasCompactSupport
  have hcd : ContDiff ℝ ∞ β := β.contDiff
  have h1_cd : ContDiff ℝ ∞ (fderiv ℝ β) := hcd.fderiv_right (by simp)
  have h2_cd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ β)) := h1_cd.fderiv_right (by simp)
  have h3_cd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (fderiv ℝ β))) := h2_cd.fderiv_right (by simp)
  obtain ⟨B₁, hB₁⟩ := h1_cd.continuous.bounded_above_of_compact_support (hcs.fderiv ℝ)
  obtain ⟨B₂, hB₂⟩ := h2_cd.continuous.bounded_above_of_compact_support ((hcs.fderiv ℝ).fderiv ℝ)
  obtain ⟨B₃, hB₃⟩ := h3_cd.continuous.bounded_above_of_compact_support
    (((hcs.fderiv ℝ).fderiv ℝ).fderiv ℝ)
  refine ⟨max 1 (max B₁ (max B₂ B₃)), le_max_left _ _, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hB₁ x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB₂ x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (hB₃ x).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Uniform dimensional constant $\ge 1$ bounding the first three Fréchet derivatives of
`stdRadialBump m`. -/
def radialBumpConst (m : ℕ) : ℝ :=
  Classical.choose (exists_radialBumpConst m)

theorem one_le_radialBumpConst (m : ℕ) : 1 ≤ radialBumpConst m :=
  (Classical.choose_spec (exists_radialBumpConst m)).1

theorem norm_fderiv_stdRadialBump_le (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (stdRadialBump m) x‖ ≤ radialBumpConst m :=
  (Classical.choose_spec (exists_radialBumpConst m)).2.1 x

theorem norm_fderiv_fderiv_stdRadialBump_le (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ (stdRadialBump m)) x‖ ≤ radialBumpConst m :=
  (Classical.choose_spec (exists_radialBumpConst m)).2.2.1 x

theorem norm_fderiv3_stdRadialBump_le (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (stdRadialBump m))) x‖ ≤ radialBumpConst m :=
  (Classical.choose_spec (exists_radialBumpConst m)).2.2.2 x

/-- Scaled smooth radial cutoff $\chi_\rho(z') = \beta_0(\rho^{-1} z')$ on $\mathbb{R}^m$. -/
def pnsRadCut (m : ℕ) (ρ : ℝ) (z' : EuclideanSpace ℝ (Fin m)) : ℝ :=
  stdRadialBump m (ρ⁻¹ • z')

theorem pns_cd_radCut (m : ℕ) (ρ : ℝ) : ContDiff ℝ ∞ (pnsRadCut m ρ) :=
  (stdRadialBump m).contDiff.comp (contDiff_id.const_smul ρ⁻¹)

theorem pnsRadCut_nonneg (m : ℕ) (ρ : ℝ) (z' : EuclideanSpace ℝ (Fin m)) :
    0 ≤ pnsRadCut m ρ z' := (stdRadialBump m).nonneg

theorem pnsRadCut_le_one (m : ℕ) (ρ : ℝ) (z' : EuclideanSpace ℝ (Fin m)) :
    pnsRadCut m ρ z' ≤ 1 := (stdRadialBump m).le_one

theorem abs_radialCutoff_le_one (m : ℕ) (ρ : ℝ) (z' : EuclideanSpace ℝ (Fin m)) :
    |pnsRadCut m ρ z'| ≤ 1 := by
  rw [abs_of_nonneg (pnsRadCut_nonneg m ρ z')]; exact pnsRadCut_le_one m ρ z'

theorem pnsRadCut_eq_one_norm_le {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {z' : EuclideanSpace ℝ (Fin m)} (hz : ‖z'‖ ≤ ρ / 2) :
    pnsRadCut m ρ z' = 1 := by
  refine (stdRadialBump m).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
  change ρ⁻¹ * ‖z'‖ ≤ 1 / 2
  have := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hρ.le)
  have hmul : ρ⁻¹ * (ρ / 2) = 1 / 2 := by field_simp
  linarith

theorem pnsRadCut_eq_zero_le_norm {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {z' : EuclideanSpace ℝ (Fin m)} (hz : ρ ≤ ‖z'‖) :
    pnsRadCut m ρ z' = 0 := by
  refine (stdRadialBump m).zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
  change (1 : ℝ) ≤ ρ⁻¹ * ‖z'‖
  have := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hρ.le)
  rwa [inv_mul_cancel₀ hρ.ne'] at this

theorem fderiv_radialCutoff_eq {m : ℕ} (ρ : ℝ) (z' : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (pnsRadCut m ρ) z' = ρ⁻¹ • fderiv ℝ (stdRadialBump m) (ρ⁻¹ • z') := by
  have hcd : ContDiff ℝ ∞ (stdRadialBump m) := (stdRadialBump m).contDiff
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ ρ⁻¹ • x)
      (ρ⁻¹ • ContinuousLinearMap.id ℝ _) z' := (hasFDerivAt_id z').const_smul ρ⁻¹
  have h2 : HasFDerivAt (stdRadialBump m) (fderiv ℝ (stdRadialBump m) (ρ⁻¹ • z')) (ρ⁻¹ • z') :=
    (hcd.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt (pnsRadCut m ρ)
      ((fderiv ℝ (stdRadialBump m) (ρ⁻¹ • z')).comp
        (ρ⁻¹ • ContinuousLinearMap.id ℝ _)) z' := h2.comp z' h1
  rw [hcomp.fderiv]
  ext v; simp

theorem fderiv_fderiv_radialCutoff_eq {m : ℕ} (ρ : ℝ) (z' : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (pnsRadCut m ρ)) z' =
      (ρ⁻¹ ^ 2) • fderiv ℝ (fderiv ℝ (stdRadialBump m)) (ρ⁻¹ • z') := by
  have hcd : ContDiff ℝ ∞ (stdRadialBump m) := (stdRadialBump m).contDiff
  have hcd1 : ContDiff ℝ ∞ (fderiv ℝ (stdRadialBump m)) := hcd.fderiv_right (by simp)
  have hfeq : fderiv ℝ (pnsRadCut m ρ) =
      fun x ↦ ρ⁻¹ • fderiv ℝ (stdRadialBump m) (ρ⁻¹ • x) :=
    funext fun x ↦ fderiv_radialCutoff_eq ρ x
  rw [hfeq]
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ ρ⁻¹ • x)
      (ρ⁻¹ • ContinuousLinearMap.id ℝ _) z' := (hasFDerivAt_id z').const_smul ρ⁻¹
  have h2 : HasFDerivAt (fderiv ℝ (stdRadialBump m))
      (fderiv ℝ (fderiv ℝ (stdRadialBump m)) (ρ⁻¹ • z')) (ρ⁻¹ • z') :=
    (hcd1.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt (fun x ↦ ρ⁻¹ • fderiv ℝ (stdRadialBump m) (ρ⁻¹ • x))
      (ρ⁻¹ • ((fderiv ℝ (fderiv ℝ (stdRadialBump m)) (ρ⁻¹ • z')).comp
        (ρ⁻¹ • ContinuousLinearMap.id ℝ _))) z' := (h2.comp z' h1).const_smul ρ⁻¹
  rw [hcomp.fderiv]
  ext v w; simp [sq, mul_assoc]

theorem norm_fderiv_radialCutoff_le {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (z' : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (pnsRadCut m ρ) z'‖ ≤ radialBumpConst m * ρ⁻¹ := by
  rw [fderiv_radialCutoff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ), mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_fderiv_stdRadialBump_le m _) (inv_nonneg.mpr hρ.le)

theorem norm_fderiv_fderiv_radialCutoff_le {m : ℕ} (ρ : ℝ)
    (z' : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ (pnsRadCut m ρ)) z'‖ ≤ radialBumpConst m * ρ⁻¹ ^ 2 := by
  rw [fderiv_fderiv_radialCutoff_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ρ⁻¹), mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_fderiv_fderiv_stdRadialBump_le m _) (sq_nonneg _)

theorem norm_fderiv_fderiv_radialCutoff_sub_le {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (a b : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ (pnsRadCut m ρ)) a - fderiv ℝ (fderiv ℝ (pnsRadCut m ρ)) b‖ ≤
      radialBumpConst m * ρ⁻¹ ^ 3 * ‖a - b‖ := by
  rw [fderiv_fderiv_radialCutoff_eq, fderiv_fderiv_radialCutoff_eq, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ρ⁻¹)]
  have hcd : ContDiff ℝ ∞ (stdRadialBump m) := (stdRadialBump m).contDiff
  have hcd1 : ContDiff ℝ ∞ (fderiv ℝ (stdRadialBump m)) := hcd.fderiv_right (by simp)
  have hcd2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (stdRadialBump m))) := hcd1.fderiv_right (by simp)
  have hmv : ‖fderiv ℝ (fderiv ℝ (stdRadialBump m)) (ρ⁻¹ • a) -
      fderiv ℝ (fderiv ℝ (stdRadialBump m)) (ρ⁻¹ • b)‖ ≤
      radialBumpConst m * ‖ρ⁻¹ • a - ρ⁻¹ • b‖ := by
    have hd : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin m))),
        DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (stdRadialBump m))) x := fun x _ ↦
      hcd2.differentiable (by simp) x
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le hd
      (fun x _ ↦ norm_fderiv3_stdRadialBump_le m x) (mem_univ _) (mem_univ _)
  have hsm : ‖ρ⁻¹ • a - ρ⁻¹ • b‖ = ρ⁻¹ * ‖a - b‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
  rw [hsm] at hmv
  calc ρ⁻¹ ^ 2 * ‖fderiv ℝ (fderiv ℝ (stdRadialBump m)) (ρ⁻¹ • a) -
          fderiv ℝ (fderiv ℝ (stdRadialBump m)) (ρ⁻¹ • b)‖
      ≤ ρ⁻¹ ^ 2 * (radialBumpConst m * (ρ⁻¹ * ‖a - b‖)) :=
        mul_le_mul_of_nonneg_left hmv (sq_nonneg _)
    _ = radialBumpConst m * ρ⁻¹ ^ 3 * ‖a - b‖ := by ring

private lemma eq_zero_of_eq_zero_on_gt_norm {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    {h : EuclideanSpace ℝ (Fin m) → F} (hh : Continuous h) {ρ : ℝ} (hρ : 0 < ρ)
    (hgt : ∀ x, ρ < ‖x‖ → h x = 0) {z' : EuclideanSpace ℝ (Fin m)} (hz : ρ ≤ ‖z'‖) :
    h z' = 0 := by
  rcases eq_or_lt_of_le hz with hEq | hlt
  · let seq : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ (1 + 1 / ((k : ℝ) + 1)) • z'
    have htend_sc : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
      simpa using h1.add tendsto_one_div_add_atTop_nhds_zero_nat
    have htend : Tendsto seq atTop (𝓝 z') := by
      simpa [seq, one_smul] using htend_sc.smul_const z'
    have hvals : ∀ k : ℕ, h (seq k) = 0 := fun k ↦ by
      refine hgt (seq k) ?_
      have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← hEq]
      nlinarith
    have hconst : Tendsto (h ∘ seq) atTop (𝓝 (0 : F)) := by
      have heq : (h ∘ seq) = fun _ ↦ (0 : F) := funext fun k ↦ hvals k
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hh.continuousAt.tendsto.comp htend) hconst
  · exact hgt z' hlt

theorem fderiv_radialCutoff_eq_zero_of_le_norm {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {z' : EuclideanSpace ℝ (Fin m)} (hz : ρ ≤ ‖z'‖) :
    fderiv ℝ (pnsRadCut m ρ) z' = 0 := by
  refine eq_zero_of_eq_zero_on_gt_norm ((pns_cd_radCut m ρ).continuous_fderiv (by simp))
    hρ (fun x hx ↦ ?_) hz
  have hev : pnsRadCut m ρ =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact pnsRadCut_eq_zero_le_norm hρ (le_of_lt hy)
  rw [hev.fderiv_eq, fderiv_fun_const]; rfl

theorem fderiv_fderiv_radialCutoff_eq_zero_of_le_norm {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {z' : EuclideanSpace ℝ (Fin m)} (hz : ρ ≤ ‖z'‖) :
    fderiv ℝ (fderiv ℝ (pnsRadCut m ρ)) z' = 0 := by
  have hcd1 : ContDiff ℝ ∞ (fderiv ℝ (pnsRadCut m ρ)) :=
    (pns_cd_radCut m ρ).fderiv_right (by simp)
  refine eq_zero_of_eq_zero_on_gt_norm (hcd1.continuous_fderiv (by simp)) hρ (fun x hx ↦ ?_) hz
  have hev : fderiv ℝ (pnsRadCut m ρ) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact fderiv_radialCutoff_eq_zero_of_le_norm hρ (le_of_lt hy)
  rw [hev.fderiv_eq, fderiv_fun_const]; rfl

/-! ### Reusable Linear Composition, Product, and Gradient Derivative Lemmas -/

theorem fderiv_clm_comp_clm {E E₁ F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L₁ : F →L[ℝ] G) (L₂ : E →L[ℝ] E₁) {h : E₁ → F} (hh : ContDiff ℝ 2 h) (w : E) :
    fderiv ℝ (fun z ↦ L₁ (h (L₂ z))) w = L₁.comp ((fderiv ℝ h (L₂ w)).comp L₂) := by
  have hd : HasFDerivAt h (fderiv ℝ h (L₂ w)) (L₂ w) :=
    (hh.differentiable (by norm_num) (L₂ w)).hasFDerivAt
  exact (L₁.hasFDerivAt.comp w (hd.comp w L₂.hasFDerivAt)).fderiv

theorem fderiv_fderiv_clm_comp_clm_apply {E E₁ F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L₁ : F →L[ℝ] G) (L₂ : E →L[ℝ] E₁) {h : E₁ → F} (hh : ContDiff ℝ 2 h) (w u v : E) :
    fderiv ℝ (fderiv ℝ (fun z ↦ L₁ (h (L₂ z)))) w u v =
      L₁ (fderiv ℝ (fderiv ℝ h) (L₂ w) (L₂ u) (L₂ v)) := by
  let Φ : (E₁ →L[ℝ] F) →L[ℝ] (E →L[ℝ] G) :=
    (ContinuousLinearMap.compL ℝ E F G L₁).comp
      ((ContinuousLinearMap.compL ℝ E E₁ F).flip L₂)
  have hfeq : fderiv ℝ (fun z ↦ L₁ (h (L₂ z))) = Φ ∘ fderiv ℝ h ∘ L₂ :=
    funext fun z ↦ by
      rw [fderiv_clm_comp_clm L₁ L₂ hh z]; rfl
  rw [hfeq]
  have hd : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (L₂ w)) (L₂ w) :=
    ((hh.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      one_ne_zero (L₂ w)).hasFDerivAt
  rw [(Φ.hasFDerivAt.comp w (hd.comp w L₂.hasFDerivAt)).fderiv]
  rfl

theorem norm_fderiv_clm_comp_clm_le {E E₁ F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L₁ : F →L[ℝ] G} {L₂ : E →L[ℝ] E₁} (hL₁ : ‖L₁‖ ≤ 1) (hL₂ : ‖L₂‖ ≤ 1)
    {h : E₁ → F} (hh : ContDiff ℝ 2 h) (w : E) :
    ‖fderiv ℝ (fun z ↦ L₁ (h (L₂ z))) w‖ ≤ ‖fderiv ℝ h (L₂ w)‖ := by
  rw [fderiv_clm_comp_clm L₁ L₂ hh w]
  calc ‖L₁.comp ((fderiv ℝ h (L₂ w)).comp L₂)‖
      ≤ ‖L₁‖ * ‖(fderiv ℝ h (L₂ w)).comp L₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖fderiv ℝ h (L₂ w)‖ * ‖L₂‖) :=
        mul_le_mul hL₁ (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖fderiv ℝ h (L₂ w)‖ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL₂ (norm_nonneg _)) zero_le_one
    _ = ‖fderiv ℝ h (L₂ w)‖ := by ring

theorem norm_fderiv_fderiv_clm_comp_clm_le {E E₁ F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L₁ : F →L[ℝ] G} {L₂ : E →L[ℝ] E₁} (hL₁ : ‖L₁‖ ≤ 1) (hL₂ : ‖L₂‖ ≤ 1)
    {h : E₁ → F} (hh : ContDiff ℝ 2 h) (w : E) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ L₁ (h (L₂ z)))) w‖ ≤ ‖fderiv ℝ (fderiv ℝ h) (L₂ w)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_fderiv_clm_comp_clm_apply L₁ L₂ hh w u v]
  have hu : ‖L₂ u‖ ≤ ‖u‖ := (L₂.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) hL₂)
  have hv : ‖L₂ v‖ ≤ ‖v‖ := (L₂.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hL₂)
  calc ‖L₁ (fderiv ℝ (fderiv ℝ h) (L₂ w) (L₂ u) (L₂ v))‖
      ≤ ‖L₁‖ * ‖fderiv ℝ (fderiv ℝ h) (L₂ w) (L₂ u) (L₂ v)‖ := L₁.le_opNorm _
    _ ≤ 1 * (‖fderiv ℝ (fderiv ℝ h) (L₂ w) (L₂ u)‖ * ‖L₂ v‖) :=
        mul_le_mul hL₁ ((fderiv ℝ (fderiv ℝ h) (L₂ w) (L₂ u)).le_opNorm _) (norm_nonneg _)
          zero_le_one
    _ ≤ 1 * ((‖fderiv ℝ (fderiv ℝ h) (L₂ w)‖ * ‖L₂ u‖) * ‖L₂ v‖) := by
        rw [one_mul, one_mul]
        exact mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ h) (L₂ w)).le_opNorm _)
          (norm_nonneg _)
    _ ≤ ‖fderiv ℝ (fderiv ℝ h) (L₂ w)‖ * ‖u‖ * ‖v‖ := by
        rw [one_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) hv (norm_nonneg _)
          (by positivity)

theorem norm_fderiv_fderiv_clm_comp_clm_sub_le {E E₁ F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L₁ : F →L[ℝ] G} {L₂ : E →L[ℝ] E₁} (hL₁ : ‖L₁‖ ≤ 1) (hL₂ : ‖L₂‖ ≤ 1)
    {h : E₁ → F} (hh : ContDiff ℝ 2 h) (a b : E) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ L₁ (h (L₂ z)))) a -
        fderiv ℝ (fderiv ℝ (fun z ↦ L₁ (h (L₂ z)))) b‖ ≤
      ‖fderiv ℝ (fderiv ℝ h) (L₂ a) - fderiv ℝ (fderiv ℝ h) (L₂ b)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let D := fderiv ℝ (fderiv ℝ h) (L₂ a) - fderiv ℝ (fderiv ℝ h) (L₂ b)
  have happ : (fderiv ℝ (fderiv ℝ (fun z ↦ L₁ (h (L₂ z)))) a -
      fderiv ℝ (fderiv ℝ (fun z ↦ L₁ (h (L₂ z)))) b) u v =
      L₁ (D (L₂ u) (L₂ v)) := by
    simp only [D, sub_apply, fderiv_fderiv_clm_comp_clm_apply L₁ L₂ hh, map_sub]
  rw [happ]
  have hu : ‖L₂ u‖ ≤ ‖u‖ := (L₂.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) hL₂)
  have hv : ‖L₂ v‖ ≤ ‖v‖ := (L₂.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hL₂)
  calc ‖L₁ (D (L₂ u) (L₂ v))‖
      ≤ ‖L₁‖ * ‖D (L₂ u) (L₂ v)‖ := L₁.le_opNorm _
    _ ≤ 1 * (‖D (L₂ u)‖ * ‖L₂ v‖) :=
        mul_le_mul hL₁ ((D (L₂ u)).le_opNorm _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * ((‖D‖ * ‖L₂ u‖) * ‖L₂ v‖) := by
        rw [one_mul, one_mul]
        exact mul_le_mul_of_nonneg_right (D.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖D‖ * ‖u‖ * ‖v‖ := by
        rw [one_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) hv (norm_nonneg _)
          (by positivity)

theorem inner_gradient_eq_fderiv {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x v : EuclideanSpace ℝ (Fin m)) :
    ⟪gradient f x, v⟫_ℝ = fderiv ℝ f x v := by
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (fderiv ℝ f x))) v =
    fderiv ℝ f x v
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem norm_gradient_eq_norm_fderiv {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (z' : EuclideanSpace ℝ (Fin m)) :
    ‖gradient f z'‖ = ‖fderiv ℝ f z'‖ := by
  change ‖(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f z')‖ = ‖fderiv ℝ f z'‖
  exact (InnerProductSpace.toDual ℝ _).symm.norm_map _

theorem fderiv_neg_gradient_eq {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ 2 f) (z' : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun x ↦ -gradient f x) z' =
      (-(InnerProductSpace.toDual ℝ _).symm.toLinearIsometry.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ f) z') := by
  have hfeq : (fun x ↦ -gradient f x) =
      fun x ↦ (-(InnerProductSpace.toDual ℝ _).symm.toLinearIsometry.toContinuousLinearMap)
        (fderiv ℝ f x) :=
    funext fun _ ↦ rfl
  rw [hfeq]
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z') z' :=
    ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero z')
      |>.hasFDerivAt
  exact (ContinuousLinearMap.hasFDerivAt _ |>.comp z' hd).fderiv

theorem norm_fderiv_neg_gradient_le {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ 2 f) (z' : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fun x ↦ -gradient f x) z'‖ ≤ ‖fderiv ℝ (fderiv ℝ f) z'‖ := by
  rw [fderiv_neg_gradient_eq hf z']
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hn : ‖-(InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin m))).symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 := by
    rw [norm_neg]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (by rw [one_mul])

theorem norm_fderiv_neg_gradient_sub_le {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ 2 f) (a b : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fun x ↦ -gradient f x) a - fderiv ℝ (fun x ↦ -gradient f x) b‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) b‖ := by
  rw [fderiv_neg_gradient_eq hf a, fderiv_neg_gradient_eq hf b, ← ContinuousLinearMap.comp_sub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hn : ‖-(InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin m))).symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 := by
    rw [norm_neg]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (by rw [one_mul])

theorem opNorm_comp_le_one {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L₁ : F →L[ℝ] G} {L₂ : E →L[ℝ] F} (h₁ : ‖L₁‖ ≤ 1) (h₂ : ‖L₂‖ ≤ 1) :
    ‖L₁.comp L₂‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one).trans (by norm_num)

theorem opNorm_linearIsometryEquiv_le_one {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    ‖e.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    change ‖e x‖ ≤ 1 * ‖x‖
    rw [one_mul, e.norm_map]

theorem norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one (fderiv ℝ f), norm_iteratedFDeriv_fderiv]

theorem pns_nfdf_sub_le_iter2 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (a b : E) :
    ‖fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) b‖ ≤
      ‖iteratedFDeriv ℝ 2 f a - iteratedFDeriv ℝ 2 f b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have happ : (fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) b) v w =
      (iteratedFDeriv ℝ 2 f a - iteratedFDeriv ℝ 2 f b) ![v, w] := by
    simp [iteratedFDeriv_two_apply]
  rw [happ]
  refine ((iteratedFDeriv ℝ 2 f a - iteratedFDeriv ℝ 2 f b).le_opNorm ![v, w]).trans ?_
  simp [Fin.prod_univ_two, mul_assoc]

theorem fderiv_mul_real_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (x : E) :
    fderiv ℝ (fun z ↦ a z * b z) x = a x • fderiv ℝ b x + b x • fderiv ℝ a x :=
  ((ha.differentiable (by norm_num) x).hasFDerivAt.fun_mul
    (hb.differentiable (by norm_num) x).hasFDerivAt).fderiv

theorem fderiv_fderiv_mul_real_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (x : E) :
    fderiv ℝ (fderiv ℝ (fun z ↦ a z * b z)) x =
      (a x • fderiv ℝ (fderiv ℝ b) x + (fderiv ℝ a x).smulRight (fderiv ℝ b x)) +
      (b x • fderiv ℝ (fderiv ℝ a) x + (fderiv ℝ b x).smulRight (fderiv ℝ a x)) := by
  have hfeq : fderiv ℝ (fun z ↦ a z * b z) = fun z ↦ a z • fderiv ℝ b z + b z • fderiv ℝ a z :=
    funext fun z ↦ fderiv_mul_real_eq ha hb z
  rw [hfeq]
  have hda : HasFDerivAt a (fderiv ℝ a x) x := (ha.differentiable (by norm_num) x).hasFDerivAt
  have hdb : HasFDerivAt b (fderiv ℝ b x) x := (hb.differentiable (by norm_num) x).hasFDerivAt
  have hdda : HasFDerivAt (fderiv ℝ a) (fderiv ℝ (fderiv ℝ a) x) x :=
    ((ha.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero x)
      |>.hasFDerivAt
  have hddb : HasFDerivAt (fderiv ℝ b) (fderiv ℝ (fderiv ℝ b) x) x :=
    ((hb.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero x)
      |>.hasFDerivAt
  exact ((hda.fun_smul hddb).fun_add (hdb.fun_smul hdda)).fderiv

end RadialCutoff

/-! ### Orthogonal Detilting Isometry $Q_0 = J_0 \circ S_0^{-1} \in \mathrm{O}(n)$ -/

section OrthogonalDetilt

variable {n : ℕ}

/-- The last coordinate unit basis vector $e_{n-1} \in \mathbb{R}^n$ (when $n > 0$). -/
def verticalBasisVec (hn : 0 < n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (1 : ℝ)

theorem tangentialCoord_verticalBasisVec (hn : 0 < n) :
    tangentialCoord (verticalBasisVec hn) = 0 := by
  ext i
  have hne : (⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n) ≠
      ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  simp [verticalBasisVec, tangentialCoord_apply, EuclideanSpace.single, hne]

theorem verticalCoord_verticalBasisVec (hn : 0 < n) :
    verticalCoord (verticalBasisVec hn) = 1 := by
  simp [verticalBasisVec, verticalCoord_apply_of_pos hn, EuclideanSpace.single]

/-- Continuous linear tangential projection $\mathbb{R}^n \to_L \mathbb{R}^{n-1}$. -/
def tanProjCLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  LinearMap.mkContinuous
    { toFun := tangentialCoord
      map_add' := tangentialCoord_add
      map_smul' := fun c x ↦ by ext i; simp [tangentialCoord_apply] }
    1 (fun x ↦ by simpa using norm_tangentialCoord_le x)

theorem tanProjCLM_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    tanProjCLM n x = tangentialCoord x := by rfl

theorem opNorm_tanProjCLM_le (n : ℕ) : ‖tanProjCLM n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Continuous linear vertical projection $\mathbb{R}^n \to_L \mathbb{R}$. -/
def vertProjCLM (hn : 0 < n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

theorem vertProjCLM_apply (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    vertProjCLM hn x = verticalCoord x := by
  simp [vertProjCLM, verticalCoord_apply_of_pos hn]

theorem opNorm_vertProjCLM_le (hn : 0 < n) : ‖vertProjCLM hn‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [vertProjCLM] using PiLp.norm_apply_le x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

/-- Continuous linear tangential embedding $y' \mapsto (y', 0)$ into $\mathbb{R}^n$. -/
def injTanCLM (hn : 0 < n) : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun y' ↦ @euclideanSplitJoin n y' 0
      map_add' := fun a b ↦ by
        ext i
        rw [PiLp.add_apply, euclideanSplitJoin_apply, euclideanSplitJoin_apply,
          euclideanSplitJoin_apply]
        split_ifs <;> simp
      map_smul' := fun c a ↦ by
        ext i
        rw [RingHom.id_apply, PiLp.smul_apply, euclideanSplitJoin_apply, euclideanSplitJoin_apply]
        split_ifs <;> simp }
    1 (fun y' ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      change ‖@euclideanSplitJoin n y' 0‖ ^ 2 ≤ ‖y'‖ ^ 2
      rw [norm_sq_euclideanSplitJoin hn]
      simp)

theorem injTanCLM_apply (hn : 0 < n) (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    injTanCLM hn y' = @euclideanSplitJoin n y' 0 := by rfl

theorem opNorm_injTanCLM_le (hn : 0 < n) : ‖injTanCLM hn‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Continuous linear vertical embedding $t \mapsto (0, t)$ into $\mathbb{R}^n$. -/
def injVertCLM (hn : 0 < n) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun t ↦ @euclideanSplitJoin n 0 t
      map_add' := fun a b ↦ by
        ext i
        rw [PiLp.add_apply, euclideanSplitJoin_apply, euclideanSplitJoin_apply,
          euclideanSplitJoin_apply]
        split_ifs <;> simp
      map_smul' := fun c a ↦ by
        ext i
        rw [RingHom.id_apply, PiLp.smul_apply, euclideanSplitJoin_apply, euclideanSplitJoin_apply]
        split_ifs <;> simp }
    1 (fun t ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      change ‖@euclideanSplitJoin n 0 t‖ ^ 2 ≤ ‖t‖ ^ 2
      rw [norm_sq_euclideanSplitJoin hn]
      simp [Real.norm_eq_abs])

@[simp]
theorem injVertCLM_apply (hn : 0 < n) (t : ℝ) :
    injVertCLM hn t = @euclideanSplitJoin n 0 t := by rfl

theorem opNorm_injVertCLM_le (hn : 0 < n) : ‖injVertCLM hn‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem euclideanSplitJoin_eq_injTan_add_injVert (hn : 0 < n)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    @euclideanSplitJoin n y' t = injTanCLM hn y' + injVertCLM hn t := by
  ext i
  change (@euclideanSplitJoin n y' t).ofLp i =
    (@euclideanSplitJoin n y' 0 + @euclideanSplitJoin n 0 t).ofLp i
  rw [PiLp.add_apply, euclideanSplitJoin_apply, euclideanSplitJoin_apply, euclideanSplitJoin_apply]
  split_ifs <;> simp

/-- Normalization factor $s = \sqrt{1 + \|v\|^2} \ge 1$ for a slope vector $v \in \mathbb{R}^{n-1}$.
-/
def detiltFactor {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (1 + ‖v‖ ^ 2)

theorem one_le_detiltFactor {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : 1 ≤ detiltFactor v := by
  rw [detiltFactor]
  conv_lhs => rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖v‖])

theorem detiltFactor_pos {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : 0 < detiltFactor v :=
  lt_of_lt_of_le zero_lt_one (one_le_detiltFactor v)

theorem detiltFactor_sq {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    detiltFactor v ^ 2 = 1 + ‖v‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Tangential contraction $P^{-1}(w') = w' - \frac{\langle v, w' \rangle}{s(s+1)} v$ on
$\mathbb{R}^m$, where $s = \sqrt{1 + \|v\|^2}$. -/
def detiltTanInv {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ContinuousLinearMap.id ℝ _ -
    ((detiltFactor v * (detiltFactor v + 1))⁻¹ •
      (InnerProductSpace.toDual ℝ _ v).smulRight v)

/-- Inverse tangential map $P(z') = z' + \frac{\langle v, z' \rangle}{s+1} v$. -/
def detiltTan {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ContinuousLinearMap.id ℝ _ +
    ((detiltFactor v + 1)⁻¹ • (InnerProductSpace.toDual ℝ _ v).smulRight v)

theorem detiltTanInv_apply {m : ℕ} (v w' : EuclideanSpace ℝ (Fin m)) :
    detiltTanInv v w' = w' - (⟪v, w'⟫_ℝ / (detiltFactor v * (detiltFactor v + 1))) • v := by
  simp only [detiltTanInv, sub_apply, ContinuousLinearMap.id_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    InnerProductSpace.toDual_apply_apply, smul_smul, div_eq_inv_mul]

theorem detiltTan_apply {m : ℕ} (v z' : EuclideanSpace ℝ (Fin m)) :
    detiltTan v z' = z' + (⟪v, z'⟫_ℝ / (detiltFactor v + 1)) • v := by
  simp only [detiltTan, add_apply, ContinuousLinearMap.id_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    InnerProductSpace.toDual_apply_apply, smul_smul, div_eq_inv_mul]

theorem inner_v_detiltTanInv {m : ℕ} (v w' : EuclideanSpace ℝ (Fin m)) :
    ⟪v, detiltTanInv v w'⟫_ℝ = ⟪v, w'⟫_ℝ / detiltFactor v := by
  rw [detiltTanInv_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  set s := detiltFactor v
  have hs : 0 < s := detiltFactor_pos v
  have hs1 : 0 < s + 1 := by linarith
  have hsq : ‖v‖ ^ 2 = s ^ 2 - 1 := by linarith [detiltFactor_sq v]
  rw [hsq]
  field_simp
  ring

theorem norm_sq_detiltTanInv_add {m : ℕ} (v w' : EuclideanSpace ℝ (Fin m)) :
    ‖detiltTanInv v w'‖ ^ 2 + (⟪v, detiltTanInv v w'⟫_ℝ) ^ 2 = ‖w'‖ ^ 2 := by
  rw [inner_v_detiltTanInv, detiltTanInv_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_right, real_inner_comm w' v]
  set s := detiltFactor v
  have hs : 0 < s := detiltFactor_pos v
  have hs1 : 0 < s + 1 := by linarith
  have hsq : ‖v‖ ^ 2 = s ^ 2 - 1 := by linarith [detiltFactor_sq v]
  rw [hsq]
  field_simp
  ring

theorem opNorm_detiltTanInv_le {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖detiltTanInv v‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w' ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  linarith [norm_sq_detiltTanInv_add v w', sq_nonneg (⟪v, detiltTanInv v w'⟫_ℝ)]

theorem detiltTan_detiltTanInv {m : ℕ} (v w' : EuclideanSpace ℝ (Fin m)) :
    detiltTan v (detiltTanInv v w') = w' := by
  rw [detiltTan_apply, inner_v_detiltTanInv, detiltTanInv_apply, sub_add_eq_add_sub,
    add_sub_assoc]
  set s := detiltFactor v
  have hs : 0 < s := detiltFactor_pos v
  have hs1 : 0 < s + 1 := by linarith
  have hcoef : ⟪v, w'⟫_ℝ / s / (s + 1) - ⟪v, w'⟫_ℝ / (s * (s + 1)) = 0 := by field_simp; ring
  have hzero : (⟪v, w'⟫_ℝ / s / (s + 1)) • v - (⟪v, w'⟫_ℝ / (s * (s + 1))) • v = 0 := by
    rw [← sub_smul, hcoef, zero_smul]
  rw [hzero, add_zero]

theorem detiltTanInv_detiltTan {m : ℕ} (v z' : EuclideanSpace ℝ (Fin m)) :
    detiltTanInv v (detiltTan v z') = z' := by
  have hin : ⟪v, detiltTan v z'⟫_ℝ = detiltFactor v * ⟪v, z'⟫_ℝ := by
    rw [detiltTan_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    set s := detiltFactor v
    have hs : 0 < s := detiltFactor_pos v
    have hs1 : 0 < s + 1 := by linarith
    have hsq : ‖v‖ ^ 2 = s ^ 2 - 1 := by linarith [detiltFactor_sq v]
    rw [hsq]
    field_simp
    ring
  rw [detiltTanInv_apply, hin, detiltTan_apply, add_sub_assoc]
  set s := detiltFactor v
  have hs : 0 < s := detiltFactor_pos v
  have hs1 : 0 < s + 1 := by linarith
  have hcoef : ⟪v, z'⟫_ℝ / (s + 1) - s * ⟪v, z'⟫_ℝ / (s * (s + 1)) = 0 := by field_simp; ring
  have hzero : (⟪v, z'⟫_ℝ / (s + 1)) • v - (s * ⟪v, z'⟫_ℝ / (s * (s + 1))) • v = 0 := by
    rw [← sub_smul, hcoef, zero_smul]
  rw [hzero, add_zero]

/-- Scaled tangential-normal map $S_0^{-1}(w', w_n) = (P^{-1} w', s^{-1} w_n)$ into
$\mathbb{R}^{n-1} \times \mathbb{R}$ with operator norm $\le 1$. -/
def detiltScaleInv (hn : 0 < n) (v : EuclideanSpace ℝ (Fin (n - 1))) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :=
  ((detiltTanInv v).comp (tanProjCLM n)).prod ((detiltFactor v)⁻¹ • vertProjCLM hn)

theorem detiltScaleInv_apply (hn : 0 < n) (v : EuclideanSpace ℝ (Fin (n - 1)))
    (w : EuclideanSpace ℝ (Fin n)) :
    detiltScaleInv hn v w =
      (detiltTanInv v (tangentialCoord w), (detiltFactor v)⁻¹ * verticalCoord w) := by
  simp [detiltScaleInv, tanProjCLM, vertProjCLM_apply]

theorem opNorm_detiltScaleInv_le (hn : 0 < n) (v : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖detiltScaleInv hn v‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul, detiltScaleInv_apply, Prod.norm_def, max_le_iff]
  constructor
  · exact ((detiltTanInv v).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (opNorm_detiltTanInv_le v)).trans
        (norm_tangentialCoord_le w))
  · have hinv : (detiltFactor v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_detiltFactor v)
    have hv : |verticalCoord w| ≤ ‖w‖ := by
      simpa [vertProjCLM_apply hn] using
        ((vertProjCLM hn).le_opNorm w).trans
          (mul_le_of_le_one_left (norm_nonneg w) (opNorm_vertProjCLM_le hn))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (detiltFactor_pos v))]
    exact (mul_le_of_le_one_left (abs_nonneg _) hinv).trans hv

/-- Exact orthogonal detilting linear isometry $Q_0 = J_0 \circ S_0^{-1} \in \mathrm{O}(n)$
mapping $(w', w_n)$ to $(z' - z_n v,\; z_n + \langle v, z' \rangle)$ with $z' = P^{-1} w'$ and
$z_n = s^{-1} w_n$. -/
def detiltOrthogonal (hn : 0 < n) (v : EuclideanSpace ℝ (Fin (n - 1))) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun w :=
    let z' := detiltTanInv v (tangentialCoord w)
    let zₙ := (detiltFactor v)⁻¹ * verticalCoord w
    @euclideanSplitJoin n (z' - zₙ • v) (zₙ + ⟪v, z'⟫_ℝ)
  invFun y :=
    let t := (verticalCoord y - ⟪v, tangentialCoord y⟫_ℝ) / detiltFactor v ^ 2
    @euclideanSplitJoin n (detiltTan v (tangentialCoord y + t • v)) (detiltFactor v * t)
  map_add' x y := by
    dsimp only
    ext i
    rw [PiLp.add_apply, euclideanSplitJoin_apply, euclideanSplitJoin_apply,
      euclideanSplitJoin_apply]
    simp only [tangentialCoord_add, verticalCoord_add, map_add, mul_add, add_smul,
      inner_add_right, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  map_smul' c x := by
    dsimp only
    have htan_smul : tangentialCoord (c • x) = c • tangentialCoord x := by
      ext i; simp [tangentialCoord_apply]
    have hvert_smul : verticalCoord (c • x) = c * verticalCoord x := by
      simp [verticalCoord_apply_of_pos hn]
    ext i
    rw [RingHom.id_apply, PiLp.smul_apply, euclideanSplitJoin_apply, euclideanSplitJoin_apply]
    simp only [htan_smul, hvert_smul, map_smul, inner_smul_right,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    split_ifs <;> ring
  left_inv w := by
    dsimp only
    set s := detiltFactor v
    have hs : 0 < s := detiltFactor_pos v
    have hsq : 1 + ‖v‖ ^ 2 = s ^ 2 := (detiltFactor_sq v).symm
    set z' := detiltTanInv v (tangentialCoord w)
    set zₙ := s⁻¹ * verticalCoord w
    have htan : tangentialCoord (@euclideanSplitJoin n (z' - zₙ • v) (zₙ + ⟪v, z'⟫_ℝ)) =
        z' - zₙ • v := tangentialCoord_euclideanSplitJoin _ _
    have hvert : verticalCoord (@euclideanSplitJoin n (z' - zₙ • v) (zₙ + ⟪v, z'⟫_ℝ)) =
        zₙ + ⟪v, z'⟫_ℝ := verticalCoord_euclideanSplitJoin hn _ _
    rw [htan, hvert]
    have ht_eq : (zₙ + ⟪v, z'⟫_ℝ - ⟪v, z' - zₙ • v⟫_ℝ) / s ^ 2 = zₙ := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hnum : zₙ + ⟪v, z'⟫_ℝ - (⟪v, z'⟫_ℝ - zₙ * ‖v‖ ^ 2) = zₙ * (1 + ‖v‖ ^ 2) := by ring
      rw [hnum, hsq]
      field_simp
    rw [ht_eq, sub_add_cancel, detiltTan_detiltTanInv]
    have hvn : s * zₙ = verticalCoord w := by simp only [zₙ]; field_simp
    rw [hvn, euclideanSplitJoin_tangentialCoord_verticalCoord]
  right_inv y := by
    dsimp only
    set s := detiltFactor v
    have hs : 0 < s := detiltFactor_pos v
    have hsq : 1 + ‖v‖ ^ 2 = s ^ 2 := (detiltFactor_sq v).symm
    set t := (verticalCoord y - ⟪v, tangentialCoord y⟫_ℝ) / s ^ 2
    rw [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hn,
      detiltTanInv_detiltTan]
    have hst : s⁻¹ * (s * t) = t := by field_simp
    rw [hst, add_sub_cancel_right]
    have hyn : t + ⟪v, tangentialCoord y + t • v⟫_ℝ = verticalCoord y := by
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have : t + (⟪v, tangentialCoord y⟫_ℝ + t * ‖v‖ ^ 2) =
          t * (1 + ‖v‖ ^ 2) + ⟪v, tangentialCoord y⟫_ℝ := by ring
      rw [this, hsq]
      simp only [t]; field_simp; ring
    rw [hyn, euclideanSplitJoin_tangentialCoord_verticalCoord]
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    set s := detiltFactor v
    have hs : 0 < s := detiltFactor_pos v
    have hsq : 1 + ‖v‖ ^ 2 = s ^ 2 := (detiltFactor_sq v).symm
    set z' := detiltTanInv v (tangentialCoord w)
    set zₙ := s⁻¹ * verticalCoord w
    change ‖@euclideanSplitJoin n (z' - zₙ • v) (zₙ + ⟪v, z'⟫_ℝ)‖ ^ 2 = ‖w‖ ^ 2
    rw [norm_sq_euclideanSplitJoin hn, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, real_inner_smul_right, real_inner_comm v z']
    have hcombine : ‖z'‖ ^ 2 - 2 * (zₙ * ⟪v, z'⟫_ℝ) + zₙ ^ 2 * ‖v‖ ^ 2 + (zₙ + ⟪v, z'⟫_ℝ) ^ 2 =
        (‖z'‖ ^ 2 + (⟪v, z'⟫_ℝ) ^ 2) + zₙ ^ 2 * (1 + ‖v‖ ^ 2) := by ring
    rw [hcombine, norm_sq_detiltTanInv_add, hsq]
    have hzsq : zₙ ^ 2 * s ^ 2 = verticalCoord w ^ 2 := by
      simp only [zₙ]; field_simp
    rw [hzsq, ← norm_sq_euclideanSplitJoin hn, euclideanSplitJoin_tangentialCoord_verticalCoord]

theorem detiltOrthogonal_apply (hn : 0 < n) (v : EuclideanSpace ℝ (Fin (n - 1)))
    (w : EuclideanSpace ℝ (Fin n)) :
    detiltOrthogonal hn v w =
      @euclideanSplitJoin n
        (detiltTanInv v (tangentialCoord w) - ((detiltFactor v)⁻¹ * verticalCoord w) • v)
        ((detiltFactor v)⁻¹ * verticalCoord w + ⟪v, detiltTanInv v (tangentialCoord w)⟫_ℝ) := by
  rfl

theorem detiltOrthogonal_apply_verticalBasisVec (hn : 0 < n)
    (v : EuclideanSpace ℝ (Fin (n - 1))) :
    detiltOrthogonal hn v (verticalBasisVec hn) =
      (-(detiltFactor v)⁻¹) • @euclideanSplitJoin n v (-1) := by
  rw [detiltOrthogonal_apply, tangentialCoord_verticalBasisVec, verticalCoord_verticalBasisVec,
    map_zero, inner_zero_right, mul_one, zero_sub, add_zero]
  ext i
  simp only [euclideanSplitJoin_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  split_ifs <;> ring

end OrthogonalDetilt

/-! ### Detilted and Radially Localized Height Profiles -/

section LocalizedProfile

/-- Detilted height profile $\psi_0(z') = \psi(z') - \langle \nabla\psi(0), z' \rangle$ with
$\psi_0(0) = 0$ and $\nabla\psi_0(0) = 0$. -/
def detiltedProfile {m : ℕ} (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    (z' : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ψ z' - ⟪gradient ψ 0, z'⟫_ℝ

theorem detiltedProfile_apply {m : ℕ} (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    (z' : EuclideanSpace ℝ (Fin m)) :
    detiltedProfile ψ z' = ψ z' - ⟪gradient ψ 0, z'⟫_ℝ := by rfl

/-- Localized detilted profile $\psi_t(z') = \chi_\rho(z') \psi_0(z')$. -/
def localizedProfile {m : ℕ} (ρ : ℝ) (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    (z' : EuclideanSpace ℝ (Fin m)) : ℝ :=
  pnsRadCut m ρ z' * detiltedProfile ψ z'

theorem localizedProfile_apply {m : ℕ} (ρ : ℝ) (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    (z' : EuclideanSpace ℝ (Fin m)) :
    localizedProfile ρ ψ z' = pnsRadCut m ρ z' * detiltedProfile ψ z' := by rfl

theorem contDiff_two_detiltedProfile {m : ℕ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 2 (detiltedProfile ψ) :=
  hψ.sub (InnerProductSpace.toDual ℝ _ (gradient ψ 0)).contDiff

theorem fderiv_detiltedProfile_eq {m : ℕ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (z' : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (detiltedProfile ψ) z' =
      fderiv ℝ ψ z' - InnerProductSpace.toDual ℝ _ (gradient ψ 0) :=
  ((hψ.differentiable (by norm_num) z').hasFDerivAt.fun_sub
    (InnerProductSpace.toDual ℝ _ (gradient ψ 0)).hasFDerivAt).fderiv

theorem fderiv_detiltedProfile_zero {m : ℕ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) : fderiv ℝ (detiltedProfile ψ) 0 = 0 := by
  rw [fderiv_detiltedProfile_eq hψ 0]
  ext v
  simp only [sub_apply, InnerProductSpace.toDual_apply_apply,
    inner_gradient_eq_fderiv, sub_self, zero_apply]

theorem fderiv_fderiv_detiltedProfile_eq {m : ℕ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (z' : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (detiltedProfile ψ)) z' = fderiv ℝ (fderiv ℝ ψ) z' := by
  have heq : fderiv ℝ (detiltedProfile ψ) =
      fun x ↦ fderiv ℝ ψ x - InnerProductSpace.toDual ℝ _ (gradient ψ 0) :=
    funext fun x ↦ fderiv_detiltedProfile_eq hψ x
  rw [heq]
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) z' :=
    (hψ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero z'
  exact (hd.hasFDerivAt.fun_sub (hasFDerivAt_const _ z')).fderiv.trans (sub_zero _)

theorem norm_fderiv_detiltedProfile_le {m : ℕ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) {M : ℝ} (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ M)
    (z' : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (detiltedProfile ψ) z'‖ ≤ M * ‖z'‖ := by
  have hd : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin m))),
      DifferentiableAt ℝ (fderiv ℝ (detiltedProfile ψ)) x := fun x _ ↦
    ((contDiff_two_detiltedProfile hψ).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero x
  have hbd : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin m))),
      ‖fderiv ℝ (fderiv ℝ (detiltedProfile ψ)) x‖ ≤ M := fun x _ ↦ by
    rw [fderiv_fderiv_detiltedProfile_eq hψ, norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two]
    exact hM₂ x
  simpa [fderiv_detiltedProfile_zero hψ] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le hd hbd (mem_univ 0) (mem_univ z')

theorem abs_detiltedProfile_le {m : ℕ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ0 : ψ 0 = 0) (hψ : ContDiff ℝ 2 ψ) {M : ℝ} (hM : 0 ≤ M)
    (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ M) (z' : EuclideanSpace ℝ (Fin m)) :
    |detiltedProfile ψ z'| ≤ M * ‖z'‖ ^ 2 := by
  have h0 : detiltedProfile ψ 0 = 0 := by simp [detiltedProfile, hψ0]
  have hconv : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin m)) ‖z'‖) :=
    convex_closedBall 0 ‖z'‖
  have hd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) ‖z'‖,
      DifferentiableAt ℝ (detiltedProfile ψ) x := fun x _ ↦
    (contDiff_two_detiltedProfile hψ).differentiable (by norm_num) x
  have hbd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) ‖z'‖,
      ‖fderiv ℝ (detiltedProfile ψ) x‖ ≤ M * ‖z'‖ := fun x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx
    exact (norm_fderiv_detiltedProfile_le hψ hM₂ x).trans
      (mul_le_mul_of_nonneg_left hx hM)
  have h0mem : (0 : EuclideanSpace ℝ (Fin m)) ∈ closedBall 0 ‖z'‖ :=
    mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact norm_nonneg z')
  have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le hd hbd h0mem
    (mem_closedBall_zero_iff.mpr le_rfl)
  simpa [h0, Real.norm_eq_abs, sq, mul_assoc] using hmv

theorem contDiff_two_localizedProfile {m : ℕ} (ρ : ℝ) {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 2 (localizedProfile ρ ψ) :=
  ((pns_cd_radCut m ρ).of_le (by simp)).mul (contDiff_two_detiltedProfile hψ)

theorem localizedProfile_zero {m : ℕ} (ρ : ℝ) {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ0 : ψ 0 = 0) : localizedProfile ρ ψ 0 = 0 := by
  simp [localizedProfile, detiltedProfile, hψ0]

theorem fderiv_localizedProfile_zero {m : ℕ} (ρ : ℝ) {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ0 : ψ 0 = 0) (hψ : ContDiff ℝ 2 ψ) : fderiv ℝ (localizedProfile ρ ψ) 0 = 0 := by
  have heq : localizedProfile ρ ψ = fun z' ↦ pnsRadCut m ρ z' * detiltedProfile ψ z' := rfl
  rw [heq, fderiv_mul_real_eq ((pns_cd_radCut m ρ).of_le (by simp))
    (contDiff_two_detiltedProfile hψ) 0, fderiv_detiltedProfile_zero hψ]
  simp [detiltedProfile, hψ0]

theorem norm_fderiv_localizedProfile_le {m : ℕ} {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ0 : ψ 0 = 0) (hψ : ContDiff ℝ 2 ψ)
    (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ M) (z' : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (localizedProfile ρ ψ) z'‖ ≤ (radialBumpConst m + 1) * M * ρ := by
  have heq : localizedProfile ρ ψ = fun x ↦ pnsRadCut m ρ x * detiltedProfile ψ x := rfl
  rw [heq, fderiv_mul_real_eq ((pns_cd_radCut m ρ).of_le (by simp))
    (contDiff_two_detiltedProfile hψ) z']
  rcases lt_or_ge ‖z'‖ ρ with hlt | hge
  · have h1 : ‖pnsRadCut m ρ z' • fderiv ℝ (detiltedProfile ψ) z'‖ ≤ M * ρ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |pnsRadCut m ρ z'| * ‖fderiv ℝ (detiltedProfile ψ) z'‖
          ≤ 1 * (M * ‖z'‖) :=
            mul_le_mul (abs_radialCutoff_le_one m ρ z') (norm_fderiv_detiltedProfile_le hψ hM₂ z')
              (norm_nonneg _) zero_le_one
        _ ≤ 1 * (M * ρ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlt.le hM) zero_le_one
        _ = M * ρ := one_mul _
    have h2 : ‖detiltedProfile ψ z' • fderiv ℝ (pnsRadCut m ρ) z'‖ ≤
        radialBumpConst m * M * ρ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |detiltedProfile ψ z'| * ‖fderiv ℝ (pnsRadCut m ρ) z'‖
          ≤ (M * ‖z'‖ ^ 2) * (radialBumpConst m * ρ⁻¹) :=
            mul_le_mul (abs_detiltedProfile_le hψ0 hψ hM hM₂ z')
              (norm_fderiv_radialCutoff_le hρ z') (norm_nonneg _) (by positivity)
        _ ≤ (M * ρ ^ 2) * (radialBumpConst m * ρ⁻¹) := by
            have hsq : ‖z'‖ ^ 2 ≤ ρ ^ 2 := sq_le_sq' (by linarith [norm_nonneg z']) hlt.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hM)
              (mul_nonneg (zero_le_one.trans (one_le_radialBumpConst m)) (inv_nonneg.mpr hρ.le))
        _ = radialBumpConst m * M * ρ := by field_simp
    calc ‖pnsRadCut m ρ z' • fderiv ℝ (detiltedProfile ψ) z' +
            detiltedProfile ψ z' • fderiv ℝ (pnsRadCut m ρ) z'‖
        ≤ ‖pnsRadCut m ρ z' • fderiv ℝ (detiltedProfile ψ) z'‖ +
          ‖detiltedProfile ψ z' • fderiv ℝ (pnsRadCut m ρ) z'‖ := norm_add_le _ _
      _ ≤ M * ρ + radialBumpConst m * M * ρ := add_le_add h1 h2
      _ = (radialBumpConst m + 1) * M * ρ := by ring
  · rw [pnsRadCut_eq_zero_le_norm hρ hge, fderiv_radialCutoff_eq_zero_of_le_norm hρ hge,
      zero_smul, smul_zero, add_zero, norm_zero]
    have hB : 0 ≤ radialBumpConst m := zero_le_one.trans (one_le_radialBumpConst m)
    positivity

theorem norm_fderiv_fderiv_localizedProfile_le {m : ℕ} {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ0 : ψ 0 = 0) (hψ : ContDiff ℝ 2 ψ)
    (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ M) (z' : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ (localizedProfile ρ ψ)) z'‖ ≤ (3 * radialBumpConst m + 1) * M := by
  have heq : localizedProfile ρ ψ = fun x ↦ pnsRadCut m ρ x * detiltedProfile ψ x := rfl
  rw [heq, fderiv_fderiv_mul_real_eq ((pns_cd_radCut m ρ).of_le (by simp))
    (contDiff_two_detiltedProfile hψ) z']
  rcases lt_or_ge ‖z'‖ ρ with hlt | hge
  · have hB : 0 ≤ radialBumpConst m := zero_le_one.trans (one_le_radialBumpConst m)
    have h1 : ‖pnsRadCut m ρ z' • fderiv ℝ (fderiv ℝ (detiltedProfile ψ)) z'‖ ≤ M := by
      rw [norm_smul, Real.norm_eq_abs, fderiv_fderiv_detiltedProfile_eq hψ,
        norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two]
      exact (mul_le_mul (abs_radialCutoff_le_one m ρ z') (hM₂ z') (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul])
    have h2 : ‖(fderiv ℝ (pnsRadCut m ρ) z').smulRight (fderiv ℝ (detiltedProfile ψ) z')‖ ≤
        radialBumpConst m * M := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      calc ‖fderiv ℝ (pnsRadCut m ρ) z'‖ * ‖fderiv ℝ (detiltedProfile ψ) z'‖
          ≤ (radialBumpConst m * ρ⁻¹) * (M * ‖z'‖) :=
            mul_le_mul (norm_fderiv_radialCutoff_le hρ z')
              (norm_fderiv_detiltedProfile_le hψ hM₂ z') (norm_nonneg _) (by positivity)
        _ ≤ (radialBumpConst m * ρ⁻¹) * (M * ρ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlt.le hM) (by positivity)
        _ = radialBumpConst m * M := by field_simp
    have h3 : ‖detiltedProfile ψ z' • fderiv ℝ (fderiv ℝ (pnsRadCut m ρ)) z'‖ ≤
        radialBumpConst m * M := by
      rw [norm_smul, Real.norm_eq_abs]
      have hsq : ‖z'‖ ^ 2 ≤ ρ ^ 2 := sq_le_sq' (by linarith [norm_nonneg z']) hlt.le
      calc |detiltedProfile ψ z'| * ‖fderiv ℝ (fderiv ℝ (pnsRadCut m ρ)) z'‖
          ≤ (M * ‖z'‖ ^ 2) * (radialBumpConst m * ρ⁻¹ ^ 2) :=
            mul_le_mul (abs_detiltedProfile_le hψ0 hψ hM hM₂ z')
              (norm_fderiv_fderiv_radialCutoff_le ρ z') (norm_nonneg _) (by positivity)
        _ ≤ (M * ρ ^ 2) * (radialBumpConst m * ρ⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hM) (by positivity)
        _ = radialBumpConst m * M := by field_simp
    have h4 : ‖(fderiv ℝ (detiltedProfile ψ) z').smulRight (fderiv ℝ (pnsRadCut m ρ) z')‖ ≤
        radialBumpConst m * M := by
      rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
      simpa [ContinuousLinearMap.norm_smulRight_apply] using h2
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans ?_
    linarith
  · rw [pnsRadCut_eq_zero_le_norm hρ hge, fderiv_radialCutoff_eq_zero_of_le_norm hρ hge,
      fderiv_fderiv_radialCutoff_eq_zero_of_le_norm hρ hge]
    simp only [zero_smul, smul_zero, ContinuousLinearMap.smulRight_zero,
      ContinuousLinearMap.zero_smulRight, add_zero, norm_zero]
    have hB : 0 ≤ radialBumpConst m := zero_le_one.trans (one_le_radialBumpConst m)
    positivity

theorem norm_fderiv_fderiv_localizedProfile_sub_le {m : ℕ} {δ ρ M : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hM : 0 ≤ M)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ0 : ψ 0 = 0) (hψ : ContDiff ℝ 2 ψ)
    (hM₂ : ∀ x, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ M)
    (hM_hold : ∀ a b, ‖iteratedFDeriv ℝ 2 ψ a - iteratedFDeriv ℝ 2 ψ b‖ ≤ M * ‖a - b‖ ^ δ)
    (a b : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ (localizedProfile ρ ψ)) a -
        fderiv ℝ (fderiv ℝ (localizedProfile ρ ψ)) b‖ ≤
      ((15 * radialBumpConst m + 3) * M * ρ⁻¹) * ‖a - b‖ ^ δ := by
  have hB : 1 ≤ radialBumpConst m := one_le_radialBumpConst m
  have hK2 : ∀ x, ‖fderiv ℝ (fderiv ℝ (localizedProfile ρ ψ)) x‖ ≤
      (3 * radialBumpConst m + 1) * M :=
    norm_fderiv_fderiv_localizedProfile_le hρ hM hψ0 hψ hM₂
  have hrho_inv_ge : 1 ≤ ρ⁻¹ := one_le_inv₀ hρ |>.mpr hρ₁
  have hpow_le : ρ ^ (1 - δ) ≤ 1 := by
    rcases eq_or_lt_of_le hδ₁ with rfl | hlt
    · simp
    · exact Real.rpow_le_one hρ.le hρ₁ (by linarith)
  have hloc_eq : localizedProfile ρ ψ = fun x ↦ pnsRadCut m ρ x * detiltedProfile ψ x := rfl
  by_cases hboth : ρ ≤ ‖a‖ ∧ ρ ≤ ‖b‖
  · have hzero : ∀ x, ρ ≤ ‖x‖ → fderiv ℝ (fderiv ℝ (localizedProfile ρ ψ)) x = 0 := fun x hx ↦ by
      rw [hloc_eq, fderiv_fderiv_mul_real_eq ((pns_cd_radCut m ρ).of_le (by simp))
        (contDiff_two_detiltedProfile hψ) x, pnsRadCut_eq_zero_le_norm hρ hx,
        fderiv_radialCutoff_eq_zero_of_le_norm hρ hx,
        fderiv_fderiv_radialCutoff_eq_zero_of_le_norm hρ hx]
      simp [ContinuousLinearMap.smulRight_zero, ContinuousLinearMap.zero_smulRight]
    rw [hzero a hboth.1, hzero b hboth.2, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hfar : ρ ≤ ‖a - b‖
  · have hpow_far : ρ ^ δ ≤ ‖a - b‖ ^ δ := Real.rpow_le_rpow hρ.le hfar hδ₀
    have hrho_le : 1 ≤ ρ⁻¹ * ρ ^ δ := by
      have : ρ⁻¹ * ρ ^ δ = ρ ^ (δ - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hρ]; congr 1; ring
      rw [this, show δ - 1 = -(1 - δ) by ring, Real.rpow_neg hρ.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hρ _)).mpr hpow_le
    calc ‖fderiv ℝ (fderiv ℝ (localizedProfile ρ ψ)) a -
            fderiv ℝ (fderiv ℝ (localizedProfile ρ ψ)) b‖
        ≤ ‖fderiv ℝ (fderiv ℝ (localizedProfile ρ ψ)) a‖ +
          ‖fderiv ℝ (fderiv ℝ (localizedProfile ρ ψ)) b‖ := norm_sub_le _ _
      _ ≤ (3 * radialBumpConst m + 1) * M + (3 * radialBumpConst m + 1) * M :=
          add_le_add (hK2 a) (hK2 b)
      _ = (6 * radialBumpConst m + 2) * M * 1 := by ring
      _ ≤ (15 * radialBumpConst m + 3) * M * (ρ⁻¹ * ρ ^ δ) :=
          mul_le_mul (by nlinarith) hrho_le zero_le_one (by positivity)
      _ ≤ (15 * radialBumpConst m + 3) * M * (ρ⁻¹ * ‖a - b‖ ^ δ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow_far (inv_nonneg.mpr hρ.le)) (by positivity)
      _ = ((15 * radialBumpConst m + 3) * M * ρ⁻¹) * ‖a - b‖ ^ δ := by ring
  · push Not at hfar
    have ha2 : ‖a‖ ≤ 2 * ρ := by
      by_cases ha : ‖a‖ < ρ
      · linarith
      · have hb : ‖b‖ < ρ := by
          by_contra hb'; exact hboth ⟨not_lt.mp ha, not_lt.mp hb'⟩
        have htri : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
          simpa [add_sub_cancel] using norm_add_le b (a - b)
        linarith
    have hb2 : ‖b‖ ≤ 2 * ρ := by
      by_cases hb : ‖b‖ < ρ
      · linarith
      · have ha : ‖a‖ < ρ := by
          by_contra ha'; exact hboth ⟨not_lt.mp ha', not_lt.mp hb⟩
        have htri : ‖b‖ ≤ ‖a‖ + ‖b - a‖ := by
          simpa [add_sub_cancel] using norm_add_le a (b - a)
        rw [norm_sub_rev] at htri
        linarith
    have hab_rpow : ‖a - b‖ ≤ ρ ^ (1 - δ) * ‖a - b‖ ^ δ := by
      rcases eq_or_lt_of_le (norm_nonneg (a - b)) with h0 | hpos
      · rw [← h0]; exact mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg le_rfl _)
      · have h1 : ‖a - b‖ ^ (1 - δ) ≤ ρ ^ (1 - δ) :=
          Real.rpow_le_rpow hpos.le hfar.le (by linarith)
        calc ‖a - b‖ = ‖a - b‖ ^ (1 - δ + δ) := by rw [sub_add_cancel, Real.rpow_one]
          _ = ‖a - b‖ ^ (1 - δ) * ‖a - b‖ ^ δ := Real.rpow_add hpos _ _
          _ ≤ ρ ^ (1 - δ) * ‖a - b‖ ^ δ :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le _)
    have hab_le_rpow : ‖a - b‖ ≤ ‖a - b‖ ^ δ :=
      hab_rpow.trans (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) hpow_le)
    let χ := pnsRadCut m ρ
    let f := detiltedProfile ψ
    have hχ_cd : ContDiff ℝ 2 χ := (pns_cd_radCut m ρ).of_le (by simp)
    have hf_cd : ContDiff ℝ 2 f := contDiff_two_detiltedProfile hψ
    have hχ_lip : |χ a - χ b| ≤ radialBumpConst m * ρ⁻¹ * ‖a - b‖ := by
      have hd : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin m))), DifferentiableAt ℝ χ x :=
        fun x _ ↦ hχ_cd.differentiable (by norm_num) x
      simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le hd
        (fun x _ ↦ norm_fderiv_radialCutoff_le hρ x) (mem_univ b) (mem_univ a)
    have hDχ_lip : ‖fderiv ℝ χ a - fderiv ℝ χ b‖ ≤ radialBumpConst m * ρ⁻¹ ^ 2 * ‖a - b‖ := by
      have hd : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin m))),
          DifferentiableAt ℝ (fderiv ℝ χ) x := fun x _ ↦
        (hχ_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero x
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le hd
        (fun x _ ↦ norm_fderiv_fderiv_radialCutoff_le ρ x) (mem_univ b) (mem_univ a)
    have hf_lip : |f a - f b| ≤ 2 * M * ρ * ‖a - b‖ := by
      have hconv : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin m)) (2 * ρ)) :=
        convex_closedBall 0 (2 * ρ)
      have hd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) (2 * ρ),
          DifferentiableAt ℝ f x := fun x _ ↦ hf_cd.differentiable (by norm_num) x
      have hbd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) (2 * ρ),
          ‖fderiv ℝ f x‖ ≤ 2 * M * ρ := fun x hx ↦ by
        rw [mem_closedBall_zero_iff] at hx
        exact (norm_fderiv_detiltedProfile_le hψ hM₂ x).trans
          (by nlinarith [mul_le_mul_of_nonneg_left hx hM])
      simpa [Real.norm_eq_abs] using hconv.norm_image_sub_le_of_norm_fderiv_le hd hbd
        (mem_closedBall_zero_iff.mpr hb2) (mem_closedBall_zero_iff.mpr ha2)
    have hDf_lip : ‖fderiv ℝ f a - fderiv ℝ f b‖ ≤ M * ‖a - b‖ := by
      have hd : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin m))),
          DifferentiableAt ℝ (fderiv ℝ f) x := fun x _ ↦
        (hf_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero x
      have hbd : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin m))),
          ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M := fun x _ ↦ by
        rw [fderiv_fderiv_detiltedProfile_eq hψ, norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two]
        exact hM₂ x
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le hd hbd (mem_univ b) (mem_univ a)
    have hD2f_hold : ‖fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) b‖ ≤ M * ‖a - b‖ ^ δ := by
      rw [fderiv_fderiv_detiltedProfile_eq hψ, fderiv_fderiv_detiltedProfile_eq hψ]
      exact (pns_nfdf_sub_le_iter2 ψ a b).trans (hM_hold a b)
    have hD2f_a : ‖fderiv ℝ (fderiv ℝ f) a‖ ≤ M := by
      rw [fderiv_fderiv_detiltedProfile_eq hψ, norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two]
      exact hM₂ a
    have hDf_a : ‖fderiv ℝ f a‖ ≤ 2 * M * ρ :=
      (norm_fderiv_detiltedProfile_le hψ hM₂ a).trans (by nlinarith)
    have hf_a : |f a| ≤ 4 * M * ρ ^ 2 := by
      have hsq : ‖a‖ ^ 2 ≤ (2 * ρ) ^ 2 := sq_le_sq' (by linarith [norm_nonneg a]) ha2
      exact (abs_detiltedProfile_le hψ0 hψ hM hM₂ a).trans (by nlinarith)
    have hT1 : ‖χ a • fderiv ℝ (fderiv ℝ f) a - χ b • fderiv ℝ (fderiv ℝ f) b‖ ≤
        (radialBumpConst m * ρ⁻¹ + 1) * M * ‖a - b‖ ^ δ := by
      have hid : χ a • fderiv ℝ (fderiv ℝ f) a - χ b • fderiv ℝ (fderiv ℝ f) b =
          (χ a - χ b) • fderiv ℝ (fderiv ℝ f) a +
          χ b • (fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) b) := by
        rw [sub_smul, smul_sub]; abel
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |χ a - χ b| * ‖fderiv ℝ (fderiv ℝ f) a‖ ≤
          radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ := by
        calc |χ a - χ b| * ‖fderiv ℝ (fderiv ℝ f) a‖
            ≤ (radialBumpConst m * ρ⁻¹ * ‖a - b‖) * M :=
              mul_le_mul hχ_lip hD2f_a (norm_nonneg _) (by positivity)
          _ ≤ (radialBumpConst m * ρ⁻¹ * ‖a - b‖ ^ δ) * M :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hab_le_rpow (by positivity)) hM
          _ = radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ := by ring
      have h2 : |χ b| * ‖fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) b‖ ≤
          M * ‖a - b‖ ^ δ :=
        (mul_le_mul (abs_radialCutoff_le_one m ρ b) hD2f_hold (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul])
      linarith
    have hT2 : ‖(fderiv ℝ χ a).smulRight (fderiv ℝ f a) -
        (fderiv ℝ χ b).smulRight (fderiv ℝ f b)‖ ≤
        3 * radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ := by
      have hid : (fderiv ℝ χ a).smulRight (fderiv ℝ f a) -
          (fderiv ℝ χ b).smulRight (fderiv ℝ f b) =
          (fderiv ℝ χ a - fderiv ℝ χ b).smulRight (fderiv ℝ f a) +
          (fderiv ℝ χ b).smulRight (fderiv ℝ f a - fderiv ℝ f b) := by
        ext u v; simp only [sub_apply, add_apply,
          ContinuousLinearMap.smulRight_apply, sub_smul, smul_sub]; abel
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]
      have h1 : ‖fderiv ℝ χ a - fderiv ℝ χ b‖ * ‖fderiv ℝ f a‖ ≤
          2 * radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ := by
        calc ‖fderiv ℝ χ a - fderiv ℝ χ b‖ * ‖fderiv ℝ f a‖
            ≤ (radialBumpConst m * ρ⁻¹ ^ 2 * ‖a - b‖) * (2 * M * ρ) :=
              mul_le_mul hDχ_lip hDf_a (norm_nonneg _) (by positivity)
          _ = 2 * radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ := by field_simp
          _ ≤ 2 * radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ :=
              mul_le_mul_of_nonneg_left hab_le_rpow (by positivity)
      have h2 : ‖fderiv ℝ χ b‖ * ‖fderiv ℝ f a - fderiv ℝ f b‖ ≤
          radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ := by
        calc ‖fderiv ℝ χ b‖ * ‖fderiv ℝ f a - fderiv ℝ f b‖
            ≤ (radialBumpConst m * ρ⁻¹) * (M * ‖a - b‖) :=
              mul_le_mul (norm_fderiv_radialCutoff_le hρ b) hDf_lip (norm_nonneg _) (by positivity)
          _ = radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ := by ring
          _ ≤ radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ :=
              mul_le_mul_of_nonneg_left hab_le_rpow (by positivity)
      linarith
    have hT3 : ‖f a • fderiv ℝ (fderiv ℝ χ) a - f b • fderiv ℝ (fderiv ℝ χ) b‖ ≤
        6 * radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ := by
      have hid : f a • fderiv ℝ (fderiv ℝ χ) a - f b • fderiv ℝ (fderiv ℝ χ) b =
          (f a - f b) • fderiv ℝ (fderiv ℝ χ) b +
          f a • (fderiv ℝ (fderiv ℝ χ) a - fderiv ℝ (fderiv ℝ χ) b) := by
        rw [sub_smul, smul_sub]; abel
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |f a - f b| * ‖fderiv ℝ (fderiv ℝ χ) b‖ ≤
          2 * radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ := by
        calc |f a - f b| * ‖fderiv ℝ (fderiv ℝ χ) b‖
            ≤ (2 * M * ρ * ‖a - b‖) * (radialBumpConst m * ρ⁻¹ ^ 2) :=
              mul_le_mul hf_lip (norm_fderiv_fderiv_radialCutoff_le ρ b) (norm_nonneg _)
                (by positivity)
          _ = 2 * radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ := by field_simp
          _ ≤ 2 * radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ :=
              mul_le_mul_of_nonneg_left hab_le_rpow (by positivity)
      have h2 : |f a| * ‖fderiv ℝ (fderiv ℝ χ) a - fderiv ℝ (fderiv ℝ χ) b‖ ≤
          4 * radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ := by
        calc |f a| * ‖fderiv ℝ (fderiv ℝ χ) a - fderiv ℝ (fderiv ℝ χ) b‖
            ≤ (4 * M * ρ ^ 2) * (radialBumpConst m * ρ⁻¹ ^ 3 * ‖a - b‖) :=
              mul_le_mul hf_a (norm_fderiv_fderiv_radialCutoff_sub_le hρ a b) (norm_nonneg _)
                (by positivity)
          _ = 4 * radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ := by field_simp
          _ ≤ 4 * radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ :=
              mul_le_mul_of_nonneg_left hab_le_rpow (by positivity)
      linarith
    have hT4 : ‖(fderiv ℝ f a).smulRight (fderiv ℝ χ a) -
        (fderiv ℝ f b).smulRight (fderiv ℝ χ b)‖ ≤
        3 * radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ := by
      have hid : (fderiv ℝ f a).smulRight (fderiv ℝ χ a) -
          (fderiv ℝ f b).smulRight (fderiv ℝ χ b) =
          (fderiv ℝ f a).smulRight (fderiv ℝ χ a - fderiv ℝ χ b) +
          (fderiv ℝ f a - fderiv ℝ f b).smulRight (fderiv ℝ χ b) := by
        ext u v; simp only [sub_apply, add_apply,
          ContinuousLinearMap.smulRight_apply, sub_smul, smul_sub]; abel
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]
      have h1 : ‖fderiv ℝ f a‖ * ‖fderiv ℝ χ a - fderiv ℝ χ b‖ ≤
          2 * radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ := by
        calc ‖fderiv ℝ f a‖ * ‖fderiv ℝ χ a - fderiv ℝ χ b‖
            ≤ (2 * M * ρ) * (radialBumpConst m * ρ⁻¹ ^ 2 * ‖a - b‖) :=
              mul_le_mul hDf_a hDχ_lip (norm_nonneg _) (by positivity)
          _ = 2 * radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ := by field_simp
          _ ≤ 2 * radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ :=
              mul_le_mul_of_nonneg_left hab_le_rpow (by positivity)
      have h2 : ‖fderiv ℝ f a - fderiv ℝ f b‖ * ‖fderiv ℝ χ b‖ ≤
          radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ := by
        calc ‖fderiv ℝ f a - fderiv ℝ f b‖ * ‖fderiv ℝ χ b‖
            ≤ (M * ‖a - b‖) * (radialBumpConst m * ρ⁻¹) :=
              mul_le_mul hDf_lip (norm_fderiv_radialCutoff_le hρ b) (norm_nonneg _) (by positivity)
          _ = radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ := by ring
          _ ≤ radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ :=
              mul_le_mul_of_nonneg_left hab_le_rpow (by positivity)
      linarith
    have hsplit : fderiv ℝ (fderiv ℝ (localizedProfile ρ ψ)) a -
        fderiv ℝ (fderiv ℝ (localizedProfile ρ ψ)) b =
        (χ a • fderiv ℝ (fderiv ℝ f) a - χ b • fderiv ℝ (fderiv ℝ f) b) +
        ((fderiv ℝ χ a).smulRight (fderiv ℝ f a) - (fderiv ℝ χ b).smulRight (fderiv ℝ f b)) +
        (f a • fderiv ℝ (fderiv ℝ χ) a - f b • fderiv ℝ (fderiv ℝ χ) b) +
        ((fderiv ℝ f a).smulRight (fderiv ℝ χ a) - (fderiv ℝ f b).smulRight (fderiv ℝ χ b)) := by
      rw [hloc_eq, fderiv_fderiv_mul_real_eq hχ_cd hf_cd a,
        fderiv_fderiv_mul_real_eq hχ_cd hf_cd b]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans
      ?_
    have hM_le : M * ‖a - b‖ ^ δ ≤ M * ρ⁻¹ * ‖a - b‖ ^ δ := by
      have : M ≤ M * ρ⁻¹ := le_mul_of_one_le_right hM hrho_inv_ge
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (norm_nonneg _) _)
    have hnn1 : 0 ≤ radialBumpConst m * ρ⁻¹ * M * ‖a - b‖ ^ δ := by positivity
    have hnn2 : 0 ≤ M * ρ⁻¹ * ‖a - b‖ ^ δ := by positivity
    linarith [hT1, hT2, hT3, hT4, hM_le, hnn1, hnn2]

end LocalizedProfile

end TauCeti.PDE
