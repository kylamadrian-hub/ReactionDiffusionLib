/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors
(PaperLib/Analysis/ParabolicEllipticSchauder/NormalLift.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public import ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.ScaledAvgB
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The normal lift: definition, first derivative and boundary derivative

Adapted from the first part of PaperLib's `NormalLift.lean`. For `g : ℝᵈ → ℝ` the normal lift is
`Φ(g)(y', t) = t ∫ g(y' - t z') η(z') dz'` (`normalLiftE`), with a fixed normalized smooth bump
`η` supported in the closed unit ball. It vanishes on `{t = 0}`, satisfies `|Φ(g)| ≤ |t| sup |g|`
and, for `g ∈ C¹` with bounded derivative, `DΦ(g)(y', 0)(v', s) = s g(y')`.

Changes from the PaperLib original: declarations renamed with an `E` suffix, private lemmas made
public, the final estimates restated with explicit constants independent of the data, and some
proofs rewritten to elaborate in this environment.
-/
public section

noncomputable section

open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped Topology

namespace ReactionDiffusionLib.ObliqueProblem.NormalLift

section NormalLiftOperator

variable {d : ℕ}

abbrev TangN (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Fixed smooth bump on $\mathbb{R}^d$ with `rIn = 1/2` and `rOut = 1`. -/
@[expose] def canonicalNormalBump (d : ℕ) : ContDiffBump (0 : TangN d) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Normalized $C_c^\infty$ averaging kernel supported in $\overline{B(0, 1)}$. -/
@[expose] def canonicalNormalKernel (d : ℕ) : TangN d → ℝ :=
  (canonicalNormalBump d).normed volume

lemma canonicalNormalKernel_nonneg (z' : TangN d) :
    0 ≤ canonicalNormalKernel d z' :=
  (canonicalNormalBump d).nonneg_normed z'

lemma integral_canonicalNormalKernel (d : ℕ) :
    ∫ z' : TangN d, canonicalNormalKernel d z' = 1 :=
  (canonicalNormalBump d).integral_normed

lemma canonicalNormalKernel_contDiff (d : ℕ) :
    ContDiff ℝ 1 (canonicalNormalKernel d) :=
  (canonicalNormalBump d).contDiff_normed

lemma canonicalNormalKernel_hasCompactSupport (d : ℕ) :
    HasCompactSupport (canonicalNormalKernel d) :=
  (canonicalNormalBump d).hasCompactSupport_normed

lemma tsupport_canonicalNormalKernel_subset (d : ℕ) :
    tsupport (canonicalNormalKernel d) ⊆ closedBall (0 : TangN d) 1 := by
  rw [canonicalNormalKernel, (canonicalNormalBump d).tsupport_normed_eq]
  rfl

lemma continuous_affine_lift (p : TangN d × ℝ) :
    Continuous (fun z' : TangN d ↦ p.1 - p.2 • z') :=
  continuous_const.sub (continuous_id.const_smul p.2)

/-- Normal-derivative lifting operator $\Phi(g)(y', t) = t \int_{\mathbb{R}^d} g(y' - t z')\,
\eta(z')\,dz'$, where $\eta$ is the canonical normalized smooth bump on $\mathbb{R}^d$. -/
@[expose] def normalLiftE (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  p.2 * ∫ z' : EuclideanSpace ℝ (Fin d), g (p.1 - p.2 • z') * canonicalNormalKernel d z'

/-- Pointwise evaluation formula for `normalLiftE`. -/
lemma normalLiftE_apply (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    normalLiftE g p =
      p.2 * ∫ z' : EuclideanSpace ℝ (Fin d),
        g (p.1 - p.2 • z') * canonicalNormalKernel d z' := by
  rfl

/-- `normalLiftE g` vanishes identically on the boundary hyperplane $\{t = 0\}$. -/
@[simp] theorem normalLiftE_zero (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (y' : EuclideanSpace ℝ (Fin d)) :
    normalLiftE g (y', 0) = 0 := by
  simp [normalLiftE]

/-- Pointwise $C^0$ bound $|\Phi(g)(y', t)| \le |t|\,B_0$ for $|g| \le B_0$. -/
theorem abs_normalLiftE_le {g : EuclideanSpace ℝ (Fin d) → ℝ} {B₀ : ℝ}
    (hg0 : ∀ y', |g y'| ≤ B₀) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    |normalLiftE g p| ≤ |p.2| * B₀ := by
  rw [normalLiftE_apply, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hint_η : Integrable (canonicalNormalKernel d) :=
    (canonicalNormalKernel_contDiff d).continuous.integrable_of_hasCompactSupport
      (canonicalNormalKernel_hasCompactSupport d)
  rw [← Real.norm_eq_abs]
  calc ‖∫ z' : TangN d, g (p.1 - p.2 • z') * canonicalNormalKernel d z'‖
      ≤ ∫ z' : TangN d, B₀ * canonicalNormalKernel d z' := by
        refine norm_integral_le_of_norm_le (hint_η.const_mul B₀)
          (Eventually.of_forall fun z' ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (canonicalNormalKernel_nonneg z')]
        exact mul_le_mul_of_nonneg_right (hg0 _) (canonicalNormalKernel_nonneg z')
    _ = B₀ := by rw [integral_const_mul, integral_canonicalNormalKernel, mul_one]

/-- Shared algebraic decomposition of the directional integrand of `normalLiftE g`. -/
lemma integral_normalLiftE_dir_eq {g : TangN d → ℝ} (hg : ContDiff ℝ 1 g)
    (p v : TangN d × ℝ) :
    ∫ z' : TangN d,
        (g (p.1 - p.2 • z') * v.2 + p.2 * fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')) *
          canonicalNormalKernel d z' =
      (∫ z' : TangN d, g (p.1 - p.2 • z') * canonicalNormalKernel d z') * v.2 +
        ∑ i : Fin d,
          scaledAvgE (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1))
            (canonicalNormalKernel d) p * v.1 i -
        (∑ i : Fin d,
          scaledAvgE (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1))
            (fun z' ↦ z' i * canonicalNormalKernel d z') p) * v.2 := by
  let η := canonicalNormalKernel d
  have hη_c1 : ContDiff ℝ 1 η := canonicalNormalKernel_contDiff d
  have hη_cs : HasCompactSupport η := canonicalNormalKernel_hasCompactSupport d
  have harg : Continuous (fun z' : TangN d ↦ p.1 - p.2 • z') := continuous_affine_lift p
  have hint_0 : Integrable (fun z' : TangN d ↦ v.2 * (g (p.1 - p.2 • z') * η z')) :=
    (((hg.continuous.comp harg).mul hη_c1.continuous).integrable_of_hasCompactSupport
      hη_cs.mul_left).const_mul v.2
  have hint_tan : ∀ i : Fin d, Integrable (fun z' : TangN d ↦
      p.2 * v.1 i * (fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1) * η z')) := by
    intro i
    have hc : Continuous (fun z' : TangN d ↦
        fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1) * η z') :=
      (((hg.continuous_fderiv one_ne_zero).comp harg).clm_apply continuous_const).mul
        hη_c1.continuous
    exact (hc.integrable_of_hasCompactSupport hη_cs.mul_left).const_mul _
  have hint_nor : ∀ i : Fin d, Integrable (fun z' : TangN d ↦
      p.2 * v.2 * (fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1) *
        (z' i * η z'))) := by
    intro i
    have hproj : Continuous (fun z' : TangN d ↦ z' i * η z') :=
      (EuclideanSpace.proj i : TangN d →L[ℝ] ℝ).continuous.mul hη_c1.continuous
    have hc : Continuous (fun z' : TangN d ↦
        fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1) * (z' i * η z')) :=
      (((hg.continuous_fderiv one_ne_zero).comp harg).clm_apply continuous_const).mul hproj
    exact (hc.integrable_of_hasCompactSupport hη_cs.mul_left.mul_left).const_mul _
  have hpt : ∀ z' : TangN d,
      (g (p.1 - p.2 • z') * v.2 +
          p.2 * fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')) * η z' =
      v.2 * (g (p.1 - p.2 • z') * η z') +
        ∑ i : Fin d,
          p.2 * v.1 i * (fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1) * η z') -
        ∑ i : Fin d,
          p.2 * v.2 * (fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1) *
            (z' i * η z')) := by
    intro z'
    have hdecomp : v.1 - v.2 • z' =
        ∑ i : Fin d, (v.1 i - v.2 * z' i) • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul]
      simp [EuclideanSpace.single]
    rw [hdecomp, map_sum]
    simp_rw [map_smul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    rw [mul_sub, add_mul, sub_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_mul]
    have hs1 : ∑ i : Fin d,
        p.2 * (v.1 i * fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1)) * η z' =
        ∑ i : Fin d,
          p.2 * v.1 i * (fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1) * η z') :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 : ∑ i : Fin d,
        p.2 * (v.2 * z' i * fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1)) * η z' =
        ∑ i : Fin d,
          p.2 * v.2 * (fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1) *
            (z' i * η z')) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs1, hs2]
    ring
  change ∫ z' : TangN d,
      (g (p.1 - p.2 • z') * v.2 +
        p.2 * fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')) * η z' = _
  simp_rw [hpt]
  have htan_sum : Integrable (fun z' : TangN d ↦
      ∑ i : Fin d, p.2 * v.1 i *
        (fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1) * η z')) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_tan i
  have hnor_sum : Integrable (fun z' : TangN d ↦
      ∑ i : Fin d, p.2 * v.2 *
        (fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1) * (z' i * η z'))) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_nor i
  have h01 : Integrable (fun z' : TangN d ↦
      v.2 * (g (p.1 - p.2 • z') * η z') +
        ∑ i : Fin d, p.2 * v.1 i *
          (fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1) * η z')) :=
    hint_0.add htan_sum
  rw [integral_sub h01 hnor_sum, integral_add hint_0 htan_sum,
    integral_finsetSum Finset.univ fun i _ ↦ hint_tan i,
    integral_finsetSum Finset.univ fun i _ ↦ hint_nor i,
    integral_const_mul]
  simp_rw [integral_const_mul, scaledAvgE_apply]
  have hsum1 : ∑ i : Fin d,
      p.2 * v.1 i * ∫ z' : TangN d,
        fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1) * η z' =
      ∑ i : Fin d,
        p.2 * (∫ z' : TangN d,
          fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1) * η z') * v.1 i :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum2 : ∑ i : Fin d,
      p.2 * v.2 * ∫ z' : TangN d,
        fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1) * (z' i * η z') =
      (∑ i : Fin d,
        p.2 * ∫ z' : TangN d,
          fderiv ℝ g (p.1 - p.2 • z') (EuclideanSpace.single i 1) * (z' i * η z')) * v.2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum1, hsum2]
  dsimp only [η]
  ring

/-- Shared pointwise bound on $\|Dg(p_1 - p_2 z')(v_1 - v_2 z')\|$ for $\|z'\| \le 1$. -/
lemma norm_fderiv_sub_smul_le {g : TangN d → ℝ} {B₁ : ℝ}
    (hB₁ : 0 ≤ B₁) (hg1 : ∀ y', ‖fderiv ℝ g y'‖ ≤ B₁)
    (p v : TangN d × ℝ) {z' : TangN d} (hz : ‖z'‖ ≤ 1) :
    ‖fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')‖ ≤ B₁ * (2 * ‖v‖) := by
  calc ‖fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')‖
      ≤ ‖fderiv ℝ g (p.1 - p.2 • z')‖ * ‖v.1 - v.2 • z'‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ B₁ * (2 * ‖v‖) := by
        refine mul_le_mul (hg1 _) ?_ (norm_nonneg _) hB₁
        calc ‖v.1 - v.2 • z'‖ ≤ ‖v.1‖ + ‖v.2 • z'‖ := norm_sub_le _ _
          _ = ‖v.1‖ + |v.2| * ‖z'‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖v‖ + ‖v‖ * 1 :=
              add_le_add (le_max_left _ _)
                (mul_le_mul (le_max_right _ _) hz (norm_nonneg _) (norm_nonneg _))
          _ = 2 * ‖v‖ := by ring

/-- First Fréchet derivative of `normalLiftE g` via differentiation under the integral sign. -/
lemma hasFDerivAt_normalLiftE {g : TangN d → ℝ} {B₀ B₁ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hg : ContDiff ℝ 1 g)
    (hg0 : ∀ y', |g y'| ≤ B₀) (hg1 : ∀ y', ‖fderiv ℝ g y'‖ ≤ B₁)
    (p₀ : TangN d × ℝ) :
    HasFDerivAt (normalLiftE g)
      ((∫ z' : TangN d, g (p₀.1 - p₀.2 • z') * canonicalNormalKernel d z') •
          ContinuousLinearMap.snd ℝ (TangN d) ℝ +
        ∑ i : Fin d,
          scaledAvgE (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1))
            (canonicalNormalKernel d) p₀ •
            ((EuclideanSpace.proj i : TangN d →L[ℝ] ℝ).comp
              (ContinuousLinearMap.fst ℝ (TangN d) ℝ)) -
        (∑ i : Fin d,
          scaledAvgE (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1))
            (fun z' ↦ z' i * canonicalNormalKernel d z') p₀) •
          ContinuousLinearMap.snd ℝ (TangN d) ℝ) p₀ := by
  let η := canonicalNormalKernel d
  have hη_c1 : ContDiff ℝ 1 η := canonicalNormalKernel_contDiff d
  have hη_cs : HasCompactSupport η := canonicalNormalKernel_hasCompactSupport d
  have hη_int : Integrable η := hη_c1.continuous.integrable_of_hasCompactSupport hη_cs
  let F : (TangN d × ℝ) → TangN d → ℝ :=
    fun p z' ↦ p.2 * g (p.1 - p.2 • z') * η z'
  let F' : (TangN d × ℝ) → TangN d → (TangN d × ℝ) →L[ℝ] ℝ :=
    fun p z' ↦
      η z' • (g (p.1 - p.2 • z') • ContinuousLinearMap.snd ℝ (TangN d) ℝ +
        p.2 • ((fderiv ℝ g (p.1 - p.2 • z')).comp
          (ContinuousLinearMap.fst ℝ (TangN d) ℝ -
            (ContinuousLinearMap.snd ℝ (TangN d) ℝ).smulRight z')))
  have hdiff : ∀ z' : TangN d, ∀ p : TangN d × ℝ,
      HasFDerivAt (fun q ↦ F q z') (F' p z') p := by
    intro z' p
    have harg : HasFDerivAt (fun q : TangN d × ℝ ↦ q.1 - q.2 • z')
        (ContinuousLinearMap.fst ℝ (TangN d) ℝ -
          (ContinuousLinearMap.snd ℝ (TangN d) ℝ).smulRight z') p := by
      have hsm : HasFDerivAt (fun q : TangN d × ℝ ↦ q.2 • z')
          ((ContinuousLinearMap.snd ℝ (TangN d) ℝ).smulRight z') p :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := TangN d) (F := ℝ)).smul_const z'
      exact (hasFDerivAt_fst (𝕜 := ℝ) (E := TangN d) (F := ℝ)).fun_sub hsm
    have hg_comp : HasFDerivAt (fun q : TangN d × ℝ ↦ g (q.1 - q.2 • z')) _ p :=
      ((hg.differentiable one_ne_zero _).hasFDerivAt).comp p harg
    have hprod := (hasFDerivAt_snd (𝕜 := ℝ) (E := TangN d) (F := ℝ)).fun_mul hg_comp
    have hmul := hprod.mul_const (η z')
    refine hmul.congr_fderiv (ContinuousLinearMap.ext fun ⟨v', s⟩ ↦ ?_)
    simp only [F', smul_apply, add_apply, comp_apply, sub_apply, coe_fst', coe_snd',
      smulRight_apply, smul_eq_mul, map_sub, map_smul]
    ring
  set Cbd : ℝ := B₀ + 2 * (|p₀.2| + 1) * B₁
  have hCbd_nn : 0 ≤ Cbd := by positivity
  have hdom : ∀ z' : TangN d, ∀ p ∈ ball p₀ 1, ‖F' p z'‖ ≤ Cbd * η z' := by
    intro z' p hp
    by_cases hz : z' ∈ tsupport η
    · have hz_norm : ‖z'‖ ≤ 1 := by
        have := tsupport_canonicalNormalKernel_subset d hz
        rwa [mem_closedBall, dist_zero_right] at this
      have hp2 : |p.2| ≤ |p₀.2| + 1 := by
        rw [mem_ball, dist_eq_norm, Prod.norm_def] at hp
        have h2 : |p.2 - p₀.2| < 1 := lt_of_le_of_lt (le_max_right _ _) hp
        linarith [abs_sub_abs_le_abs_sub p.2 p₀.2]
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg hCbd_nn (canonicalNormalKernel_nonneg z')) fun v ↦ ?_
      simp only [F', smul_apply, add_apply, comp_apply, sub_apply, coe_fst', coe_snd',
        smulRight_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (canonicalNormalKernel_nonneg z')]
      have hinner : |g (p.1 - p.2 • z') * v.2 +
          p.2 * fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')| ≤ Cbd * ‖v‖ := by
        calc |g (p.1 - p.2 • z') * v.2 +
              p.2 * fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')|
            ≤ |g (p.1 - p.2 • z') * v.2| +
              |p.2 * fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')| := abs_add_le _ _
          _ = |g (p.1 - p.2 • z')| * |v.2| +
              |p.2| * ‖fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')‖ := by
              rw [abs_mul, abs_mul, Real.norm_eq_abs]
          _ ≤ B₀ * ‖v‖ + (|p₀.2| + 1) * (B₁ * (2 * ‖v‖)) :=
              add_le_add (mul_le_mul (hg0 _) (le_max_right _ _) (abs_nonneg _) hB₀)
                (mul_le_mul hp2 (norm_fderiv_sub_smul_le hB₁ hg1 p v hz_norm)
                  (norm_nonneg _) (by positivity))
          _ = Cbd * ‖v‖ := by dsimp [Cbd]; ring
      calc η z' * |g (p.1 - p.2 • z') * v.2 +
            p.2 * fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')|
          ≤ η z' * (Cbd * ‖v‖) :=
            mul_le_mul_of_nonneg_left hinner (canonicalNormalKernel_nonneg z')
        _ = Cbd * η z' * ‖v‖ := by ring
    · have hη0 : η z' = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [F', hη0]
  have hF_cont : ∀ p : TangN d × ℝ, Continuous (F p) := fun p ↦
    (continuous_const.mul (hg.continuous.comp (continuous_affine_lift p))).mul hη_c1.continuous
  have hF'_cont : Continuous (F' p₀) := by
    have harg : Continuous (fun z' : TangN d ↦ p₀.1 - p₀.2 • z') :=
      continuous_affine_lift p₀
    have hsm : Continuous (fun z' : TangN d ↦
        (ContinuousLinearMap.snd ℝ (TangN d) ℝ).smulRight z') :=
      ((ContinuousLinearMap.smulRightL ℝ (TangN d × ℝ) (TangN d))
          (ContinuousLinearMap.snd ℝ (TangN d) ℝ)).continuous
    have hcomp : Continuous (fun z' : TangN d ↦
        (fderiv ℝ g (p₀.1 - p₀.2 • z')).comp
          (ContinuousLinearMap.fst ℝ (TangN d) ℝ -
            (ContinuousLinearMap.snd ℝ (TangN d) ℝ).smulRight z')) :=
      (ContinuousLinearMap.compL ℝ (TangN d × ℝ) (TangN d) ℝ).continuous₂.comp₂
        ((hg.continuous_fderiv one_ne_zero).comp harg) (continuous_const.sub hsm)
    exact hη_c1.continuous.smul
      (((hg.continuous.comp harg).smul continuous_const).add (hcomp.const_smul p₀.2))
  have hfd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (ball_mem_nhds p₀ zero_lt_one)
    (Eventually.of_forall fun p ↦ (hF_cont p).aestronglyMeasurable)
    ((hF_cont p₀).integrable_of_hasCompactSupport hη_cs.mul_left)
    hF'_cont.aestronglyMeasurable
    (Eventually.of_forall hdom)
    (hη_int.const_mul Cbd)
    (Eventually.of_forall fun z' p _ ↦ hdiff z' p)
  have hlift_eq : normalLiftE g = fun p ↦ ∫ z' : TangN d, F p z' := by
    funext p
    rw [normalLiftE_apply, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z' ↦ ?_)
    dsimp [F]; ring
  rw [hlift_eq]
  refine hfd_int.congr_fderiv ?_
  have hint_F' : Integrable (F' p₀) :=
    (hη_int.const_mul Cbd).mono' hF'_cont.aestronglyMeasurable
      (Eventually.of_forall fun z' ↦ hdom z' p₀ (mem_ball_self zero_lt_one))
  refine ContinuousLinearMap.ext fun ⟨v', s⟩ ↦ ?_
  rw [ContinuousLinearMap.integral_apply hint_F' (v', s)]
  simp only [F', sub_apply, add_apply, smul_apply, sum_apply, comp_apply, coe_fst', coe_snd',
    smulRight_apply, PiLp.proj_apply, smul_eq_mul]
  have hcomm : (∫ z' : TangN d, η z' *
      (g (p₀.1 - p₀.2 • z') * s +
        p₀.2 * fderiv ℝ g (p₀.1 - p₀.2 • z') (v' - s • z'))) =
      ∫ z' : TangN d,
        (g (p₀.1 - p₀.2 • z') * s +
          p₀.2 * fderiv ℝ g (p₀.1 - p₀.2 • z') (v' - s • z')) *
          canonicalNormalKernel d z' :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hcomm]
  exact integral_normalLiftE_dir_eq hg p₀ (v', s)

/-- Boundary Fréchet derivative: at $(y', 0)$, $D\Phi(g)(y', 0)(v', s) = s\,g(y')$. -/
theorem fderiv_normalLiftE_zero {g : EuclideanSpace ℝ (Fin d) → ℝ} {B₀ B₁ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hg : ContDiff ℝ 1 g)
    (hg0 : ∀ y', |g y'| ≤ B₀) (hg1 : ∀ y', ‖fderiv ℝ g y'‖ ≤ B₁)
    (y' v' : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    fderiv ℝ (normalLiftE g) (y', 0) (v', s) = s * g y' := by
  rw [(hasFDerivAt_normalLiftE hB₀ hB₁ hg hg0 hg1 (y', 0)).fderiv]
  simp only [smul_apply, coe_snd', smul_eq_mul, scaledAvgE_apply, zero_smul, sub_zero, zero_mul,
    Finset.sum_const_zero, add_zero, integral_const_mul, integral_canonicalNormalKernel, mul_one]
  ring

/-- First-derivative bound $\|D\Phi(g)(y', t)\| \le B_0 + 2|t|B_1$. -/
theorem norm_fderiv_normalLiftE_le {g : EuclideanSpace ℝ (Fin d) → ℝ} {B₀ B₁ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hg : ContDiff ℝ 1 g)
    (hg0 : ∀ y', |g y'| ≤ B₀) (hg1 : ∀ y', ‖fderiv ℝ g y'‖ ≤ B₁)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    ‖fderiv ℝ (normalLiftE g) p‖ ≤ B₀ + 2 * |p.2| * B₁ := by
  let η := canonicalNormalKernel d
  have hη_c1 : ContDiff ℝ 1 η := canonicalNormalKernel_contDiff d
  have hη_cs : HasCompactSupport η := canonicalNormalKernel_hasCompactSupport d
  have hη_int : Integrable η := hη_c1.continuous.integrable_of_hasCompactSupport hη_cs
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [(hasFDerivAt_normalLiftE hB₀ hB₁ hg hg0 hg1 p).fderiv]
  have heval : ((∫ z' : TangN d, g (p.1 - p.2 • z') * η z') •
      ContinuousLinearMap.snd ℝ (TangN d) ℝ +
    ∑ i : Fin d,
      scaledAvgE (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1)) η p •
        ((EuclideanSpace.proj i : TangN d →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (TangN d) ℝ)) -
    (∑ i : Fin d,
      scaledAvgE (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1))
        (fun z' ↦ z' i * η z') p) •
      ContinuousLinearMap.snd ℝ (TangN d) ℝ) v =
      ∫ z' : TangN d,
        (g (p.1 - p.2 • z') * v.2 + p.2 * fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')) *
          η z' := by
    simp only [sub_apply, add_apply, smul_apply, sum_apply, comp_apply, coe_fst', coe_snd',
      PiLp.proj_apply, smul_eq_mul]
    exact (integral_normalLiftE_dir_eq hg p v).symm
  rw [heval]
  calc ‖∫ z' : TangN d,
          (g (p.1 - p.2 • z') * v.2 + p.2 * fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')) *
            η z'‖
      ≤ ∫ z' : TangN d, ((B₀ + 2 * |p.2| * B₁) * ‖v‖) * η z' := by
        refine norm_integral_le_of_norm_le (hη_int.const_mul _)
          (Eventually.of_forall fun z' ↦ ?_)
        by_cases hz : z' ∈ tsupport η
        · have hz_norm : ‖z'‖ ≤ 1 := by
            have := tsupport_canonicalNormalKernel_subset d hz
            rwa [mem_closedBall, dist_zero_right] at this
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (canonicalNormalKernel_nonneg z')]
          refine mul_le_mul_of_nonneg_right ?_ (canonicalNormalKernel_nonneg z')
          calc |g (p.1 - p.2 • z') * v.2 +
                p.2 * fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')|
              ≤ |g (p.1 - p.2 • z') * v.2| +
                |p.2 * fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')| := abs_add_le _ _
            _ = |g (p.1 - p.2 • z')| * |v.2| +
                |p.2| * ‖fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')‖ := by
                rw [abs_mul, abs_mul, Real.norm_eq_abs]
            _ ≤ B₀ * ‖v‖ + |p.2| * (B₁ * (2 * ‖v‖)) :=
                add_le_add (mul_le_mul (hg0 _) (le_max_right _ _) (abs_nonneg _) hB₀)
                  (mul_le_mul_of_nonneg_left
                    (norm_fderiv_sub_smul_le hB₁ hg1 p v hz_norm) (abs_nonneg _))
            _ = (B₀ + 2 * |p.2| * B₁) * ‖v‖ := by ring
        · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero, norm_zero]
    _ = (B₀ + 2 * |p.2| * B₁) * ‖v‖ := by
        rw [integral_const_mul, integral_canonicalNormalKernel, mul_one]

end NormalLiftOperator

end ReactionDiffusionLib.ObliqueProblem.NormalLift

end
