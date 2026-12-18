module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.ParabolicEllipticSchauder.ScaledAvg
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Normal-Derivative Lifting Operator from $C^{1,\theta}(\mathbb{R}^d)$ to $C^{2,\theta}$

This module constructs an explicit, (under standard Lean axioms) normal-derivative lifting operator
$\Phi(g)(y', t) = t \int_{\mathbb{R}^d} g(y' - t z')\,\eta(z')\,dz'$ on
$\mathbb{R}^d \times \mathbb{R}$, where $\eta \in C_c^\infty(\mathbb{R}^d)$ is a fixed
nonnegative radially supported bump of integral $1$ supported in $\overline{B(0, 1)}$.

For any $g \in C^{1,\theta}(\mathbb{R}^d)$ ($\theta > 0$) with bounded value, bounded gradient,
and globally $\theta$-Hölder gradient, the lift $\Phi(g)$ is globally $C^2$ with globally bounded
and globally $\theta$-Hölder second Fréchet derivative, vanishes on $\{t = 0\}$, has boundary
derivative $D\Phi(g)(y', 0)(v', s) = s\,g(y')$, and satisfies quantitative $C^0$ and $C^1$ bounds
linear in $|t|$.

## Main declarations

* `TauCeti.PDE.normalLift`: the normal-derivative lifting operator $\Phi(g)(y', t)$.
* `TauCeti.PDE.normalLift_zero`: vanishing $\Phi(g)(y', 0) = 0$ on the boundary hyperplane.
* `TauCeti.PDE.abs_normalLift_le`: pointwise estimate $|\Phi(g)(y', t)| \le |t|\,\|g\|_\infty$.
* `TauCeti.PDE.norm_fderiv_normalLift_le`: first-derivative bound
  $\|D\Phi(g)(y', t)\| \le B_0 + 2|t|B_1$.
* `TauCeti.PDE.fderiv_normalLift_zero`: boundary Fréchet derivative
  $D\Phi(g)(y', 0)(v', s) = s\,g(y')$.
* `TauCeti.PDE.normalLift_contDiff`: global $C^2$ regularity of $\Phi(g)$.
* `TauCeti.PDE.exists_holder_fderiv_fderiv_normalLift`: global boundedness and global
  $\theta$-Hölder continuity of $D^2\Phi(g)$.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped Topology

namespace TauCeti.PDE

section NormalLiftOperator

variable {d : ℕ}

private abbrev TangN (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Fixed smooth bump on $\mathbb{R}^d$ with `rIn = 1/2` and `rOut = 1`. -/
private def canonicalNormalBump (d : ℕ) : ContDiffBump (0 : TangN d) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Normalized $C_c^\infty$ averaging kernel supported in $\overline{B(0, 1)}$. -/
private def canonicalNormalKernel (d : ℕ) : TangN d → ℝ :=
  (canonicalNormalBump d).normed volume

private lemma canonicalNormalKernel_nonneg (z' : TangN d) :
    0 ≤ canonicalNormalKernel d z' :=
  (canonicalNormalBump d).nonneg_normed z'

private lemma integral_canonicalNormalKernel (d : ℕ) :
    ∫ z' : TangN d, canonicalNormalKernel d z' = 1 :=
  (canonicalNormalBump d).integral_normed

private lemma canonicalNormalKernel_contDiff (d : ℕ) :
    ContDiff ℝ 1 (canonicalNormalKernel d) :=
  (canonicalNormalBump d).contDiff_normed

private lemma canonicalNormalKernel_hasCompactSupport (d : ℕ) :
    HasCompactSupport (canonicalNormalKernel d) :=
  (canonicalNormalBump d).hasCompactSupport_normed

private lemma tsupport_canonicalNormalKernel_subset (d : ℕ) :
    tsupport (canonicalNormalKernel d) ⊆ closedBall (0 : TangN d) 1 := by
  rw [canonicalNormalKernel, (canonicalNormalBump d).tsupport_normed_eq]
  rfl

private lemma continuous_affine_lift (p : TangN d × ℝ) :
    Continuous (fun z' : TangN d ↦ p.1 - p.2 • z') :=
  continuous_const.sub (continuous_id.const_smul p.2)

/-- Normal-derivative lifting operator $\Phi(g)(y', t) = t \int_{\mathbb{R}^d} g(y' - t z')\,
\eta(z')\,dz'$, where $\eta$ is the canonical normalized smooth bump on $\mathbb{R}^d$. -/
def normalLift (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  p.2 * ∫ z' : EuclideanSpace ℝ (Fin d), g (p.1 - p.2 • z') * canonicalNormalKernel d z'

/-- Pointwise evaluation formula for `normalLift`. -/
private lemma normalLift_apply (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    normalLift g p =
      p.2 * ∫ z' : EuclideanSpace ℝ (Fin d),
        g (p.1 - p.2 • z') * canonicalNormalKernel d z' := by
  rfl

/-- `normalLift g` vanishes identically on the boundary hyperplane $\{t = 0\}$. -/
@[simp] theorem normalLift_zero (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (y' : EuclideanSpace ℝ (Fin d)) :
    normalLift g (y', 0) = 0 := by
  simp [normalLift]

/-- Pointwise $C^0$ bound $|\Phi(g)(y', t)| \le |t|\,B_0$ for $|g| \le B_0$. -/
theorem abs_normalLift_le {g : EuclideanSpace ℝ (Fin d) → ℝ} {B₀ : ℝ}
    (hg0 : ∀ y', |g y'| ≤ B₀) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    |normalLift g p| ≤ |p.2| * B₀ := by
  rw [normalLift_apply, abs_mul]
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

/-- Shared algebraic decomposition of the directional integrand of `normalLift g`. -/
private lemma integral_normalLift_dir_eq {g : TangN d → ℝ} (hg : ContDiff ℝ 1 g)
    (p v : TangN d × ℝ) :
    ∫ z' : TangN d,
        (g (p.1 - p.2 • z') * v.2 + p.2 * fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')) *
          canonicalNormalKernel d z' =
      (∫ z' : TangN d, g (p.1 - p.2 • z') * canonicalNormalKernel d z') * v.2 +
        ∑ i : Fin d,
          scaledAvg (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1))
            (canonicalNormalKernel d) p * v.1 i -
        (∑ i : Fin d,
          scaledAvg (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1))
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
  simp_rw [integral_const_mul, scaledAvg_apply]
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
private lemma norm_fderiv_sub_smul_le {g : TangN d → ℝ} {B₁ : ℝ}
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

/-- First Fréchet derivative of `normalLift g` via differentiation under the integral sign. -/
private lemma hasFDerivAt_normalLift {g : TangN d → ℝ} {B₀ B₁ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hg : ContDiff ℝ 1 g)
    (hg0 : ∀ y', |g y'| ≤ B₀) (hg1 : ∀ y', ‖fderiv ℝ g y'‖ ≤ B₁)
    (p₀ : TangN d × ℝ) :
    HasFDerivAt (normalLift g)
      ((∫ z' : TangN d, g (p₀.1 - p₀.2 • z') * canonicalNormalKernel d z') •
          ContinuousLinearMap.snd ℝ (TangN d) ℝ +
        ∑ i : Fin d,
          scaledAvg (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1))
            (canonicalNormalKernel d) p₀ •
            ((EuclideanSpace.proj i : TangN d →L[ℝ] ℝ).comp
              (ContinuousLinearMap.fst ℝ (TangN d) ℝ)) -
        (∑ i : Fin d,
          scaledAvg (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1))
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
  have hlift_eq : normalLift g = fun p ↦ ∫ z' : TangN d, F p z' := by
    funext p
    rw [normalLift_apply, ← integral_const_mul]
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
  exact integral_normalLift_dir_eq hg p₀ (v', s)

/-- Boundary Fréchet derivative: at $(y', 0)$, $D\Phi(g)(y', 0)(v', s) = s\,g(y')$. -/
theorem fderiv_normalLift_zero {g : EuclideanSpace ℝ (Fin d) → ℝ} {B₀ B₁ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hg : ContDiff ℝ 1 g)
    (hg0 : ∀ y', |g y'| ≤ B₀) (hg1 : ∀ y', ‖fderiv ℝ g y'‖ ≤ B₁)
    (y' v' : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    fderiv ℝ (normalLift g) (y', 0) (v', s) = s * g y' := by
  rw [(hasFDerivAt_normalLift hB₀ hB₁ hg hg0 hg1 (y', 0)).fderiv]
  simp only [smul_apply, coe_snd', smul_eq_mul, scaledAvg_apply, zero_smul, sub_zero, zero_mul,
    Finset.sum_const_zero, add_zero, integral_const_mul, integral_canonicalNormalKernel, mul_one]
  ring

/-- First-derivative bound $\|D\Phi(g)(y', t)\| \le B_0 + 2|t|B_1$. -/
theorem norm_fderiv_normalLift_le {g : EuclideanSpace ℝ (Fin d) → ℝ} {B₀ B₁ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hg : ContDiff ℝ 1 g)
    (hg0 : ∀ y', |g y'| ≤ B₀) (hg1 : ∀ y', ‖fderiv ℝ g y'‖ ≤ B₁)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    ‖fderiv ℝ (normalLift g) p‖ ≤ B₀ + 2 * |p.2| * B₁ := by
  let η := canonicalNormalKernel d
  have hη_c1 : ContDiff ℝ 1 η := canonicalNormalKernel_contDiff d
  have hη_cs : HasCompactSupport η := canonicalNormalKernel_hasCompactSupport d
  have hη_int : Integrable η := hη_c1.continuous.integrable_of_hasCompactSupport hη_cs
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [(hasFDerivAt_normalLift hB₀ hB₁ hg hg0 hg1 p).fderiv]
  have heval : ((∫ z' : TangN d, g (p.1 - p.2 • z') * η z') •
      ContinuousLinearMap.snd ℝ (TangN d) ℝ +
    ∑ i : Fin d,
      scaledAvg (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1)) η p •
        ((EuclideanSpace.proj i : TangN d →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (TangN d) ℝ)) -
    (∑ i : Fin d,
      scaledAvg (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1))
        (fun z' ↦ z' i * η z') p) •
      ContinuousLinearMap.snd ℝ (TangN d) ℝ) v =
      ∫ z' : TangN d,
        (g (p.1 - p.2 • z') * v.2 + p.2 * fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')) *
          η z' := by
    simp only [sub_apply, add_apply, smul_apply, sum_apply, comp_apply, coe_fst', coe_snd',
      PiLp.proj_apply, smul_eq_mul]
    exact (integral_normalLift_dir_eq hg p v).symm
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

/-- Regularity of the unscaled averaging term $A_0(y', t) = \int g(y' - t z')\,\eta(z')\,dz'$. -/
private lemma avgTerm_c1_holder {g : TangN d → ℝ} {θ B₁ B₂ : ℝ}
    (hθ0 : 0 < θ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hg : ContDiff ℝ 1 g)
    (hg1 : ∀ y', ‖fderiv ℝ g y'‖ ≤ B₁)
    (hg2 : ∀ a b, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ B₂ * ‖a - b‖ ^ θ) :
    let A₀ : TangN d × ℝ → ℝ :=
      fun p ↦ ∫ z' : TangN d, g (p.1 - p.2 • z') * canonicalNormalKernel d z'
    ContDiff ℝ 1 A₀ ∧
      ∃ K : ℝ, 0 ≤ K ∧
        (∀ p, ‖fderiv ℝ A₀ p‖ ≤ K) ∧
        (∀ p q, ‖fderiv ℝ A₀ p - fderiv ℝ A₀ q‖ ≤ K * ‖p - q‖ ^ θ) := by
  intro A₀
  let η := canonicalNormalKernel d
  have hη_c1 : ContDiff ℝ 1 η := canonicalNormalKernel_contDiff d
  have hη_cs : HasCompactSupport η := canonicalNormalKernel_hasCompactSupport d
  have hη_int : Integrable η := hη_c1.continuous.integrable_of_hasCompactSupport hη_cs
  let F' : (TangN d × ℝ) → TangN d → (TangN d × ℝ) →L[ℝ] ℝ :=
    fun p z' ↦
      η z' • ((fderiv ℝ g (p.1 - p.2 • z')).comp
        (ContinuousLinearMap.fst ℝ (TangN d) ℝ -
          (ContinuousLinearMap.snd ℝ (TangN d) ℝ).smulRight z'))
  have hF'_norm : ∀ p z', ‖F' p z'‖ ≤ (2 * B₁) * η z' := by
    intro p z'
    by_cases hz : z' ∈ tsupport η
    · have hz_norm : ‖z'‖ ≤ 1 := by
        have := tsupport_canonicalNormalKernel_subset d hz
        rwa [mem_closedBall, dist_zero_right] at this
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (by positivity) (canonicalNormalKernel_nonneg z')) fun v ↦ ?_
      simp only [F', smul_apply, comp_apply, sub_apply, coe_fst', coe_snd', smulRight_apply,
        smul_eq_mul, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (canonicalNormalKernel_nonneg z')]
      calc η z' * |fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')|
          = η z' * ‖fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z')‖ := by
            rw [Real.norm_eq_abs]
        _ ≤ η z' * (B₁ * (2 * ‖v‖)) :=
            mul_le_mul_of_nonneg_left
              (norm_fderiv_sub_smul_le hB₁ hg1 p v hz_norm) (canonicalNormalKernel_nonneg z')
        _ = 2 * B₁ * η z' * ‖v‖ := by ring
    · have hη0 : η z' = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [F', hη0]
  have hF'_cont : ∀ p : TangN d × ℝ, Continuous (F' p) := fun p ↦ by
    have harg : Continuous (fun z' : TangN d ↦ p.1 - p.2 • z') := continuous_affine_lift p
    have hsm : Continuous (fun z' : TangN d ↦
        (ContinuousLinearMap.snd ℝ (TangN d) ℝ).smulRight z') :=
      ((ContinuousLinearMap.smulRightL ℝ (TangN d × ℝ) (TangN d))
          (ContinuousLinearMap.snd ℝ (TangN d) ℝ)).continuous
    exact hη_c1.continuous.smul
      ((ContinuousLinearMap.compL ℝ (TangN d × ℝ) (TangN d) ℝ).continuous₂.comp₂
        ((hg.continuous_fderiv one_ne_zero).comp harg) (continuous_const.sub hsm))
  have hfd : ∀ p : TangN d × ℝ, HasFDerivAt A₀ (∫ z' : TangN d, F' p z') p := by
    intro p₀
    have hF_cont : ∀ p : TangN d × ℝ,
        Continuous (fun z' : TangN d ↦ g (p.1 - p.2 • z') * η z') := fun p ↦
      (hg.continuous.comp (continuous_affine_lift p)).mul hη_c1.continuous
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (ball_mem_nhds p₀ zero_lt_one)
      (Eventually.of_forall fun p ↦ (hF_cont p).aestronglyMeasurable)
      ((hF_cont p₀).integrable_of_hasCompactSupport hη_cs.mul_left)
      (hF'_cont p₀).aestronglyMeasurable
      (Eventually.of_forall fun z' p _ ↦ hF'_norm p z')
      (hη_int.const_mul (2 * B₁))
      (Eventually.of_forall fun z' p _ ↦ ?_)
    have harg : HasFDerivAt (fun q : TangN d × ℝ ↦ q.1 - q.2 • z')
        (ContinuousLinearMap.fst ℝ (TangN d) ℝ -
          (ContinuousLinearMap.snd ℝ (TangN d) ℝ).smulRight z') p := by
      have hsm : HasFDerivAt (fun q : TangN d × ℝ ↦ q.2 • z')
          ((ContinuousLinearMap.snd ℝ (TangN d) ℝ).smulRight z') p :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := TangN d) (F := ℝ)).smul_const z'
      exact (hasFDerivAt_fst (𝕜 := ℝ) (E := TangN d) (F := ℝ)).fun_sub hsm
    have hg_comp : HasFDerivAt (fun q : TangN d × ℝ ↦ g (q.1 - q.2 • z')) _ p :=
      ((hg.differentiable one_ne_zero _).hasFDerivAt).comp p harg
    have hmul := hg_comp.mul_const (η z')
    refine hmul.congr_fderiv (ContinuousLinearMap.ext fun ⟨v', s⟩ ↦ ?_)
    simp only [F', smul_apply, comp_apply, sub_apply, coe_fst', coe_snd', smulRight_apply,
      smul_eq_mul]
  have hfderiv_eq : fderiv ℝ A₀ = fun p ↦ ∫ z' : TangN d, F' p z' :=
    funext fun p ↦ (hfd p).fderiv
  have hbd : ∀ p : TangN d × ℝ, ‖fderiv ℝ A₀ p‖ ≤ 2 * B₁ := by
    intro p
    rw [hfderiv_eq]
    calc ‖∫ z' : TangN d, F' p z'‖
        ≤ ∫ z' : TangN d, (2 * B₁) * η z' :=
          norm_integral_le_of_norm_le (hη_int.const_mul (2 * B₁))
            (Eventually.of_forall fun z' ↦ hF'_norm p z')
      _ = 2 * B₁ := by rw [integral_const_mul, integral_canonicalNormalKernel, mul_one]
  set Kh : ℝ := 2 * B₂ * (2 : ℝ) ^ θ
  have hKh_nn : 0 ≤ Kh := by positivity
  have hhold : ∀ p q : TangN d × ℝ,
      ‖fderiv ℝ A₀ p - fderiv ℝ A₀ q‖ ≤ Kh * ‖p - q‖ ^ θ := by
    intro p q
    rw [hfderiv_eq]
    have hint_p : Integrable (F' p) :=
      (hη_int.const_mul (2 * B₁)).mono' (hF'_cont p).aestronglyMeasurable
        (Eventually.of_forall fun z' ↦ hF'_norm p z')
    have hint_q : Integrable (F' q) :=
      (hη_int.const_mul (2 * B₁)).mono' (hF'_cont q).aestronglyMeasurable
        (Eventually.of_forall fun z' ↦ hF'_norm q z')
    rw [← integral_sub hint_p hint_q]
    calc ‖∫ z' : TangN d, (F' p z' - F' q z')‖
        ≤ ∫ z' : TangN d, (Kh * ‖p - q‖ ^ θ) * η z' := by
          refine norm_integral_le_of_norm_le (hη_int.const_mul _)
            (Eventually.of_forall fun z' ↦ ?_)
          by_cases hz : z' ∈ tsupport η
          · have hz_norm : ‖z'‖ ≤ 1 := by
              have := tsupport_canonicalNormalKernel_subset d hz
              rwa [mem_closedBall, dist_zero_right] at this
            refine ContinuousLinearMap.opNorm_le_bound _
              (mul_nonneg (mul_nonneg hKh_nn (Real.rpow_nonneg (norm_nonneg _) θ))
                (canonicalNormalKernel_nonneg z')) fun v ↦ ?_
            simp only [F', sub_apply, smul_apply, comp_apply, coe_fst', coe_snd',
              smulRight_apply, smul_eq_mul, ← mul_sub, Real.norm_eq_abs, abs_mul]
            rw [abs_of_nonneg (canonicalNormalKernel_nonneg z')]
            have harg_le : ‖(p.1 - p.2 • z') - (q.1 - q.2 • z')‖ ≤ 2 * ‖p - q‖ := by
              have hrew : (p.1 - p.2 • z') - (q.1 - q.2 • z') =
                  (p.1 - q.1) - (p.2 - q.2) • z' := by rw [sub_smul]; abel
              rw [hrew]
              calc ‖(p.1 - q.1) - (p.2 - q.2) • z'‖
                  ≤ ‖p.1 - q.1‖ + ‖(p.2 - q.2) • z'‖ := norm_sub_le _ _
                _ = ‖p.1 - q.1‖ + |p.2 - q.2| * ‖z'‖ := by rw [norm_smul, Real.norm_eq_abs]
                _ ≤ ‖p - q‖ + ‖p - q‖ * 1 :=
                    add_le_add (le_max_left _ _)
                      (mul_le_mul (le_max_right _ _) hz_norm (norm_nonneg _) (norm_nonneg _))
                _ = 2 * ‖p - q‖ := by ring
            have hdiff_v : ‖v.1 - v.2 • z'‖ ≤ 2 * ‖v‖ := by
              calc ‖v.1 - v.2 • z'‖ ≤ ‖v.1‖ + ‖v.2 • z'‖ := norm_sub_le _ _
                _ = ‖v.1‖ + |v.2| * ‖z'‖ := by rw [norm_smul, Real.norm_eq_abs]
                _ ≤ ‖v‖ + ‖v‖ * 1 :=
                    add_le_add (le_max_left _ _)
                      (mul_le_mul (le_max_right _ _) hz_norm (norm_nonneg _) (norm_nonneg _))
                _ = 2 * ‖v‖ := by ring
            calc η z' * |fderiv ℝ g (p.1 - p.2 • z') (v.1 - v.2 • z') -
                  fderiv ℝ g (q.1 - q.2 • z') (v.1 - v.2 • z')|
                = η z' * ‖(fderiv ℝ g (p.1 - p.2 • z') - fderiv ℝ g (q.1 - q.2 • z'))
                    (v.1 - v.2 • z')‖ := by rw [sub_apply, Real.norm_eq_abs]
              _ ≤ η z' * ((B₂ * (2 * ‖p - q‖) ^ θ) * (2 * ‖v‖)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (canonicalNormalKernel_nonneg z')
                  calc ‖(fderiv ℝ g (p.1 - p.2 • z') - fderiv ℝ g (q.1 - q.2 • z'))
                        (v.1 - v.2 • z')‖
                      ≤ ‖fderiv ℝ g (p.1 - p.2 • z') - fderiv ℝ g (q.1 - q.2 • z')‖ *
                        ‖v.1 - v.2 • z'‖ := ContinuousLinearMap.le_opNorm _ _
                    _ ≤ (B₂ * (2 * ‖p - q‖) ^ θ) * (2 * ‖v‖) := by
                        refine mul_le_mul ?_ hdiff_v (norm_nonneg _) (by positivity)
                        exact (hg2 _ _).trans (mul_le_mul_of_nonneg_left
                          (Real.rpow_le_rpow (norm_nonneg _) harg_le hθ0.le) hB₂)
              _ = Kh * ‖p - q‖ ^ θ * η z' * ‖v‖ := by
                  rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
                  dsimp [Kh]; ring
          · have hη0 : η z' = 0 := image_eq_zero_of_notMem_tsupport hz
            simp [F', hη0]
      _ = Kh * ‖p - q‖ ^ θ := by
          rw [integral_const_mul, integral_canonicalNormalKernel, mul_one]
  have hcont_fd : Continuous (fderiv ℝ A₀) := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [Metric.continuousAt_iff]
    intro ε hε
    have htend : Tendsto (fun b : TangN d × ℝ ↦ Kh * ‖b - a‖ ^ θ) (𝓝 a) (𝓝 0) := by
      have h0 : (0 : ℝ) = Kh * ‖a - a‖ ^ θ := by
        rw [sub_self, norm_zero, Real.zero_rpow hθ0.ne', mul_zero]
      rw [h0]
      exact (continuous_const.mul
        ((Real.continuous_rpow_const hθ0.le).comp
          (continuous_norm.comp (continuous_id.sub continuous_const)))).continuousAt
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (htend (Iio_mem_nhds hε))
    refine ⟨δ, hδ, fun b hb ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hhold b a).trans_lt (hsub hb)
  have hc1 : ContDiff ℝ 1 A₀ := by
    rw [contDiff_one_iff_fderiv]
    exact ⟨fun p ↦ (hfd p).differentiableAt, hcont_fd⟩
  refine ⟨hc1, max (2 * B₁) Kh, le_trans (by positivity) (le_max_left _ _), ?_, ?_⟩
  · intro p; exact (hbd p).trans (le_max_left _ _)
  · intro p q
    exact (hhold p q).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) θ))

/-- Helper: if $c : E \to \mathbb{R}$ is $C^1$ with bounded and $\theta$-Hölder derivative,
then $p \mapsto c(p) \cdot L$ is $C^1$ with bounded and $\theta$-Hölder derivative. -/
private lemma smul_const_c1_holder {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {θ : ℝ} {c : E → ℝ} {L : W}
    (hc : ContDiff ℝ 1 c) {K : ℝ}
    (hbd : ∀ p, ‖fderiv ℝ c p‖ ≤ K)
    (hhold : ∀ p q, ‖fderiv ℝ c p - fderiv ℝ c q‖ ≤ K * ‖p - q‖ ^ θ) :
    ContDiff ℝ 1 (fun p ↦ c p • L) ∧
      (∀ p, ‖fderiv ℝ (fun x ↦ c x • L) p‖ ≤ K * ‖L‖) ∧
      (∀ p q, ‖fderiv ℝ (fun x ↦ c x • L) p - fderiv ℝ (fun x ↦ c x • L) q‖ ≤
        (K * ‖L‖) * ‖p - q‖ ^ θ) := by
  have hfd : ∀ p : E, fderiv ℝ (fun x ↦ c x • L) p =
      (fderiv ℝ c p).smulRight L := fun p ↦
    ((hc.differentiable one_ne_zero p).hasFDerivAt.smul_const L).fderiv
  refine ⟨hc.smul contDiff_const, fun p ↦ ?_, fun p q ↦ ?_⟩
  · rw [hfd p, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hbd p) (norm_nonneg L)
  · have hsub_sr : (fderiv ℝ c p).smulRight L - (fderiv ℝ c q).smulRight L =
        (fderiv ℝ c p - fderiv ℝ c q).smulRight L :=
      ContinuousLinearMap.ext fun x ↦ by simp [sub_smul]
    rw [hfd p, hfd q, hsub_sr, ContinuousLinearMap.norm_smulRight_apply]
    calc ‖fderiv ℝ c p - fderiv ℝ c q‖ * ‖L‖
        ≤ (K * ‖p - q‖ ^ θ) * ‖L‖ :=
          mul_le_mul_of_nonneg_right (hhold p q) (norm_nonneg L)
      _ = (K * ‖L‖) * ‖p - q‖ ^ θ := by ring

/-- Combined global $C^2$ regularity and global bounded/$\theta$-Hölder $D^2$ estimate for
`normalLift g`. -/
private lemma normalLift_c2_and_holder {g : TangN d → ℝ} {θ B₀ B₁ B₂ : ℝ}
    (hθ0 : 0 < θ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hg : ContDiff ℝ 1 g) (hg0 : ∀ y', |g y'| ≤ B₀)
    (hg1 : ∀ y', ‖fderiv ℝ g y'‖ ≤ B₁)
    (hg2 : ∀ a b, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ B₂ * ‖a - b‖ ^ θ) :
    ContDiff ℝ 2 (normalLift g) ∧
      ∃ K : ℝ, 0 ≤ K ∧
        (∀ p, ‖fderiv ℝ (fderiv ℝ (normalLift g)) p‖ ≤ K) ∧
        (∀ p q, ‖fderiv ℝ (fderiv ℝ (normalLift g)) p -
            fderiv ℝ (fderiv ℝ (normalLift g)) q‖ ≤ K * ‖p - q‖ ^ θ) := by
  let P := TangN d × ℝ
  let η := canonicalNormalKernel d
  have hη_c1 : ContDiff ℝ 1 η := canonicalNormalKernel_contDiff d
  have hη_cs : HasCompactSupport η := canonicalNormalKernel_hasCompactSupport d
  let A₀ : P → ℝ := fun p ↦ ∫ z' : TangN d, g (p.1 - p.2 • z') * η z'
  let S₁ : Fin d → P → ℝ := fun i ↦
    scaledAvg (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1)) η
  let S₂ : Fin d → P → ℝ := fun i ↦
    scaledAvg (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1)) (fun z' ↦ z' i * η z')
  let Ls : P →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (TangN d) ℝ
  let Li : Fin d → (P →L[ℝ] ℝ) := fun i ↦
    (EuclideanSpace.proj i : TangN d →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (TangN d) ℝ)
  have hfderiv_eq : fderiv ℝ (normalLift g) =
      fun p ↦ A₀ p • Ls + (∑ i : Fin d, S₁ i p • Li i) -
        (∑ i : Fin d, S₂ i p) • Ls := by
    funext p
    exact (hasFDerivAt_normalLift hB₀ hB₁ hg hg0 hg1 p).fderiv
  have hA₀ := avgTerm_c1_holder hθ0 hB₁ hB₂ hg hg1 hg2
  obtain ⟨hA₀_c1, K₀, hK₀_nn, hA₀_bd, hA₀_hold⟩ := hA₀
  have hgi_props : ∀ i : Fin d,
      (∀ y', |fderiv ℝ g y' (EuclideanSpace.single i 1)| ≤ B₁) ∧
      (∀ a b, |fderiv ℝ g a (EuclideanSpace.single i 1) -
          fderiv ℝ g b (EuclideanSpace.single i 1)| ≤ B₂ * ‖a - b‖ ^ θ) := by
    intro i
    have hnorm_e : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.single, PiLp.norm_single]
    refine ⟨fun y' ↦ ?_, fun a b ↦ ?_⟩
    · calc |fderiv ℝ g y' (EuclideanSpace.single i 1)|
          = ‖fderiv ℝ g y' (EuclideanSpace.single i 1)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ g y'‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ B₁ * 1 := (mul_le_mul_of_nonneg_right (hg1 y') (norm_nonneg _)).trans
            (by rw [hnorm_e])
        _ = B₁ := mul_one _
    · calc |fderiv ℝ g a (EuclideanSpace.single i 1) -
            fderiv ℝ g b (EuclideanSpace.single i 1)|
          = ‖(fderiv ℝ g a - fderiv ℝ g b) (EuclideanSpace.single i 1)‖ := by
            rw [sub_apply, Real.norm_eq_abs]
        _ ≤ ‖fderiv ℝ g a - fderiv ℝ g b‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (B₂ * ‖a - b‖ ^ θ) * 1 := by rw [hnorm_e, mul_one, mul_one]; exact hg2 a b
        _ = B₂ * ‖a - b‖ ^ θ := mul_one _
  have hS₁ : ∀ i : Fin d, ContDiff ℝ 1 (S₁ i) ∧
      ∃ K : ℝ, 0 ≤ K ∧
        (∀ p, ‖fderiv ℝ (S₁ i) p‖ ≤ K) ∧
        (∀ p q, ‖fderiv ℝ (S₁ i) p - fderiv ℝ (S₁ i) q‖ ≤
          K * ‖p - q‖ ^ θ) := fun i ↦
    scaledAvg_c1_holder hθ0 hB₁ hB₂ (hgi_props i).1 (hgi_props i).2 hη_c1 hη_cs
  have hS₂ : ∀ i : Fin d, ContDiff ℝ 1 (S₂ i) ∧
      ∃ K : ℝ, 0 ≤ K ∧
        (∀ p, ‖fderiv ℝ (S₂ i) p‖ ≤ K) ∧
        (∀ p q, ‖fderiv ℝ (S₂ i) p - fderiv ℝ (S₂ i) q‖ ≤
          K * ‖p - q‖ ^ θ) := fun i ↦
    scaledAvg_c1_holder hθ0 hB₁ hB₂ (hgi_props i).1 (hgi_props i).2
      ((EuclideanSpace.proj i : TangN d →L[ℝ] ℝ).contDiff.mul hη_c1) hη_cs.mul_left
  choose K₁ hK₁_nn hS₁_bd hS₁_hold using fun i ↦ (hS₁ i).2
  choose K₂ hK₂_nn hS₂_bd hS₂_hold using fun i ↦ (hS₂ i).2
  have hT0 := smul_const_c1_holder (L := Ls) hA₀_c1 hA₀_bd hA₀_hold
  have hT1 : ∀ i : Fin d, ContDiff ℝ 1 (fun p ↦ S₁ i p • Li i) ∧
      (∀ p, ‖fderiv ℝ (fun x ↦ S₁ i x • Li i) p‖ ≤ K₁ i * ‖Li i‖) ∧
      (∀ p q, ‖fderiv ℝ (fun x ↦ S₁ i x • Li i) p -
          fderiv ℝ (fun x ↦ S₁ i x • Li i) q‖ ≤
        (K₁ i * ‖Li i‖) * ‖p - q‖ ^ θ) := fun i ↦
    smul_const_c1_holder (L := Li i) (hS₁ i).1 (hS₁_bd i) (hS₁_hold i)
  have hT2 : ∀ i : Fin d, ContDiff ℝ 1 (fun p ↦ S₂ i p • Ls) ∧
      (∀ p, ‖fderiv ℝ (fun x ↦ S₂ i x • Ls) p‖ ≤ K₂ i * ‖Ls‖) ∧
      (∀ p q, ‖fderiv ℝ (fun x ↦ S₂ i x • Ls) p -
          fderiv ℝ (fun x ↦ S₂ i x • Ls) q‖ ≤
        (K₂ i * ‖Ls‖) * ‖p - q‖ ^ θ) := fun i ↦
    smul_const_c1_holder (L := Ls) (hS₂ i).1 (hS₂_bd i) (hS₂_hold i)
  have hfderiv_rew : fderiv ℝ (normalLift g) =
      fun p ↦ A₀ p • Ls + (∑ i : Fin d, S₁ i p • Li i) -
        ∑ i : Fin d, S₂ i p • Ls := by
    rw [hfderiv_eq]
    funext p
    rw [Finset.sum_smul]
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ (normalLift g)) := by
    rw [hfderiv_rew]
    exact (hT0.1.add (ContDiff.sum fun i _ ↦ (hT1 i).1)).sub (ContDiff.sum fun i _ ↦ (hT2 i).1)
  have hc2 : ContDiff ℝ 2 (normalLift g) := by
    change ContDiff ℝ ((1 : ℕ) + 1) (normalLift g)
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun p ↦ (hasFDerivAt_normalLift hB₀ hB₁ hg hg0 hg1 p).differentiableAt,
      by simp, hfd_c1⟩
  have hD2_eq : ∀ p : P,
      fderiv ℝ (fderiv ℝ (normalLift g)) p =
        fderiv ℝ (fun x ↦ A₀ x • Ls) p +
          (∑ i : Fin d, fderiv ℝ (fun x ↦ S₁ i x • Li i) p) -
          ∑ i : Fin d, fderiv ℝ (fun x ↦ S₂ i x • Ls) p := by
    intro p
    rw [hfderiv_rew]
    have hd0 : DifferentiableAt ℝ (fun x ↦ A₀ x • Ls) p :=
      hT0.1.differentiable one_ne_zero p
    have hd1 : ∀ i : Fin d, DifferentiableAt ℝ (fun x ↦ S₁ i x • Li i) p := fun i ↦
      (hT1 i).1.differentiable one_ne_zero p
    have hd2 : ∀ i : Fin d, DifferentiableAt ℝ (fun x ↦ S₂ i x • Ls) p := fun i ↦
      (hT2 i).1.differentiable one_ne_zero p
    have hsum1 : HasFDerivAt (fun x ↦ ∑ i : Fin d, S₁ i x • Li i)
        (∑ i : Fin d, fderiv ℝ (fun x ↦ S₁ i x • Li i) p) p :=
      HasFDerivAt.fun_sum fun i _ ↦ (hd1 i).hasFDerivAt
    have hsum2 : HasFDerivAt (fun x ↦ ∑ i : Fin d, S₂ i x • Ls)
        (∑ i : Fin d, fderiv ℝ (fun x ↦ S₂ i x • Ls) p) p :=
      HasFDerivAt.fun_sum fun i _ ↦ (hd2 i).hasFDerivAt
    exact ((hd0.hasFDerivAt.fun_add hsum1).fun_sub hsum2).fderiv
  set Ktot : ℝ :=
    K₀ * ‖Ls‖ + (∑ i : Fin d, K₁ i * ‖Li i‖) + ∑ i : Fin d, K₂ i * ‖Ls‖
  have hKtot_nn : 0 ≤ Ktot :=
    add_nonneg (add_nonneg (mul_nonneg hK₀_nn (norm_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hK₁_nn i) (norm_nonneg _)))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hK₂_nn i) (norm_nonneg _))
  refine ⟨hc2, Ktot, hKtot_nn, fun p ↦ ?_, fun p q ↦ ?_⟩
  · rw [hD2_eq p]
    let t0 := fderiv ℝ (fun x ↦ A₀ x • Ls) p
    let t1 := ∑ i : Fin d, fderiv ℝ (fun x ↦ S₁ i x • Li i) p
    let t2 := ∑ i : Fin d, fderiv ℝ (fun x ↦ S₂ i x • Ls) p
    have hle1 : ‖t0 + t1 - t2‖ ≤ ‖t0‖ + ‖t1‖ + ‖t2‖ :=
      (norm_sub_le (t0 + t1) t2).trans (add_le_add (norm_add_le t0 t1) le_rfl)
    have hle2 : ‖t0‖ + ‖t1‖ + ‖t2‖ ≤ Ktot :=
      add_le_add (add_le_add (hT0.2.1 p)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hT1 i).2.1 p)))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hT2 i).2.1 p))
    exact hle1.trans hle2
  · rw [hD2_eq p, hD2_eq q]
    let d0 := fderiv ℝ (fun x ↦ A₀ x • Ls) p - fderiv ℝ (fun x ↦ A₀ x • Ls) q
    let d1 := ∑ i : Fin d,
      (fderiv ℝ (fun x ↦ S₁ i x • Li i) p - fderiv ℝ (fun x ↦ S₁ i x • Li i) q)
    let d2 := ∑ i : Fin d,
      (fderiv ℝ (fun x ↦ S₂ i x • Ls) p - fderiv ℝ (fun x ↦ S₂ i x • Ls) q)
    have hrew :
        (fderiv ℝ (fun x ↦ A₀ x • Ls) p +
            (∑ i : Fin d, fderiv ℝ (fun x ↦ S₁ i x • Li i) p) -
            ∑ i : Fin d, fderiv ℝ (fun x ↦ S₂ i x • Ls) p) -
        (fderiv ℝ (fun x ↦ A₀ x • Ls) q +
            (∑ i : Fin d, fderiv ℝ (fun x ↦ S₁ i x • Li i) q) -
            ∑ i : Fin d, fderiv ℝ (fun x ↦ S₂ i x • Ls) q) = d0 + d1 - d2 := by
      dsimp only [d0, d1, d2]
      simp only [Finset.sum_sub_distrib]
      abel
    rw [hrew]
    have hle1 : ‖d0 + d1 - d2‖ ≤ ‖d0‖ + ‖d1‖ + ‖d2‖ :=
      (norm_sub_le (d0 + d1) d2).trans (add_le_add (norm_add_le d0 d1) le_rfl)
    have hle2 : ‖d0‖ + ‖d1‖ + ‖d2‖ ≤
        (K₀ * ‖Ls‖) * ‖p - q‖ ^ θ +
          (∑ i : Fin d, (K₁ i * ‖Li i‖) * ‖p - q‖ ^ θ) +
          ∑ i : Fin d, (K₂ i * ‖Ls‖) * ‖p - q‖ ^ θ :=
      add_le_add (add_le_add (hT0.2.2 p q)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hT1 i).2.2 p q)))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hT2 i).2.2 p q))
    have heq3 : (K₀ * ‖Ls‖) * ‖p - q‖ ^ θ +
          (∑ i : Fin d, (K₁ i * ‖Li i‖) * ‖p - q‖ ^ θ) +
          ∑ i : Fin d, (K₂ i * ‖Ls‖) * ‖p - q‖ ^ θ = Ktot * ‖p - q‖ ^ θ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      dsimp [Ktot]
      ring
    exact (hle1.trans hle2).trans_eq heq3

/-- Global $C^2$ regularity of `normalLift g` for $g \in C^{1,\theta}(\mathbb{R}^d)$. -/
theorem normalLift_contDiff {g : EuclideanSpace ℝ (Fin d) → ℝ} {θ B₀ B₁ B₂ : ℝ}
    (hθ0 : 0 < θ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hg : ContDiff ℝ 1 g) (hg0 : ∀ y', |g y'| ≤ B₀)
    (hg1 : ∀ y', ‖fderiv ℝ g y'‖ ≤ B₁)
    (hg2 : ∀ a b, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ B₂ * ‖a - b‖ ^ θ) :
    ContDiff ℝ 2 (normalLift g) :=
  (normalLift_c2_and_holder hθ0 hB₀ hB₁ hB₂ hg hg0 hg1 hg2).1

/-- Global boundedness and global $\theta$-Hölder continuity of the second Fréchet derivative of
`normalLift g` for $g \in C^{1,\theta}(\mathbb{R}^d)$. -/
theorem exists_holder_fderiv_fderiv_normalLift {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ B₀ B₁ B₂ : ℝ} (hθ0 : 0 < θ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hB₂ : 0 ≤ B₂) (hg : ContDiff ℝ 1 g) (hg0 : ∀ y', |g y'| ≤ B₀)
    (hg1 : ∀ y', ‖fderiv ℝ g y'‖ ≤ B₁)
    (hg2 : ∀ a b, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ B₂ * ‖a - b‖ ^ θ) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ p, ‖fderiv ℝ (fderiv ℝ (normalLift g)) p‖ ≤ K) ∧
      (∀ p q, ‖fderiv ℝ (fderiv ℝ (normalLift g)) p -
          fderiv ℝ (fderiv ℝ (normalLift g)) q‖ ≤ K * ‖p - q‖ ^ θ) :=
  (normalLift_c2_and_holder hθ0 hB₀ hB₁ hB₂ hg hg0 hg1 hg2).2

end NormalLiftOperator

end TauCeti.PDE

end
