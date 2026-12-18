module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# $C^{0,\theta} \to C^{1,\theta}$ Regularity of Scaled Convolution-Type Averages

This module develops the $C^{0,\theta} \to C^{1,\theta}$ smoothing theorem for the scaled
averaging operator
$$J(F, \zeta)(y', t) = t \int_{\mathbb{R}^d} F(y' - t z')\,\zeta(z')\,dz'$$
on $\mathbb{R}^d \times \mathbb{R}$, where $F : \mathbb{R}^d \to \mathbb{R}$ is globally bounded
and globally $\theta$-Hölder ($\theta > 0$) and $\zeta \in C_c^1(\mathbb{R}^d)$.

For $t \ne 0$, changing variables $u' = y' - t z'$ moves the parameter $(y', t)$ onto the smooth
kernel $\zeta$, allowing differentiation under the integral sign. At $t = 0$, the integration-by-
parts identity $\int_{\mathbb{R}^d} D\zeta(z')(z')\,dz' = -d \int_{\mathbb{R}^d} \zeta(z')\,dz'$
shows that the candidate derivative reduces to $(v', s) \mapsto s\,F(y')\int \zeta$, matching the
direct $\theta$-Hölder Taylor remainder bound.

## Main declarations

* `TauCeti.PDE.scaledAvg`: the scaled averaging operator $J(F, \zeta)(y', t)$.
* `TauCeti.PDE.scaledAvg_c1_holder`: global $C^1$ regularity with globally bounded and globally
  $\theta$-Hölder Fréchet derivative.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped Topology

namespace TauCeti.PDE

section ScalingKernel

variable {d : ℕ}

private abbrev Tang (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Derivative of the scaling factor $\tau \mapsto \tau\,|\tau|^{-d}$ away from zero. -/
private lemma hasDerivAt_mul_inv_abs_pow (d : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun τ : ℝ ↦ τ * (|τ| ^ d)⁻¹) ((1 - (d : ℝ)) * (|t| ^ d)⁻¹) t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hev : (fun τ : ℝ ↦ τ * (|τ| ^ d)⁻¹) =ᶠ[𝓝 t]
        fun τ ↦ τ * ((-τ) ^ d)⁻¹ := by
      filter_upwards [isOpen_Iio.mem_nhds hneg] with τ hτ
      rw [abs_of_neg hτ]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hpow : HasDerivAt (fun τ : ℝ ↦ (-τ) ^ d) ((d : ℝ) * (-t) ^ (d - 1) * (-1)) t := by
      have hneg_id : HasDerivAt (fun τ : ℝ ↦ -τ) (-1 : ℝ) t := (hasDerivAt_id' t).neg
      simpa [Function.comp_def] using (hasDerivAt_pow d (-t)).comp t hneg_id
    have hinv : HasDerivAt (fun τ : ℝ ↦ ((-τ) ^ d)⁻¹)
        (-((d : ℝ) * (-t) ^ (d - 1) * (-1)) / ((-t) ^ d) ^ 2) t :=
      hpow.inv (pow_ne_zero d (neg_ne_zero.mpr ht))
    have hmul := (hasDerivAt_id' t).fun_mul hinv
    refine hmul.congr_deriv ?_
    rw [abs_of_neg hneg]
    cases d with
    | zero => simp
    | succ k =>
      have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [hnt]
      ring
  · have hev : (fun τ : ℝ ↦ τ * (|τ| ^ d)⁻¹) =ᶠ[𝓝 t]
        fun τ ↦ τ * (τ ^ d)⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds hpos] with τ hτ
      rw [abs_of_pos hτ]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hinv : HasDerivAt (fun τ : ℝ ↦ (τ ^ d)⁻¹)
        (-((d : ℝ) * t ^ (d - 1)) / (t ^ d) ^ 2) t :=
      (hasDerivAt_pow d t).inv (pow_ne_zero d ht)
    have hmul := (hasDerivAt_id' t).fun_mul hinv
    refine hmul.congr_deriv ?_
    rw [abs_of_pos hpos]
    cases d with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [ht]
      ring

/-- Integration-by-parts identity $\int_{\mathbb{R}^d} D\zeta(z')(z')\,dz' =
-d \int_{\mathbb{R}^d} \zeta(z')\,dz'$ for $\zeta \in C_c^1(\mathbb{R}^d)$. -/
private lemma integral_fderiv_self_eq_neg_dim_mul
    {ζ : Tang d → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) :
    ∫ z' : Tang d, fderiv ℝ ζ z' z' = -((d : ℝ) * ∫ z' : Tang d, ζ z') := by
  have hint_ζ : Integrable ζ := hζ.continuous.integrable_of_hasCompactSupport hζc
  have hterm : ∀ i : Fin d,
      ∫ z' : Tang d, (ζ z' + z' i * fderiv ℝ ζ z' (EuclideanSpace.single i 1)) = 0 := by
    intro i
    let pi : Tang d →L[ℝ] ℝ := EuclideanSpace.proj i
    let ui : Tang d → ℝ := fun z' ↦ z' i * ζ z'
    have hui_c1 : ContDiff ℝ 1 ui := pi.contDiff.mul hζ
    have hui_cs : HasCompactSupport ui := hζc.mul_left
    have hzero := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
      hui_c1 hui_cs (EuclideanSpace.single i 1)
    have hpoint : ∀ z' : Tang d,
        fderiv ℝ ui z' (EuclideanSpace.single i 1) =
          ζ z' + z' i * fderiv ℝ ζ z' (EuclideanSpace.single i 1) := by
      intro z'
      have hfd := pi.hasFDerivAt.fun_mul ((hζ.differentiable one_ne_zero z').hasFDerivAt)
      have heq : ui = fun w ↦ pi w * ζ w := rfl
      rw [heq, hfd.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, pi, PiLp.proj_apply,
        EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
      ring
    simpa only [hpoint] using hzero
  have hint_i : ∀ i : Fin d,
      Integrable (fun z' : Tang d ↦
        ζ z' + z' i * fderiv ℝ ζ z' (EuclideanSpace.single i 1)) := by
    intro i
    refine hint_ζ.add ?_
    have hcont : Continuous (fun z' : Tang d ↦
        z' i * fderiv ℝ ζ z' (EuclideanSpace.single i 1)) :=
      (EuclideanSpace.proj i : Tang d →L[ℝ] ℝ).continuous.mul
        ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hcs : HasCompactSupport (fun z' : Tang d ↦
        z' i * fderiv ℝ ζ z' (EuclideanSpace.single i 1)) :=
      (hζc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).mul_left
    exact hcont.integrable_of_hasCompactSupport hcs
  have hsum_zero : ∫ z' : Tang d,
      ∑ i : Fin d, (ζ z' + z' i * fderiv ℝ ζ z' (EuclideanSpace.single i 1)) = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    exact Finset.sum_eq_zero fun i _ ↦ hterm i
  have hpoint_sum : ∀ z' : Tang d,
      ∑ i : Fin d, (ζ z' + z' i * fderiv ℝ ζ z' (EuclideanSpace.single i 1)) =
        (d : ℝ) * ζ z' + fderiv ℝ ζ z' z' := by
    intro z'
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1
    have hdecomp : z' = ∑ i : Fin d, z' i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp [EuclideanSpace.single]
    have happly : fderiv ℝ ζ z' z' =
        ∑ i : Fin d, z' i * fderiv ℝ ζ z' (EuclideanSpace.single i 1) := by
      conv_lhs => arg 2; rw [hdecomp]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    exact happly.symm
  have hint_self : Integrable (fun z' : Tang d ↦ fderiv ℝ ζ z' z') := by
    have hcont : Continuous (fun z' : Tang d ↦ fderiv ℝ ζ z' z') :=
      (hζ.continuous_fderiv one_ne_zero).clm_apply continuous_id
    have hcs : HasCompactSupport (fun z' : Tang d ↦ fderiv ℝ ζ z' z') :=
      (hζc.fderiv (𝕜 := ℝ)).mono fun z' hz' ↦ by
        simp only [Function.mem_support, ne_eq] at hz' ⊢
        intro h0; exact hz' (by rw [h0, zero_apply])
    exact hcont.integrable_of_hasCompactSupport hcs
  simp_rw [hpoint_sum] at hsum_zero
  rw [integral_add (hint_ζ.const_mul (d : ℝ)) hint_self, integral_const_mul] at hsum_zero
  linarith

/-- Change of variables $u' = y' - t z'$ for integrals on $\mathbb{R}^d$ when $t \ne 0$. -/
private lemma integral_sub_smul_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Φ : Tang d → Tang d → V) (y' : Tang d) {t : ℝ} (ht : t ≠ 0) :
    ∫ z' : Tang d, Φ (y' - t • z') z' =
      (|t| ^ d)⁻¹ • ∫ u' : Tang d, Φ u' (t⁻¹ • (y' - u')) := by
  let g : Tang d → V := fun w ↦ Φ (y' - w) (t⁻¹ • w)
  have h1 : (fun z' : Tang d ↦ Φ (y' - t • z') z') = fun z' ↦ g (t • z') := by
    funext z'; simp [g, inv_smul_smul₀ ht]
  rw [h1, Measure.integral_comp_smul volume g t, finrank_euclideanSpace_fin, abs_inv, abs_pow]
  congr 1
  have h2 := integral_sub_left_eq_self (fun u' : Tang d ↦ Φ u' (t⁻¹ • (y' - u'))) volume y'
  simpa [g] using h2

/-- Scaled averaging operator $J(F, \zeta)(y', t) = t \int F(y' - t z')\,\zeta(z')\,dz'$. -/
def scaledAvg (F ζ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  p.2 * ∫ z' : EuclideanSpace ℝ (Fin d), F (p.1 - p.2 • z') * ζ z'

/-- Definitional unfolding of `scaledAvg`. -/
theorem scaledAvg_def (F ζ : EuclideanSpace ℝ (Fin d) → ℝ) :
    scaledAvg F ζ = fun p ↦
      p.2 * ∫ z' : EuclideanSpace ℝ (Fin d), F (p.1 - p.2 • z') * ζ z' := by
  rfl

/-- Pointwise evaluation formula for `scaledAvg`. -/
@[simp, grind =] theorem scaledAvg_apply (F ζ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    scaledAvg F ζ p =
      p.2 * ∫ z' : EuclideanSpace ℝ (Fin d), F (p.1 - p.2 • z') * ζ z' := by
  rfl

/-- `scaledAvg F ζ` vanishes on $\{t = 0\}$. -/
theorem scaledAvg_zero (F ζ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y' : EuclideanSpace ℝ (Fin d)) :
    scaledAvg F ζ (y', 0) = 0 := by
  simp [scaledAvg]

/-- Candidate Fréchet derivative of `scaledAvg F ζ` at `p = (y', t)`. -/
private def scaledAvgDeriv (F ζ : Tang d → ℝ) (p : Tang d × ℝ) :
    (Tang d × ℝ) →L[ℝ] ℝ :=
  (∫ z' : Tang d, F (p.1 - p.2 • z') • fderiv ℝ ζ z').comp
      (ContinuousLinearMap.fst ℝ (Tang d) ℝ) +
    (∫ z' : Tang d, F (p.1 - p.2 • z') *
        ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')) •
      ContinuousLinearMap.snd ℝ (Tang d) ℝ

private lemma continuous_affine_tang (p : Tang d × ℝ) :
    Continuous (fun z' : Tang d ↦ p.1 - p.2 • z') :=
  continuous_const.sub (continuous_id.const_smul p.2)

private lemma hasCompactSupport_fderiv_self
    {ζ : Tang d → ℝ} (hζc : HasCompactSupport ζ) :
    HasCompactSupport (fun z' : Tang d ↦ fderiv ℝ ζ z' z') :=
  (hζc.fderiv (𝕜 := ℝ)).mono fun z' hz' ↦ by
    simp only [Function.mem_support, ne_eq] at hz' ⊢
    intro h0; exact hz' (by rw [h0, zero_apply])

private lemma scaledAvgDeriv_apply {F ζ : Tang d → ℝ}
    (hF_cont : Continuous F) (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (p v : Tang d × ℝ) :
    scaledAvgDeriv F ζ p v =
      ∫ z' : Tang d, F (p.1 - p.2 • z') *
        (fderiv ℝ ζ z' v.1 + v.2 * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')) := by
  have hFp_cont : Continuous (fun z' : Tang d ↦ F (p.1 - p.2 • z')) :=
    hF_cont.comp (continuous_affine_tang p)
  have hint_df : Integrable (fun z' : Tang d ↦ F (p.1 - p.2 • z') • fderiv ℝ ζ z') := by
    have hc : Continuous (fun z' : Tang d ↦ F (p.1 - p.2 • z') • fderiv ℝ ζ z') :=
      hFp_cont.smul (hζ.continuous_fderiv one_ne_zero)
    have hcs : HasCompactSupport (fun z' : Tang d ↦ F (p.1 - p.2 • z') • fderiv ℝ ζ z') :=
      (hζc.fderiv (𝕜 := ℝ)).mono fun z' hz' ↦ by
        simp only [Function.mem_support, ne_eq] at hz' ⊢
        intro h0; exact hz' (by rw [h0, smul_zero])
    exact hc.integrable_of_hasCompactSupport hcs
  have hint_1 : Integrable (fun z' : Tang d ↦ F (p.1 - p.2 • z') * fderiv ℝ ζ z' v.1) := by
    simpa [smul_eq_mul] using (ContinuousLinearMap.apply ℝ ℝ v.1).integrable_comp hint_df
  have hint_2 : Integrable (fun z' : Tang d ↦
      F (p.1 - p.2 • z') * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')) := by
    have hc : Continuous (fun z' : Tang d ↦
        F (p.1 - p.2 • z') * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')) :=
      hFp_cont.mul ((continuous_const.mul hζ.continuous).sub
        ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_id))
    have hcs : HasCompactSupport (fun z' : Tang d ↦
        (1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z') :=
      hζc.mul_left.sub (hasCompactSupport_fderiv_self hζc)
    exact hc.integrable_of_hasCompactSupport hcs.mul_left
  simp only [scaledAvgDeriv, add_apply, comp_apply, coe_fst', smul_apply, coe_snd', smul_eq_mul]
  rw [ContinuousLinearMap.integral_apply hint_df v.1]
  simp only [smul_apply, smul_eq_mul]
  rw [mul_comm _ v.2, ← integral_const_mul, ← integral_add hint_1 (hint_2.const_mul v.2)]
  refine integral_congr_ae (Eventually.of_forall fun z' ↦ ?_)
  ring

private lemma hasFDerivAt_scaledAvg_of_ne_zero {F ζ : Tang d → ℝ} {M₀ : ℝ}
    (hF_cont : Continuous F) (hF0 : ∀ y', |F y'| ≤ M₀)
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (p₀ : Tang d × ℝ) (ht₀ : p₀.2 ≠ 0) :
    HasFDerivAt (scaledAvg F ζ) (scaledAvgDeriv F ζ p₀) p₀ := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg (F 0)).trans (hF0 0)
  obtain ⟨R₀, hR₀⟩ := hζc.isBounded.subset_closedBall (0 : Tang d)
  set Rζ : ℝ := max R₀ 1
  have hRζ_pos : 0 < Rζ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htsupp_sub : tsupport ζ ⊆ closedBall (0 : Tang d) Rζ :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨Bζ, hBζ⟩ := hζc.exists_bound_of_continuousOn hζ.continuous.continuousOn
  obtain ⟨Bdζ, hBdζ⟩ := (hζc.fderiv (𝕜 := ℝ)).exists_bound_of_continuousOn
    (hζ.continuous_fderiv one_ne_zero).continuousOn
  have hζ_le : ∀ z' : Tang d, |ζ z'| ≤ max Bζ 0 := fun z' ↦ by
    by_cases hz : z' ∈ tsupport ζ
    · have h1 : |ζ z'| ≤ Bζ := by simpa [Real.norm_eq_abs] using hBζ z' hz
      exact h1.trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]; exact le_max_right _ _
  have hdζ_le : ∀ z' : Tang d, ‖fderiv ℝ ζ z'‖ ≤ max Bdζ 0 := fun z' ↦ by
    by_cases hz : z' ∈ tsupport (fderiv ℝ ζ)
    · exact (hBdζ z' hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_right _ _
  set Mζ : ℝ := max Bζ 0 + max Bdζ 0
  have hMζ_nn : 0 ≤ Mζ := add_nonneg (le_max_right _ _) (le_max_right _ _)
  set r : ℝ := min 1 (|p₀.2| / 2)
  have hr_pos : 0 < r := lt_min zero_lt_one (half_pos (abs_pos.mpr ht₀))
  let kern : (Tang d × ℝ) → Tang d → ℝ :=
    fun p u' ↦ F u' * (p.2 * (|p.2| ^ d)⁻¹ * ζ (p.2⁻¹ • (p.1 - u')))
  let Dkern : (Tang d × ℝ) → Tang d → (Tang d × ℝ) →L[ℝ] ℝ :=
    fun p u' ↦
      let q := p.2⁻¹ • (p.1 - u')
      (F u' * (|p.2| ^ d)⁻¹) •
        ((fderiv ℝ ζ q).comp (ContinuousLinearMap.fst ℝ (Tang d) ℝ) +
          ((1 - (d : ℝ)) * ζ q - fderiv ℝ ζ q q) •
            ContinuousLinearMap.snd ℝ (Tang d) ℝ)
  have hp_props : ∀ p ∈ ball p₀ r,
      p.2 ≠ 0 ∧ |p₀.2| / 2 ≤ |p.2| ∧
        |p.2| ≤ |p₀.2| + 1 ∧ ‖p.1 - p₀.1‖ ≤ 1 := by
    intro p hp
    rw [mem_ball, dist_eq_norm, Prod.norm_def] at hp
    have h1 : ‖p.1 - p₀.1‖ < r := lt_of_le_of_lt (le_max_left _ _) hp
    have h2 : |p.2 - p₀.2| < r := lt_of_le_of_lt (le_max_right _ _) hp
    have h2' : |p.2 - p₀.2| < |p₀.2| / 2 := h2.trans_le (min_le_right _ _)
    have h2'' : |p.2 - p₀.2| ≤ 1 := h2.le.trans (min_le_left _ _)
    have habs_sub := abs_sub_abs_le_abs_sub p₀.2 p.2
    rw [abs_sub_comm] at habs_sub
    have hlo : |p₀.2| / 2 ≤ |p.2| := by linarith
    have hne : p.2 ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hlo; linarith [abs_pos.mpr ht₀]
    have hhi : |p.2| ≤ |p₀.2| + 1 := by
      have := abs_sub_abs_le_abs_sub p.2 p₀.2
      linarith
    exact ⟨hne, hlo, hhi, h1.le.trans (min_le_left _ _)⟩
  have hscaled_eq : ∀ p ∈ ball p₀ r, scaledAvg F ζ p = ∫ u' : Tang d, kern p u' := by
    intro p hp
    have hne := (hp_props p hp).1
    dsimp only [scaledAvg, kern]
    rw [integral_sub_smul_eq (fun a b ↦ F a * ζ b) p.1 hne, smul_eq_mul, ← mul_assoc,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u' ↦ ?_)
    ring
  have hdiff_kern : ∀ u' : Tang d, ∀ p ∈ ball p₀ r,
      HasFDerivAt (fun q : Tang d × ℝ ↦ kern q u') (Dkern p u') p := by
    intro u' p hp
    have hne : p.2 ≠ 0 := (hp_props p hp).1
    let q : Tang d := p.2⁻¹ • (p.1 - u')
    have ha : HasFDerivAt (fun x : Tang d × ℝ ↦ x.2 * (|x.2| ^ d)⁻¹)
        (((1 - (d : ℝ)) * (|p.2| ^ d)⁻¹) • ContinuousLinearMap.snd ℝ (Tang d) ℝ) p := by
      have hc := (hasDerivAt_mul_inv_abs_pow d hne).hasFDerivAt.comp p
        (hasFDerivAt_snd (𝕜 := ℝ) (E := Tang d) (F := ℝ))
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun ⟨v', s⟩ ↦ ?_)
      simp [mul_comm]
    have hinv : HasFDerivAt (fun x : Tang d × ℝ ↦ x.2⁻¹)
        ((-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ (Tang d) ℝ) p := by
      have hc := (hasDerivAt_inv hne).hasFDerivAt.comp p
        (hasFDerivAt_snd (𝕜 := ℝ) (E := Tang d) (F := ℝ))
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun ⟨v', s⟩ ↦ ?_)
      simp [mul_comm]
    have hsub : HasFDerivAt (fun x : Tang d × ℝ ↦ x.1 - u')
        (ContinuousLinearMap.fst ℝ (Tang d) ℝ) p :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := Tang d) (F := ℝ)).sub_const u'
    have hsmul := hinv.fun_smul hsub
    have hζ_comp : HasFDerivAt (fun x : Tang d × ℝ ↦ ζ (x.2⁻¹ • (x.1 - u'))) _ p :=
      ((hζ.differentiable one_ne_zero q).hasFDerivAt).comp p hsmul
    have hprod := ha.fun_mul hζ_comp
    have hconst := hprod.const_mul (F u')
    refine hconst.congr_fderiv (ContinuousLinearMap.ext fun ⟨v', s⟩ ↦ ?_)
    simp only [Dkern, q, smul_apply, add_apply, comp_apply, coe_fst', coe_snd', smulRight_apply,
      smul_eq_mul, map_add, map_smul]
    have hyu : p.1 - u' = p.2 • (p.2⁻¹ • (p.1 - u')) :=
      (smul_inv_smul₀ hne (p.1 - u')).symm
    have hfd_yu : fderiv ℝ ζ (p.2⁻¹ • (p.1 - u')) (p.1 - u') =
        p.2 * fderiv ℝ ζ (p.2⁻¹ • (p.1 - u')) (p.2⁻¹ • (p.1 - u')) := by
      conv_lhs => arg 2; rw [hyu]
      rw [map_smul, smul_eq_mul]
    rw [hfd_yu]
    field_simp [hne]
    ring
  set Rdom : ℝ := (|p₀.2| + 1) * Rζ + 1
  set Cdom : ℝ :=
    M₀ * ((|p₀.2| / 2) ^ d)⁻¹ * (Mζ + (|1 - (d : ℝ)| * Mζ + Mζ * Rζ))
  have hCdom_nn : 0 ≤ Cdom := by
    have : 0 < |p₀.2| / 2 := half_pos (abs_pos.mpr ht₀)
    positivity
  let bound : Tang d → ℝ := (closedBall p₀.1 Rdom).indicator fun _ ↦ Cdom
  have hbound_int : Integrable bound :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hdom : ∀ u' : Tang d, ∀ p ∈ ball p₀ r, ‖Dkern p u'‖ ≤ bound u' := by
    intro u' p hp
    obtain ⟨hne, hlo, hhi, h1⟩ := hp_props p hp
    let q : Tang d := p.2⁻¹ • (p.1 - u')
    by_cases hu : u' ∈ closedBall p₀.1 Rdom
    · rw [show bound u' = Cdom from indicator_of_mem hu _]
      by_cases hq : q ∈ tsupport ζ
      · have hq_norm : ‖q‖ ≤ Rζ := by
          have := htsupp_sub hq
          rwa [mem_closedBall, dist_zero_right] at this
        have hpow_le : (|p.2| ^ d)⁻¹ ≤ ((|p₀.2| / 2) ^ d)⁻¹ := by
          have hpos : 0 < (|p₀.2| / 2) ^ d := pow_pos (half_pos (abs_pos.mpr ht₀)) d
          exact inv_anti₀ hpos (pow_le_pow_left₀ (half_pos (abs_pos.mpr ht₀)).le hlo d)
        refine ContinuousLinearMap.opNorm_le_bound _ hCdom_nn fun v ↦ ?_
        simp only [Dkern, smul_apply, add_apply, comp_apply, coe_fst', coe_snd', smul_eq_mul,
          Real.norm_eq_abs, abs_mul]
        have hF_le : |F u'| ≤ M₀ := hF0 u'
        have hinv_nn : 0 ≤ (|p.2| ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg (abs_nonneg _) d)
        have h1_le : |fderiv ℝ ζ q v.1| ≤ Mζ * ‖v‖ := by
          calc |fderiv ℝ ζ q v.1| = ‖fderiv ℝ ζ q v.1‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ ζ q‖ * ‖v.1‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ Mζ * ‖v‖ :=
                mul_le_mul ((hdζ_le q).trans (le_add_of_nonneg_left (le_max_right _ _)))
                  (le_max_left _ _) (norm_nonneg _) hMζ_nn
        have h2_le : |((1 - (d : ℝ)) * ζ q - fderiv ℝ ζ q q) * v.2| ≤
            (|1 - (d : ℝ)| * Mζ + Mζ * Rζ) * ‖v‖ := by
          rw [abs_mul]
          refine mul_le_mul ?_ (le_max_right _ _) (abs_nonneg _) (by positivity)
          calc |(1 - (d : ℝ)) * ζ q - fderiv ℝ ζ q q|
              ≤ |(1 - (d : ℝ)) * ζ q| + |fderiv ℝ ζ q q| := abs_sub _ _
            _ = |1 - (d : ℝ)| * |ζ q| + ‖fderiv ℝ ζ q q‖ := by
                rw [abs_mul, Real.norm_eq_abs]
            _ ≤ |1 - (d : ℝ)| * Mζ + ‖fderiv ℝ ζ q‖ * ‖q‖ := by
                gcongr
                · exact (hζ_le q).trans (le_add_of_nonneg_right (le_max_right _ _))
                · exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ |1 - (d : ℝ)| * Mζ + Mζ * Rζ := by
                gcongr
                exact (hdζ_le q).trans (le_add_of_nonneg_left (le_max_right _ _))
        have hsum_le : |fderiv ℝ ζ q v.1 +
            ((1 - (d : ℝ)) * ζ q - fderiv ℝ ζ q q) * v.2| ≤
            (Mζ + (|1 - (d : ℝ)| * Mζ + Mζ * Rζ)) * ‖v‖ := by
          calc |fderiv ℝ ζ q v.1 + ((1 - (d : ℝ)) * ζ q - fderiv ℝ ζ q q) * v.2|
              ≤ |fderiv ℝ ζ q v.1| + |((1 - (d : ℝ)) * ζ q - fderiv ℝ ζ q q) * v.2| :=
                abs_add_le _ _
            _ ≤ Mζ * ‖v‖ + (|1 - (d : ℝ)| * Mζ + Mζ * Rζ) * ‖v‖ :=
                add_le_add h1_le h2_le
            _ = (Mζ + (|1 - (d : ℝ)| * Mζ + Mζ * Rζ)) * ‖v‖ := by ring
        rw [abs_of_nonneg hinv_nn]
        calc |F u'| * (|p.2| ^ d)⁻¹ *
              |fderiv ℝ ζ q v.1 + ((1 - (d : ℝ)) * ζ q - fderiv ℝ ζ q q) * v.2|
            ≤ M₀ * ((|p₀.2| / 2) ^ d)⁻¹ *
              ((Mζ + (|1 - (d : ℝ)| * Mζ + Mζ * Rζ)) * ‖v‖) := by
              gcongr
          _ = Cdom * ‖v‖ := by ring
      · have hζ0 : ζ q = 0 := image_eq_zero_of_notMem_tsupport hq
        have hdζ0 : fderiv ℝ ζ q = 0 := fderiv_of_notMem_tsupport ℝ hq
        have hD0 : Dkern p u' = 0 :=
          ContinuousLinearMap.ext fun ⟨v', s⟩ ↦ by simp [Dkern, q, hζ0, hdζ0]
        rw [hD0, norm_zero]
        exact hCdom_nn
    · have hq_not : q ∉ tsupport ζ := by
        intro hq
        have hq_norm : ‖q‖ ≤ Rζ := by
          have := htsupp_sub hq
          rwa [mem_closedBall, dist_zero_right] at this
        have hpu : ‖p.1 - u'‖ ≤ (|p₀.2| + 1) * Rζ := by
          have hnorm : ‖q‖ = |p.2|⁻¹ * ‖p.1 - u'‖ := by
            simp [q, norm_smul, Real.norm_eq_abs]
          have hpos : 0 < |p.2| := abs_pos.mpr hne
          have hmul : ‖p.1 - u'‖ ≤ |p.2| * Rζ := by
            have := (inv_mul_le_iff₀ hpos).mp (hnorm ▸ hq_norm)
            linarith
          exact hmul.trans (mul_le_mul_of_nonneg_right hhi hRζ_pos.le)
        apply hu
        rw [mem_closedBall, dist_eq_norm]
        calc ‖u' - p₀.1‖ = ‖(u' - p.1) + (p.1 - p₀.1)‖ := by abel_nf
          _ ≤ ‖u' - p.1‖ + ‖p.1 - p₀.1‖ := norm_add_le _ _
          _ = ‖p.1 - u'‖ + ‖p.1 - p₀.1‖ := by rw [norm_sub_rev]
          _ ≤ (|p₀.2| + 1) * Rζ + 1 := add_le_add hpu h1
      have hζ0 : ζ q = 0 := image_eq_zero_of_notMem_tsupport hq_not
      have hdζ0 : fderiv ℝ ζ q = 0 := fderiv_of_notMem_tsupport ℝ hq_not
      have hD0 : Dkern p u' = 0 :=
        ContinuousLinearMap.ext fun ⟨v', s⟩ ↦ by simp [Dkern, q, hζ0, hdζ0]
      rw [hD0, norm_zero, show bound u' = 0 from indicator_of_notMem hu _]
  have hkern_cont : ∀ p : Tang d × ℝ, p.2 ≠ 0 → Continuous (kern p) := fun p _ ↦ by
    have hq_cont : Continuous (fun u' : Tang d ↦ p.2⁻¹ • (p.1 - u')) :=
      (continuous_const.sub continuous_id).const_smul p.2⁻¹
    exact hF_cont.mul (continuous_const.mul (hζ.continuous.comp hq_cont))
  have hkern_cs : ∀ p : Tang d × ℝ, p.2 ≠ 0 →
      HasCompactSupport (kern p) := fun p hne ↦ by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall p.1 (|p.2| * Rζ)) fun u' hu' ↦ ?_
    have hq : p.2⁻¹ • (p.1 - u') ∈ tsupport ζ := by
      by_contra hnot
      exact hu' (by simp [kern, image_eq_zero_of_notMem_tsupport hnot])
    have hq_norm : ‖p.2⁻¹ • (p.1 - u')‖ ≤ Rζ := by
      have := htsupp_sub hq
      rwa [mem_closedBall, dist_zero_right] at this
    rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne)] at hq_norm
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hq_norm
  have hDkern_cont : Continuous (Dkern p₀) := by
    have hq_cont : Continuous (fun u' : Tang d ↦ p₀.2⁻¹ • (p₀.1 - u')) :=
      (continuous_const.sub continuous_id).const_smul p₀.2⁻¹
    have h1 : Continuous (fun u' : Tang d ↦
        (fderiv ℝ ζ (p₀.2⁻¹ • (p₀.1 - u'))).comp
          (ContinuousLinearMap.fst ℝ (Tang d) ℝ)) :=
      ((ContinuousLinearMap.compL ℝ (Tang d × ℝ) (Tang d) ℝ).flip
        (ContinuousLinearMap.fst ℝ (Tang d) ℝ)).continuous.comp
          ((hζ.continuous_fderiv one_ne_zero).comp hq_cont)
    have h2 : Continuous (fun u' : Tang d ↦
        ((1 - (d : ℝ)) * ζ (p₀.2⁻¹ • (p₀.1 - u')) -
            fderiv ℝ ζ (p₀.2⁻¹ • (p₀.1 - u')) (p₀.2⁻¹ • (p₀.1 - u'))) •
          ContinuousLinearMap.snd ℝ (Tang d) ℝ) :=
      ((continuous_const.mul (hζ.continuous.comp hq_cont)).sub
        (((hζ.continuous_fderiv one_ne_zero).comp hq_cont).clm_apply hq_cont)).smul
          continuous_const
    exact (hF_cont.mul continuous_const).smul (h1.add h2)
  have hfd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (ball_mem_nhds p₀ hr_pos)
    (Eventually.mono (ball_mem_nhds p₀ hr_pos) fun p hp ↦
      (hkern_cont p (hp_props p hp).1).aestronglyMeasurable)
    ((hkern_cont p₀ ht₀).integrable_of_hasCompactSupport (hkern_cs p₀ ht₀))
    hDkern_cont.aestronglyMeasurable
    (Eventually.of_forall hdom)
    hbound_int
    (Eventually.of_forall hdiff_kern)
  have hfd_scaled : HasFDerivAt (scaledAvg F ζ) (∫ u' : Tang d, Dkern p₀ u') p₀ :=
    hfd_int.congr_of_eventuallyEq (Eventually.mono (ball_mem_nhds p₀ hr_pos) hscaled_eq)
  refine hfd_scaled.congr_fderiv ?_
  have hint_Dkern : Integrable (Dkern p₀) :=
    hbound_int.mono' hDkern_cont.aestronglyMeasurable
      (Eventually.of_forall fun u' ↦ hdom u' p₀ (mem_ball_self hr_pos))
  refine ContinuousLinearMap.ext fun ⟨v', s⟩ ↦ ?_
  rw [ContinuousLinearMap.integral_apply hint_Dkern (v', s),
    scaledAvgDeriv_apply hF_cont hζ hζc p₀ (v', s)]
  rw [integral_sub_smul_eq (fun a b ↦
    F a * (fderiv ℝ ζ b v' + s * ((1 - (d : ℝ)) * ζ b - fderiv ℝ ζ b b))) p₀.1 ht₀,
    smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u' ↦ ?_)
  simp only [Dkern, smul_apply, add_apply, comp_apply, coe_fst', coe_snd', smul_eq_mul]
  ring

private lemma hasFDerivAt_scaledAvg_zero {F ζ : Tang d → ℝ} {θ M₁ : ℝ}
    (hθ0 : 0 < θ) (hM₁ : 0 ≤ M₁)
    (hF_cont : Continuous F) (hF1 : ∀ a b, |F a - F b| ≤ M₁ * ‖a - b‖ ^ θ)
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (y'₀ : Tang d) :
    HasFDerivAt (scaledAvg F ζ) (scaledAvgDeriv F ζ (y'₀, 0)) (y'₀, 0) := by
  have hint_ζ : Integrable ζ := hζ.continuous.integrable_of_hasCompactSupport hζc
  have hint_abs_ζ : Integrable (fun z' : Tang d ↦ |ζ z'|) := hint_ζ.abs
  have hint_self : Integrable (fun z' : Tang d ↦ fderiv ℝ ζ z' z') :=
    ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_id).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_self hζc)
  have hL0 : ∀ v : Tang d × ℝ,
      scaledAvgDeriv F ζ (y'₀, 0) v = v.2 * (F y'₀ * ∫ z' : Tang d, ζ z') := by
    intro v
    rw [scaledAvgDeriv_apply hF_cont hζ hζc (y'₀, 0) v]
    simp only [zero_smul, sub_zero]
    rw [integral_const_mul]
    have h1 : Integrable (fun z' : Tang d ↦ fderiv ℝ ζ z' v.1) :=
      TauCeti.integrable_fderiv_apply_of_hasCompactSupport hζ hζc v.1
    have h2 : Integrable (fun z' : Tang d ↦ (1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z') :=
      (hint_ζ.const_mul _).sub hint_self
    rw [integral_add h1 (h2.const_mul v.2),
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hζ hζc v.1, zero_add,
      integral_const_mul]
    have hscale : ∫ z' : Tang d, ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z') =
        ∫ z' : Tang d, ζ z' := by
      rw [integral_sub (hint_ζ.const_mul _) hint_self, integral_const_mul,
        integral_fderiv_self_eq_neg_dim_mul hζ hζc]
      ring
    rw [hscale]
    ring
  obtain ⟨R₀, hR₀⟩ := hζc.isBounded.subset_closedBall (0 : Tang d)
  set Rζ : ℝ := max R₀ 1
  have htsupp_sub : tsupport ζ ⊆ closedBall (0 : Tang d) Rζ :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  set C : ℝ := M₁ * (1 + Rζ) ^ θ * ∫ z' : Tang d, |ζ z'|
  have hC_nn : 0 ≤ C := by
    have hR : 0 ≤ 1 + Rζ := by linarith [le_max_right R₀ (1 : ℝ)]
    exact mul_nonneg (mul_nonneg hM₁ (Real.rpow_nonneg hR θ))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have htend : Tendsto (fun v : Tang d × ℝ ↦ C * ‖v‖ ^ θ) (𝓝 0) (𝓝 0) := by
    have h0 : (0 : ℝ) = C * ‖(0 : Tang d × ℝ)‖ ^ θ := by
      rw [norm_zero, Real.zero_rpow hθ0.ne', mul_zero]
    rw [h0]
    exact (continuous_const.mul
      ((Real.continuous_rpow_const hθ0.le).comp continuous_norm)).continuousAt
  filter_upwards [htend (Iio_mem_nhds hc)] with v hv
  have herr : scaledAvg F ζ ((y'₀, 0) + v) - scaledAvg F ζ (y'₀, 0) -
      scaledAvgDeriv F ζ (y'₀, 0) v =
      v.2 * ∫ z' : Tang d, (F (y'₀ + v.1 - v.2 • z') - F y'₀) * ζ z' := by
    rw [hL0 v]
    simp only [scaledAvg, Prod.fst_add, Prod.snd_add, zero_add, zero_mul, sub_zero]
    have harg_v : Continuous (fun z' : Tang d ↦ y'₀ + v.1 - v.2 • z') :=
      continuous_affine_tang (y'₀ + v.1, v.2)
    have hi1 : Integrable (fun z' : Tang d ↦ F (y'₀ + v.1 - v.2 • z') * ζ z') :=
      ((hF_cont.comp harg_v).mul hζ.continuous).integrable_of_hasCompactSupport hζc.mul_left
    have hi2 : Integrable (fun z' : Tang d ↦ F y'₀ * ζ z') := hint_ζ.const_mul (F y'₀)
    have hsub : (∫ z' : Tang d, (F (y'₀ + v.1 - v.2 • z') - F y'₀) * ζ z') =
        (∫ z' : Tang d, F (y'₀ + v.1 - v.2 • z') * ζ z') -
          F y'₀ * ∫ z' : Tang d, ζ z' := by
      simp_rw [sub_mul]
      rw [integral_sub hi1 hi2, integral_const_mul]
    rw [hsub]
    ring
  rw [herr, Real.norm_eq_abs, abs_mul]
  have hint_le : |∫ z' : Tang d, (F (y'₀ + v.1 - v.2 • z') - F y'₀) * ζ z'| ≤
      M₁ * (1 + Rζ) ^ θ * ‖v‖ ^ θ * ∫ z' : Tang d, |ζ z'| := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ z' : Tang d, (F (y'₀ + v.1 - v.2 • z') - F y'₀) * ζ z'‖
        ≤ ∫ z' : Tang d, (M₁ * (1 + Rζ) ^ θ * ‖v‖ ^ θ) * |ζ z'| := by
          refine norm_integral_le_of_norm_le (hint_abs_ζ.const_mul _)
            (Eventually.of_forall fun z' ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hz : z' ∈ tsupport ζ
          · have hz_norm : ‖z'‖ ≤ Rζ := by
              have := htsupp_sub hz
              rwa [mem_closedBall, dist_zero_right] at this
            have hdiff_norm : ‖(y'₀ + v.1 - v.2 • z') - y'₀‖ ≤ (1 + Rζ) * ‖v‖ := by
              have hrew : (y'₀ + v.1 - v.2 • z') - y'₀ = v.1 - v.2 • z' := by abel
              rw [hrew]
              calc ‖v.1 - v.2 • z'‖ ≤ ‖v.1‖ + ‖v.2 • z'‖ := norm_sub_le _ _
                _ = ‖v.1‖ + |v.2| * ‖z'‖ := by rw [norm_smul, Real.norm_eq_abs]
                _ ≤ ‖v‖ + ‖v‖ * Rζ :=
                    add_le_add (le_max_left _ _)
                      (mul_le_mul (le_max_right _ _) hz_norm (norm_nonneg _) (norm_nonneg _))
                _ = (1 + Rζ) * ‖v‖ := by ring
            have hF_diff : |F (y'₀ + v.1 - v.2 • z') - F y'₀| ≤
                M₁ * (1 + Rζ) ^ θ * ‖v‖ ^ θ := by
              calc |F (y'₀ + v.1 - v.2 • z') - F y'₀|
                  ≤ M₁ * ‖(y'₀ + v.1 - v.2 • z') - y'₀‖ ^ θ := hF1 _ _
                _ ≤ M₁ * ((1 + Rζ) * ‖v‖) ^ θ :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow (norm_nonneg _) hdiff_norm hθ0.le) hM₁
                _ = M₁ * (1 + Rζ) ^ θ * ‖v‖ ^ θ := by
                    rw [Real.mul_rpow (by linarith [le_max_right R₀ (1 : ℝ)]) (norm_nonneg _)]
                    ring
            exact mul_le_mul_of_nonneg_right hF_diff (abs_nonneg _)
          · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero, mul_zero, mul_zero]
      _ = M₁ * (1 + Rζ) ^ θ * ‖v‖ ^ θ * ∫ z' : Tang d, |ζ z'| := integral_const_mul _ _
  calc |v.2| * |∫ z' : Tang d, (F (y'₀ + v.1 - v.2 • z') - F y'₀) * ζ z'|
      ≤ ‖v‖ * (C * ‖v‖ ^ θ) := by
        refine mul_le_mul (le_max_right _ _) ?_ (abs_nonneg _) (norm_nonneg _)
        simpa [C, mul_assoc, mul_left_comm, mul_comm] using hint_le
    _ = (C * ‖v‖ ^ θ) * ‖v‖ := by ring
    _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right (le_of_lt hv) (norm_nonneg _)

/-- Master $C^{0,\theta} \to C^{1,\theta}$ regularity theorem for `scaledAvg F ζ`:
if $F$ is globally bounded and globally $\theta$-Hölder and $\zeta \in C_c^1(\mathbb{R}^d)$,
then `scaledAvg F ζ` is globally $C^1$ with globally bounded and globally $\theta$-Hölder
Fréchet derivative. -/
theorem scaledAvg_c1_holder {F ζ : EuclideanSpace ℝ (Fin d) → ℝ} {θ M₀ M₁ : ℝ}
    (hθ0 : 0 < θ) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hF0 : ∀ y', |F y'| ≤ M₀) (hF1 : ∀ a b, |F a - F b| ≤ M₁ * ‖a - b‖ ^ θ)
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) :
    ContDiff ℝ 1 (scaledAvg F ζ) ∧
      ∃ K : ℝ, 0 ≤ K ∧
        (∀ p, ‖fderiv ℝ (scaledAvg F ζ) p‖ ≤ K) ∧
        (∀ p q, ‖fderiv ℝ (scaledAvg F ζ) p - fderiv ℝ (scaledAvg F ζ) q‖ ≤
          K * ‖p - q‖ ^ θ) := by
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [Metric.continuousAt_iff]
    intro ε hε
    have htend : Tendsto (fun b : Tang d ↦ M₁ * ‖b - a‖ ^ θ) (𝓝 a) (𝓝 0) := by
      have h0 : (0 : ℝ) = M₁ * ‖a - a‖ ^ θ := by
        rw [sub_self, norm_zero, Real.zero_rpow hθ0.ne', mul_zero]
      rw [h0]
      exact (continuous_const.mul
        ((Real.continuous_rpow_const hθ0.le).comp
          (continuous_norm.comp (continuous_id.sub continuous_const)))).continuousAt
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (htend (Iio_mem_nhds hε))
    refine ⟨δ, hδ, fun b hb ↦ ?_⟩
    rw [Real.dist_eq]
    exact (hF1 b a).trans_lt (hsub hb)
  have hfd : ∀ p : Tang d × ℝ, HasFDerivAt (scaledAvg F ζ) (scaledAvgDeriv F ζ p) p := by
    intro p
    by_cases ht : p.2 = 0
    · rcases p with ⟨y', t⟩
      dsimp at ht; subst ht
      exact hasFDerivAt_scaledAvg_zero hθ0 hM₁ hF_cont hF1 hζ hζc y'
    · exact hasFDerivAt_scaledAvg_of_ne_zero hF_cont hF0 hζ hζc p ht
  have hfderiv_eq : fderiv ℝ (scaledAvg F ζ) = scaledAvgDeriv F ζ :=
    funext fun p ↦ (hfd p).fderiv
  obtain ⟨R₀, hR₀⟩ := hζc.isBounded.subset_closedBall (0 : Tang d)
  set Rζ : ℝ := max R₀ 1
  have htsupp_sub : tsupport ζ ⊆ closedBall (0 : Tang d) Rζ :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  let W : Tang d → ℝ :=
    fun z' ↦ ‖fderiv ℝ ζ z'‖ + |(1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z'|
  have hW_int : Integrable W := by
    have hc : Continuous W :=
      (hζ.continuous_fderiv one_ne_zero).norm.add
        ((continuous_const.mul hζ.continuous).sub
          ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_id)).abs
    have hcs : HasCompactSupport W := by
      refine HasCompactSupport.of_support_subset_isCompact hζc.isCompact fun z' hz' ↦ ?_
      by_contra hnot
      have h1 : ζ z' = 0 := image_eq_zero_of_notMem_tsupport hnot
      have h2 : fderiv ℝ ζ z' = 0 := fderiv_of_notMem_tsupport ℝ hnot
      exact hz' (by dsimp only [W]; rw [h1, h2, norm_zero, zero_apply]; simp)
    exact hc.integrable_of_hasCompactSupport hcs
  set Iζ : ℝ := ∫ z' : Tang d, W z'
  have hIζ_nn : 0 ≤ Iζ := integral_nonneg fun _ ↦ add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hker_le : ∀ z' : Tang d, ∀ v : Tang d × ℝ,
      |fderiv ℝ ζ z' v.1 + v.2 * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')| ≤
        W z' * ‖v‖ := by
    intro z' v
    calc |fderiv ℝ ζ z' v.1 + v.2 * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')|
        ≤ |fderiv ℝ ζ z' v.1| + |v.2 * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')| :=
          abs_add_le _ _
      _ = ‖fderiv ℝ ζ z' v.1‖ + |v.2| * |(1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z'| := by
          rw [Real.norm_eq_abs, abs_mul]
      _ ≤ ‖fderiv ℝ ζ z'‖ * ‖v‖ +
            ‖v‖ * |(1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z'| :=
          add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      _ = W z' * ‖v‖ := by dsimp [W]; ring
  have hL_bd : ∀ p : Tang d × ℝ, ‖scaledAvgDeriv F ζ p‖ ≤ M₀ * Iζ := by
    intro p
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM₀ hIζ_nn) fun v ↦ ?_
    rw [scaledAvgDeriv_apply hF_cont hζ hζc p v]
    calc ‖∫ z' : Tang d, F (p.1 - p.2 • z') *
            (fderiv ℝ ζ z' v.1 + v.2 * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z'))‖
        ≤ ∫ z' : Tang d, M₀ * (W z' * ‖v‖) := by
          refine norm_integral_le_of_norm_le ((hW_int.mul_const ‖v‖).const_mul M₀)
            (Eventually.of_forall fun z' ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hF0 _) (hker_le z' v) (abs_nonneg _) hM₀
      _ = M₀ * Iζ * ‖v‖ := by
          rw [integral_const_mul, integral_mul_const]; ring
  set K_hold : ℝ := M₁ * (1 + Rζ) ^ θ * Iζ
  have hKh_nn : 0 ≤ K_hold := by
    have hR : 0 ≤ 1 + Rζ := by linarith [le_max_right R₀ (1 : ℝ)]
    exact mul_nonneg (mul_nonneg hM₁ (Real.rpow_nonneg hR θ)) hIζ_nn
  have hL_hold : ∀ p q : Tang d × ℝ,
      ‖scaledAvgDeriv F ζ p - scaledAvgDeriv F ζ q‖ ≤ K_hold * ‖p - q‖ ^ θ := by
    intro p q
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hKh_nn (Real.rpow_nonneg (norm_nonneg _) θ)) fun v ↦ ?_
    rw [sub_apply, scaledAvgDeriv_apply hF_cont hζ hζc p v,
      scaledAvgDeriv_apply hF_cont hζ hζc q v]
    have hker_cont : Continuous (fun z' : Tang d ↦
        fderiv ℝ ζ z' v.1 + v.2 * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')) :=
      ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
        (continuous_const.mul ((continuous_const.mul hζ.continuous).sub
          ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_id)))
    have hint_pv : ∀ r : Tang d × ℝ, Integrable (fun z' : Tang d ↦ F (r.1 - r.2 • z') *
        (fderiv ℝ ζ z' v.1 +
          v.2 * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z'))) := fun r ↦ by
      refine ((hW_int.mul_const ‖v‖).const_mul M₀).mono' ?_
        (Eventually.of_forall fun z' ↦ ?_)
      · exact ((hF_cont.comp (continuous_affine_tang r)).mul hker_cont).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hF0 _) (hker_le z' v) (abs_nonneg _) hM₀
    rw [← integral_sub (hint_pv p) (hint_pv q)]
    calc ‖∫ z' : Tang d, (F (p.1 - p.2 • z') *
            (fderiv ℝ ζ z' v.1 + v.2 * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')) -
          F (q.1 - q.2 • z') *
            (fderiv ℝ ζ z' v.1 + v.2 * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')))‖
        ≤ ∫ z' : Tang d, (M₁ * (1 + Rζ) ^ θ * ‖p - q‖ ^ θ) * (W z' * ‖v‖) := by
          refine norm_integral_le_of_norm_le
            ((hW_int.mul_const ‖v‖).const_mul _) (Eventually.of_forall fun z' ↦ ?_)
          rw [← sub_mul, Real.norm_eq_abs, abs_mul]
          by_cases hz : z' ∈ tsupport ζ
          · have hz_norm : ‖z'‖ ≤ Rζ := by
              have := htsupp_sub hz
              rwa [mem_closedBall, dist_zero_right] at this
            have harg_le : ‖(p.1 - p.2 • z') - (q.1 - q.2 • z')‖ ≤
                (1 + Rζ) * ‖p - q‖ := by
              have hrew : (p.1 - p.2 • z') - (q.1 - q.2 • z') =
                  (p.1 - q.1) - (p.2 - q.2) • z' := by
                rw [sub_smul]; abel
              rw [hrew]
              calc ‖(p.1 - q.1) - (p.2 - q.2) • z'‖
                  ≤ ‖p.1 - q.1‖ + ‖(p.2 - q.2) • z'‖ := norm_sub_le _ _
                _ = ‖p.1 - q.1‖ + |p.2 - q.2| * ‖z'‖ := by rw [norm_smul, Real.norm_eq_abs]
                _ ≤ ‖p - q‖ + ‖p - q‖ * Rζ :=
                    add_le_add (le_max_left _ _)
                      (mul_le_mul (le_max_right _ _) hz_norm (norm_nonneg _) (norm_nonneg _))
                _ = (1 + Rζ) * ‖p - q‖ := by ring
            have hF_diff : |F (p.1 - p.2 • z') - F (q.1 - q.2 • z')| ≤
                M₁ * (1 + Rζ) ^ θ * ‖p - q‖ ^ θ := by
              calc |F (p.1 - p.2 • z') - F (q.1 - q.2 • z')|
                  ≤ M₁ * ‖(p.1 - p.2 • z') - (q.1 - q.2 • z')‖ ^ θ := hF1 _ _
                _ ≤ M₁ * ((1 + Rζ) * ‖p - q‖) ^ θ :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow (norm_nonneg _) harg_le hθ0.le) hM₁
                _ = M₁ * (1 + Rζ) ^ θ * ‖p - q‖ ^ θ := by
                    rw [Real.mul_rpow (by linarith [le_max_right R₀ (1 : ℝ)]) (norm_nonneg _)]
                    ring
            have hcoef_nn : 0 ≤ M₁ * (1 + Rζ) ^ θ * ‖p - q‖ ^ θ :=
              mul_nonneg (mul_nonneg hM₁ (Real.rpow_nonneg
                (by linarith [le_max_right R₀ (1 : ℝ)]) θ))
                (Real.rpow_nonneg (norm_nonneg _) θ)
            exact mul_le_mul hF_diff (hker_le z' v) (abs_nonneg _) hcoef_nn
          · have h1 : ζ z' = 0 := image_eq_zero_of_notMem_tsupport hz
            have h2 : fderiv ℝ ζ z' = 0 := fderiv_of_notMem_tsupport ℝ hz
            dsimp only [W]
            rw [h1, h2, zero_apply, zero_apply, norm_zero, mul_zero, sub_zero, abs_zero,
              mul_zero, add_zero, abs_zero, mul_zero, zero_mul, mul_zero]
      _ = K_hold * ‖p - q‖ ^ θ * ‖v‖ := by
          rw [integral_const_mul, integral_mul_const]; dsimp [K_hold]; ring
  have hL_cont : Continuous (scaledAvgDeriv F ζ) := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [Metric.continuousAt_iff]
    intro ε hε
    have htend : Tendsto (fun b : Tang d × ℝ ↦ K_hold * ‖b - a‖ ^ θ)
        (𝓝 a) (𝓝 0) := by
      have h0 : (0 : ℝ) = K_hold * ‖a - a‖ ^ θ := by
        rw [sub_self, norm_zero, Real.zero_rpow hθ0.ne', mul_zero]
      rw [h0]
      exact (continuous_const.mul
        ((Real.continuous_rpow_const hθ0.le).comp
          (continuous_norm.comp (continuous_id.sub continuous_const)))).continuousAt
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (htend (Iio_mem_nhds hε))
    refine ⟨δ, hδ, fun b hb ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hL_hold b a).trans_lt (hsub hb)
  have hc1 : ContDiff ℝ 1 (scaledAvg F ζ) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun p ↦ (hfd p).differentiableAt, ?_⟩
    rwa [hfderiv_eq]
  refine ⟨hc1, max (M₀ * Iζ) K_hold,
    le_trans (mul_nonneg hM₀ hIζ_nn) (le_max_left _ _), ?_, ?_⟩
  · intro p; rw [hfderiv_eq]; exact (hL_bd p).trans (le_max_left _ _)
  · intro p q
    rw [hfderiv_eq]
    exact (hL_hold p q).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) θ))

end ScalingKernel

end TauCeti.PDE

end
