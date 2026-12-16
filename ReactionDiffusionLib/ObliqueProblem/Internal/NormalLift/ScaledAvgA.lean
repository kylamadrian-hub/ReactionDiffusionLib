/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors
(PaperLib/Analysis/ParabolicEllipticSchauder/ScaledAvg.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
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
# Scaled averages: the derivative away from `t = 0`

Adapted from the first part of PaperLib's `ScaledAvg.lean`, kept here so that the final estimate can
be stated with an explicit constant. For `F : ℝᵈ → ℝ` bounded and `ζ ∈ C¹_c(ℝᵈ)`, the scaled
average `J(F, ζ)(y', t) = t ∫ F(y' - t z') ζ(z') dz'` (`scaledAvgE`) has the Fréchet derivative
`scaledAvgEDeriv F ζ (y', t)` at every point with `t ≠ 0`.

Changes from the PaperLib original: declarations renamed with an `E` suffix, private lemmas made
public, the final estimates restated with explicit constants independent of the data, and some
proofs rewritten to elaborate in this environment.
`scaledAvgE_c1_holder` takes an extra radius `R₀` and gives the bound
`(M₀ + M₁) * scaledAvgConst`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped Topology

namespace ReactionDiffusionLib.ObliqueProblem.NormalLift

section ScalingKernel

variable {d : ℕ}

abbrev TangS (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Derivative of the scaling factor $\tau \mapsto \tau\,|\tau|^{-d}$ away from zero. -/
lemma hasDerivAt_mul_inv_abs_pow (d : ℕ) {t : ℝ} (ht : t ≠ 0) :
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
lemma integral_fderiv_self_eq_neg_dim_mul
    {ζ : TangS d → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) :
    ∫ z' : TangS d, fderiv ℝ ζ z' z' = -((d : ℝ) * ∫ z' : TangS d, ζ z') := by
  have hint_ζ : Integrable ζ := hζ.continuous.integrable_of_hasCompactSupport hζc
  have hterm : ∀ i : Fin d,
      ∫ z' : TangS d, (ζ z' + z' i * fderiv ℝ ζ z' (EuclideanSpace.single i 1)) = 0 := by
    intro i
    let pi : TangS d →L[ℝ] ℝ := EuclideanSpace.proj i
    let ui : TangS d → ℝ := fun z' ↦ z' i * ζ z'
    have hui_c1 : ContDiff ℝ 1 ui := pi.contDiff.mul hζ
    have hui_cs : HasCompactSupport ui := hζc.mul_left
    have hzero := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
      hui_c1 hui_cs (EuclideanSpace.single i 1)
    have hpoint : ∀ z' : TangS d,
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
      Integrable (fun z' : TangS d ↦
        ζ z' + z' i * fderiv ℝ ζ z' (EuclideanSpace.single i 1)) := by
    intro i
    refine hint_ζ.add ?_
    have hcont : Continuous (fun z' : TangS d ↦
        z' i * fderiv ℝ ζ z' (EuclideanSpace.single i 1)) :=
      (EuclideanSpace.proj i : TangS d →L[ℝ] ℝ).continuous.mul
        ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hcs : HasCompactSupport (fun z' : TangS d ↦
        z' i * fderiv ℝ ζ z' (EuclideanSpace.single i 1)) :=
      (hζc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).mul_left
    exact hcont.integrable_of_hasCompactSupport hcs
  have hsum_zero : ∫ z' : TangS d,
      ∑ i : Fin d, (ζ z' + z' i * fderiv ℝ ζ z' (EuclideanSpace.single i 1)) = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    exact Finset.sum_eq_zero fun i _ ↦ hterm i
  have hpoint_sum : ∀ z' : TangS d,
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
  have hint_self : Integrable (fun z' : TangS d ↦ fderiv ℝ ζ z' z') := by
    have hcont : Continuous (fun z' : TangS d ↦ fderiv ℝ ζ z' z') :=
      (hζ.continuous_fderiv one_ne_zero).clm_apply continuous_id
    have hcs : HasCompactSupport (fun z' : TangS d ↦ fderiv ℝ ζ z' z') :=
      (hζc.fderiv (𝕜 := ℝ)).mono fun z' hz' ↦ by
        simp only [Function.mem_support, ne_eq] at hz' ⊢
        intro h0; exact hz' (by rw [h0, zero_apply])
    exact hcont.integrable_of_hasCompactSupport hcs
  simp_rw [hpoint_sum] at hsum_zero
  rw [integral_add (hint_ζ.const_mul (d : ℝ)) hint_self, integral_const_mul] at hsum_zero
  linarith

/-- Change of variables $u' = y' - t z'$ for integrals on $\mathbb{R}^d$ when $t \ne 0$. -/
lemma integral_sub_smul_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Φ : TangS d → TangS d → V) (y' : TangS d) {t : ℝ} (ht : t ≠ 0) :
    ∫ z' : TangS d, Φ (y' - t • z') z' =
      (|t| ^ d)⁻¹ • ∫ u' : TangS d, Φ u' (t⁻¹ • (y' - u')) := by
  let g : TangS d → V := fun w ↦ Φ (y' - w) (t⁻¹ • w)
  have h1 : (fun z' : TangS d ↦ Φ (y' - t • z') z') = fun z' ↦ g (t • z') := by
    funext z'; simp [g, inv_smul_smul₀ ht]
  rw [h1, Measure.integral_comp_smul volume g t, finrank_euclideanSpace_fin, abs_inv, abs_pow]
  congr 1
  have h2 := integral_sub_left_eq_self (fun u' : TangS d ↦ Φ u' (t⁻¹ • (y' - u'))) volume y'
  simpa [g] using h2

/-- Scaled averaging operator $J(F, \zeta)(y', t) = t \int F(y' - t z')\,\zeta(z')\,dz'$. -/
def scaledAvgE (F ζ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  p.2 * ∫ z' : EuclideanSpace ℝ (Fin d), F (p.1 - p.2 • z') * ζ z'

/-- Definitional unfolding of `scaledAvgE`. -/
theorem scaledAvgE_def (F ζ : EuclideanSpace ℝ (Fin d) → ℝ) :
    scaledAvgE F ζ = fun p ↦
      p.2 * ∫ z' : EuclideanSpace ℝ (Fin d), F (p.1 - p.2 • z') * ζ z' := by
  rfl

/-- Pointwise evaluation formula for `scaledAvgE`. -/
@[simp, grind =] theorem scaledAvgE_apply (F ζ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    scaledAvgE F ζ p =
      p.2 * ∫ z' : EuclideanSpace ℝ (Fin d), F (p.1 - p.2 • z') * ζ z' := by
  rfl

/-- `scaledAvgE F ζ` vanishes on $\{t = 0\}$. -/
theorem scaledAvgE_zero (F ζ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y' : EuclideanSpace ℝ (Fin d)) :
    scaledAvgE F ζ (y', 0) = 0 := by
  simp [scaledAvgE]

/-- Candidate Fréchet derivative of `scaledAvgE F ζ` at `p = (y', t)`. -/
@[expose] def scaledAvgEDeriv (F ζ : TangS d → ℝ) (p : TangS d × ℝ) :
    (TangS d × ℝ) →L[ℝ] ℝ :=
  (∫ z' : TangS d, F (p.1 - p.2 • z') • fderiv ℝ ζ z').comp
      (ContinuousLinearMap.fst ℝ (TangS d) ℝ) +
    (∫ z' : TangS d, F (p.1 - p.2 • z') *
        ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')) •
      ContinuousLinearMap.snd ℝ (TangS d) ℝ

lemma continuous_affine_tang (p : TangS d × ℝ) :
    Continuous (fun z' : TangS d ↦ p.1 - p.2 • z') :=
  continuous_const.sub (continuous_id.const_smul p.2)

lemma hasCompactSupport_fderiv_self
    {ζ : TangS d → ℝ} (hζc : HasCompactSupport ζ) :
    HasCompactSupport (fun z' : TangS d ↦ fderiv ℝ ζ z' z') :=
  (hζc.fderiv (𝕜 := ℝ)).mono fun z' hz' ↦ by
    simp only [Function.mem_support, ne_eq] at hz' ⊢
    intro h0; exact hz' (by rw [h0, zero_apply])

lemma scaledAvgEDeriv_apply {F ζ : TangS d → ℝ}
    (hF_cont : Continuous F) (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (p v : TangS d × ℝ) :
    scaledAvgEDeriv F ζ p v =
      ∫ z' : TangS d, F (p.1 - p.2 • z') *
        (fderiv ℝ ζ z' v.1 + v.2 * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')) := by
  have hFp_cont : Continuous (fun z' : TangS d ↦ F (p.1 - p.2 • z')) :=
    hF_cont.comp (continuous_affine_tang p)
  have hint_df : Integrable (fun z' : TangS d ↦ F (p.1 - p.2 • z') • fderiv ℝ ζ z') := by
    have hc : Continuous (fun z' : TangS d ↦ F (p.1 - p.2 • z') • fderiv ℝ ζ z') :=
      hFp_cont.smul (hζ.continuous_fderiv one_ne_zero)
    have hcs : HasCompactSupport (fun z' : TangS d ↦ F (p.1 - p.2 • z') • fderiv ℝ ζ z') :=
      (hζc.fderiv (𝕜 := ℝ)).mono fun z' hz' ↦ by
        simp only [Function.mem_support, ne_eq] at hz' ⊢
        intro h0; exact hz' (by rw [h0, smul_zero])
    exact hc.integrable_of_hasCompactSupport hcs
  have hint_1 : Integrable (fun z' : TangS d ↦ F (p.1 - p.2 • z') * fderiv ℝ ζ z' v.1) := by
    simpa [smul_eq_mul] using (ContinuousLinearMap.apply ℝ ℝ v.1).integrable_comp hint_df
  have hint_2 : Integrable (fun z' : TangS d ↦
      F (p.1 - p.2 • z') * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')) := by
    have hc : Continuous (fun z' : TangS d ↦
        F (p.1 - p.2 • z') * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')) :=
      hFp_cont.mul ((continuous_const.mul hζ.continuous).sub
        ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_id))
    have hcs : HasCompactSupport (fun z' : TangS d ↦
        (1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z') :=
      hζc.mul_left.sub (hasCompactSupport_fderiv_self hζc)
    exact hc.integrable_of_hasCompactSupport hcs.mul_left
  simp only [scaledAvgEDeriv, add_apply, comp_apply, coe_fst', smul_apply, coe_snd', smul_eq_mul]
  rw [ContinuousLinearMap.integral_apply hint_df v.1]
  simp only [smul_apply, smul_eq_mul]
  rw [mul_comm _ v.2, ← integral_const_mul, ← integral_add hint_1 (hint_2.const_mul v.2)]
  refine integral_congr_ae (Eventually.of_forall fun z' ↦ ?_)
  ring

lemma hasFDerivAt_scaledAvgE_of_ne_zero {F ζ : TangS d → ℝ} {M₀ : ℝ}
    (hF_cont : Continuous F) (hF0 : ∀ y', |F y'| ≤ M₀)
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (p₀ : TangS d × ℝ) (ht₀ : p₀.2 ≠ 0) :
    HasFDerivAt (scaledAvgE F ζ) (scaledAvgEDeriv F ζ p₀) p₀ := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg (F 0)).trans (hF0 0)
  obtain ⟨R₀, hR₀⟩ := hζc.isBounded.subset_closedBall (0 : TangS d)
  set Rζ : ℝ := max R₀ 1
  have hRζ_pos : 0 < Rζ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htsupp_sub : tsupport ζ ⊆ closedBall (0 : TangS d) Rζ :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨Bζ, hBζ⟩ := hζc.exists_bound_of_continuousOn hζ.continuous.continuousOn
  obtain ⟨Bdζ, hBdζ⟩ := (hζc.fderiv (𝕜 := ℝ)).exists_bound_of_continuousOn
    (hζ.continuous_fderiv one_ne_zero).continuousOn
  have hζ_le : ∀ z' : TangS d, |ζ z'| ≤ max Bζ 0 := fun z' ↦ by
    by_cases hz : z' ∈ tsupport ζ
    · have h1 : |ζ z'| ≤ Bζ := by simpa [Real.norm_eq_abs] using hBζ z' hz
      exact h1.trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]; exact le_max_right _ _
  have hdζ_le : ∀ z' : TangS d, ‖fderiv ℝ ζ z'‖ ≤ max Bdζ 0 := fun z' ↦ by
    by_cases hz : z' ∈ tsupport (fderiv ℝ ζ)
    · exact (hBdζ z' hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_right _ _
  set Mζ : ℝ := max Bζ 0 + max Bdζ 0
  have hMζ_nn : 0 ≤ Mζ := add_nonneg (le_max_right _ _) (le_max_right _ _)
  set r : ℝ := min 1 (|p₀.2| / 2)
  have hr_pos : 0 < r := lt_min zero_lt_one (half_pos (abs_pos.mpr ht₀))
  let kern : (TangS d × ℝ) → TangS d → ℝ :=
    fun p u' ↦ F u' * (p.2 * (|p.2| ^ d)⁻¹ * ζ (p.2⁻¹ • (p.1 - u')))
  let Dkern : (TangS d × ℝ) → TangS d → (TangS d × ℝ) →L[ℝ] ℝ :=
    fun p u' ↦
      let q := p.2⁻¹ • (p.1 - u')
      (F u' * (|p.2| ^ d)⁻¹) •
        ((fderiv ℝ ζ q).comp (ContinuousLinearMap.fst ℝ (TangS d) ℝ) +
          ((1 - (d : ℝ)) * ζ q - fderiv ℝ ζ q q) •
            ContinuousLinearMap.snd ℝ (TangS d) ℝ)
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
  have hscaled_eq : ∀ p ∈ ball p₀ r, scaledAvgE F ζ p = ∫ u' : TangS d, kern p u' := by
    intro p hp
    have hne := (hp_props p hp).1
    dsimp only [scaledAvgE, kern]
    rw [integral_sub_smul_eq (fun a b ↦ F a * ζ b) p.1 hne, smul_eq_mul, ← mul_assoc,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u' ↦ ?_)
    ring
  have hdiff_kern : ∀ u' : TangS d, ∀ p ∈ ball p₀ r,
      HasFDerivAt (fun q : TangS d × ℝ ↦ kern q u') (Dkern p u') p := by
    intro u' p hp
    have hne : p.2 ≠ 0 := (hp_props p hp).1
    let q : TangS d := p.2⁻¹ • (p.1 - u')
    have ha : HasFDerivAt (fun x : TangS d × ℝ ↦ x.2 * (|x.2| ^ d)⁻¹)
        (((1 - (d : ℝ)) * (|p.2| ^ d)⁻¹) • ContinuousLinearMap.snd ℝ (TangS d) ℝ) p := by
      have hc := (hasDerivAt_mul_inv_abs_pow d hne).hasFDerivAt.comp p
        (hasFDerivAt_snd (𝕜 := ℝ) (E := TangS d) (F := ℝ))
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun ⟨v', s⟩ ↦ ?_)
      simp [mul_comm]
    have hinv : HasFDerivAt (fun x : TangS d × ℝ ↦ x.2⁻¹)
        ((-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ (TangS d) ℝ) p := by
      have hc := (hasDerivAt_inv hne).hasFDerivAt.comp p
        (hasFDerivAt_snd (𝕜 := ℝ) (E := TangS d) (F := ℝ))
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun ⟨v', s⟩ ↦ ?_)
      simp [mul_comm]
    have hsub : HasFDerivAt (fun x : TangS d × ℝ ↦ x.1 - u')
        (ContinuousLinearMap.fst ℝ (TangS d) ℝ) p :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := TangS d) (F := ℝ)).sub_const u'
    have hsmul := hinv.fun_smul hsub
    have hζ_comp : HasFDerivAt (fun x : TangS d × ℝ ↦ ζ (x.2⁻¹ • (x.1 - u'))) _ p :=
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
  let bound : TangS d → ℝ := (closedBall p₀.1 Rdom).indicator fun _ ↦ Cdom
  have hbound_int : Integrable bound :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hdom : ∀ u' : TangS d, ∀ p ∈ ball p₀ r, ‖Dkern p u'‖ ≤ bound u' := by
    intro u' p hp
    obtain ⟨hne, hlo, hhi, h1⟩ := hp_props p hp
    let q : TangS d := p.2⁻¹ • (p.1 - u')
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
  have hkern_cont : ∀ p : TangS d × ℝ, p.2 ≠ 0 → Continuous (kern p) := fun p _ ↦ by
    have hq_cont : Continuous (fun u' : TangS d ↦ p.2⁻¹ • (p.1 - u')) :=
      (continuous_const.sub continuous_id).const_smul p.2⁻¹
    exact hF_cont.mul (continuous_const.mul (hζ.continuous.comp hq_cont))
  have hkern_cs : ∀ p : TangS d × ℝ, p.2 ≠ 0 →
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
    have hq_cont : Continuous (fun u' : TangS d ↦ p₀.2⁻¹ • (p₀.1 - u')) :=
      (continuous_const.sub continuous_id).const_smul p₀.2⁻¹
    have h1 : Continuous (fun u' : TangS d ↦
        (fderiv ℝ ζ (p₀.2⁻¹ • (p₀.1 - u'))).comp
          (ContinuousLinearMap.fst ℝ (TangS d) ℝ)) :=
      ((ContinuousLinearMap.compL ℝ (TangS d × ℝ) (TangS d) ℝ).flip
        (ContinuousLinearMap.fst ℝ (TangS d) ℝ)).continuous.comp
          ((hζ.continuous_fderiv one_ne_zero).comp hq_cont)
    have h2 : Continuous (fun u' : TangS d ↦
        ((1 - (d : ℝ)) * ζ (p₀.2⁻¹ • (p₀.1 - u')) -
            fderiv ℝ ζ (p₀.2⁻¹ • (p₀.1 - u')) (p₀.2⁻¹ • (p₀.1 - u'))) •
          ContinuousLinearMap.snd ℝ (TangS d) ℝ) :=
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
  have hfd_scaled : HasFDerivAt (scaledAvgE F ζ) (∫ u' : TangS d, Dkern p₀ u') p₀ :=
    hfd_int.congr_of_eventuallyEq (Eventually.mono (ball_mem_nhds p₀ hr_pos) hscaled_eq)
  refine hfd_scaled.congr_fderiv ?_
  have hint_Dkern : Integrable (Dkern p₀) :=
    hbound_int.mono' hDkern_cont.aestronglyMeasurable
      (Eventually.of_forall fun u' ↦ hdom u' p₀ (mem_ball_self hr_pos))
  refine ContinuousLinearMap.ext fun ⟨v', s⟩ ↦ ?_
  rw [ContinuousLinearMap.integral_apply hint_Dkern (v', s),
    scaledAvgEDeriv_apply hF_cont hζ hζc p₀ (v', s)]
  rw [integral_sub_smul_eq (fun a b ↦
    F a * (fderiv ℝ ζ b v' + s * ((1 - (d : ℝ)) * ζ b - fderiv ℝ ζ b b))) p₀.1 ht₀,
    smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u' ↦ ?_)
  simp only [Dkern, smul_apply, add_apply, comp_apply, coe_fst', coe_snd', smul_eq_mul]
  ring

end ScalingKernel

end ReactionDiffusionLib.ObliqueProblem.NormalLift

end
