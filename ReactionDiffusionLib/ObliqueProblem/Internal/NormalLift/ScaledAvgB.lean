/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors
(PaperLib/Analysis/ParabolicEllipticSchauder/ScaledAvg.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.ScaledAvgA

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
# Scaled averages: `C^{0,θ} → C^{1,θ}` with an explicit constant

Adapted from the second part of PaperLib's `ScaledAvg.lean`. For `F` bounded by `M₀` and
`θ`-Hölder with constant `M₁`, and `ζ ∈ C¹_c(ℝᵈ)`, the scaled average `scaledAvgE F ζ` is `C¹`
with derivative bounded by, and `θ`-Hölder with constant, `(M₀ + M₁) * c` where `c` depends only on
`ζ` and `θ` (`scaledAvgE_c1_holder_uniform`).

Changes from the PaperLib original: declarations renamed with an `E` suffix, private lemmas made
public, the final estimates restated with explicit constants independent of the data, and some
proofs rewritten to elaborate in this environment.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped Topology

namespace ReactionDiffusionLib.ObliqueProblem.NormalLift

section ScalingKernel

variable {d : ℕ}

lemma hasFDerivAt_scaledAvgE_zero {F ζ : TangS d → ℝ} {θ M₁ : ℝ}
    (hθ0 : 0 < θ) (hM₁ : 0 ≤ M₁)
    (hF_cont : Continuous F) (hF1 : ∀ a b, |F a - F b| ≤ M₁ * ‖a - b‖ ^ θ)
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (y'₀ : TangS d) :
    HasFDerivAt (scaledAvgE F ζ) (scaledAvgEDeriv F ζ (y'₀, 0)) (y'₀, 0) := by
  have hint_ζ : Integrable ζ := hζ.continuous.integrable_of_hasCompactSupport hζc
  have hint_abs_ζ : Integrable (fun z' : TangS d ↦ |ζ z'|) := hint_ζ.abs
  have hint_self : Integrable (fun z' : TangS d ↦ fderiv ℝ ζ z' z') :=
    ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_id).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_self hζc)
  have hL0 : ∀ v : TangS d × ℝ,
      scaledAvgEDeriv F ζ (y'₀, 0) v = v.2 * (F y'₀ * ∫ z' : TangS d, ζ z') := by
    intro v
    rw [scaledAvgEDeriv_apply hF_cont hζ hζc (y'₀, 0) v]
    simp only [zero_smul, sub_zero]
    rw [integral_const_mul]
    have h1 : Integrable (fun z' : TangS d ↦ fderiv ℝ ζ z' v.1) :=
      TauCeti.integrable_fderiv_apply_of_hasCompactSupport hζ hζc v.1
    have h2 : Integrable (fun z' : TangS d ↦ (1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z') :=
      (hint_ζ.const_mul _).sub hint_self
    rw [integral_add h1 (h2.const_mul v.2),
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hζ hζc v.1, zero_add,
      integral_const_mul]
    have hscale : ∫ z' : TangS d, ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z') =
        ∫ z' : TangS d, ζ z' := by
      rw [integral_sub (hint_ζ.const_mul _) hint_self, integral_const_mul,
        integral_fderiv_self_eq_neg_dim_mul hζ hζc]
      ring
    rw [hscale]
    ring
  obtain ⟨R₀, hR₀⟩ := hζc.isBounded.subset_closedBall (0 : TangS d)
  set Rζ : ℝ := max R₀ 1
  have htsupp_sub : tsupport ζ ⊆ closedBall (0 : TangS d) Rζ :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  set C : ℝ := M₁ * (1 + Rζ) ^ θ * ∫ z' : TangS d, |ζ z'|
  have hC_nn : 0 ≤ C := by
    have hR : 0 ≤ 1 + Rζ := by linarith [le_max_right R₀ (1 : ℝ)]
    exact mul_nonneg (mul_nonneg hM₁ (Real.rpow_nonneg hR θ))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have htend : Tendsto (fun v : TangS d × ℝ ↦ C * ‖v‖ ^ θ) (𝓝 0) (𝓝 0) := by
    have h0 : (0 : ℝ) = C * ‖(0 : TangS d × ℝ)‖ ^ θ := by
      rw [norm_zero, Real.zero_rpow hθ0.ne', mul_zero]
    rw [h0]
    exact (continuous_const.mul
      ((Real.continuous_rpow_const hθ0.le).comp continuous_norm)).continuousAt
  filter_upwards [htend (Iio_mem_nhds hc)] with v hv
  have herr : scaledAvgE F ζ ((y'₀, 0) + v) - scaledAvgE F ζ (y'₀, 0) -
      scaledAvgEDeriv F ζ (y'₀, 0) v =
      v.2 * ∫ z' : TangS d, (F (y'₀ + v.1 - v.2 • z') - F y'₀) * ζ z' := by
    rw [hL0 v]
    simp only [scaledAvgE_apply, Prod.fst_add, Prod.snd_add, zero_add, zero_mul, sub_zero]
    have harg_v : Continuous (fun z' : TangS d ↦ y'₀ + v.1 - v.2 • z') :=
      continuous_affine_tang (y'₀ + v.1, v.2)
    have hi1 : Integrable (fun z' : TangS d ↦ F (y'₀ + v.1 - v.2 • z') * ζ z') :=
      ((hF_cont.comp harg_v).mul hζ.continuous).integrable_of_hasCompactSupport hζc.mul_left
    have hi2 : Integrable (fun z' : TangS d ↦ F y'₀ * ζ z') := hint_ζ.const_mul (F y'₀)
    have hsub : (∫ z' : TangS d, (F (y'₀ + v.1 - v.2 • z') - F y'₀) * ζ z') =
        (∫ z' : TangS d, F (y'₀ + v.1 - v.2 • z') * ζ z') -
          F y'₀ * ∫ z' : TangS d, ζ z' := by
      simp_rw [sub_mul]
      rw [integral_sub hi1 hi2, integral_const_mul]
    rw [hsub]
    ring
  rw [herr, Real.norm_eq_abs, abs_mul]
  have hint_le : |∫ z' : TangS d, (F (y'₀ + v.1 - v.2 • z') - F y'₀) * ζ z'| ≤
      M₁ * (1 + Rζ) ^ θ * ‖v‖ ^ θ * ∫ z' : TangS d, |ζ z'| := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ z' : TangS d, (F (y'₀ + v.1 - v.2 • z') - F y'₀) * ζ z'‖
        ≤ ∫ z' : TangS d, (M₁ * (1 + Rζ) ^ θ * ‖v‖ ^ θ) * |ζ z'| := by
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
      _ = M₁ * (1 + Rζ) ^ θ * ‖v‖ ^ θ * ∫ z' : TangS d, |ζ z'| := integral_const_mul _ _
  calc |v.2| * |∫ z' : TangS d, (F (y'₀ + v.1 - v.2 • z') - F y'₀) * ζ z'|
      ≤ ‖v‖ * (C * ‖v‖ ^ θ) := by
        refine mul_le_mul (le_max_right _ _) ?_ (abs_nonneg _) (norm_nonneg _)
        simpa [C, mul_assoc, mul_left_comm, mul_comm] using hint_le
    _ = (C * ‖v‖ ^ θ) * ‖v‖ := by ring
    _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right (le_of_lt hv) (norm_nonneg _)

/-- The constant of the scaled-average estimate: `(1 + max R 1)^θ ∫ (‖Dζ‖ + |(1-d)ζ - Dζ(z)z|)`,
for a radius `R` of the support of `ζ`. -/
@[expose] def scaledAvgConst (ζ : TangS d → ℝ) (θ R : ℝ) : ℝ :=
  (1 + max R 1) ^ θ *
    ∫ z' : TangS d, (‖fderiv ℝ ζ z'‖ + |(1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z'|)

/-- Master $C^{0,\theta} \to C^{1,\theta}$ regularity theorem for `scaledAvgE F ζ`:
if $F$ is globally bounded and globally $\theta$-Hölder and $\zeta \in C_c^1(\mathbb{R}^d)$,
then `scaledAvgE F ζ` is globally $C^1$ with globally bounded and globally $\theta$-Hölder
Fréchet derivative. -/
theorem scaledAvgE_c1_holder {F ζ : EuclideanSpace ℝ (Fin d) → ℝ} {θ M₀ M₁ : ℝ}
    (hθ0 : 0 < θ) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hF0 : ∀ y', |F y'| ≤ M₀) (hF1 : ∀ a b, |F a - F b| ≤ M₁ * ‖a - b‖ ^ θ)
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (R₀ : ℝ)
    (hR₀ : tsupport ζ ⊆ closedBall (0 : TangS d) R₀) :
    ContDiff ℝ 1 (scaledAvgE F ζ) ∧
        (∀ p, ‖fderiv ℝ (scaledAvgE F ζ) p‖ ≤ (M₀ + M₁) * scaledAvgConst ζ θ R₀) ∧
        (∀ p q, ‖fderiv ℝ (scaledAvgE F ζ) p - fderiv ℝ (scaledAvgE F ζ) q‖ ≤
          ((M₀ + M₁) * scaledAvgConst ζ θ R₀) * ‖p - q‖ ^ θ) := by
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [Metric.continuousAt_iff]
    intro ε hε
    have htend : Tendsto (fun b : TangS d ↦ M₁ * ‖b - a‖ ^ θ) (𝓝 a) (𝓝 0) := by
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
  have hfd : ∀ p : TangS d × ℝ, HasFDerivAt (scaledAvgE F ζ) (scaledAvgEDeriv F ζ p) p := by
    intro p
    by_cases ht : p.2 = 0
    · rcases p with ⟨y', t⟩
      dsimp at ht; subst ht
      exact hasFDerivAt_scaledAvgE_zero hθ0 hM₁ hF_cont hF1 hζ hζc y'
    · exact hasFDerivAt_scaledAvgE_of_ne_zero hF_cont hF0 hζ hζc p ht
  have hfderiv_eq : fderiv ℝ (scaledAvgE F ζ) = scaledAvgEDeriv F ζ :=
    funext fun p ↦ (hfd p).fderiv
  set Rζ : ℝ := max R₀ 1
  have htsupp_sub : tsupport ζ ⊆ closedBall (0 : TangS d) Rζ :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  let W : TangS d → ℝ :=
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
  set Iζ : ℝ := ∫ z' : TangS d, W z'
  have hIζ_nn : 0 ≤ Iζ := integral_nonneg fun _ ↦ add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hker_le : ∀ z' : TangS d, ∀ v : TangS d × ℝ,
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
  have hL_bd : ∀ p : TangS d × ℝ, ‖scaledAvgEDeriv F ζ p‖ ≤ M₀ * Iζ := by
    intro p
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM₀ hIζ_nn) fun v ↦ ?_
    rw [scaledAvgEDeriv_apply hF_cont hζ hζc p v]
    calc ‖∫ z' : TangS d, F (p.1 - p.2 • z') *
            (fderiv ℝ ζ z' v.1 + v.2 * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z'))‖
        ≤ ∫ z' : TangS d, M₀ * (W z' * ‖v‖) := by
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
  have hL_hold : ∀ p q : TangS d × ℝ,
      ‖scaledAvgEDeriv F ζ p - scaledAvgEDeriv F ζ q‖ ≤ K_hold * ‖p - q‖ ^ θ := by
    intro p q
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hKh_nn (Real.rpow_nonneg (norm_nonneg _) θ)) fun v ↦ ?_
    rw [sub_apply, scaledAvgEDeriv_apply hF_cont hζ hζc p v,
      scaledAvgEDeriv_apply hF_cont hζ hζc q v]
    have hker_cont : Continuous (fun z' : TangS d ↦
        fderiv ℝ ζ z' v.1 + v.2 * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')) :=
      ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
        (continuous_const.mul ((continuous_const.mul hζ.continuous).sub
          ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_id)))
    have hint_pv : ∀ r : TangS d × ℝ, Integrable (fun z' : TangS d ↦ F (r.1 - r.2 • z') *
        (fderiv ℝ ζ z' v.1 +
          v.2 * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z'))) := fun r ↦ by
      refine ((hW_int.mul_const ‖v‖).const_mul M₀).mono' ?_
        (Eventually.of_forall fun z' ↦ ?_)
      · exact ((hF_cont.comp (continuous_affine_tang r)).mul hker_cont).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hF0 _) (hker_le z' v) (abs_nonneg _) hM₀
    rw [← integral_sub (hint_pv p) (hint_pv q)]
    calc ‖∫ z' : TangS d, (F (p.1 - p.2 • z') *
            (fderiv ℝ ζ z' v.1 + v.2 * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')) -
          F (q.1 - q.2 • z') *
            (fderiv ℝ ζ z' v.1 + v.2 * ((1 - (d : ℝ)) * ζ z' - fderiv ℝ ζ z' z')))‖
        ≤ ∫ z' : TangS d, (M₁ * (1 + Rζ) ^ θ * ‖p - q‖ ^ θ) * (W z' * ‖v‖) := by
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
  have hL_cont : Continuous (scaledAvgEDeriv F ζ) := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [Metric.continuousAt_iff]
    intro ε hε
    have htend : Tendsto (fun b : TangS d × ℝ ↦ K_hold * ‖b - a‖ ^ θ)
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
  have hc1 : ContDiff ℝ 1 (scaledAvgE F ζ) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun p ↦ (hfd p).differentiableAt, ?_⟩
    rwa [hfderiv_eq]
  have hone : 1 ≤ (1 + Rζ) ^ θ :=
    Real.one_le_rpow (by linarith [le_max_right R₀ (1 : ℝ)]) hθ0.le
  have hmax : max (M₀ * Iζ) K_hold ≤ (M₀ + M₁) * scaledAvgConst ζ θ R₀ := by
    have hc : scaledAvgConst ζ θ R₀ = (1 + Rζ) ^ θ * Iζ := rfl
    rw [hc]
    refine max_le ?_ ?_
    · nlinarith [mul_nonneg hM₀ hIζ_nn, mul_nonneg hM₁ hIζ_nn,
        mul_nonneg (mul_nonneg hM₁ hIζ_nn) (sub_nonneg.2 hone)]
    · dsimp only [K_hold]
      nlinarith [mul_nonneg (mul_nonneg hM₀ hIζ_nn) (zero_le_one.trans hone)]
  refine ⟨hc1, ?_, ?_⟩
  · intro p; rw [hfderiv_eq]; exact (hL_bd p).trans ((le_max_left _ _).trans hmax)
  · intro p q
    rw [hfderiv_eq]
    exact (hL_hold p q).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hmax)
      (Real.rpow_nonneg (norm_nonneg _) θ))

/-- `scaledAvgE_c1_holder` with a constant depending only on `ζ` and `θ`. -/
theorem scaledAvgE_c1_holder_uniform {ζ : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ}
    (hθ0 : 0 < θ) (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {F : EuclideanSpace ℝ (Fin d) → ℝ} {M₀ M₁ : ℝ}, 0 ≤ M₀ → 0 ≤ M₁ →
      (∀ y', |F y'| ≤ M₀) → (∀ a b, |F a - F b| ≤ M₁ * ‖a - b‖ ^ θ) →
      ContDiff ℝ 1 (scaledAvgE F ζ) ∧
        (∀ p, ‖fderiv ℝ (scaledAvgE F ζ) p‖ ≤ (M₀ + M₁) * c) ∧
        (∀ p q, ‖fderiv ℝ (scaledAvgE F ζ) p - fderiv ℝ (scaledAvgE F ζ) q‖ ≤
          ((M₀ + M₁) * c) * ‖p - q‖ ^ θ) := by
  obtain ⟨R₀, hR₀⟩ := hζc.isBounded.subset_closedBall (0 : TangS d)
  refine ⟨scaledAvgConst ζ θ R₀, ?_, fun hM₀ hM₁ hF0 hF1 ↦
    scaledAvgE_c1_holder hθ0 hM₀ hM₁ hF0 hF1 hζ hζc R₀ hR₀⟩
  exact mul_nonneg (Real.rpow_nonneg (by positivity) θ)
    (integral_nonneg fun _ ↦ add_nonneg (norm_nonneg _) (abs_nonneg _))

end ScalingKernel

end ReactionDiffusionLib.ObliqueProblem.NormalLift

end
