/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors
(PaperLib/Analysis/ParabolicEllipticSchauder/NormalLift.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.LiftA
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The normal lift: `C^{2,θ}` bounds with an explicit constant

Adapted from the second part of PaperLib's `NormalLift.lean`. For `g ∈ C¹(ℝᵈ)` with `|g| ≤ B₀`,
`‖Dg‖ ≤ B₁` and `Dg` `θ`-Hölder with constant `B₂`, the normal lift `normalLiftE g` is `C²` and its
second derivative is bounded by, and `θ`-Hölder with constant, `c (B₁ + B₂)` with `c` depending
only on `d` and `θ` (`normalLiftE_c2_uniform`).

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

lemma avgTerm_c1_holder {g : TangN d → ℝ} {θ B₁ B₂ : ℝ}
    (hθ0 : 0 < θ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hg : ContDiff ℝ 1 g)
    (hg1 : ∀ y', ‖fderiv ℝ g y'‖ ≤ B₁)
    (hg2 : ∀ a b, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ B₂ * ‖a - b‖ ^ θ) :
    let A₀ : TangN d × ℝ → ℝ :=
      fun p ↦ ∫ z' : TangN d, g (p.1 - p.2 • z') * canonicalNormalKernel d z'
    ContDiff ℝ 1 A₀ ∧
      ∃ K : ℝ, 0 ≤ K ∧ K ≤ 2 * 2 ^ θ * (B₁ + B₂) ∧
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
  have hKle : max (2 * B₁) Kh ≤ 2 * 2 ^ θ * (B₁ + B₂) := by
    have h1 : (1 : ℝ) ≤ 2 ^ θ := Real.one_le_rpow (by norm_num) hθ0.le
    refine max_le ?_ ?_
    · nlinarith
    · dsimp only [Kh]; nlinarith [Real.rpow_nonneg (zero_le_two (α := ℝ)) θ]
  refine ⟨hc1, max (2 * B₁) Kh, le_trans (by positivity) (le_max_left _ _), hKle, ?_, ?_⟩
  · intro p; exact (hbd p).trans (le_max_left _ _)
  · intro p q
    exact (hhold p q).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) θ))

/-- Helper: if $c : E \to \mathbb{R}$ is $C^1$ with bounded and $\theta$-Hölder derivative,
then $p \mapsto c(p) \cdot L$ is $C^1$ with bounded and $\theta$-Hölder derivative. -/
lemma smul_const_c1_holder {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
`normalLiftE g`. -/
lemma add_sub_aux {G : Type*} [AddCommGroup G] (a b c a' b' c' : G) :
    a + b - c - (a' + b' - c') = a - a' + (b - b') - (c - c') := by abel

lemma sum_bound_aux {K₀ L₀ A : ℝ} {K₁ K₂ L₁ : Fin d → ℝ} (hK₀ : 0 ≤ K₀) (hK₀A : K₀ ≤ A)
    (hL₀ : L₀ ≤ 1) (hK₁ : ∀ i, 0 ≤ K₁ i) (hL₁ : ∀ i, L₁ i ≤ 1) (hK₂ : ∀ i, 0 ≤ K₂ i) :
    K₀ * L₀ + (∑ i : Fin d, K₁ i * L₁ i) + ∑ i : Fin d, K₂ i * L₀ ≤
      A + ∑ i : Fin d, K₁ i + ∑ i : Fin d, K₂ i :=
  add_le_add (add_le_add ((mul_le_of_le_one_right hK₀ hL₀).trans hK₀A)
    (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hK₁ i) (hL₁ i)))
    (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hK₂ i) hL₀)

lemma normalLiftE_c2_and_holder {g : TangN d → ℝ} {θ B₀ B₁ B₂ c₁ : ℝ} {c₂ : Fin d → ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : ∀ i, 0 ≤ c₂ i)
    (hU₁ : ∀ {F : TangN d → ℝ} {M₀ M₁ : ℝ}, 0 ≤ M₀ → 0 ≤ M₁ →
      (∀ y', |F y'| ≤ M₀) → (∀ a b, |F a - F b| ≤ M₁ * ‖a - b‖ ^ θ) →
      ContDiff ℝ 1 (scaledAvgE F (canonicalNormalKernel d)) ∧
        (∀ p, ‖fderiv ℝ (scaledAvgE F (canonicalNormalKernel d)) p‖ ≤ (M₀ + M₁) * c₁) ∧
        (∀ p q, ‖fderiv ℝ (scaledAvgE F (canonicalNormalKernel d)) p -
          fderiv ℝ (scaledAvgE F (canonicalNormalKernel d)) q‖ ≤
            ((M₀ + M₁) * c₁) * ‖p - q‖ ^ θ))
    (hU₂ : ∀ i : Fin d, ∀ {F : TangN d → ℝ} {M₀ M₁ : ℝ}, 0 ≤ M₀ → 0 ≤ M₁ →
      (∀ y', |F y'| ≤ M₀) → (∀ a b, |F a - F b| ≤ M₁ * ‖a - b‖ ^ θ) →
      ContDiff ℝ 1 (scaledAvgE F (fun z' ↦ z' i * canonicalNormalKernel d z')) ∧
        (∀ p, ‖fderiv ℝ (scaledAvgE F (fun z' ↦ z' i * canonicalNormalKernel d z')) p‖ ≤
          (M₀ + M₁) * c₂ i) ∧
        (∀ p q, ‖fderiv ℝ (scaledAvgE F (fun z' ↦ z' i * canonicalNormalKernel d z')) p -
          fderiv ℝ (scaledAvgE F (fun z' ↦ z' i * canonicalNormalKernel d z')) q‖ ≤
            ((M₀ + M₁) * c₂ i) * ‖p - q‖ ^ θ))
    (hθ0 : 0 < θ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hg : ContDiff ℝ 1 g) (hg0 : ∀ y', |g y'| ≤ B₀)
    (hg1 : ∀ y', ‖fderiv ℝ g y'‖ ≤ B₁)
    (hg2 : ∀ a b, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ B₂ * ‖a - b‖ ^ θ) :
    ContDiff ℝ 2 (normalLiftE g) ∧
      ∃ K : ℝ, 0 ≤ K ∧
        K ≤ 2 * 2 ^ θ * (B₁ + B₂) + ∑ _i : Fin d, (B₁ + B₂) * c₁ +
          ∑ i : Fin d, (B₁ + B₂) * c₂ i ∧
        (∀ p, ‖fderiv ℝ (fderiv ℝ (normalLiftE g)) p‖ ≤ K) ∧
        (∀ p q, ‖fderiv ℝ (fderiv ℝ (normalLiftE g)) p -
            fderiv ℝ (fderiv ℝ (normalLiftE g)) q‖ ≤ K * ‖p - q‖ ^ θ) := by
  let η := canonicalNormalKernel d
  have hη_c1 : ContDiff ℝ 1 η := canonicalNormalKernel_contDiff d
  have hη_cs : HasCompactSupport η := canonicalNormalKernel_hasCompactSupport d
  let A₀ : (TangN d × ℝ) → ℝ := fun p ↦ ∫ z' : TangN d, g (p.1 - p.2 • z') * η z'
  let S₁ : Fin d → (TangN d × ℝ) → ℝ := fun i ↦
    scaledAvgE (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1)) η
  let S₂ : Fin d → (TangN d × ℝ) → ℝ := fun i ↦
    scaledAvgE (fun y' ↦ fderiv ℝ g y' (EuclideanSpace.single i 1)) (fun z' ↦ z' i * η z')
  let Ls : (TangN d × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (TangN d) ℝ
  let Li : Fin d → ((TangN d × ℝ) →L[ℝ] ℝ) := fun i ↦
    (EuclideanSpace.proj i : TangN d →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (TangN d) ℝ)
  have hfderiv_eq : fderiv ℝ (normalLiftE g) =
      fun p ↦ A₀ p • Ls + (∑ i : Fin d, S₁ i p • Li i) -
        (∑ i : Fin d, S₂ i p) • Ls := by
    funext p
    exact (hasFDerivAt_normalLiftE hB₀ hB₁ hg hg0 hg1 p).fderiv
  have hA₀ := avgTerm_c1_holder hθ0 hB₁ hB₂ hg hg1 hg2
  obtain ⟨hA₀_c1, K₀, hK₀_nn, hK₀_le, hA₀_bd, hA₀_hold⟩ := hA₀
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
      ∃ K : ℝ, 0 ≤ K ∧ K ≤ (B₁ + B₂) * c₁ ∧
        (∀ p, ‖fderiv ℝ (S₁ i) p‖ ≤ K) ∧
        (∀ p q, ‖fderiv ℝ (S₁ i) p - fderiv ℝ (S₁ i) q‖ ≤
          K * ‖p - q‖ ^ θ) := fun i ↦
    have h := hU₁ hB₁ hB₂ (hgi_props i).1 (hgi_props i).2
    ⟨h.1, _, by positivity, le_rfl, h.2.1, h.2.2⟩
  have hS₂ : ∀ i : Fin d, ContDiff ℝ 1 (S₂ i) ∧
      ∃ K : ℝ, 0 ≤ K ∧ K ≤ (B₁ + B₂) * c₂ i ∧
        (∀ p, ‖fderiv ℝ (S₂ i) p‖ ≤ K) ∧
        (∀ p q, ‖fderiv ℝ (S₂ i) p - fderiv ℝ (S₂ i) q‖ ≤
          K * ‖p - q‖ ^ θ) := fun i ↦
    have h := hU₂ i hB₁ hB₂ (hgi_props i).1 (hgi_props i).2
    ⟨h.1, _, mul_nonneg (by positivity) (hc₂ i), le_rfl, h.2.1, h.2.2⟩
  choose K₁ hK₁_nn hK₁_le hS₁_bd hS₁_hold using fun i ↦ (hS₁ i).2
  choose K₂ hK₂_nn hK₂_le hS₂_bd hS₂_hold using fun i ↦ (hS₂ i).2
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
  have hfderiv_rew : fderiv ℝ (normalLiftE g) =
      fun p ↦ A₀ p • Ls + (∑ i : Fin d, S₁ i p • Li i) -
        ∑ i : Fin d, S₂ i p • Ls := by
    rw [hfderiv_eq]
    funext p
    rw [Finset.sum_smul]
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ (normalLiftE g)) := by
    rw [hfderiv_rew]
    exact (hT0.1.add (ContDiff.sum fun i _ ↦ (hT1 i).1)).sub (ContDiff.sum fun i _ ↦ (hT2 i).1)
  have hc2 : ContDiff ℝ 2 (normalLiftE g) := by
    change ContDiff ℝ ((1 : ℕ) + 1) (normalLiftE g)
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun p ↦ (hasFDerivAt_normalLiftE hB₀ hB₁ hg hg0 hg1 p).differentiableAt,
      by simp, hfd_c1⟩
  have hD2_eq : ∀ p : (TangN d × ℝ),
      fderiv ℝ (fderiv ℝ (normalLiftE g)) p =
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
  have hLs : ‖Ls‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]; exact norm_snd_le x
  have hLi : ∀ i, ‖Li i‖ ≤ 1 := fun i ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simp only [Li, ContinuousLinearMap.comp_apply, one_mul]
    exact (PiLp.norm_apply_le x.1 i).trans (norm_fst_le x)
  have hKtot_le : Ktot ≤ 2 * 2 ^ θ * (B₁ + B₂) + ∑ i : Fin d, K₁ i + ∑ i : Fin d, K₂ i :=
    sum_bound_aux hK₀_nn hK₀_le hLs hK₁_nn hLi hK₂_nn
  refine ⟨hc2, Ktot, hKtot_nn, hKtot_le.trans (add_le_add (add_le_add le_rfl
    (Finset.sum_le_sum fun i _ ↦ hK₁_le i)) (Finset.sum_le_sum fun i _ ↦ hK₂_le i)),
    fun p ↦ ?_, fun p q ↦ ?_⟩
  · rw [hD2_eq p]
    let t0 := fderiv ℝ (fun x ↦ A₀ x • Ls) p
    let t1 := ∑ i : Fin d, fderiv ℝ (fun x ↦ S₁ i x • Li i) p
    let t2 := ∑ i : Fin d, fderiv ℝ (fun x ↦ S₂ i x • Ls) p
    have hle1 : ‖t0 + t1 - t2‖ ≤ ‖t0‖ + ‖t1‖ + ‖t2‖ :=
      (norm_sub_le (t0 + t1) t2).trans (add_le_add (norm_add_le t0 t1) le_rfl)
    have ht1 : ‖t1‖ ≤ ∑ i : Fin d, K₁ i * ‖Li i‖ :=
      (norm_sum_le (E := (TangN d × ℝ) →L[ℝ] (TangN d × ℝ) →L[ℝ] ℝ) _ _).trans
        (Finset.sum_le_sum fun i _ ↦ (hT1 i).2.1 p)
    have ht2 : ‖t2‖ ≤ ∑ i : Fin d, K₂ i * ‖Ls‖ :=
      (norm_sum_le (E := (TangN d × ℝ) →L[ℝ] (TangN d × ℝ) →L[ℝ] ℝ) _ _).trans
        (Finset.sum_le_sum fun i _ ↦ (hT2 i).2.1 p)
    have hle2 : ‖t0‖ + ‖t1‖ + ‖t2‖ ≤ Ktot :=
      add_le_add (add_le_add (hT0.2.1 p) ht1) ht2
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
      have e1 : d1 = (∑ i : Fin d, fderiv ℝ (fun x ↦ S₁ i x • Li i) p) -
          ∑ i : Fin d, fderiv ℝ (fun x ↦ S₁ i x • Li i) q :=
        Finset.sum_sub_distrib (G := (TangN d × ℝ) →L[ℝ] (TangN d × ℝ) →L[ℝ] ℝ) _ _
      have e2 : d2 = (∑ i : Fin d, fderiv ℝ (fun x ↦ S₂ i x • Ls) p) -
          ∑ i : Fin d, fderiv ℝ (fun x ↦ S₂ i x • Ls) q :=
        Finset.sum_sub_distrib (G := (TangN d × ℝ) →L[ℝ] (TangN d × ℝ) →L[ℝ] ℝ) _ _
      rw [e1, e2]
      exact add_sub_aux (G := (TangN d × ℝ) →L[ℝ] (TangN d × ℝ) →L[ℝ] ℝ) _ _ _ _ _ _
    rw [hrew]
    have hle1 : ‖d0 + d1 - d2‖ ≤ ‖d0‖ + ‖d1‖ + ‖d2‖ :=
      (norm_sub_le (d0 + d1) d2).trans (add_le_add (norm_add_le d0 d1) le_rfl)
    have hle2 : ‖d0‖ + ‖d1‖ + ‖d2‖ ≤
        (K₀ * ‖Ls‖) * ‖p - q‖ ^ θ +
          (∑ i : Fin d, (K₁ i * ‖Li i‖) * ‖p - q‖ ^ θ) +
          ∑ i : Fin d, (K₂ i * ‖Ls‖) * ‖p - q‖ ^ θ :=
      add_le_add (add_le_add (hT0.2.2 p q)
        ((norm_sum_le (E := (TangN d × ℝ) →L[ℝ] (TangN d × ℝ) →L[ℝ] ℝ) _ _).trans
          (Finset.sum_le_sum fun i _ ↦ (hT1 i).2.2 p q)))
        ((norm_sum_le (E := (TangN d × ℝ) →L[ℝ] (TangN d × ℝ) →L[ℝ] ℝ) _ _).trans
          (Finset.sum_le_sum fun i _ ↦ (hT2 i).2.2 p q))
    have heq3 : (K₀ * ‖Ls‖) * ‖p - q‖ ^ θ +
          (∑ i : Fin d, (K₁ i * ‖Li i‖) * ‖p - q‖ ^ θ) +
          ∑ i : Fin d, (K₂ i * ‖Ls‖) * ‖p - q‖ ^ θ = Ktot * ‖p - q‖ ^ θ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      dsimp [Ktot]
      ring
    exact (hle1.trans hle2).trans_eq heq3

/-- **Normal lift with an explicit constant.** For `g ∈ C¹(ℝᵈ)` with `|g| ≤ B₀`, `‖Dg‖ ≤ B₁`
and `Dg` `θ`-Hölder with constant `B₂`, `normalLiftE g` is `C²` and `D²(normalLiftE g)` is
bounded by, and `θ`-Hölder with constant, `c (B₁ + B₂)`, with `c` depending only on `d, θ`. -/
theorem normalLiftE_c2_uniform (d : ℕ) {θ : ℝ} (hθ0 : 0 < θ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ} {B₀ B₁ B₂ : ℝ},
      0 ≤ B₀ → 0 ≤ B₁ → 0 ≤ B₂ → ContDiff ℝ 1 g → (∀ y', |g y'| ≤ B₀) →
      (∀ y', ‖fderiv ℝ g y'‖ ≤ B₁) →
      (∀ a b, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ B₂ * ‖a - b‖ ^ θ) →
      ContDiff ℝ 2 (normalLiftE g) ∧
        (∀ p, ‖fderiv ℝ (fderiv ℝ (normalLiftE g)) p‖ ≤ c * (B₁ + B₂)) ∧
        (∀ p q, ‖fderiv ℝ (fderiv ℝ (normalLiftE g)) p -
            fderiv ℝ (fderiv ℝ (normalLiftE g)) q‖ ≤ (c * (B₁ + B₂)) * ‖p - q‖ ^ θ) := by
  have hη_c1 := canonicalNormalKernel_contDiff d
  have hη_cs := canonicalNormalKernel_hasCompactSupport d
  obtain ⟨c₁, hc₁, hU₁⟩ := scaledAvgE_c1_holder_uniform hθ0 hη_c1 hη_cs
  have h2 : ∀ i : Fin d, ∃ c : ℝ, 0 ≤ c ∧ ∀ {F : TangN d → ℝ} {M₀ M₁ : ℝ}, 0 ≤ M₀ → 0 ≤ M₁ →
      (∀ y', |F y'| ≤ M₀) → (∀ a b, |F a - F b| ≤ M₁ * ‖a - b‖ ^ θ) →
      ContDiff ℝ 1 (scaledAvgE F (fun z' ↦ z' i * canonicalNormalKernel d z')) ∧
        (∀ p, ‖fderiv ℝ (scaledAvgE F (fun z' ↦ z' i * canonicalNormalKernel d z')) p‖ ≤
          (M₀ + M₁) * c) ∧
        (∀ p q, ‖fderiv ℝ (scaledAvgE F (fun z' ↦ z' i * canonicalNormalKernel d z')) p -
          fderiv ℝ (scaledAvgE F (fun z' ↦ z' i * canonicalNormalKernel d z')) q‖ ≤
            ((M₀ + M₁) * c) * ‖p - q‖ ^ θ) := fun i ↦
    scaledAvgE_c1_holder_uniform hθ0
      ((EuclideanSpace.proj i : TangN d →L[ℝ] ℝ).contDiff.mul hη_c1) hη_cs.mul_left
  choose c₂ hc₂ hU₂ using h2
  refine ⟨2 * 2 ^ θ + ∑ _i : Fin d, c₁ + ∑ i : Fin d, c₂ i,
    by positivity [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hc₂ i], ?_⟩
  intro g B₀ B₁ B₂ hB₀ hB₁ hB₂ hg hg0 hg1 hg2
  obtain ⟨hc2, K, hK0, hKle', hbd, hhold⟩ := normalLiftE_c2_and_holder hc₁ hc₂ hU₁
    hU₂ hθ0 hB₀ hB₁ hB₂ hg hg0 hg1 hg2
  have hKle : K ≤ (2 * 2 ^ θ + ∑ _i : Fin d, c₁ + ∑ i : Fin d, c₂ i) * (B₁ + B₂) := by
    refine hKle'.trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  exact ⟨hc2, fun p ↦ (hbd p).trans hKle, fun p q ↦ (hhold p q).trans
    (mul_le_mul_of_nonneg_right hKle (Real.rpow_nonneg (norm_nonneg _) θ))⟩

end NormalLiftOperator

end ReactionDiffusionLib.ObliqueProblem.NormalLift

end
