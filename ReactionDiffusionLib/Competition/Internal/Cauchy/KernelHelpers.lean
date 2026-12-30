/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.PicardClippedDuhamel
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.HeatKernelGradientPotential
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.HeatSemigroupRegularity
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.ShiftSolutionComPrinUniqueness

/-!
# Helper lemmas on the clip, the heat kernel and Duhamel terms

`exClip_nonneg`, `exClip_le`, `exClip_of_mem`, `exClip_continuous`, `exClip_lip`,
`exF_measurable`, `exF_abs_le`, `ex_conv_measurable`, `ex_conv_of_nonpos`, `ex_duh_of_nonpos`,
`ex_duh_measurable`, `ex_param_ii`, `ex_conv_integrable'`, `ex_M_nonneg`, `exLim_measurable`,
`eq_ii_sub`, `eq_K_continuous`, `eq_hk_jcont`, `eq_K_jcont`, `eq_hk_mul_sq_le`,
`eq_hk_le_inv_sqrt`, `eq_K_mul_sq_le`, `eq_K_le_inv`, `eq_hk_L1`, `shiftF_of_pos`,
`st_conv_hasDerivAt1`, `st_conv_sub_le`.
-/

@[expose] public section

open ReactionDiffusionLib.Cauchy ReactionDiffusionLib.Heat

namespace ReactionDiffusionLib.Competition.Internal.Cauchy

open Set Filter Topology MeasureTheory
open scoped ContDiff

lemma exClip_nonneg (R u : ℝ) : 0 ≤ clipTo R u := le_max_left _ _

lemma exClip_le {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : clipTo R u ≤ R :=
  max_le hR (min_le_right _ _)

lemma exClip_of_mem {R u : ℝ} (h0 : 0 ≤ u) (hR : u ≤ R) : clipTo R u = u := by
  unfold clipTo; rw [min_eq_left hR, max_eq_right h0]

lemma exClip_continuous (R : ℝ) : Continuous (clipTo R) := by
  unfold clipTo; fun_prop

lemma exClip_lip (R u v : ℝ) : |clipTo R u - clipTo R v| ≤ |u - v| := by
  unfold clipTo
  exact (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (by simp) (abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)))

lemma exF_measurable {g s : ℝ → ℝ} {u : ℝ × ℝ → ℝ} (R : ℝ) (hg : Measurable g)
    (hs : Measurable s) (hu : Measurable u) : Measurable (clippedReaction g s R u) := by
  have hc : Measurable (fun q => clipTo R (u q)) := (exClip_continuous R).measurable.comp hu
  have hgs : Measurable (fun q : ℝ × ℝ => g (q.2 - s q.1)) :=
    hg.comp (measurable_snd.sub (hs.comp measurable_fst))
  exact hc.mul (hgs.sub hc)

lemma exF_abs_le {g s : ℝ → ℝ} {R M : ℝ} (hR : 0 ≤ R) (hgM : ∀ x, |g x| ≤ M)
    (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : |clippedReaction g s R u q| ≤ R * (M + R) := by
  unfold clippedReaction
  have h0 := exClip_nonneg R (u q)
  have h1 := exClip_le hR (u q)
  have hg := abs_le.1 (hgM (q.2 - s q.1))
  rw [abs_mul, abs_of_nonneg h0]
  refine mul_le_mul h1 ?_ (abs_nonneg _) hR
  rw [abs_le]; constructor <;> linarith

lemma ex_conv_measurable {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (fun q : ℝ × ℝ => heatConv q.1 φ q.2) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => ReactionDiffusionLib.heatKernel p.1.1 (p.1.2 - p.2)
      * φ p.2) := by
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma ex_conv_of_nonpos {t : ℝ} (ht : t ≤ 0) (φ : ℝ → ℝ) (x : ℝ) : heatConv t φ x = 0 := by
  unfold heatConv; simp [heatKernel_of_nonpos ht]

lemma ex_duh_of_nonpos {t : ℝ} (ht : t ≤ 0) (F : ℝ × ℝ → ℝ) (x : ℝ) : duhamelTerm F t x = 0 := by
  unfold duhamelTerm
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro τ hτ
  rw [uIcc_of_ge ht] at hτ
  simp [heatKernel_of_nonpos (show t - τ ≤ 0 by linarith [hτ.1])]

lemma ex_duh_measurable {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    Measurable (fun q : ℝ × ℝ => duhamelTerm F q.1 q.2) := by
  set φ : (ℝ × ℝ) × ℝ → ℝ := fun p => ∫ z, ReactionDiffusionLib.heatKernel (p.1.1 - p.2) (p.1.2 -
      z) * F (p.2, z)
    with hφ
  have hφm : StronglyMeasurable φ := by
    have hm : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
        ReactionDiffusionLib.heatKernel (p.1.1.1 - p.1.2) (p.1.1.2 - p.2) * F (p.1.2, p.2)) := by
      fun_prop
    exact hm.stronglyMeasurable.integral_prod_right'
  set S : Set ((ℝ × ℝ) × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ p.1.1} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hψ : StronglyMeasurable (S.indicator φ) := hφm.indicator hSm
  have hm := hψ.integral_prod_right' (ν := (volume : Measure ℝ))
  have key : ∀ q : ℝ × ℝ, duhamelTerm F q.1 q.2 = ∫ τ, S.indicator φ (q, τ) := by
    intro q
    rcases le_or_gt q.1 0 with hq | hq
    · rw [ex_duh_of_nonpos hq]
      refine (integral_eq_zero_of_ae (Eventually.of_forall fun τ => ?_)).symm
      simp only [Pi.zero_apply]
      refine indicator_of_notMem (fun h => ?_) _
      exact absurd (h.1.trans_le h.2) (not_lt.2 hq)
    · unfold duhamelTerm
      rw [intervalIntegral.integral_of_le hq.le, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      simp only
      by_cases hτ : τ ∈ Ioc 0 q.1
      · rw [indicator_of_mem hτ, indicator_of_mem (show (q, τ) ∈ S from hτ)]
      · rw [indicator_of_notMem hτ, indicator_of_notMem (show (q, τ) ∉ S from hτ)]
  rw [show (fun q : ℝ × ℝ => duhamelTerm F q.1 q.2) = fun q => ∫ τ, S.indicator φ (q, τ) from
    funext key]
  exact hm.measurable

lemma ex_param_ii {H : ℝ × ℝ → ℝ} (hH : Measurable H) {C : ℝ} (hC : ∀ q, |H q| ≤ C)
    (t x a b : ℝ) :
    IntervalIntegrable (fun τ => ∫ z, ReactionDiffusionLib.heatKernel (t - τ) (x - z) * H (τ, z))
        volume a b :=
  intervalIntegrable_of_bdd_aestronglyMeasurable (stronglyMeasurable_heatConv_param hH t
      x).aestronglyMeasurable
    (fun _ => dh_conv_abs_le _ _ fun _ => hC _) a b

lemma ex_conv_integrable' {H : ℝ × ℝ → ℝ} (hH : Measurable H) {C : ℝ} (hC : ∀ q, |H q| ≤ C)
    (t x τ : ℝ) : Integrable (fun z => ReactionDiffusionLib.heatKernel t (x - z) * H (τ, z)) :=
  integrable_heatKernel_mul t x (hH.comp measurable_prodMk_left).aestronglyMeasurable fun _ => hC _

lemma ex_M_nonneg {g : ℝ → ℝ} {M : ℝ} (hgM : ∀ x, |g x| ≤ M) : 0 ≤ M :=
  (abs_nonneg _).trans (hgM 0)

lemma exLim_measurable {g s n₀ : ℝ → ℝ} {R M : ℝ} (hR : 0 ≤ R) (hgM : ∀ x, |g x| ≤ M)
    (hg : Measurable g) (hs : Measurable s) (hn₀ : Measurable n₀) :
    Measurable (picardLim g s n₀ R) :=
  measurable_of_tendsto_metrizable (measurable_picardIter R hg hs hn₀)
    (tendsto_pi_nhds.2 (tendsto_picardIter hR hgM hg hs hn₀))

lemma eq_ii_sub {f : ℝ → ℝ} {a b c d : ℝ} (hf : IntervalIntegrable f volume a b) (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b) : IntervalIntegrable f volume c d :=
  hf.mono_set (by
    rw [uIcc_of_le hcd, uIcc_of_le (hac.trans (hcd.trans hdb))]
    exact Icc_subset_Icc hac hdb)

lemma eq_K_continuous {s : ℝ} : Continuous (eqK s) := by
  unfold eqK ReactionDiffusionLib.heatKernel; fun_prop

lemma eq_hk_jcont : ContinuousOn (fun p : ℝ × ℝ => ReactionDiffusionLib.heatKernel p.1 p.2) (Ioi 0
    ×ˢ univ) := by
  intro p hp
  have hp1 : 0 < p.1 := hp.1
  apply ContinuousAt.continuousWithinAt
  unfold ReactionDiffusionLib.heatKernel
  have h1 : ContinuousAt (fun q : ℝ × ℝ => -q.2 ^ 2 / (4 * q.1)) p :=
    by fun_prop (disch := exact (mul_pos (by norm_num) hp1).ne')
  exact (Real.continuous_exp.continuousAt.comp h1).div
    (Real.continuous_sqrt.comp (by fun_prop)).continuousAt
    (Real.sqrt_pos.2 (by positivity)).ne'

lemma eq_K_jcont : ContinuousOn (fun p : ℝ × ℝ => eqK p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro p hp
  have hp1 : 0 < p.1 := hp.1
  apply ContinuousAt.continuousWithinAt
  unfold eqK
  have h1 : ContinuousAt (fun q : ℝ × ℝ => q.2 / (2 * q.1)) p :=
    by fun_prop (disch := exact (mul_pos (by norm_num) hp1).ne')
  exact h1.neg.mul ((eq_hk_jcont p hp).continuousAt
    (prod_mem_nhds (Ioi_mem_nhds hp1) univ_mem))

/-- `G(s, w) w² ≤ 4√s`. -/
lemma eq_hk_mul_sq_le {s : ℝ} (hs : 0 < s) (w : ℝ) :
    ReactionDiffusionLib.heatKernel s w * w ^ 2 ≤ 4 * Real.sqrt s := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h4 : Real.sqrt s ≤ Real.sqrt (4 * Real.pi * s) :=
    Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  set x := w ^ 2 / (4 * s) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxe : x * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp x]
  have hw2 : w ^ 2 = 4 * s * x := by rw [hx]; field_simp
  unfold ReactionDiffusionLib.heatKernel
  rw [show -w ^ 2 / (4 * s) = -x by rw [hx]; ring, div_mul_eq_mul_div, hw2,
    div_le_iff₀ (by positivity)]
  have hs2 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
  calc Real.exp (-x) * (4 * s * x) = 4 * s * (x * Real.exp (-x)) := by ring
    _ ≤ 4 * s * 1 := by gcongr
    _ = 4 * Real.sqrt s * Real.sqrt s := by rw [mul_one, mul_assoc 4 (Real.sqrt s), hs2]
    _ ≤ 4 * Real.sqrt s * Real.sqrt (4 * Real.pi * s) := by gcongr

lemma eq_hk_le_inv_sqrt {s : ℝ} (hs : 0 < s) (w : ℝ) :
    ReactionDiffusionLib.heatKernel s w ≤ 1 / Real.sqrt s := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h4 : Real.sqrt s ≤ Real.sqrt (4 * Real.pi * s) :=
    Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  unfold ReactionDiffusionLib.heatKernel
  have he : Real.exp (-w ^ 2 / (4 * s)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have : 0 ≤ w ^ 2 / (4 * s) := by positivity
    rw [neg_div]; linarith
  calc Real.exp (-w ^ 2 / (4 * s)) / Real.sqrt (4 * Real.pi * s)
      ≤ 1 / Real.sqrt (4 * Real.pi * s) := by gcongr
    _ ≤ 1 / Real.sqrt s := by gcongr

/-- `|∂G(s, w)| w² ≤ 16`. -/
lemma eq_K_mul_sq_le {s : ℝ} (hs : 0 < s) (w : ℝ) : |eqK s w| * w ^ 2 ≤ 16 := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h1 := abs_heatKernelDeriv_le hs w
  have h2 := eq_hk_mul_sq_le (show 0 < 2 * s by positivity) w
  have h3 : Real.sqrt (2 * s) ≤ 2 * Real.sqrt s := by
    rw [Real.sqrt_mul (by norm_num)]
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
    exact mul_le_mul_of_nonneg_right this hss.le
  calc |eqK s w| * w ^ 2 ≤ 2 / Real.sqrt s * ReactionDiffusionLib.heatKernel (2 * s) w * w ^ 2 :=
      by gcongr
    _ = 2 / Real.sqrt s * (ReactionDiffusionLib.heatKernel (2 * s) w * w ^ 2) := by ring
    _ ≤ 2 / Real.sqrt s * (4 * (2 * Real.sqrt s)) := by
        exact mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))) (by positivity)
    _ = 16 := by field_simp; ring

lemma eq_K_le_inv {s : ℝ} (hs : 0 < s) (w : ℝ) : |eqK s w| ≤ 2 / s := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h1 := abs_heatKernelDeriv_le hs w
  have h2 := eq_hk_le_inv_sqrt (show 0 < 2 * s by positivity) w
  have h3 : Real.sqrt s ≤ Real.sqrt (2 * s) := Real.sqrt_le_sqrt (by linarith)
  have hs2 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
  calc |eqK s w| ≤ 2 / Real.sqrt s * ReactionDiffusionLib.heatKernel (2 * s) w := h1
    _ ≤ 2 / Real.sqrt s * (1 / Real.sqrt (2 * s)) := by gcongr
    _ ≤ 2 / Real.sqrt s * (1 / Real.sqrt s) := by gcongr
    _ = 2 / s := by rw [div_mul_div_comm, mul_one, hs2]

lemma eq_hk_L1 {s Θ : ℝ} (hs : 0 < s) (hsΘ : s ≤ Θ) (w : ℝ) :
    Integrable (fun ξ => ReactionDiffusionLib.heatKernel s (w - ξ)) ∧
      ∫ ξ, |ReactionDiffusionLib.heatKernel s (w - ξ)| ≤ Real.sqrt Θ / Real.sqrt s := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hi : Integrable (fun ξ => ReactionDiffusionLib.heatKernel s (w - ξ)) := by
    simpa using integrable_heatKernel_sub_sub hs w 0
  refine ⟨hi, ?_⟩
  have : ∫ ξ, |ReactionDiffusionLib.heatKernel s (w - ξ)| = 1 := by
    rw [← integral_heatKernel_sub_sub hs w 0]
    congr 1; funext ξ; rw [abs_of_nonneg (heatKernel_nonneg _ _), sub_zero]
  rw [this, le_div_iff₀ hss, one_mul]
  exact Real.sqrt_le_sqrt hsΘ

theorem shiftF_of_pos {g s : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {t : ℝ} (ht : 0 < t) (z : ℝ) :
    shiftF g s n (t, z) = n (t, z) * (g (z - s t) - n (t, z)) := by
  unfold shiftF
  rw [posTime_indicator_of_pos ht, Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]

/-- `G_ε ⋆ w` has derivative `∫ eqK(ε, x − z) w(z) dz`. -/
lemma st_conv_hasDerivAt1 {ε M : ℝ} (hε : 0 < ε) {w : ℝ → ℝ} (hw : Measurable w)
    (hM : ∀ y, |w y| ≤ M) (x : ℝ) :
    HasDerivAt (heatConv ε w) (∫ z, eqK ε (x - z) * w z) x := by
  have h := hasDerivAt_heatConv_drift (c := 0) hε hw.aestronglyMeasurable hM x
  simp only [sub_zero] at h
  exact h

/-- `|G_ε ⋆ f − f| ≤ 13 C √ε` for a `C`-Lipschitz function `f`. -/
lemma st_conv_sub_le {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hint : ∀ x, Integrable (fun y => ReactionDiffusionLib.heatKernel ε (x - y) * f y))
    (hlip : ∀ x y, |f x - f y| ≤ C * |x - y|) (x : ℝ) :
    |heatConv ε f x - f x| ≤ 13 * C * Real.sqrt ε := by
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = Real.sqrt ε := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact Real.sqrt_pos.2 hε
  have hδ2 : δ * δ = ε := by rw [hδdef]; exact Real.mul_self_sqrt hε.le
  rw [← hδdef]
  have hGi := integrable_heatKernel_sub hε x
  have hG1 := integral_heatKernel_sub hε x
  obtain ⟨hS1, hS2⟩ := tl_hk_sq_moment hε x
  have hdec : heatConv ε f x - f x = ∫ y, ReactionDiffusionLib.heatKernel ε (x - y) * (f y - f x)
      := by
    have e : (fun y => ReactionDiffusionLib.heatKernel ε (x - y) * (f y - f x)) =
        fun y => ReactionDiffusionLib.heatKernel ε (x - y) * f y - f x *
            ReactionDiffusionLib.heatKernel ε (x - y) := by
      funext y; ring
    rw [e, integral_sub (hint x) (hGi.const_mul _), integral_const_mul, hG1, mul_one]
    rfl
  rw [hdec]
  have hb1 : Integrable (fun y => C / δ * (ReactionDiffusionLib.heatKernel ε (x - y) * (y - x) ^
      2)) :=
    hS1.const_mul _
  have hb2 : Integrable (fun y => C * δ * ReactionDiffusionLib.heatKernel ε (x - y)) :=
      hGi.const_mul _
  have hb : Integrable (fun y => C / δ * (ReactionDiffusionLib.heatKernel ε (x - y) * (y - x) ^ 2) +
      C * δ * ReactionDiffusionLib.heatKernel ε (x - y)) := hb1.add hb2
  have hle := norm_integral_le_of_norm_le hb
    (f := fun y => ReactionDiffusionLib.heatKernel ε (x - y) * (f y - f x)) (Eventually.of_forall
        fun y => by
      have hG := heatKernel_nonneg ε (x - y)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG]
      have h1 := hlip y x
      have h2 : |y - x| ≤ (y - x) ^ 2 / δ + δ := by
        rw [← sub_nonneg]
        have e : (y - x) ^ 2 / δ + δ - |y - x| = ((|y - x| - δ) ^ 2 + δ * |y - x|) / δ := by
          field_simp
          rw [← sq_abs (y - x)]; ring
        rw [e]
        have := abs_nonneg (y - x)
        positivity
      change ReactionDiffusionLib.heatKernel ε (x - y) * |f y - f x| ≤
        C / δ * (ReactionDiffusionLib.heatKernel ε (x - y) * (y - x) ^ 2) + C * δ *
            ReactionDiffusionLib.heatKernel ε (x - y)
      calc ReactionDiffusionLib.heatKernel ε (x - y) * |f y - f x|
          ≤ ReactionDiffusionLib.heatKernel ε (x - y) * (C * ((y - x) ^ 2 / δ + δ)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hC)) hG
        _ = C / δ * (ReactionDiffusionLib.heatKernel ε (x - y) * (y - x) ^ 2) + C * δ *
            ReactionDiffusionLib.heatKernel ε (x - y) := by
            ring)
  rw [Real.norm_eq_abs] at hle
  refine hle.trans ?_
  rw [integral_add hb1 hb2, integral_const_mul, integral_const_mul, hG1, mul_one]
  have h3 : C / δ * ∫ y, ReactionDiffusionLib.heatKernel ε (x - y) * (y - x) ^ 2 ≤ C / δ * (12 * ε)
      :=
    mul_le_mul_of_nonneg_left hS2 (by positivity)
  have h4 : C / δ * (12 * ε) = 12 * C * δ := by
    rw [← hδ2]; field_simp
  linarith

end ReactionDiffusionLib.Competition.Internal.Cauchy
