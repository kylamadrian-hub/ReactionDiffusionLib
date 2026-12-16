/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.LineDeriv
public import ReactionDiffusionLib.Krylov.Internal.Ch02.FourierX
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Correlation of an `L_2` function with a continuous compactly supported kernel

Infrastructure for Krylov, GSM 96, Theorem 2.1.6 (p. 50) for `p = 2`. For `g ∈ L_2` and a
continuous compactly supported real `h`, the function
`corr μ g h y = ∫ g(w) h(w + y) dw`
is bounded and continuous, lies in `L_2` (`‖corr g h‖_{L_2} ≤ ‖h‖_{L_1} ‖g‖_{L_2}`, a case of
Young's inequality, proved by the Cauchy–Schwarz inequality and Tonelli's theorem), and is
differentiable along every line, the derivative falling on the kernel.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E]

/-- The correlation `corr μ g h y = ∫ g(w) h(w + y) dμ(w)`. -/
noncomputable def corr [NormedSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (g : E → ℂ)
    (h : E → ℝ) (y : E) : ℂ :=
  ∫ w, g w * (h (w + y) : ℂ) ∂μ

/-- A continuous compactly supported function is bounded and vanishes outside a ball. -/
theorem exists_bound_radius [ProperSpace E] {h : E → ℝ} (hh : Continuous h)
    (hs : HasCompactSupport h) :
    ∃ C R : ℝ, (∀ u, |h u| ≤ C) ∧ ∀ u, R < ‖u‖ → h u = 0 := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hh
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  refine ⟨C, R, fun u => by simpa [Real.norm_eq_abs] using hC u, fun u hu => ?_⟩
  by_contra hne
  have := hR (subset_tsupport _ hne)
  rw [mem_closedBall, dist_zero_right] at this
  linarith

/-- The pointwise domination used for continuity and differentiation of `corr`. -/
theorem norm_mul_shift_le {g : E → ℂ} {h : E → ℝ} {C R : ℝ} (hC : ∀ u, |h u| ≤ C)
    (hR : ∀ u, R < ‖u‖ → h u = 0) {c y : E} {δ : ℝ} (hy : ‖y - c‖ ≤ δ) (w : E) :
    ‖g w * (h (w + y) : ℂ)‖ ≤ C * (closedBall (-c) (R + δ)).indicator (fun w => ‖g w‖) w := by
  by_cases hw : w ∈ closedBall (-c) (R + δ)
  · rw [indicator_of_mem hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · rw [indicator_of_notMem hw, mul_zero]
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, not_le] at hw
    have h1 : R < ‖w + y‖ := by
      have : ‖w + c‖ ≤ ‖w + y‖ + ‖y - c‖ := by
        calc ‖w + c‖ = ‖(w + y) - (y - c)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      linarith
    simp [hR _ h1]

variable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E] {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ]

omit [NormedSpace ℝ E] in
theorem integrable_indicator_norm {g : E → ℂ} (hg : MemLp g 2 μ) (c : E) (r C : ℝ) :
    Integrable (fun w => C * (closedBall c r).indicator (fun w => ‖g w‖) w) μ := by
  have : IsFiniteMeasure (μ.restrict (closedBall c r)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hi : Integrable g (μ.restrict (closedBall c r)) := (hg.restrict _).integrable one_le_two
  exact ((integrable_indicator_iff measurableSet_closedBall).2 hi.norm).const_mul C

omit [NormedSpace ℝ E] [ProperSpace E] in
theorem memLp_shift {h : E → ℝ} (hh : Continuous h) (hs : HasCompactSupport h) (y : E)
    (p : ℝ≥0∞) : MemLp (fun w => (h (w + y) : ℂ)) p μ := by
  have hs' : HasCompactSupport (fun w => h (w + y)) := hs.comp_homeomorph (Homeomorph.addRight y)
  exact (Complex.continuous_ofReal.comp (hh.comp (continuous_id.add continuous_const)))
    |>.memLp_of_hasCompactSupport (hs'.comp_left Complex.ofReal_zero)

omit [NormedSpace ℝ E] [ProperSpace E] in
theorem integrable_corr {g : E → ℂ} (hg : MemLp g 2 μ) {h : E → ℝ} (hh : Continuous h)
    (hs : HasCompactSupport h) (y : E) : Integrable (fun w => g w * (h (w + y) : ℂ)) μ :=
  hg.integrable_mul (memLp_shift hh hs y 2)

omit [ProperSpace E] in
/-- `corr` is bounded: `|corr g h y| ≤ ‖g‖_{L_2} ‖h‖_{L_2}`. -/
theorem eNorm_corr_le [μ.IsAddRightInvariant] {g : E → ℂ} (hg : MemLp g 2 μ) {h : E → ℝ}
    (hh : Continuous h) (hs : HasCompactSupport h) (y : E) :
    ‖corr μ g h y‖ₑ ≤ eLpNorm g 2 μ * eLpNorm (fun w => (h w : ℂ)) 2 μ := by
  have hk := memLp_shift (μ := μ) hh hs 0 2
  simp only [add_zero] at hk
  calc ‖corr μ g h y‖ₑ ≤ ∫⁻ w, ‖g w * (h (w + y) : ℂ)‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (g • fun w => (h (w + y) : ℂ)) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm (hg.aestronglyMeasurable.smul
          (memLp_shift hh hs y 2).aestronglyMeasurable)]
        rfl
    _ ≤ eLpNorm g 2 μ * eLpNorm (fun w => (h (w + y) : ℂ)) 2 μ :=
        eLpNorm_smul_le_mul_eLpNorm hg.aestronglyMeasurable
          (memLp_shift hh hs y 2).aestronglyMeasurable
    _ = _ := by
        congr 1
        exact eLpNorm_comp_measurePreserving (f := fun w => w + y) hk.aestronglyMeasurable
          (measurePreserving_add_right μ y)

omit [ProperSpace E] in
theorem exists_bound_corr [μ.IsAddRightInvariant] {g : E → ℂ} (hg : MemLp g 2 μ) {h : E → ℝ}
    (hh : Continuous h) (hs : HasCompactSupport h) : ∃ C, ∀ y, ‖corr μ g h y‖ ≤ C := by
  have hk := memLp_shift (μ := μ) hh hs 0 2
  simp only [add_zero] at hk
  refine ⟨(eLpNorm g 2 μ * eLpNorm (fun w => (h w : ℂ)) 2 μ).toReal, fun y => ?_⟩
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_lt_top.ne hk.eLpNorm_lt_top.ne)
    (eNorm_corr_le hg hh hs y)

/-- `corr` is continuous. -/
theorem continuous_corr {g : E → ℂ} (hg : MemLp g 2 μ) {h : E → ℝ} (hh : Continuous h)
    (hs : HasCompactSupport h) : Continuous (corr μ g h) := by
  obtain ⟨C, R, hC, hR⟩ := exists_bound_radius hh hs
  refine continuous_iff_continuousAt.2 fun y0 => ?_
  refine continuousAt_of_dominated
    (Eventually.of_forall fun y => (integrable_corr hg hh hs y).aestronglyMeasurable)
    ?_ (integrable_indicator_norm hg (-y0) (R + 1) C) (Eventually.of_forall fun w => ?_)
  · filter_upwards [ball_mem_nhds y0 one_pos] with y hy
    exact Eventually.of_forall fun w =>
      norm_mul_shift_le hC hR (by rw [← dist_eq_norm]; exact (mem_ball.1 hy).le) w
  · exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (hh.comp (continuous_const.add continuous_id)))).continuousAt

/-- **Differentiation of `corr` along a line**: the derivative falls on the kernel. -/
theorem hasDerivAt_corr {g : E → ℂ} (hg : MemLp g 2 μ) {h h' : E → ℝ} (hh : Continuous h)
    (hs : HasCompactSupport h) (hh' : Continuous h') (hs' : HasCompactSupport h') {e : E}
    (hd : ∀ u, HasDerivAt (fun s : ℝ => h (u + s • e)) (h' u) 0) (y : E) (s0 : ℝ) :
    HasDerivAt (fun s : ℝ => corr μ g h (y + s • e)) (corr μ g h' (y + s0 • e)) s0 := by
  obtain ⟨C, R, hC, hR⟩ := exists_bound_radius hh' hs'
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := s0)
    (F := fun s w => g w * (h (w + (y + s • e)) : ℂ))
    (F' := fun s w => g w * (h' (w + (y + s • e)) : ℂ)) (ball_mem_nhds s0 one_pos)
    (Eventually.of_forall fun s => (integrable_corr hg hh hs _).aestronglyMeasurable)
    (integrable_corr hg hh hs _) (integrable_corr hg hh' hs' _).aestronglyMeasurable
    (bound := fun w => C * (closedBall (-(y + s0 • e)) (R + ‖e‖)).indicator (fun w => ‖g w‖) w)
    ?_ (integrable_indicator_norm hg _ _ C) ?_
  · exact key.2
  · refine Eventually.of_forall fun w s hs0 => norm_mul_shift_le hC hR ?_ w
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [← Real.dist_eq]; exact (mem_ball.1 hs0).le)
  · refine Eventually.of_forall fun w s _ => ?_
    have h1 : HasDerivAt (fun r : ℝ => (h ((w + (y + s • e)) + r • e) : ℂ))
        (h' (w + (y + s • e)) : ℂ) 0 := (hd _).ofReal_comp
    have h2 := hasDerivAt_line_of_shift (F := fun u => (h (w + u) : ℂ)) (z := y) (s := s)
      (by simpa only [add_assoc] using h1)
    exact h2.const_mul (g w)

section Young

variable [μ.IsAddRightInvariant] [μ.IsAddLeftInvariant] [SFinite μ]

theorem sq_rpow_half (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

omit [ProperSpace E] [IsFiniteMeasureOnCompacts μ] [μ.IsAddLeftInvariant] [SFinite μ] in
/-- The Cauchy–Schwarz step: `|corr g h y|² ≤ ‖h‖_{L_1} ∫ |g(w)|² |h(w + y)| dw`. -/
theorem eNorm_corr_sq_le {g : E → ℂ} (hg : Measurable g) {h : E → ℝ} (hh : Continuous h)
    (y : E) :
    ‖corr μ g h y‖ₑ ^ 2 ≤ (∫⁻ u, ‖(h u : ℂ)‖ₑ ∂μ) *
      ∫⁻ w, ‖g w‖ₑ ^ 2 * ‖(h (w + y) : ℂ)‖ₑ ∂μ := by
  set H : E → ℝ≥0∞ := fun u => ‖(h u : ℂ)‖ₑ
  have hH : Measurable H := (Complex.continuous_ofReal.comp hh).measurable.eNorm
  have hHy : Measurable fun w => H (w + y) := hH.comp (measurable_add_const y)
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun w => ‖g w‖ₑ * H (w + y) ^ (1 / 2 : ℝ)) (g := fun w => H (w + y) ^ (1 / 2 : ℝ))
    (hg.eNorm.mul (hHy.pow_const _)).aemeasurable (hHy.pow_const _).aemeasurable
  have e1 : ∀ w, ((fun w => ‖g w‖ₑ * H (w + y) ^ (1 / 2 : ℝ)) *
      fun w => H (w + y) ^ (1 / 2 : ℝ)) w = ‖g w‖ₑ * H (w + y) := by
    intro w
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← sq, sq_rpow_half]
  have e2 : ∀ w, (‖g w‖ₑ * H (w + y) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = ‖g w‖ₑ ^ 2 * H (w + y) := by
    intro w
    rw [ENNReal.rpow_two, mul_pow, sq_rpow_half]
  have e3 : ∀ w, (H (w + y) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = H (w + y) := by
    intro w
    rw [ENNReal.rpow_two, sq_rpow_half]
  simp_rw [e1, e2, e3] at hcs
  rw [lintegral_add_right_eq_self (μ := μ) H y] at hcs
  calc ‖corr μ g h y‖ₑ ^ 2 ≤ (∫⁻ w, ‖g w‖ₑ * H (w + y) ∂μ) ^ 2 := by
        gcongr
        refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
        simp_rw [eNorm_mul]
        rfl
    _ ≤ ((∫⁻ w, ‖g w‖ₑ ^ 2 * H (w + y) ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ u, H u ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, sq_rpow_half, sq_rpow_half, mul_comm]

omit [IsFiniteMeasureOnCompacts μ] in
/-- **Young's inequality** for `corr` (`L_2 × L_1 → L_2`), in squared form. -/
theorem lintegral_corr_sq_le {g : E → ℂ} (hg : Measurable g) {h : E → ℝ} (hh : Continuous h) :
    ∫⁻ y, ‖corr μ g h y‖ₑ ^ 2 ∂μ ≤
      (∫⁻ u, ‖(h u : ℂ)‖ₑ ∂μ) ^ 2 * ∫⁻ w, ‖g w‖ₑ ^ 2 ∂μ := by
  set H : E → ℝ≥0∞ := fun u => ‖(h u : ℂ)‖ₑ
  have hH : Measurable H := (Complex.continuous_ofReal.comp hh).measurable.eNorm
  have hm : Measurable (Function.uncurry fun y w => ‖g w‖ₑ ^ 2 * H (w + y)) :=
    (hg.eNorm.pow_const 2).comp measurable_snd |>.mul (hH.comp (measurable_snd.add measurable_fst))
  calc ∫⁻ y, ‖corr μ g h y‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ y, (∫⁻ u, H u ∂μ) * ∫⁻ w, ‖g w‖ₑ ^ 2 * H (w + y) ∂μ ∂μ :=
        lintegral_mono fun y => eNorm_corr_sq_le hg hh y
    _ = (∫⁻ u, H u ∂μ) * ∫⁻ w, ∫⁻ y, ‖g w‖ₑ ^ 2 * H (w + y) ∂μ ∂μ := by
        rw [lintegral_const_mul _ (f := fun y => ∫⁻ w, ‖g w‖ₑ ^ 2 * H (w + y) ∂μ)
          hm.lintegral_prod_right',
          lintegral_lintegral_swap hm.aemeasurable]
    _ = (∫⁻ u, H u ∂μ) * ∫⁻ w, ‖g w‖ₑ ^ 2 * ∫⁻ u, H u ∂μ ∂μ := by
        congr 1
        refine lintegral_congr fun w => ?_
        rw [lintegral_const_mul _ (f := fun y => H (w + y)) (hH.comp (measurable_const_add w)),
          lintegral_add_left_eq_self (μ := μ) H w]
    _ = _ := by
        rw [lintegral_mul_const _ (hg.eNorm.pow_const 2), sq]
        ring

/-- `corr g h ∈ L_2` for `g ∈ L_2` and `h` continuous with compact support. -/
theorem memLp_corr {g : E → ℂ} (hg : MemLp g 2 μ) {h : E → ℝ} (hh : Continuous h)
    (hs : HasCompactSupport h) : MemLp (corr μ g h) 2 μ := by
  set g' := hg.aestronglyMeasurable.mk g
  have hg' : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have heq : corr μ g h = corr μ g' h := by
    funext y
    exact integral_congr_ae (hg.aestronglyMeasurable.ae_eq_mk.mono fun w hw => by
      simp only; rw [hw])
  rw [memLp_iff, heq]
  have hcm : AEStronglyMeasurable (corr μ g' h) μ := by
    rw [← heq]; exact (continuous_corr hg hh hs).aestronglyMeasurable
  have hY := lintegral_corr_sq_le (μ := μ) hg'.measurable hh
  rw [← eLpNorm_two_sq hcm] at hY
  have hg2 : ∫⁻ w, ‖g' w‖ₑ ^ 2 ∂μ < ⊤ := by
    rw [← eLpNorm_two_sq hg'.aestronglyMeasurable,
      eLpNorm_congr_ae hg.aestronglyMeasurable.ae_eq_mk.symm]
    exact ENNReal.pow_lt_top hg.eLpNorm_lt_top
  have hh1 : ∫⁻ u, ‖(h u : ℂ)‖ₑ ∂μ < ⊤ :=
    ((Complex.continuous_ofReal.comp hh).integrable_of_hasCompactSupport
      (hs.comp_left Complex.ofReal_zero)).2
  have hlt := hY.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top hh1) hg2)
  by_contra hne
  rw [not_lt, top_le_iff] at hne
  simp [hne] at hlt

end Young

omit [ProperSpace E] in
/-- `corr` is additive in the kernel. -/
theorem corr_add {g : E → ℂ} (hg : MemLp g 2 μ) {h₁ h₂ : E → ℝ} (hh₁ : Continuous h₁)
    (hs₁ : HasCompactSupport h₁) (hh₂ : Continuous h₂) (hs₂ : HasCompactSupport h₂) (y : E) :
    corr μ g (h₁ + h₂) y = corr μ g h₁ y + corr μ g h₂ y := by
  unfold corr
  rw [← integral_add (integrable_corr hg hh₁ hs₁ y) (integrable_corr hg hh₂ hs₂ y)]
  congr 1
  funext w
  simp [mul_add]

omit [BorelSpace E] [ProperSpace E] [IsFiniteMeasureOnCompacts μ] in
theorem corr_smul (g : E → ℂ) (h : E → ℝ) (c : ℝ) (y : E) :
    corr μ g (c • h) y = c * corr μ g h y := by
  unfold corr
  rw [← integral_const_mul]
  congr 1
  funext w
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

end ReactionDiffusionLib.Krylov

end
