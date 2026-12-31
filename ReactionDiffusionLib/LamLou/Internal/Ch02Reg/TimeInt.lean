/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Time integrals over `[0, 1]` depending on a space parameter (internal)

For `f : ℝᴺ × ℝ → ℝ`:

* `continuousOn_timeInt`: `x ↦ ∫_0^1 f(x, t) dt` is continuous on a compact `s` if `f` is
  continuous on `s × [0, 1]`;
* `hasLineDerivAt_timeInt`: differentiation under the integral sign in a spatial direction;
* `memLp_timeAvg`: `‖∫ W(·, t) dν(t)‖_{L^q(μ)} < ∞` if `W ∈ L^q(μ ⊗ ν)`, `ν` a probability
  measure (Jensen);
* `sq_intervalIntegral_le`: `(∫_0^1 V)² ≤ ∫_0^1 V²` (Cauchy–Schwarz).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Interval

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Continuity of time integrals. -/
theorem continuousOn_timeInt {s : Set E} (hs : IsCompact s) {f : E × ℝ → ℝ}
    (hf : ContinuousOn f (s ×ˢ Icc 0 1)) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) s := by
  obtain ⟨M, hM⟩ := (hs.prod isCompact_Icc).exists_bound_of_continuousOn hf
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine continuousOn_of_dominated (bound := fun _ => M) (fun x hx => ?_)
    (fun x hx => ?_) (integrable_const _) ?_
  · exact ((hf.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hx, ht⟩).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      hM (x, t) ⟨hx, Ioc_subset_Icc_self ht⟩
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      hf.comp (continuousOn_id.prodMk continuousOn_const) fun y hy =>
        ⟨hy, Ioc_subset_Icc_self ht⟩

/-- **Differentiation under the integral sign** in a spatial direction. -/
theorem hasLineDerivAt_timeInt {Ω : Set E} (hΩo : IsOpen Ω) {f f' : E × ℝ → ℝ} {v : E}
    (hfc : ContinuousOn f (Ω ×ˢ Icc 0 1)) (hf'c : ContinuousOn f' (Ω ×ˢ Icc 0 1))
    (hd : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 1,
      HasLineDerivAt ℝ (fun y => f (y, X.2)) (f' X) X.1 v)
    {x : E} (hx : x ∈ Ω) :
    HasLineDerivAt ℝ (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) (∫ t in (0 : ℝ)..1, f' (x, t))
      x v := by
  obtain ⟨r0, hr0, hr0Ω⟩ := Metric.isOpen_iff.1 hΩo x hx
  set ρ := r0 / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρΩ : closedBall x ρ ⊆ Ω :=
    (closedBall_subset_ball (by rw [hρdef]; linarith)).trans hr0Ω
  have hK : IsCompact (closedBall x ρ ×ˢ Icc (0 : ℝ) 1) := (isCompact_closedBall _ _).prod
    isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hf'c.mono (prod_mono hρΩ subset_rfl))
  set ε := ρ / (‖v‖ + 1) with hε
  have hεpos : 0 < ε := by positivity
  have hmem : ∀ s ∈ ball (0 : ℝ) ε, x + s • v ∈ closedBall x ρ := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    rw [mem_ball, dist_zero_right] at hs
    calc ‖s‖ * ‖v‖ ≤ ε * (‖v‖ + 1) := by
          apply mul_le_mul hs.le (by linarith) (norm_nonneg _) hεpos.le
      _ = ρ := by rw [hε]; field_simp
  have hcont : ∀ s ∈ ball (0 : ℝ) ε, ContinuousOn (fun t => f (x + s • v, t)) (Icc 0 1) :=
    fun s hs => hfc.comp (continuousOn_const.prodMk continuousOn_id) fun t ht =>
      ⟨hρΩ (hmem s hs), ht⟩
  have hmeas : ∀ s ∈ ball (0 : ℝ) ε, AEStronglyMeasurable (fun t => f (x + s • v, t))
      (volume.restrict (Ι (0 : ℝ) 1)) := fun s hs => by
    rw [uIoc_of_le zero_le_one]
    exact ((hcont s hs).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h0 : (0 : ℝ) ∈ ball (0 : ℝ) ε := mem_ball_self hεpos
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => f (x + s • v, t)) (F' := fun s t => f' (x + s • v, t)) (x₀ := 0)
    (bound := fun _ => M) (a := 0) (b := 1) (μ := volume) (ball_mem_nhds 0 hεpos)
    (eventually_of_mem (ball_mem_nhds 0 hεpos) hmeas)
    ((hcont 0 h0).intervalIntegrable_of_Icc zero_le_one)
    (by
      rw [uIoc_of_le zero_le_one]
      exact ((hf'c.comp (continuousOn_const.prodMk continuousOn_id) fun t ht =>
        ⟨hρΩ (hmem 0 h0), ht⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc)
    (ae_of_all _ fun t ht s hs => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hM (x + s • v, t) ⟨hmem s hs, Ioc_subset_Icc_self ht⟩)
    intervalIntegrable_const
    (ae_of_all _ fun t ht s hs => by
      rw [uIoc_of_le zero_le_one] at ht
      have h1 := hd (x + s • v, t) ⟨hρΩ (hmem s hs), Ioc_subset_Icc_self ht⟩
      unfold HasLineDerivAt at h1
      have h1' : HasDerivAt (fun r => f (x + s • v + r • v, t)) (f' (x + s • v, t)) (s - s) := by
        rw [sub_self]; exact h1
      have h2 := HasDerivAt.comp_sub_const s s h1'
      convert h2 using 2 with r
      congr 2
      rw [sub_smul]
      abel)
  simpa [HasLineDerivAt] using key.2

/-- **Jensen in time.** -/
theorem memLp_timeAvg {μ : Measure E} [SFinite μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {W : E × ℝ → ℝ} {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ∞) (hW : MemLp W q (μ.prod ν)) :
    MemLp (fun x => ∫ t, W (x, t) ∂ν) q μ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hmeas : AEStronglyMeasurable (fun x => ∫ t, W (x, t) ∂ν) μ :=
    hW.aestronglyMeasurable.integral_prod_right'
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hq hmeas]
  set r := q.toReal
  have hr : 0 < r := ENNReal.toReal_pos hq0 hq
  have hW' := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hq hW.aestronglyMeasurable).1 hW
  rw [lintegral_prod _ (hW.aestronglyMeasurable.eNorm.pow_const r)] at hW'
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hW'
  filter_upwards [hW.aestronglyMeasurable.prodMk_left] with x hx
  have h1 : ‖∫ t, W (x, t) ∂ν‖ₑ ≤ eLpNorm (fun t => W (x, t)) q ν :=
    (eNorm_integral_le_lintegral_eNorm _).trans (by
      rw [← eLpNorm_one_eq_lintegral_eNorm hx]
      exact eLpNorm_le_eLpNorm_of_exponent_le hq1)
  have h2 : eLpNorm (fun t => W (x, t)) q ν ^ r = ∫⁻ t, ‖W (x, t)‖ₑ ^ r ∂ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hx, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]
  rw [← h2]
  exact ENNReal.rpow_le_rpow h1 hr.le

/-- **Cauchy–Schwarz on `[0, 1]`.** -/
theorem sq_intervalIntegral_le {V : ℝ → ℝ} (hV : IntervalIntegrable V volume 0 1)
    (hV2 : IntervalIntegrable (fun t => V t ^ 2) volume 0 1) :
    (∫ t in (0 : ℝ)..1, V t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, V t ^ 2 := by
  set m := ∫ t in (0 : ℝ)..1, V t
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..1, (V t - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have e : (fun t => (V t - m) ^ 2) = fun t => V t ^ 2 - 2 * m * V t + m ^ 2 := by
    funext t; ring
  rw [e, intervalIntegral.integral_add (hV2.sub (hV.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hV2 (hV.const_mul _), intervalIntegral.integral_const_mul]
    at h0
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h0
  nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
