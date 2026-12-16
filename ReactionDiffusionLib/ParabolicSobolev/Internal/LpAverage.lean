/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# `L¹` averages controlled by `L_p` norms

Hölder's inequality on a set of finite measure: `∫_s ‖g‖ ≤ |s|^{1 − 1/p} ‖g‖_{L_p(s)}`, the
step `⨍_Q |g| ≤ |Q|^{−1/p} ‖g‖_{L_p(Q)}` of the parabolic Morrey–Campanato argument
(N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Exercise 10.1.14).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {F : Type*} [NormedAddCommGroup F]

/-- Hölder on a set of finite measure: `∫_s ‖g‖ ≤ |s|^{1 − 1/p} ‖g‖_{L_p(s)}`, `1 ≤ p ≤ ∞`. -/
theorem setIntegral_norm_le_measureReal_rpow_mul_eLpNorm {s : Set X} (hμ : μ s ≠ ∞)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {g : X → F} (hg : MemLp g p (μ.restrict s)) :
    ∫ x in s, ‖g x‖ ∂μ ≤
      μ.real s ^ (1 - 1 / p.toReal) * (eLpNorm g p (μ.restrict s)).toReal := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := p) hp1 hg.aestronglyMeasurable
  rw [Measure.restrict_apply_univ] at h
  have hp0 : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ∞ with rfl | hpt
    · simp
    · have : 1 ≤ p.toReal := by
        rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp1
      rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have hfin : eLpNorm g p (μ.restrict s) * μ s ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ∞ :=
    ENNReal.mul_ne_top hg.eLpNorm_ne_top (by
      simp only [ENNReal.toReal_one, div_one]
      exact ENNReal.rpow_ne_top_of_nonneg hp0 hμ)
  rw [integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
  calc (eLpNorm g 1 (μ.restrict s)).toReal
      ≤ (eLpNorm g p (μ.restrict s) * μ s ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal :=
        ENNReal.toReal_mono hfin h
    _ = _ := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm]
        simp [measureReal_def]

end ReactionDiffusionLib.ParabolicSobolev

end
