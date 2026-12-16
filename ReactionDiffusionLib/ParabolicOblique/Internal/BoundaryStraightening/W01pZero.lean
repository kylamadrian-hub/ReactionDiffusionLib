/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.IsW01pZero
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# `W̊^{0,1}_p(Q)`: two tools

For the definition `ReactionDiffusionLib.ParabolicOblique.IsW01pZero`:
* `isW01pZero_of_approx`: it suffices to approximate within `1/n` for every `n`;
* `tendsto_eLpNorm_mul_of_tendsto_zero`: dominated convergence in `L_p`, `p < ∞`: if
  `|c_n| ≤ 1` and `c_n → 0` a.e., then `‖c_n f‖_p → 0`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-- Approximation within `1/n` for every `n` gives `W̊^{0,1}_p(Q)`. -/
theorem isW01pZero_of_approx {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict Q)) (hhx : ∀ i, MemLp (hx i) p (volume.restrict Q))
    (happrox : ∀ n : ℕ, ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      HasCompactSupport ψ ∧ tsupport ψ ⊆ Q ∧
      eLpNorm (ψ - h) p (volume.restrict Q) ≤ (n : ℝ≥0∞)⁻¹ ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ ψ z (0, Pi.single i 1) - hx i z) p
        (volume.restrict Q) ≤ (n : ℝ≥0∞)⁻¹) :
    IsW01pZero p Q h := by
  choose ψ hψs hψc hψQ hψ0 hψ1 using happrox
  refine ⟨hh, hx, ψ, hhx, fun n => ⟨hψs n, hψc n, hψQ n⟩, ?_, fun i => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun n => bot_le) hψ0
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun n => bot_le) (fun n => hψ1 n i)

/-- Dominated convergence in `L_p` (`0 < p < ∞`): if `|c_n| ≤ 1` and `c_n → 0` a.e., then
`‖c_n f‖_p → 0`. -/
theorem tendsto_eLpNorm_mul_of_tendsto_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : α → ℂ} (hf : MemLp f p μ) {c : ℕ → α → ℝ}
    (hc : ∀ n, AEStronglyMeasurable (c n) μ) (hc1 : ∀ n a, |c n a| ≤ 1)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => c n a) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun a => (c n a : ℂ) * f a) p μ) atTop (𝓝 0) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hmeas : ∀ n, AEStronglyMeasurable (fun a => (c n a : ℂ) * f a) μ := fun n =>
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (hc n)).mul hf.aestronglyMeasurable
  have heq : ∀ n, eLpNorm (fun a => (c n a : ℂ) * f a) p μ =
      (∫⁻ a, ‖(c n a : ℂ) * f a‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := fun n =>
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hmeas n)
  simp_rw [heq]
  have hlint : Tendsto (fun n => ∫⁻ a, ‖(c n a : ℂ) * f a‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun n a => ‖(c n a : ℂ) * f a‖ₑ ^ p.toReal) (f := fun _ => 0)
      (fun a => ‖f a‖ₑ ^ p.toReal) (fun n => ((hmeas n).eNorm).pow_const _)
      (fun n => ae_of_all _ fun a => ?_)
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp hf.eLpNorm_lt_top).ne ?_
    · simpa using h
    · refine ENNReal.rpow_le_rpow ?_ hpr.le
      rw [eNorm_mul]
      refine mul_le_of_le_one_left zero_le ?_
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_one.2 (hc1 n a)
    · filter_upwards [hlim] with a ha
      have h1 : Tendsto (fun n => (c n a : ℂ) * f a) atTop (𝓝 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp ha).mul_const (f a)
      have h1' := h1.eNorm
      rw [eNorm_zero] at h1'
      have h2 := (ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0 |>.comp h1'
      rw [ENNReal.zero_rpow_of_pos hpr] at h2
      exact h2
  have h3 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp hlint
  rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p.toReal)] at h3
  exact h3

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
