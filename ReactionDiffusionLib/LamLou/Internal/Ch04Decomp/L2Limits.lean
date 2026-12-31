/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# From `L²` convergence to convergence of integrals

Two elementary consequences of `‖f_i‖_{L²(μ)} → 0`, used for the initial traces of
Lam–Lou, Theorem 4.2.2(2):

* `tendsto_integral_sq_of_eLpNorm`: `∫ f_i² dμ → 0`;
* `tendsto_integral_abs_of_eLpNorm`: `∫ |f_i| dμ → 0` if `μ` is finite.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Decomp

open MeasureTheory Filter Topology

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}

/-- `∫ f² dμ = (‖f‖_{L²(μ)}²).toReal` (both sides are `0` if `f ∉ L²`). -/
theorem integral_sq_eq_toReal_eLpNorm {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫ x, f x ^ 2 ∂μ = (eLpNorm f 2 μ ^ (2 : ℝ)).toReal := by
  have h2 : ((2 : NNReal) : ENNReal) = 2 := rfl
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) two_ne_zero hf
  rw [h2, NNReal.coe_ofNat] at h
  rw [h, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (f x))
    (hf.pow 2)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    Real.rpow_two, sq_abs]

/-- `‖f_i‖_{L²(μ)} → 0` implies `∫ f_i² dμ → 0`. -/
theorem tendsto_integral_sq_of_eLpNorm {f : ι → α → ℝ}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (h : Tendsto (fun i => eLpNorm (f i) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, f i x ^ 2 ∂μ) l (𝓝 0) := by
  have h1 : Tendsto (fun i => (eLpNorm (f i) 2 μ ^ (2 : ℝ)).toReal) l (𝓝 0) := by
    have hc : Tendsto (fun z : ENNReal => (z ^ (2 : ℝ)).toReal) (𝓝 0) (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := 2)).tendsto 0)
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
      have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
      rw [ENNReal.toReal_zero] at h3
      exact h3
    exact hc.comp h
  refine h1.congr' ?_
  filter_upwards [hf] with i hi
  exact (integral_sq_eq_toReal_eLpNorm hi).symm

/-- `‖f_i‖_{L²(μ)} → 0` implies `∫ |f_i| dμ → 0` for a finite measure `μ`. -/
theorem tendsto_integral_abs_of_eLpNorm [IsFiniteMeasure μ] {f : ι → α → ℝ}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (h : Tendsto (fun i => eLpNorm (f i) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, |f i x| ∂μ) l (𝓝 0) := by
  set b : ENNReal := μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal)
  have hb : b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)
  have h1 : Tendsto (fun i => eLpNorm (f i) 1 μ) l (𝓝 0) := by
    have hm : Tendsto (fun i => eLpNorm (f i) 2 μ * b) l (𝓝 (0 * b)) :=
      ENNReal.Tendsto.mul_const h (Or.inr hb)
    rw [zero_mul] at hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hf] with i hi
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hi
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  refine h2.congr' ?_
  filter_upwards [hf] with i hi
  simp only [Function.comp_apply]
  rw [eLpNorm_one_eq_lintegral_eNorm hi, ← integral_norm_eq_lintegral_eNorm hi]
  simp only [Real.norm_eq_abs]

end ReactionDiffusionLib.LamLou.Internal.Ch04Decomp

end
