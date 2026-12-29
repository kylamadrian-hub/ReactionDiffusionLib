/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod

/-!
# A segment estimate for smooth functions vanishing at the end of a segment

Ingredient of the boundary trace of `W̊^1_q(Ω)` functions (used for the pointwise boundary
condition of strong solutions, Lam–Lou p. 15). If `φ ∈ C¹(ℝᴺ)` vanishes at `y − L ν`
(`‖ν‖ ≤ 1`), then `|φ(y)| ≤ ∫₀ᴸ Σᵢ |∂ᵢφ(y + (s − L)ν)| ds` (fundamental theorem of calculus),
and integrating over the starting points `y ∈ S` (Tonelli and translation invariance):
`∫_S |φ| ≤ L Σᵢ ∫_B |∂ᵢφ|` whenever the segments stay in `B`.

## Main statements

* `enorm_le_lintegral_of_vanish`
* `lintegral_enorm_le_of_vanish`
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {n : ℕ}

/-- `‖A ν‖ ≤ Σᵢ ‖A eᵢ‖` for `‖ν‖ ≤ 1`. -/
theorem enorm_apply_le_sum_of_norm_le_one (A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ ≤ 1) :
    ‖A ν‖ₑ ≤ ∑ i, ‖A (EuclideanSpace.single i 1)‖ₑ := by
  have hsum : ν = ∑ i, ν i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr ν]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  rw [hsum, map_sum]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, eNorm_smul]
  refine mul_le_of_le_one_left bot_le ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one]
  calc |ν i| = ‖ν i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖ν‖ := PiLp.norm_apply_le ν i
    _ ≤ 1 := hν

/-- **FTC along a segment.** If `φ ∈ C¹` vanishes at `y − L ν`, `L ≥ 0`, `‖ν‖ ≤ 1`, then
`|φ(y)| ≤ ∫_{(0, L]} Σᵢ |∂ᵢφ(y + (s − L)ν)| ds`. -/
theorem enorm_le_lintegral_of_vanish {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ 1 φ)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (y : EuclideanSpace ℝ (Fin n)) (h0 : φ (y + (-L) • ν) = 0) :
    ‖φ y‖ₑ ≤ ∫⁻ s in Ioc 0 L,
      ∑ i, ‖fderiv ℝ φ (y + (s - L) • ν) (EuclideanSpace.single i 1)‖ₑ := by
  set g' : ℝ → ℂ := fun s => fderiv ℝ φ (y + (s - L) • ν) ν with hg'
  have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ => y + (t - L) • ν) ν s := fun s => by
    simpa using (((hasDerivAt_id s).sub_const L).smul_const ν).const_add y
  have hder : ∀ s : ℝ, HasDerivAt (fun t : ℝ => φ (y + (t - L) • ν)) (g' s) s := fun s =>
    ((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s (hline s)
  have hcont : Continuous g' :=
    ((hφ.continuous_fderiv one_ne_zero).comp
      (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))).clm_apply
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
    (hcont.intervalIntegrable 0 L)
  simp only [sub_self, zero_smul, add_zero, zero_sub] at hftc
  rw [h0, sub_zero, intervalIntegral.integral_of_le hL] at hftc
  rw [← hftc]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s => ?_)
  exact enorm_apply_le_sum_of_norm_le_one _ hν

/-- **Integrated segment estimate.** If `φ ∈ C¹` vanishes at `y − Lν` for every `y ∈ S` and the
segments `y + (s − L)ν`, `0 < s ≤ L`, stay in the measurable set `B`, then
`∫_S |φ| ≤ L Σᵢ ∫_B |∂ᵢφ|`. -/
theorem lintegral_enorm_le_of_vanish {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ 1 φ)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    {S B : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) (hB : MeasurableSet B)
    (h0 : ∀ y ∈ S, φ (y + (-L) • ν) = 0)
    (hSB : ∀ y ∈ S, ∀ s ∈ Ioc 0 L, y + (s - L) • ν ∈ B) :
    ∫⁻ y in S, ‖φ y‖ₑ ≤
      ENNReal.ofReal L * ∑ i, ∫⁻ z in B, ‖fderiv ℝ φ z (EuclideanSpace.single i 1)‖ₑ := by
  set F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun z => ∑ i, ‖fderiv ℝ φ z (EuclideanSpace.single i 1)‖ₑ with hF
  have hFi : ∀ i, Measurable fun z => ‖fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))‖ₑ :=
    fun i => (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).eNorm).measurable
  have hFm : Measurable F := Finset.measurable_sum _ fun i _ => hFi i
  have hmap : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.1 + (p.2 - L) • ν :=
    continuous_fst.add ((continuous_snd.sub continuous_const).smul continuous_const)
  calc ∫⁻ y in S, ‖φ y‖ₑ
      ≤ ∫⁻ y in S, ∫⁻ s in Ioc 0 L, B.indicator F (y + (s - L) • ν) := by
        refine setLIntegral_mono' hS fun y hy => ?_
        refine (enorm_le_lintegral_of_vanish hφ hν hL y (h0 y hy)).trans
          (setLIntegral_mono' measurableSet_Ioc fun s hs => ?_)
        rw [indicator_of_mem (hSB y hy s hs)]
    _ ≤ ∫⁻ y, ∫⁻ s in Ioc 0 L, B.indicator F (y + (s - L) • ν) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ s in Ioc 0 L, ∫⁻ y, B.indicator F (y + (s - L) • ν) :=
        lintegral_lintegral_swap (((hFm.indicator hB).comp hmap.measurable).aemeasurable)
    _ = ∫⁻ s in Ioc 0 L, ∫⁻ z, B.indicator F z := by
        congr 1; funext s; exact lintegral_add_right_eq_self (B.indicator F) ((s - L) • ν)
    _ = ENNReal.ofReal L * ∫⁻ z in B, F z := by
        rw [setLIntegral_const, lintegral_indicator hB, Real.volume_Ioc, sub_zero, mul_comm]
    _ = ENNReal.ofReal L * ∑ i, ∫⁻ z in B, ‖fderiv ℝ φ z (EuclideanSpace.single i 1)‖ₑ := by
        rw [hF, lintegral_finsetSum _ fun i _ => hFi i]

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
