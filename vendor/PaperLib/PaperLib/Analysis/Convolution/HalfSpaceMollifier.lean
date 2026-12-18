/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Sobolev.Trace.HalfSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Half-Space Physical-Space Mollifier, `C¹` `L²` Regularity, and `C³` Hölder Derivative Bounds

This module constructs the canonical half-space boundary mollifier on `WithLp 2 (ℝ × E)` for any
finite-dimensional real inner product space `E`, combining:

1. Standard smooth spatial and temporal bump functions `stdSpatialBump`, `stdTimeBump`, and the
   normalized spatial mollifier `stdSpatialMollifier E` supported in `closedBall 0 1`.
2. Reusable `L²` and Haar-measure shear/scaling helpers together with the scaled kernel
   `stdSpatialKernel`, its exact Fréchet derivative `stdSpatialKernelDeriv`, the uncut mollifier
   `halfSpaceMollifierCore`, and the temporally cut-off mollifier `halfSpaceMollifierRaw`.
3. `C¹` regularity of `halfSpaceMollifierCore f` and `halfSpaceMollifierRaw f` on
   `normalHalfSpace 0` for `f ∈ L²(E)`, with an explicit difference cancellation formula for the
   Fréchet derivative.
4. Higher-order (`C³`) regularity and sharp singular derivative estimates
   `‖D^j (halfSpaceMollifierCore g₀) x‖ ≤ C_j H x.fst ^ (α - j)` (`j = 1, 2, 3`) for bounded
   continuous `α`-Hölder boundary data `g₀ : E → ℝ`.

## Main definitions

* `PaperLib.Analysis.Convolution.stdSpatialBump`: smooth bump on `E` supported in `closedBall 0 1`.
* `PaperLib.Analysis.Convolution.stdTimeBump`: smooth cutoff on `ℝ` equal to `1` on `[-1/2, 1/2]`.
* `PaperLib.Analysis.Convolution.stdSpatialMollifier`: normalized spatial mollifier on `E`.
* `PaperLib.Analysis.Convolution.stdSpatialKernel`: scaled kernel `t^{-d} ρ(t⁻¹ • (y - w))`.
* `PaperLib.Analysis.Convolution.stdSpatialKernelDeriv`: exact Fréchet derivative of the kernel.
* `PaperLib.Analysis.Convolution.halfSpaceMollifierCore`: uncut half-space boundary mollifier.
* `PaperLib.Analysis.Convolution.halfSpaceMollifierRaw`: temporally cut-off half-space mollifier.

## Main results

* `PaperLib.Analysis.Convolution.contDiffOn_one_halfSpaceMollifierCore`: `C¹` regularity of
  `halfSpaceMollifierCore f` on `normalHalfSpace 0` for `f ∈ L²(E)`.
* `PaperLib.Analysis.Convolution.contDiffOn_one_halfSpaceMollifierRaw`: `C¹` regularity of
  `halfSpaceMollifierRaw f` on `normalHalfSpace 0` for `f ∈ L²(E)`.
* `PaperLib.Analysis.Convolution.fderiv_halfSpaceMollifierCore_eq_diff`: cancellation formula for
  the Fréchet derivative of `halfSpaceMollifierCore f`.
* `PaperLib.Analysis.Convolution.exists_halfSpaceMollifierCore_holder_bounds`: `C³` regularity,
  uniform and boundary approximation bounds, and singular derivative estimates `O(t^{α - j})`
  (`j = 1, 2, 3`) for `halfSpaceMollifierCore g₀` on bounded continuous `α`-Hölder boundary data.

## References

* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., Graduate Studies in Mathematics 181,
  AMS, 2017. DOI: 10.1090/gsm/181.
* L. Tartar, *An Introduction to Sobolev Spaces and Interpolation Spaces*, Springer, 2007.
  DOI: 10.1007/978-3-540-71483-5.
* Z. Ding, *A proof of the trace theorem of Sobolev spaces on Lipschitz domains*, Proc. Amer.
  Math. Soc. 124 (1996), 591–600. DOI: 10.1090/s0002-9939-96-03132-2.
* E. Di Nezza, G. Palatucci, and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. 136 (2012), 521–573. DOI: 10.1016/j.bulsci.2011.12.004.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001. DOI: 10.1007/978-3-642-61798-0.
* S. Agmon, A. Douglis, and L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions. I*, Comm. Pure Appl. Math.
  12 (1959), 623–727. DOI: 10.1002/cpa.3160120405.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics 12, AMS, 1996. DOI: 10.1090/gsm/012.
-/

public section

noncomputable section

namespace PaperLib.Analysis.Convolution

open MeasureTheory Metric Module Set Filter Topology TauCeti
open scoped ENNReal NNReal ContDiff

/-! ### `L²` membership helpers -/

/-- An `AEStronglyMeasurable` function whose squared norm has finite Lebesgue integral belongs to
`MemLp _ 2 μ`. -/
theorem memLp_two_of_lintegral_ofReal_norm_sq_lt_top {α F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] {f : α → F} (hm : AEStronglyMeasurable f μ)
    (hfin : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ < ⊤) :
    MemLp f 2 μ := by
  change eLpNorm f 2 μ < ⊤
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat]
  have heq : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [heq]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

private theorem lintegral_ofReal_norm_sq_eq {α F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] (g : Lp F 2 μ) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ = ENNReal.ofReal (‖g‖ ^ 2) := by
  have h1 : eLpNorm g 2 μ = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (f := g) (μ := μ)
      (by norm_num) ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable g)
  have h2 : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ = (eLpNorm g 2 μ) ^ (2 : ℝ) := by
    rw [h1, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have hL : ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hL, h2, ENNReal.rpow_two, Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]

/-! ### Standard spatial and temporal mollifiers -/

section BumpDefs

/-- Standard smooth bump function on `E` supported in `closedBall 0 1`. -/
def stdSpatialBump (E : Type*) [NormedAddCommGroup E] :
    ContDiffBump (0 : E) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Standard smooth time cutoff on `ℝ`, equal to `1` on `[-1/2, 1/2]` and supported in `[-1, 1]`. -/
def stdTimeBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Normalized spatial mollifier `ρ` on `E` with `∫ ρ = 1` and `tsupport ρ = closedBall 0 1`. -/
def stdSpatialMollifier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : E → ℝ :=
  (stdSpatialBump E).normed (volume : Measure E)

/-- Explicit uniform upper bound for `stdSpatialMollifier`. -/
def stdSpatialMollifierBound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  1 / (volume : Measure E).real (closedBall (0 : E) (1 / 2))

end BumpDefs

section HalfSpaceMollifierCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `stdSpatialMollifier` is everywhere nonnegative. -/
theorem stdSpatialMollifier_nonneg (z : E) : 0 ≤ stdSpatialMollifier E z :=
  (stdSpatialBump E).nonneg_normed z

/-- `stdSpatialMollifier` is smooth. -/
theorem stdSpatialMollifier_contDiff : ContDiff ℝ ∞ (stdSpatialMollifier E) :=
  (stdSpatialBump E).contDiff_normed

/-- `stdSpatialMollifier` has unit integral on `E`. -/
theorem stdSpatialMollifier_integral_eq_one : ∫ z : E, stdSpatialMollifier E z = 1 :=
  (stdSpatialBump E).integral_normed

/-- `stdSpatialMollifier` is integrable on `E`. -/
theorem stdSpatialMollifier_integrable : Integrable (stdSpatialMollifier E) (volume : Measure E) :=
  (stdSpatialBump E).integrable_normed

/-- `stdSpatialMollifier` vanishes outside `closedBall 0 1`. -/
theorem stdSpatialMollifier_eq_zero_of_notMem_closedBall {z : E}
    (hz : z ∉ closedBall (0 : E) 1) : stdSpatialMollifier E z = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  rw [stdSpatialMollifier, (stdSpatialBump E).tsupport_normed_eq]
  exact hz

private theorem fderiv_stdSpatialMollifier_eq_zero_of_notMem_closedBall {z : E}
    (hz : z ∉ closedBall (0 : E) 1) : fderiv ℝ (stdSpatialMollifier E) z = 0 := by
  have hnt : z ∉ tsupport (stdSpatialMollifier E) := by
    rw [stdSpatialMollifier, (stdSpatialBump E).tsupport_normed_eq]
    exact hz
  exact (HasFDerivAt.of_notMem_tsupport ℝ hnt).fderiv

/-- Positivity of `stdSpatialMollifierBound`. -/
theorem stdSpatialMollifierBound_pos : 0 < stdSpatialMollifierBound E := by
  rw [stdSpatialMollifierBound]
  have hm : 0 < (volume : Measure E).real (closedBall (0 : E) (1 / 2)) :=
    ENNReal.toReal_pos
      (measure_closedBall_pos (volume : Measure E) (0 : E) (by norm_num)).ne'
      measure_closedBall_lt_top.ne
  positivity

/-- Uniform bound on `|stdSpatialMollifier E z|`. -/
theorem abs_stdSpatialMollifier_le (z : E) :
    |stdSpatialMollifier E z| ≤ stdSpatialMollifierBound E := by
  rw [abs_of_nonneg (stdSpatialMollifier_nonneg z)]
  exact (stdSpatialBump E).normed_le_div_measure_closedBall_rIn (volume : Measure E) z

section SpatialDerivConst
variable (E)

private theorem exists_fderiv_stdSpatialMollifier_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E, ‖fderiv ℝ (stdSpatialMollifier E) z‖ ≤ M := by
  have hcont : Continuous (fderiv ℝ (stdSpatialMollifier E)) :=
    (stdSpatialMollifier_contDiff (E := E)).continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall (0 : E) 1
  · exact (hC z hz).trans (le_max_left _ _)
  · rw [fderiv_stdSpatialMollifier_eq_zero_of_notMem_closedBall hz, norm_zero]
    exact le_max_right _ _

private def stdSpatialMollifierDerivBound : ℝ :=
  (exists_fderiv_stdSpatialMollifier_bound E).choose

/-- Explicit constant bounding the scaled kernel Fréchet derivative. -/
def kernelDerivConst : ℝ :=
  (finrank ℝ E : ℝ) * stdSpatialMollifierBound E + 2 * stdSpatialMollifierDerivBound E

end SpatialDerivConst

private theorem stdSpatialMollifierDerivBound_nonneg :
    0 ≤ stdSpatialMollifierDerivBound E :=
  (exists_fderiv_stdSpatialMollifier_bound E).choose_spec.1

private theorem norm_fderiv_stdSpatialMollifier_le (z : E) :
    ‖fderiv ℝ (stdSpatialMollifier E) z‖ ≤ stdSpatialMollifierDerivBound E :=
  (exists_fderiv_stdSpatialMollifier_bound E).choose_spec.2 z

/-- Nonnegativity of `kernelDerivConst`. -/
theorem kernelDerivConst_nonneg : 0 ≤ kernelDerivConst E := by
  have h1 := stdSpatialMollifierBound_pos (E := E)
  have h2 := stdSpatialMollifierDerivBound_nonneg (E := E)
  rw [kernelDerivConst]; positivity

/-- `stdTimeBump` equals `1` at `0`. -/
@[simp] theorem stdTimeBump_zero : stdTimeBump 0 = 1 :=
  stdTimeBump.one_of_mem_closedBall (by simp [stdTimeBump])

/-- `stdTimeBump` vanishes for `t > 1`. -/
theorem stdTimeBump_eq_zero_of_one_lt {t : ℝ} (ht : 1 < t) : stdTimeBump t = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  rw [stdTimeBump.tsupport_eq]
  simp only [stdTimeBump, mem_closedBall_zero_iff, Real.norm_eq_abs, not_le]
  exact ht.trans_le (le_abs_self t)

/-- The derivative of `stdTimeBump` vanishes for `t > 1`. -/
theorem deriv_stdTimeBump_eq_zero_of_one_lt {t : ℝ} (ht : 1 < t) :
    deriv (fun r : ℝ ↦ stdTimeBump r) t = 0 := by
  apply deriv_of_notMem_tsupport
  rw [stdTimeBump.tsupport_eq]
  simp only [stdTimeBump, mem_closedBall_zero_iff, Real.norm_eq_abs, not_le]
  exact ht.trans_le (le_abs_self t)

private theorem exists_deriv_stdTimeBump_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv (fun r : ℝ ↦ stdTimeBump r) t| ≤ M := by
  have hcont : Continuous (deriv (fun r : ℝ ↦ stdTimeBump r)) :=
    (stdTimeBump.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ closedBall (0 : ℝ) 1
  · exact ((Real.norm_eq_abs _).symm.trans_le (hC t ht)).trans (le_max_left _ _)
  · have hnt : t ∉ tsupport (fun r : ℝ ↦ stdTimeBump r) := by
      rw [stdTimeBump.tsupport_eq]; exact ht
    rw [deriv_of_notMem_tsupport hnt, abs_zero]
    exact le_max_right _ _

/-- Uniform bound on `|deriv stdTimeBump|`. -/
def stdTimeBumpDerivBound : ℝ := exists_deriv_stdTimeBump_bound.choose

/-- Nonnegativity of `stdTimeBumpDerivBound`. -/
theorem stdTimeBumpDerivBound_nonneg : 0 ≤ stdTimeBumpDerivBound :=
  exists_deriv_stdTimeBump_bound.choose_spec.1

/-- Pointwise derivative bound for `stdTimeBump`. -/
theorem abs_deriv_stdTimeBump_le (t : ℝ) :
    |deriv (fun r : ℝ ↦ stdTimeBump r) t| ≤ stdTimeBumpDerivBound :=
  exists_deriv_stdTimeBump_bound.choose_spec.2 t

/-! ### Reusable `L²` and Haar-measure helpers -/

/-- Any `L²` function on `E` is integrable on every closed ball. -/
theorem integrableOn_closedBall_of_memLp {f : E → ℝ}
    (hf : MemLp f 2 (volume : Measure E)) (c : E) (R : ℝ) :
    IntegrableOn f (closedBall c R) (volume : Measure E) :=
  (hf.locallyIntegrable one_le_two).integrableOn_isCompact (isCompact_closedBall c R)

/-- Scaling and reflecting an `L²(E)` function `z ↦ f (y - t • z)` remains in `L²(E)`. -/
theorem memLp_comp_sub_smul (f : Lp ℝ 2 (volume : Measure E)) (y : E)
    {t : ℝ} (ht : 0 < t) :
    MemLp (fun z : E ↦ f (y - t • z)) 2 (volume : Measure E) := by
  have hm1 : MeasurePreserving (fun u : E ↦ y - u) volume volume :=
    Measure.measurePreserving_sub_left volume y
  have hf1 : MemLp (fun u : E ↦ f (y - u)) 2 volume :=
    (Lp.memLp f).comp_measurePreserving hm1
  have hqmp : QuasiMeasurePreserving (fun z : E ↦ t • z) (volume : Measure E) volume := by
    refine ⟨(continuous_const.smul continuous_id).measurable.aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul volume ht.ne']
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  refine memLp_two_of_lintegral_ofReal_norm_sq_lt_top
    (hf1.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp) ?_
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 t ht.ne')).toMeasurableEquiv
  have hsc : ∫⁻ z : E, ENNReal.ofReal (‖f (y - t • z)‖ ^ 2) =
      ENNReal.ofReal |(t ^ finrank ℝ E)⁻¹| * ∫⁻ u : E, ENNReal.ofReal (‖f (y - u)‖ ^ 2) := by
    have hmap := lintegral_map_equiv (μ := (volume : Measure E))
      (fun u : E ↦ ENNReal.ofReal (‖f (y - u)‖ ^ 2)) e
    change ∫⁻ u : E, ENNReal.ofReal (‖f (y - u)‖ ^ 2) ∂Measure.map (fun z : E ↦ t • z) volume =
      ∫⁻ z : E, ENNReal.ofReal (‖f (y - t • z)‖ ^ 2) at hmap
    rw [← hmap, Measure.map_addHaar_smul volume ht.ne', lintegral_smul_measure, smul_eq_mul]
  have hfin : ∫⁻ u : E, ENNReal.ofReal (‖f (y - u)‖ ^ 2) = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [lintegral_sub_left_eq_self (fun u : E ↦ ENNReal.ofReal (‖f u‖ ^ 2)) y]
    exact lintegral_ofReal_norm_sq_eq f
  rw [hsc, hfin]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The left shear `(y, z) ↦ (y + c • z, z)` preserves `volume.prod (volume.restrict B)`. -/
theorem measurePreserving_prod_shear_left (c : ℝ) (B : Set E) :
    MeasurePreserving (fun p : E × E ↦ (p.1 + c • p.2, p.2))
      ((volume : Measure E).prod ((volume : Measure E).restrict B))
      ((volume : Measure E).prod ((volume : Measure E).restrict B)) := by
  have hmap : Measurable (fun p : E × E ↦ (p.1 + c • p.2, p.2)) :=
    (continuous_fst.add (continuous_const.smul continuous_snd)).measurable.prodMk measurable_snd
  refine ⟨hmap, ?_⟩
  ext s hs
  rw [Measure.map_apply hmap hs, Measure.prod_apply_symm (hmap hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun z ↦ ?_
  simpa [Set.preimage, Prod.mk.injEq] using
    (measurePreserving_add_right (volume : Measure E) (c • z)).measure_preimage
      (measurable_prodMk_right hs).nullMeasurableSet

/-- The right shear `(z, y) ↦ (z, y + c • z)` preserves `(volume.restrict B).prod volume`. -/
theorem measurePreserving_prod_shear_right (c : ℝ) (B : Set E) :
    MeasurePreserving (fun p : E × E ↦ (p.1, p.2 + c • p.1))
      (((volume : Measure E).restrict B).prod (volume : Measure E))
      (((volume : Measure E).restrict B).prod (volume : Measure E)) := by
  have hmap : Measurable (fun p : E × E ↦ (p.1, p.2 + c • p.1)) :=
    measurable_fst.prodMk (continuous_snd.add (continuous_const.smul continuous_fst)).measurable
  refine ⟨hmap, ?_⟩
  ext s hs
  rw [Measure.map_apply hmap hs, Measure.prod_apply (hmap hs), Measure.prod_apply hs]
  refine lintegral_congr fun z ↦ ?_
  simpa [Set.preimage, Prod.mk.injEq] using
    (measurePreserving_add_right (volume : Measure E) (c • z)).measure_preimage
      (measurable_prodMk_left hs).nullMeasurableSet

/-! ### Scaled mollifier kernel and its exact Fréchet derivative -/

/-- Scaled spatial mollifier kernel `K((t, y), w) = t^{-d} ρ(t⁻¹ (y - w))` for `t > 0`, and `0`
for `t ≤ 0`. -/
def stdSpatialKernel (x : WithLp 2 (ℝ × E)) (w : E) : ℝ :=
  if 0 < x.fst then
    (x.fst ^ finrank ℝ E)⁻¹ * stdSpatialMollifier E (x.fst⁻¹ • (x.snd - w))
  else 0

/-- Exact Fréchet derivative of `x ↦ stdSpatialKernel x w` for `0 < x.fst`. -/
def stdSpatialKernelDeriv (x : WithLp 2 (ℝ × E)) (w : E) :
    WithLp 2 (ℝ × E) →L[ℝ] ℝ :=
  let d := finrank ℝ E
  let z := x.fst⁻¹ • (x.snd - w)
  let π₁ := WithLp.fstL 2 ℝ ℝ E
  let π₂ := WithLp.sndL 2 ℝ ℝ E
  (x.fst ^ (d + 1))⁻¹ •
    ((-(d : ℝ) * stdSpatialMollifier E z - fderiv ℝ (stdSpatialMollifier E) z z) • π₁ +
      (fderiv ℝ (stdSpatialMollifier E) z).comp π₂)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem mem_closedBall_zero_one_iff_mem_closedBall {t : ℝ} (ht : 0 < t) (y w : E) :
    t⁻¹ • (y - w) ∈ closedBall (0 : E) 1 ↔ w ∈ closedBall y t := by
  rw [mem_closedBall_zero_iff, mem_closedBall, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos ht, norm_sub_rev w y, inv_mul_le_iff₀ ht, mul_one]

private theorem stdSpatialKernel_eq_zero_of_notMem_closedBall {x : WithLp 2 (ℝ × E)}
    (hx : 0 < x.fst) {w : E} (hw : w ∉ closedBall x.snd x.fst) :
    stdSpatialKernel x w = 0 := by
  simp only [stdSpatialKernel, hx, ↓reduceIte]
  have hz : x.fst⁻¹ • (x.snd - w) ∉ closedBall (0 : E) 1 := by
    rwa [mem_closedBall_zero_one_iff_mem_closedBall hx]
  rw [stdSpatialMollifier_eq_zero_of_notMem_closedBall hz, mul_zero]

/-- `stdSpatialKernelDeriv x w` vanishes for `w ∉ closedBall x.snd x.fst`. -/
theorem stdSpatialKernelDeriv_eq_zero_of_notMem_closedBall {x : WithLp 2 (ℝ × E)}
    (hx : 0 < x.fst) {w : E} (hw : w ∉ closedBall x.snd x.fst) :
    stdSpatialKernelDeriv x w = 0 := by
  have hz : x.fst⁻¹ • (x.snd - w) ∉ closedBall (0 : E) 1 := by
    rwa [mem_closedBall_zero_one_iff_mem_closedBall hx]
  simp only [stdSpatialKernelDeriv, stdSpatialMollifier_eq_zero_of_notMem_closedBall hz,
    fderiv_stdSpatialMollifier_eq_zero_of_notMem_closedBall hz, ContinuousLinearMap.zero_comp,
    zero_apply, mul_zero, sub_zero, zero_smul, add_zero, smul_zero]

private theorem continuous_stdSpatialKernel_snd {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    Continuous (fun w : E ↦ stdSpatialKernel x w) := by
  have heq : (fun w : E ↦ stdSpatialKernel x w) = fun w ↦
      (x.fst ^ finrank ℝ E)⁻¹ * stdSpatialMollifier E (x.fst⁻¹ • (x.snd - w)) := by
    ext w; simp only [stdSpatialKernel, hx, ↓reduceIte]
  rw [heq]
  exact continuous_const.mul ((stdSpatialMollifier_contDiff (E := E)).continuous.comp
    (continuous_const.smul (continuous_const.sub continuous_id)))

private theorem continuous_stdSpatialKernelDeriv_snd (x : WithLp 2 (ℝ × E)) :
    Continuous (fun w : E ↦ stdSpatialKernelDeriv x w) := by
  have hz : Continuous (fun w : E ↦ x.fst⁻¹ • (x.snd - w)) :=
    continuous_const.smul (continuous_const.sub continuous_id)
  have hρ := (stdSpatialMollifier_contDiff (E := E)).continuous.comp hz
  have hDρ := ((stdSpatialMollifier_contDiff (E := E)).continuous_fderiv (by simp)).comp hz
  have hDρz := hDρ.clm_apply hz
  have hcomp :=
    ((ContinuousLinearMap.compL ℝ (WithLp 2 (ℝ × E)) E ℝ).flip
      (WithLp.sndL 2 ℝ ℝ E)).continuous.comp hDρ
  have h1 : Continuous (fun w : E ↦
      (-(finrank ℝ E : ℝ) * stdSpatialMollifier E (x.fst⁻¹ • (x.snd - w)) -
        fderiv ℝ (stdSpatialMollifier E) (x.fst⁻¹ • (x.snd - w)) (x.fst⁻¹ • (x.snd - w))) •
        WithLp.fstL 2 ℝ ℝ E) :=
    ((continuous_const.mul hρ).sub hDρz).smul continuous_const
  exact (h1.add hcomp).const_smul (x.fst ^ (finrank ℝ E + 1))⁻¹

/-- Operator-norm bound on `stdSpatialKernelDeriv`. -/
theorem norm_stdSpatialKernelDeriv_le {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) (w : E) :
    ‖stdSpatialKernelDeriv x w‖ ≤ kernelDerivConst E * (x.fst ^ (finrank ℝ E + 1))⁻¹ := by
  by_cases hw : w ∈ closedBall x.snd x.fst
  · set d := finrank ℝ E
    set z := x.fst⁻¹ • (x.snd - w)
    have hz_norm : ‖z‖ ≤ 1 := by
      simpa [mem_closedBall_zero_iff] using
        (mem_closedBall_zero_one_iff_mem_closedBall hx x.snd w).2 hw
    have hρ : |stdSpatialMollifier E z| ≤ stdSpatialMollifierBound E :=
      abs_stdSpatialMollifier_le z
    have hDρ : ‖fderiv ℝ (stdSpatialMollifier E) z‖ ≤ stdSpatialMollifierDerivBound E :=
      norm_fderiv_stdSpatialMollifier_le z
    have hDρz : |fderiv ℝ (stdSpatialMollifier E) z z| ≤ stdSpatialMollifierDerivBound E := by
      calc
        |fderiv ℝ (stdSpatialMollifier E) z z| = ‖fderiv ℝ (stdSpatialMollifier E) z z‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (stdSpatialMollifier E) z‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ stdSpatialMollifierDerivBound E * 1 :=
          mul_le_mul hDρ hz_norm (norm_nonneg _) (stdSpatialMollifierDerivBound_nonneg (E := E))
        _ = stdSpatialMollifierDerivBound E := mul_one _
    have hcoeff : |-(d : ℝ) * stdSpatialMollifier E z - fderiv ℝ (stdSpatialMollifier E) z z| ≤
        (d : ℝ) * stdSpatialMollifierBound E + stdSpatialMollifierDerivBound E := by
      calc
        |-(d : ℝ) * stdSpatialMollifier E z - fderiv ℝ (stdSpatialMollifier E) z z|
          ≤ |-(d : ℝ) * stdSpatialMollifier E z| + |fderiv ℝ (stdSpatialMollifier E) z z| :=
            abs_sub _ _
        _ = (d : ℝ) * |stdSpatialMollifier E z| + |fderiv ℝ (stdSpatialMollifier E) z z| := by
            rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg d)]
        _ ≤ (d : ℝ) * stdSpatialMollifierBound E + stdSpatialMollifierDerivBound E :=
            add_le_add (mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg d)) hDρz
    have hsum :
        ‖(-(d : ℝ) * stdSpatialMollifier E z - fderiv ℝ (stdSpatialMollifier E) z z) •
            WithLp.fstL 2 ℝ ℝ E +
          (fderiv ℝ (stdSpatialMollifier E) z).comp (WithLp.sndL 2 ℝ ℝ E)‖ ≤
        kernelDerivConst E := by
      calc
        _ ≤ ‖(-(d : ℝ) * stdSpatialMollifier E z - fderiv ℝ (stdSpatialMollifier E) z z) •
              WithLp.fstL 2 ℝ ℝ E‖ +
            ‖(fderiv ℝ (stdSpatialMollifier E) z).comp (WithLp.sndL 2 ℝ ℝ E)‖ :=
          norm_add_le _ _
        _ ≤ ((d : ℝ) * stdSpatialMollifierBound E + stdSpatialMollifierDerivBound E) * 1 +
            stdSpatialMollifierDerivBound E * 1 := by
          refine add_le_add ?_ ?_
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul hcoeff (WithLp.norm_fstL_le_one 2 ℝ ℝ E) (norm_nonneg _) (by
              have := stdSpatialMollifierBound_pos (E := E)
              have := stdSpatialMollifierDerivBound_nonneg (E := E); positivity)
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hDρ (WithLp.norm_sndL_le_one 2 ℝ ℝ E) (norm_nonneg _)
                (stdSpatialMollifierDerivBound_nonneg (E := E)))
        _ = kernelDerivConst E := by rw [kernelDerivConst]; ring
    rw [stdSpatialKernelDeriv, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _)
  · rw [stdSpatialKernelDeriv_eq_zero_of_notMem_closedBall hx hw, norm_zero]
    have hK := kernelDerivConst_nonneg (E := E)
    positivity

private theorem hasFDerivAt_stdSpatialKernel {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) (w : E) :
    HasFDerivAt (fun p : WithLp 2 (ℝ × E) ↦ stdSpatialKernel p w)
      (stdSpatialKernelDeriv x w) x := by
  let d := finrank ℝ E
  let π₁ : WithLp 2 (ℝ × E) →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ E
  let π₂ : WithLp 2 (ℝ × E) →L[ℝ] E := WithLp.sndL 2 ℝ ℝ E
  let z : E := x.fst⁻¹ • (x.snd - w)
  have h1_deriv : HasDerivAt (fun r : ℝ ↦ (r ^ d)⁻¹) (-(d : ℝ) * (x.fst ^ (d + 1))⁻¹) x.fst := by
    have hpow := (hasDerivAt_pow d x.fst).inv (pow_ne_zero d hx.ne')
    convert hpow using 1
    cases d with
    | zero => simp
    | succ k =>
      have hne : x.fst ≠ 0 := hx.ne'
      simp only [Nat.add_sub_cancel]
      field_simp [hne]; ring
  have h1 : HasFDerivAt (fun p : WithLp 2 (ℝ × E) ↦ (p.fst ^ d)⁻¹)
      ((-(d : ℝ) * (x.fst ^ (d + 1))⁻¹) • π₁) x :=
    h1_deriv.comp_hasFDerivAt x π₁.hasFDerivAt
  have hinv : HasFDerivAt (fun p : WithLp 2 (ℝ × E) ↦ p.fst⁻¹)
      ((-(x.fst ^ 2)⁻¹) • π₁) x :=
    (hasDerivAt_inv hx.ne').comp_hasFDerivAt x π₁.hasFDerivAt
  have hsub : HasFDerivAt (fun p : WithLp 2 (ℝ × E) ↦ p.snd - w) π₂ x :=
    π₂.hasFDerivAt.sub_const w
  have hz_fderiv : HasFDerivAt (fun p : WithLp 2 (ℝ × E) ↦ p.fst⁻¹ • (p.snd - w))
      (x.fst⁻¹ • π₂ + ((-(x.fst ^ 2)⁻¹) • π₁).smulRight (x.snd - w)) x :=
    hinv.smul hsub
  have hρ_fderiv : HasFDerivAt (stdSpatialMollifier E) (fderiv ℝ (stdSpatialMollifier E) z) z :=
    ((stdSpatialMollifier_contDiff (E := E)).differentiable (by simp) z).hasFDerivAt
  have h2 : HasFDerivAt (fun p : WithLp 2 (ℝ × E) ↦ stdSpatialMollifier E (p.fst⁻¹ • (p.snd - w)))
      ((fderiv ℝ (stdSpatialMollifier E) z).comp
        (x.fst⁻¹ • π₂ + ((-(x.fst ^ 2)⁻¹) • π₁).smulRight (x.snd - w))) x :=
    hρ_fderiv.comp x hz_fderiv
  have hmul := h1.mul h2
  have heq_fn : (fun p : WithLp 2 (ℝ × E) ↦ stdSpatialKernel p w) =ᶠ[𝓝 x]
      (fun p : WithLp 2 (ℝ × E) ↦
        (p.fst ^ d)⁻¹ * stdSpatialMollifier E (p.fst⁻¹ • (p.snd - w))) := by
    have hopen : IsOpen {p : WithLp 2 (ℝ × E) | 0 < p.fst} :=
      isOpen_lt continuous_const (WithLp.fstL 2 ℝ ℝ E).continuous
    filter_upwards [hopen.mem_nhds hx] with p hp
    simp only [stdSpatialKernel, hp, ↓reduceIte, d]
  refine (hmul.congr_of_eventuallyEq heq_fn).congr_fderiv ?_
  ext v
  simp only [stdSpatialKernelDeriv, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, map_add, map_smul, π₁, π₂, z, d]
  have hne : x.fst ≠ 0 := hx.ne'
  have hpow : (x.fst ^ (finrank ℝ E + 1))⁻¹ = (x.fst ^ finrank ℝ E)⁻¹ * x.fst⁻¹ := by
    rw [pow_succ, mul_inv]
  rw [hpow]
  field_simp [hne]
  ring

private theorem continuousAt_stdSpatialKernelDeriv {x : WithLp 2 (ℝ × E)}
    (hx : 0 < x.fst) (w : E) :
    ContinuousAt (fun p : WithLp 2 (ℝ × E) ↦ stdSpatialKernelDeriv p w) x := by
  let d := finrank ℝ E
  let π₁ : WithLp 2 (ℝ × E) →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ E
  let π₂ : WithLp 2 (ℝ × E) →L[ℝ] E := WithLp.sndL 2 ℝ ℝ E
  have hfst : ContinuousAt (fun p : WithLp 2 (ℝ × E) ↦ p.fst) x := π₁.continuous.continuousAt
  have hsnd : ContinuousAt (fun p : WithLp 2 (ℝ × E) ↦ p.snd) x := π₂.continuous.continuousAt
  have hpow : ContinuousAt (fun p : WithLp 2 (ℝ × E) ↦ (p.fst ^ (d + 1))⁻¹) x :=
    (hfst.pow (d + 1)).inv₀ (pow_ne_zero _ hx.ne')
  have hz : ContinuousAt (fun p : WithLp 2 (ℝ × E) ↦ p.fst⁻¹ • (p.snd - w)) x :=
    (hfst.inv₀ hx.ne').smul (hsnd.sub continuousAt_const)
  have hρ : ContinuousAt (fun p : WithLp 2 (ℝ × E) ↦
      stdSpatialMollifier E (p.fst⁻¹ • (p.snd - w))) x :=
    ((stdSpatialMollifier_contDiff (E := E)).continuous.continuousAt).comp hz
  have hDρ : ContinuousAt (fun p : WithLp 2 (ℝ × E) ↦
      fderiv ℝ (stdSpatialMollifier E) (p.fst⁻¹ • (p.snd - w))) x :=
    (((stdSpatialMollifier_contDiff (E := E)).continuous_fderiv (by simp)).continuousAt).comp hz
  have hDρz : ContinuousAt (fun p : WithLp 2 (ℝ × E) ↦
      fderiv ℝ (stdSpatialMollifier E) (p.fst⁻¹ • (p.snd - w)) (p.fst⁻¹ • (p.snd - w))) x :=
    ContinuousAt.clm_apply hDρ hz
  have hcomp : ContinuousAt (fun p : WithLp 2 (ℝ × E) ↦
      (fderiv ℝ (stdSpatialMollifier E) (p.fst⁻¹ • (p.snd - w))).comp π₂) x :=
    ((ContinuousLinearMap.compL ℝ (WithLp 2 (ℝ × E)) E ℝ).flip π₂).continuous.continuousAt.comp hDρ
  exact hpow.smul ((((continuousAt_const.mul hρ).sub hDρz).smul continuousAt_const).add hcomp)

/-- Change of variables for the scaled spatial mollifier integral. -/
theorem integral_stdSpatialKernel_mul_eq (f : E → ℝ) {x : WithLp 2 (ℝ × E)}
    (hx : 0 < x.fst) :
    ∫ w : E, stdSpatialKernel x w * f w =
      ∫ z : E, stdSpatialMollifier E z * f (x.snd - x.fst • z) := by
  have h1 : ∀ w : E, stdSpatialKernel x w * f w =
      (x.fst ^ finrank ℝ E)⁻¹ * (stdSpatialMollifier E (x.fst⁻¹ • (x.snd - w)) * f w) := fun w ↦ by
    simp only [stdSpatialKernel, hx, ↓reduceIte, mul_assoc]
  simp_rw [h1]
  rw [integral_const_mul]
  have hsub : ∫ w : E, stdSpatialMollifier E (x.fst⁻¹ • (x.snd - w)) * f w =
      ∫ u : E, stdSpatialMollifier E (x.fst⁻¹ • u) * f (x.snd - u) := by
    simpa [sub_sub_cancel] using
      integral_sub_left_eq_self
        (fun u : E ↦ stdSpatialMollifier E (x.fst⁻¹ • u) * f (x.snd - u))
        (volume : Measure E) x.snd
  rw [hsub]
  have hscale := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure E))
    (fun z : E ↦ stdSpatialMollifier E z * f (x.snd - x.fst • z)) hx.le
  simp only [smul_inv_smul₀ hx.ne', smul_eq_mul] at hscale
  rw [hscale, inv_mul_cancel_left₀ (pow_ne_zero _ hx.ne')]

private theorem integral_stdSpatialKernel_eq_one {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    ∫ w : E, stdSpatialKernel x w = 1 := by
  simpa [mul_one, stdSpatialMollifier_integral_eq_one] using
    integral_stdSpatialKernel_mul_eq (fun _ : E ↦ (1 : ℝ)) hx

/-- Open neighborhood of `x₀ ∈ normalHalfSpace 0` on which the scaled kernel has uniformly compact
support and bounded derivative. -/
private def halfSpaceNbhd (x₀ : WithLp 2 (ℝ × E)) : Set (WithLp 2 (ℝ × E)) :=
  {x | x₀.fst / 2 < x.fst ∧ x.fst < 2 * x₀.fst ∧ ‖x.snd - x₀.snd‖ < 1}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem halfSpaceNbhd_mem_nhds {x₀ : WithLp 2 (ℝ × E)} (hx₀ : 0 < x₀.fst) :
    halfSpaceNbhd x₀ ∈ 𝓝 x₀ := by
  have hopen : IsOpen (halfSpaceNbhd x₀) := by
    have h1 : IsOpen {x : WithLp 2 (ℝ × E) | x₀.fst / 2 < x.fst} :=
      isOpen_lt continuous_const (WithLp.fstL 2 ℝ ℝ E).continuous
    have h2 : IsOpen {x : WithLp 2 (ℝ × E) | x.fst < 2 * x₀.fst} :=
      isOpen_lt (WithLp.fstL 2 ℝ ℝ E).continuous continuous_const
    have h3 : IsOpen {x : WithLp 2 (ℝ × E) | ‖x.snd - x₀.snd‖ < 1} :=
      isOpen_lt (((WithLp.sndL 2 ℝ ℝ E).continuous.sub continuous_const).norm) continuous_const
    exact h1.inter (h2.inter h3)
  exact hopen.mem_nhds ⟨by linarith, by linarith, by simp⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem halfSpaceNbhd_subset_closedBall {x₀ x : WithLp 2 (ℝ × E)}
    (hx : x ∈ halfSpaceNbhd x₀) {w : E} (hw : w ∈ closedBall x.snd x.fst) :
    w ∈ closedBall x₀.snd (2 * x₀.fst + 1) := by
  simp only [mem_closedBall, dist_eq_norm] at hw ⊢
  calc
    ‖w - x₀.snd‖ = ‖(w - x.snd) + (x.snd - x₀.snd)‖ := by abel_nf
    _ ≤ ‖w - x.snd‖ + ‖x.snd - x₀.snd‖ := norm_add_le _ _
    _ ≤ x.fst + 1 := add_le_add hw hx.2.2.le
    _ ≤ 2 * x₀.fst + 1 := by linarith [hx.2.1]

private theorem norm_stdSpatialKernelDeriv_le_indicator {x₀ x : WithLp 2 (ℝ × E)}
    (hx₀ : 0 < x₀.fst) (hx : x ∈ halfSpaceNbhd x₀) (w : E) :
    ‖stdSpatialKernelDeriv x w‖ ≤
      (closedBall x₀.snd (2 * x₀.fst + 1)).indicator
        (fun _ ↦ kernelDerivConst E * ((x₀.fst / 2) ^ (finrank ℝ E + 1))⁻¹) w := by
  have hxt : 0 < x.fst := by linarith [hx.1]
  by_cases hw : w ∈ closedBall x.snd x.fst
  · rw [indicator_of_mem (halfSpaceNbhd_subset_closedBall hx hw)]
    refine (norm_stdSpatialKernelDeriv_le hxt w).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (kernelDerivConst_nonneg (E := E))
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hx.1.le _)
  · rw [stdSpatialKernelDeriv_eq_zero_of_notMem_closedBall hxt hw, norm_zero]
    exact indicator_nonneg (fun _ _ ↦ by
      have := kernelDerivConst_nonneg (E := E); positivity) w

private theorem integral_stdSpatialKernelDeriv_eq_zero {x₀ : WithLp 2 (ℝ × E)} (hx₀ : 0 < x₀.fst) :
    ∫ w : E, stdSpatialKernelDeriv x₀ w = 0 := by
  let s := halfSpaceNbhd x₀
  let R := 2 * x₀.fst + 1
  let B : E → ℝ := (closedBall x₀.snd R).indicator
    (fun _ ↦ kernelDerivConst E * ((x₀.fst / 2) ^ (finrank ℝ E + 1))⁻¹)
  have hs : s ∈ 𝓝 x₀ := halfSpaceNbhd_mem_nhds hx₀
  have hB_int : Integrable B (volume : Measure E) :=
    IntegrableOn.integrable_indicator
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall
  have hK_int : Integrable (fun w : E ↦ stdSpatialKernel x₀ w) (volume : Measure E) :=
    (continuous_stdSpatialKernel_snd hx₀).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀.snd x₀.fst)
        fun w hw ↦ by
          by_contra hnot; exact hw (stdSpatialKernel_eq_zero_of_notMem_closedBall hx₀ hnot))
  have hbound : ∀ x ∈ s, ∀ w : E, ‖stdSpatialKernelDeriv x w‖ ≤ B w :=
    fun _ hx w ↦ norm_stdSpatialKernelDeriv_le_indicator hx₀ hx w
  have hdiff_int : HasFDerivAt (fun x : WithLp 2 (ℝ × E) ↦ ∫ w : E, stdSpatialKernel x w)
      (∫ w : E, stdSpatialKernelDeriv x₀ w) x₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x w ↦ stdSpatialKernel x w) (F' := fun x w ↦ stdSpatialKernelDeriv x w)
      (bound := B) hs
      (Filter.Eventually.mono hs fun x hx ↦ (continuous_stdSpatialKernel_snd
        (show 0 < x.fst by linarith [hx.1, hx₀])).aestronglyMeasurable)
      hK_int (continuous_stdSpatialKernelDeriv_snd x₀).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w x hx ↦ hbound x hx w) hB_int
      (Filter.Eventually.of_forall fun w x hx ↦
        hasFDerivAt_stdSpatialKernel (show 0 < x.fst by linarith [hx.1, hx₀]) w)
  have hconst : HasFDerivAt (fun x : WithLp 2 (ℝ × E) ↦ ∫ w : E, stdSpatialKernel x w)
      (0 : WithLp 2 (ℝ × E) →L[ℝ] ℝ) x₀ :=
    (hasFDerivAt_const (1 : ℝ) x₀).congr_of_eventuallyEq
      (Filter.Eventually.mono hs fun x hx ↦
        integral_stdSpatialKernel_eq_one (show 0 < x.fst by linarith [hx.1, hx₀]))
  exact hdiff_int.unique hconst

/-! ### Half-space mollifier operator and `C¹` `L²` regularity -/

/-- Uncut physical-space mollifier `x = (t, y) ↦ ∫ K(x, w) f(w) dw` on `WithLp 2 (ℝ × E)`. -/
def halfSpaceMollifierCore (f : E → ℝ) (x : WithLp 2 (ℝ × E)) : ℝ :=
  ∫ w : E, stdSpatialKernel x w * f w

/-- Cutoff physical-space mollifier `x = (t, y) ↦ χ(t) ∫ K(x, w) f(w) dw`. -/
def halfSpaceMollifierRaw (f : E → ℝ) (x : WithLp 2 (ℝ × E)) : ℝ :=
  stdTimeBump x.fst * halfSpaceMollifierCore f x

/-- Pointwise evaluation formula for `halfSpaceMollifierCore`. -/
theorem halfSpaceMollifierCore_apply (f : E → ℝ) (x : WithLp 2 (ℝ × E)) :
    halfSpaceMollifierCore f x = ∫ w : E, stdSpatialKernel x w * f w := by
  rw [halfSpaceMollifierCore]

/-- Pointwise evaluation formula for `halfSpaceMollifierRaw`. -/
theorem halfSpaceMollifierRaw_apply (f : E → ℝ) (x : WithLp 2 (ℝ × E)) :
    halfSpaceMollifierRaw f x = stdTimeBump x.fst * halfSpaceMollifierCore f x := by
  rw [halfSpaceMollifierRaw]

/-- `halfSpaceMollifierCore` vanishes identically on the zero function. -/
@[simp] theorem halfSpaceMollifierCore_zero (x : WithLp 2 (ℝ × E)) :
    halfSpaceMollifierCore (0 : E → ℝ) x = 0 := by
  simp [halfSpaceMollifierCore]

/-- `halfSpaceMollifierCore` vanishes when `¬ 0 < x.fst`. -/
theorem halfSpaceMollifierCore_eq_zero_of_not_pos (f : E → ℝ) {x : WithLp 2 (ℝ × E)}
    (hx : ¬ 0 < x.fst) : halfSpaceMollifierCore f x = 0 := by
  simp [halfSpaceMollifierCore, stdSpatialKernel, hx]

/-- For continuous `g₀ : E → ℝ` and `0 < x.fst`, `w ↦ stdSpatialKernel x w * g₀ w` is
integrable. -/
theorem integrable_stdSpatialKernel_mul_of_continuous {g₀ : E → ℝ} (hg₀ : Continuous g₀)
    {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    Integrable (fun w : E ↦ stdSpatialKernel x w * g₀ w) (volume : Measure E) := by
  refine ((continuous_stdSpatialKernel_snd hx).mul hg₀).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x.snd x.fst) ?_
  intro w hw
  by_contra hnot
  exact hw (by simp [stdSpatialKernel_eq_zero_of_notMem_closedBall hx hnot])

/-- Additivity of `halfSpaceMollifierCore` on continuous functions. -/
theorem halfSpaceMollifierCore_add_of_continuous {g₁ g₂ : E → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (x : WithLp 2 (ℝ × E)) :
    halfSpaceMollifierCore (g₁ + g₂) x =
      halfSpaceMollifierCore g₁ x + halfSpaceMollifierCore g₂ x := by
  by_cases hx : 0 < x.fst
  · simp only [halfSpaceMollifierCore, Pi.add_apply, mul_add]
    exact integral_add (integrable_stdSpatialKernel_mul_of_continuous hg₁ hx)
      (integrable_stdSpatialKernel_mul_of_continuous hg₂ hx)
  · simp [halfSpaceMollifierCore_eq_zero_of_not_pos _ hx]

/-- Scalar homogeneity of `halfSpaceMollifierCore`. -/
theorem halfSpaceMollifierCore_smul (c : ℝ) (f : E → ℝ) (x : WithLp 2 (ℝ × E)) :
    halfSpaceMollifierCore (c • f) x = c * halfSpaceMollifierCore f x := by
  simp only [halfSpaceMollifierCore, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact integral_const_mul c _

private theorem halfSpaceMollifierCore_congr_ae {f₁ f₂ : E → ℝ}
    (h : f₁ =ᵐ[(volume : Measure E)] f₂) (x : WithLp 2 (ℝ × E)) :
    halfSpaceMollifierCore f₁ x = halfSpaceMollifierCore f₂ x := by
  refine integral_congr_ae ?_
  filter_upwards [h] with w hw
  rw [hw]

/-- `halfSpaceMollifierRaw` depends only on the a.e. equivalence class of `f`. -/
theorem halfSpaceMollifierRaw_congr_ae {f₁ f₂ : E → ℝ}
    (h : f₁ =ᵐ[(volume : Measure E)] f₂) (x : WithLp 2 (ℝ × E)) :
    halfSpaceMollifierRaw f₁ x = halfSpaceMollifierRaw f₂ x := by
  rw [halfSpaceMollifierRaw, halfSpaceMollifierRaw, halfSpaceMollifierCore_congr_ae h]

private theorem integrable_stdSpatialKernel_mul (f : Lp ℝ 2 (volume : Measure E))
    (x : WithLp 2 (ℝ × E)) :
    Integrable (fun w : E ↦ stdSpatialKernel x w * f w) (volume : Measure E) := by
  by_cases hx : 0 < x.fst
  · have hf_on : IntegrableOn (f : E → ℝ) (closedBall x.snd x.fst) (volume : Measure E) :=
      integrableOn_closedBall_of_memLp (Lp.memLp f) x.snd x.fst
    let C := (x.fst ^ finrank ℝ E)⁻¹ * stdSpatialMollifierBound E
    have hdom : Integrable ((closedBall x.snd x.fst).indicator (fun w ↦ C * |f w|))
        (volume : Measure E) :=
      (IntegrableOn.integrable_indicator (hf_on.norm.const_mul C) measurableSet_closedBall).congr
        (Filter.Eventually.of_forall fun w ↦ by simp [Real.norm_eq_abs])
    refine hdom.mono' ((continuous_stdSpatialKernel_snd hx).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)) (Filter.Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ closedBall x.snd x.fst
    · rw [indicator_of_mem hw, Real.norm_eq_abs, abs_mul]
      simp only [stdSpatialKernel, hx, ↓reduceIte, abs_mul, abs_of_pos (by positivity :
        0 < (x.fst ^ finrank ℝ E)⁻¹)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_stdSpatialMollifier_le _) (by positivity)) (abs_nonneg _)
    · rw [stdSpatialKernel_eq_zero_of_notMem_closedBall hx hw, zero_mul, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ by
        have := stdSpatialMollifierBound_pos (E := E); positivity) w
  · have hzero : (fun w : E ↦ stdSpatialKernel x w * f w) = 0 := by
      ext w; simp [stdSpatialKernel, hx]
    rw [hzero]; exact integrable_zero _ _ _

/-- Additivity of `halfSpaceMollifierRaw` on `L²(E)`. -/
theorem halfSpaceMollifierRaw_add (f g : Lp ℝ 2 (volume : Measure E))
    (x : WithLp 2 (ℝ × E)) :
    halfSpaceMollifierRaw ((f + g : Lp ℝ 2 (volume : Measure E)) : E → ℝ) x =
      halfSpaceMollifierRaw (f : E → ℝ) x + halfSpaceMollifierRaw (g : E → ℝ) x := by
  rw [halfSpaceMollifierRaw_congr_ae (Lp.coeFn_add f g), halfSpaceMollifierRaw,
    halfSpaceMollifierRaw, halfSpaceMollifierRaw, ← mul_add]
  congr 1
  simp only [halfSpaceMollifierCore, Pi.add_apply, mul_add]
  exact integral_add (integrable_stdSpatialKernel_mul f x) (integrable_stdSpatialKernel_mul g x)

/-- Scalar homogeneity of `halfSpaceMollifierRaw` on `L²(E)`. -/
theorem halfSpaceMollifierRaw_smul (c : ℝ) (f : Lp ℝ 2 (volume : Measure E))
    (x : WithLp 2 (ℝ × E)) :
    halfSpaceMollifierRaw ((c • f : Lp ℝ 2 (volume : Measure E)) : E → ℝ) x =
      c * halfSpaceMollifierRaw (f : E → ℝ) x := by
  rw [halfSpaceMollifierRaw_congr_ae (Lp.coeFn_smul c f), halfSpaceMollifierRaw,
    halfSpaceMollifierRaw, mul_left_comm]
  congr 1
  exact halfSpaceMollifierCore_smul c (f : E → ℝ) x

private theorem halfSpaceMollifierCore_fderiv_aux (f : Lp ℝ 2 (volume : Measure E))
    {x₀ : WithLp 2 (ℝ × E)} (hx₀ : 0 < x₀.fst) :
    HasFDerivAt (halfSpaceMollifierCore (f : E → ℝ))
      (∫ w : E, f w • stdSpatialKernelDeriv x₀ w) x₀ ∧
    ContinuousAt (fun x : WithLp 2 (ℝ × E) ↦ ∫ w : E, f w • stdSpatialKernelDeriv x w) x₀ := by
  let s := halfSpaceNbhd x₀
  let R := 2 * x₀.fst + 1
  let C₀ := kernelDerivConst E * ((x₀.fst / 2) ^ (finrank ℝ E + 1))⁻¹
  let B : E → ℝ := (closedBall x₀.snd R).indicator (fun w ↦ C₀ * |f w|)
  have hs : s ∈ 𝓝 x₀ := halfSpaceNbhd_mem_nhds hx₀
  have hC₀ : 0 ≤ C₀ := by
    have := kernelDerivConst_nonneg (E := E); positivity
  have hf_on : IntegrableOn (f : E → ℝ) (closedBall x₀.snd R) (volume : Measure E) :=
    integrableOn_closedBall_of_memLp (Lp.memLp f) x₀.snd R
  have hB_int : Integrable B (volume : Measure E) :=
    (IntegrableOn.integrable_indicator (hf_on.norm.const_mul C₀) measurableSet_closedBall).congr
      (Filter.Eventually.of_forall fun w ↦ by simp [B, Real.norm_eq_abs])
  have hbound : ∀ x ∈ s, ∀ w : E, ‖f w • stdSpatialKernelDeriv x w‖ ≤ B w := by
    intro x hx w
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := norm_stdSpatialKernelDeriv_le_indicator hx₀ hx w
    calc
      |f w| * ‖stdSpatialKernelDeriv x w‖
        ≤ |f w| * (closedBall x₀.snd R).indicator (fun _ ↦ C₀) w :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = B w := by
          by_cases hw : w ∈ closedBall x₀.snd R
          · simp [B, hw, mul_comm]
          · simp [B, hw]
  have hdiff : HasFDerivAt (halfSpaceMollifierCore (f : E → ℝ))
      (∫ w : E, f w • stdSpatialKernelDeriv x₀ w) x₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x w ↦ stdSpatialKernel x w * f w)
      (F' := fun x w ↦ f w • stdSpatialKernelDeriv x w) hs
      (Filter.Eventually.mono hs fun x hx ↦
        (continuous_stdSpatialKernel_snd
          (show 0 < x.fst by linarith [hx.1, hx₀])).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable f))
      (integrable_stdSpatialKernel_mul f x₀)
      ((Lp.aestronglyMeasurable f).smul
        (continuous_stdSpatialKernelDeriv_snd x₀).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w x hx ↦ hbound x hx w)
      hB_int
      (Filter.Eventually.of_forall fun w x hx ↦ ?_)
    have hxt : 0 < x.fst := by linarith [hx.1, hx₀]
    have hkd := (hasFDerivAt_stdSpatialKernel hxt w).const_mul (f w)
    simpa only [mul_comm (f w)] using hkd
  have hcont : ContinuousAt
      (fun x : WithLp 2 (ℝ × E) ↦ ∫ w : E, f w • stdSpatialKernelDeriv x w) x₀ := by
    refine continuousAt_of_dominated
      (Filter.Eventually.mono hs fun x _ ↦
        (Lp.aestronglyMeasurable f).smul
          (continuous_stdSpatialKernelDeriv_snd x).aestronglyMeasurable)
      (Filter.Eventually.mono hs fun x hx ↦ Filter.Eventually.of_forall fun w ↦ hbound x hx w)
      hB_int
      (Filter.Eventually.of_forall fun w ↦
        (continuousAt_stdSpatialKernelDeriv hx₀ w).const_smul (f w))
  exact ⟨hdiff, hcont⟩

/-- `halfSpaceMollifierCore f` is `C¹` on `normalHalfSpace 0`. -/
theorem contDiffOn_one_halfSpaceMollifierCore (f : Lp ℝ 2 (volume : Measure E)) :
    ContDiffOn ℝ 1 (halfSpaceMollifierCore (f : E → ℝ))
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
  have hopen : IsOpen (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (normalHalfSpace 0).isOpen
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨fun x hx ↦
      (halfSpaceMollifierCore_fderiv_aux f
        ((mem_normalHalfSpace 0 x).1 hx)).1.differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  intro x hx
  have heq : fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) =ᶠ[𝓝 x]
      fun p : WithLp 2 (ℝ × E) ↦ ∫ w : E, f w • stdSpatialKernelDeriv p w :=
    Filter.Eventually.mono (hopen.mem_nhds hx) fun p hp ↦
      (halfSpaceMollifierCore_fderiv_aux f ((mem_normalHalfSpace 0 p).1 hp)).1.fderiv
  exact ((halfSpaceMollifierCore_fderiv_aux f
    ((mem_normalHalfSpace 0 x).1 hx)).2.congr heq.symm).continuousWithinAt

/-- `halfSpaceMollifierRaw f` is `C¹` on the open half-space `normalHalfSpace 0` for every
`f ∈ L²(E)`. -/
theorem contDiffOn_one_halfSpaceMollifierRaw (f : Lp ℝ 2 (volume : Measure E)) :
    ContDiffOn ℝ 1 (halfSpaceMollifierRaw (f : E → ℝ))
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
  have hχ : ContDiffOn ℝ 1 (fun x : WithLp 2 (ℝ × E) ↦ stdTimeBump x.fst)
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    ((stdTimeBump.contDiff (n := (1 : ℕ∞))).comp (WithLp.fstL 2 ℝ ℝ E).contDiff).contDiffOn
  exact hχ.mul (contDiffOn_one_halfSpaceMollifierCore f)

/-- `halfSpaceMollifierRaw f` is continuous on the open half-space `normalHalfSpace 0`. -/
theorem continuousOn_halfSpaceMollifierRaw (f : Lp ℝ 2 (volume : Measure E)) :
    ContinuousOn (halfSpaceMollifierRaw (f : E → ℝ))
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
  (contDiffOn_one_halfSpaceMollifierRaw f).continuousOn

/-- Difference cancellation formula for the Fréchet derivative of `halfSpaceMollifierCore f`. -/
theorem fderiv_halfSpaceMollifierCore_eq_diff (f : Lp ℝ 2 (volume : Measure E))
    {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst) :
    fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) x =
      ∫ w : E, (f w - f x.snd) • stdSpatialKernelDeriv x w := by
  rw [(halfSpaceMollifierCore_fderiv_aux f hx).1.fderiv]
  have hK'_int : Integrable (fun w : E ↦ stdSpatialKernelDeriv x w) (volume : Measure E) := by
    refine (continuous_stdSpatialKernelDeriv_snd x).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x.snd x.fst) ?_
    intro w hw
    by_contra hnot
    exact hw (stdSpatialKernelDeriv_eq_zero_of_notMem_closedBall hx hnot)
  have hfK'_int :
      Integrable (fun w : E ↦ f w • stdSpatialKernelDeriv x w) (volume : Measure E) := by
    have hf_on : IntegrableOn (f : E → ℝ) (closedBall x.snd x.fst) (volume : Measure E) :=
      integrableOn_closedBall_of_memLp (Lp.memLp f) x.snd x.fst
    let C := kernelDerivConst E * (x.fst ^ (finrank ℝ E + 1))⁻¹
    have hdom : Integrable ((closedBall x.snd x.fst).indicator (fun w ↦ C * |f w|))
        (volume : Measure E) :=
      (IntegrableOn.integrable_indicator (hf_on.norm.const_mul C) measurableSet_closedBall).congr
        (Filter.Eventually.of_forall fun w ↦ by simp [Real.norm_eq_abs])
    refine hdom.mono'
      ((Lp.aestronglyMeasurable f).smul
        (continuous_stdSpatialKernelDeriv_snd x).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ closedBall x.snd x.fst
    · rw [indicator_of_mem hw, norm_smul, Real.norm_eq_abs, mul_comm C]
      exact mul_le_mul_of_nonneg_left (norm_stdSpatialKernelDeriv_le hx w) (abs_nonneg _)
    · rw [stdSpatialKernelDeriv_eq_zero_of_notMem_closedBall hx hw, smul_zero, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ by
        have := kernelDerivConst_nonneg (E := E); positivity) w
  have hsub : ∫ w : E, (f w - f x.snd) • stdSpatialKernelDeriv x w =
      (∫ w : E, f w • stdSpatialKernelDeriv x w) -
        (∫ w : E, f x.snd • stdSpatialKernelDeriv x w) := by
    simp_rw [sub_smul]
    exact integral_sub hfK'_int (hK'_int.smul (f x.snd))
  rw [hsub, integral_smul, integral_stdSpatialKernelDeriv_eq_zero hx, smul_zero, sub_zero]

/-! ### Higher-order (`C³`) regularity and singular Hölder derivative bounds -/

/-- Homogeneous kernel profile `Ψ(z) = (z.fst ^ d)⁻¹ * ρ(z.fst⁻¹ • z.snd)` on
`WithLp 2 (ℝ × E)`. -/
private def stdKernelProfile (z : WithLp 2 (ℝ × E)) : ℝ :=
  (z.fst ^ finrank ℝ E)⁻¹ * stdSpatialMollifier E (z.fst⁻¹ • z.snd)

private theorem stdSpatialKernel_eq_stdKernelProfile {x : WithLp 2 (ℝ × E)} (hx : 0 < x.fst)
    (w : E) :
    stdSpatialKernel x w = stdKernelProfile (x - WithLp.toLp 2 (0, w)) := by
  simp only [stdSpatialKernel, hx, ↓reduceIte, stdKernelProfile, WithLp.sub_fst, WithLp.sub_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, sub_zero]

private theorem contDiffOn_stdKernelProfile :
    ContDiffOn ℝ (4 : ℕ) (stdKernelProfile (E := E))
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
  have hinv : ContDiffOn ℝ (4 : ℕ) (fun z : WithLp 2 (ℝ × E) ↦ z.fst⁻¹)
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (WithLp.fstL 2 ℝ ℝ E).contDiff.contDiffOn.inv fun z hz ↦
      ne_of_gt ((mem_normalHalfSpace 0 z).1 hz)
  have hpow : ContDiffOn ℝ (4 : ℕ) (fun z : WithLp 2 (ℝ × E) ↦ (z.fst ^ finrank ℝ E)⁻¹)
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    ((WithLp.fstL 2 ℝ ℝ E).contDiff.contDiffOn.pow (finrank ℝ E)).inv fun z hz ↦
      pow_ne_zero _ (ne_of_gt ((mem_normalHalfSpace 0 z).1 hz))
  have harg : ContDiffOn ℝ (4 : ℕ) (fun z : WithLp 2 (ℝ × E) ↦ z.fst⁻¹ • z.snd)
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    hinv.smul (WithLp.sndL 2 ℝ ℝ E).contDiff.contDiffOn
  exact hpow.mul (((stdSpatialMollifier_contDiff (E := E)).of_le (by simp)).comp_contDiffOn harg)

private theorem stdKernelProfile_nonneg {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :
    0 ≤ stdKernelProfile z := by
  have hz0 : 0 < z.fst := (mem_normalHalfSpace 0 z).1 hz
  exact mul_nonneg (by positivity) (stdSpatialMollifier_nonneg _)

private theorem stdKernelProfile_eq_zero_of_lt_norm {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
    (hgt : z.fst < ‖z.snd‖) :
    stdKernelProfile z = 0 := by
  have hz0 : 0 < z.fst := (mem_normalHalfSpace 0 z).1 hz
  have hnotmem : z.fst⁻¹ • z.snd ∉ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz0),
      inv_mul_eq_div, not_le, one_lt_div hz0]
    exact hgt
  rw [stdKernelProfile, stdSpatialMollifier_eq_zero_of_notMem_closedBall hnotmem, mul_zero]

private theorem stdKernelProfile_smul {c : ℝ} (hc : 0 < c) (z : WithLp 2 (ℝ × E)) :
    stdKernelProfile (c • z) = (c⁻¹ ^ finrank ℝ E) • stdKernelProfile z := by
  have hc0 : c ≠ 0 := hc.ne'
  simp only [stdKernelProfile, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul, mul_pow, mul_inv,
    smul_smul]
  have hcancel : z.fst⁻¹ * c⁻¹ * c = z.fst⁻¹ := by field_simp [hc0]
  rw [mul_comm c⁻¹ z.fst⁻¹, hcancel, inv_pow]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_toLp_const_mk (t : ℝ) :
    Continuous (fun y : E ↦ WithLp.toLp 2 (t, y)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
    (continuous_const.prodMk continuous_id)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_eq_zero_of_lt_norm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : WithLp 2 (ℝ × E) → G}
    (hvan : ∀ z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      z.fst < ‖z.snd‖ → Φ z = 0)
    {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
    (hgt : z.fst < ‖z.snd‖) :
    fderiv ℝ Φ z = 0 := by
  let W : Set (WithLp 2 (ℝ × E)) :=
    (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) ∩ {y | y.fst < ‖y.snd‖}
  have hW_open : IsOpen W :=
    (normalHalfSpace 0).isOpen.inter
      (isOpen_lt (WithLp.fstL 2 ℝ ℝ E).continuous (WithLp.sndL 2 ℝ ℝ E).continuous.norm)
  have hev : Φ =ᶠ[𝓝 z] fun _ ↦ (0 : G) :=
    Filter.eventually_of_mem (hW_open.mem_nhds ⟨hz, hgt⟩) fun y hy ↦ hvan y hy.1 hy.2
  rw [hev.fderiv_eq, fderiv_const_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_smul_of_homog {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : ℕ) {Φ : WithLp 2 (ℝ × E) → G}
    (hdiff : ∀ z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      DifferentiableAt ℝ Φ z)
    (hhom : ∀ {c : ℝ}, 0 < c → ∀ z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      Φ (c • z) = (c⁻¹ ^ p) • Φ z)
    {c : ℝ} (hc : 0 < c) {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :
    fderiv ℝ Φ (c • z) = (c⁻¹ ^ (p + 1)) • fderiv ℝ Φ z := by
  have hcz : c • z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (mem_normalHalfSpace 0 (c • z)).2 <| by
      rw [WithLp.smul_fst, smul_eq_mul]; exact mul_pos hc ((mem_normalHalfSpace 0 z).1 hz)
  have h1 : HasFDerivAt (fun w ↦ Φ (c • w))
      ((fderiv ℝ Φ (c • z)).comp (c • ContinuousLinearMap.id ℝ _)) z :=
    (hdiff (c • z) hcz).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul c)
  have hev : (fun w ↦ Φ (c • w)) =ᶠ[𝓝 z] fun w ↦ (c⁻¹ ^ p) • Φ w :=
    Filter.eventually_of_mem ((normalHalfSpace 0).isOpen.mem_nhds hz) fun w hw ↦ hhom hc w hw
  have h2 : HasFDerivAt (fun w ↦ Φ (c • w)) ((c⁻¹ ^ p) • fderiv ℝ Φ z) z :=
    ((hdiff z hz).hasFDerivAt.const_smul (c⁻¹ ^ p)).congr_of_eventuallyEq hev
  have heq := h1.unique h2
  have hcomp : (fderiv ℝ Φ (c • z)).comp
      (c • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E))) = c • fderiv ℝ Φ (c • z) := by
    ext v; simp
  rw [hcomp] at heq
  simpa [smul_smul, hc.ne', pow_succ'] using congrArg (fun L ↦ c⁻¹ • L) heq

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_homog_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : ℕ) {Φ : WithLp 2 (ℝ × E) → G}
    (hcont : ContinuousOn Φ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
    (hvan : ∀ z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      z.fst < ‖z.snd‖ → Φ z = 0)
    (hhom : ∀ {c : ℝ}, 0 < c → ∀ z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      Φ (c • z) = (c⁻¹ ^ p) • Φ z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      ‖Φ z‖ ≤ C * z.fst⁻¹ ^ p := by
  let S₁ : Set (WithLp 2 (ℝ × E)) := (fun y : E ↦ WithLp.toLp 2 ((1 : ℝ), y)) '' closedBall 0 1
  have hS₁_comp : IsCompact S₁ :=
    (isCompact_closedBall (0 : E) 1).image (continuous_toLp_const_mk 1)
  have hS₁_sub : S₁ ⊆ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
    rintro _ ⟨y, _, rfl⟩
    exact (mem_normalHalfSpace 0 _).2 (by simp)
  obtain ⟨M, hM⟩ := hS₁_comp.exists_bound_of_continuousOn (hcont.mono hS₁_sub)
  refine ⟨max 0 M, le_max_left _ _, fun z hz ↦ ?_⟩
  have hz0 : 0 < z.fst := (mem_normalHalfSpace 0 z).1 hz
  by_cases hgt : z.fst < ‖z.snd‖
  · rw [hvan z hz hgt, norm_zero]
    exact mul_nonneg (le_max_left _ _) (by positivity)
  · push Not at hgt
    let y : E := z.fst⁻¹ • z.snd
    have hy : y ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz0),
        inv_mul_eq_div, div_le_one hz0]
      exact hgt
    let z₁ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, y)
    have hz₁_mem : z₁ ∈ S₁ := ⟨y, hy, rfl⟩
    have hz_eq : z = z.fst • z₁ := by
      apply (WithLp.equiv 2 (ℝ × E)).injective
      ext
      · simp [z₁]
      · simp [z₁, y, smul_smul, mul_inv_cancel₀ hz0.ne']
    conv_lhs => rw [hz_eq]
    rw [hhom hz0 z₁ (hS₁_sub hz₁_mem), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ z.fst⁻¹ ^ p), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM z₁ hz₁_mem).trans (le_max_right _ _)) (by positivity)

private theorem hasFDerivAt_mollifier_integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : WithLp 2 (ℝ × E) → G}
    (hΦ_cd : ContDiffOn ℝ 1 Φ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
    (hΦ_van : ∀ z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      z.fst < ‖z.snd‖ → Φ z = 0)
    {g₀ : E → ℝ} {M : ℝ}
    (hg₀_cont : Continuous g₀) (hg₀_bdd : ∀ w, |g₀ w| ≤ M)
    {x₀ : WithLp 2 (ℝ × E)}
    (hx₀ : x₀ ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :
    HasFDerivAt (fun x ↦ ∫ w : E, g₀ w • Φ (x - WithLp.toLp 2 (0, w)))
      (∫ w : E, g₀ w • fderiv ℝ Φ (x₀ - WithLp.toLp 2 (0, w))) x₀ := by
  have hx₀0 : 0 < x₀.fst := (mem_normalHalfSpace 0 x₀).1 hx₀
  set r₀ : ℝ := x₀.fst / 2 with hr₀_def
  have hr₀ : 0 < r₀ := half_pos hx₀0
  set K : Set E := closedBall x₀.snd (2 * x₀.fst)
  have hfst_le : ∀ x : WithLp 2 (ℝ × E), |x.fst - x₀.fst| ≤ ‖x - x₀‖ := fun x ↦ by
    calc |x.fst - x₀.fst| = ‖WithLp.fstL 2 ℝ ℝ E (x - x₀)‖ := by
          rw [WithLp.fstL_apply, WithLp.sub_fst, Real.norm_eq_abs]
      _ ≤ ‖WithLp.fstL 2 ℝ ℝ E‖ * ‖x - x₀‖ := (WithLp.fstL 2 ℝ ℝ E).le_opNorm _
      _ ≤ 1 * ‖x - x₀‖ :=
          mul_le_mul_of_nonneg_right (WithLp.norm_fstL_le_one 2 ℝ ℝ E) (norm_nonneg _)
      _ = ‖x - x₀‖ := one_mul _
  have hmem_half : ∀ x ∈ closedBall x₀ r₀, ∀ w : E,
      x - WithLp.toLp 2 (0, w) ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
    intro x hx w
    refine (mem_normalHalfSpace 0 _).2 ?_
    change 0 < x.fst - (0 : ℝ)
    rw [sub_zero]
    have hdist : |x.fst - x₀.fst| ≤ r₀ := (hfst_le x).trans (mem_closedBall_iff_norm.mp hx)
    linarith [(abs_le.mp hdist).1, hr₀_def]
  have hout : ∀ x ∈ ball x₀ r₀, ∀ w : E, w ∉ K →
      (x - WithLp.toLp 2 (0, w)).fst < ‖(x - WithLp.toLp 2 (0, w)).snd‖ := by
    intro x hx w hw
    have hw' : 2 * x₀.fst < ‖w - x₀.snd‖ := by
      simpa only [K, mem_closedBall_iff_norm, not_le] using hw
    have hx_dist : ‖x - x₀‖ < r₀ := mem_ball_iff_norm.mp hx
    have hx0_lt : x.fst < 3 / 2 * x₀.fst := by
      linarith [(abs_le.mp (hfst_le x)).2, hx_dist, hr₀_def]
    have ht_dist : ‖x.snd - x₀.snd‖ < r₀ := by
      calc ‖x.snd - x₀.snd‖ = ‖WithLp.sndL 2 ℝ ℝ E (x - x₀)‖ := by
            rw [WithLp.sndL_apply, WithLp.sub_snd]
        _ ≤ ‖WithLp.sndL 2 ℝ ℝ E‖ * ‖x - x₀‖ := (WithLp.sndL 2 ℝ ℝ E).le_opNorm _
        _ ≤ 1 * ‖x - x₀‖ :=
            mul_le_mul_of_nonneg_right (WithLp.norm_sndL_le_one 2 ℝ ℝ E) (norm_nonneg _)
        _ = ‖x - x₀‖ := one_mul _
        _ < r₀ := hx_dist
    have htri : ‖w - x₀.snd‖ ≤ ‖x.snd - w‖ + ‖x.snd - x₀.snd‖ := by
      calc ‖w - x₀.snd‖ = ‖(x.snd - x₀.snd) - (x.snd - w)‖ := by congr 1; abel
        _ ≤ ‖x.snd - x₀.snd‖ + ‖x.snd - w‖ := norm_sub_le _ _
        _ = ‖x.snd - w‖ + ‖x.snd - x₀.snd‖ := add_comm _ _
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, sub_zero]
    linarith [hr₀_def]
  have hΦ'_cont : ContinuousOn (fderiv ℝ Φ)
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    hΦ_cd.continuousOn_fderiv_of_isOpen (normalHalfSpace 0).isOpen le_rfl
  have hinr_cont : Continuous (fun w : E ↦ WithLp.toLp 2 ((0 : ℝ), w)) :=
    continuous_toLp_const_mk 0
  have hcomp_cont : Continuous (fun p : WithLp 2 (ℝ × E) × E ↦ p.1 - WithLp.toLp 2 (0, p.2)) :=
    continuous_fst.sub (hinr_cont.comp continuous_snd)
  have hK_prod : IsCompact (closedBall x₀ r₀ ×ˢ K) :=
    (isCompact_closedBall x₀ r₀).prod (isCompact_closedBall x₀.snd (2 * x₀.fst))
  obtain ⟨B, hB⟩ := hK_prod.exists_bound_of_continuousOn
    (hΦ'_cont.comp hcomp_cont.continuousOn fun p hp ↦ hmem_half p.1 hp.1 p.2)
  have hM0 : 0 ≤ M := (abs_nonneg (g₀ 0)).trans (hg₀_bdd 0)
  let bound : E → ℝ := K.indicator fun _ ↦ M * B
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hF_cont : ∀ x ∈ ball x₀ r₀,
      Continuous (fun w : E ↦ g₀ w • Φ (x - WithLp.toLp 2 (0, w))) := fun x hx ↦
    hg₀_cont.smul (hΦ_cd.continuousOn.comp_continuous (continuous_const.sub hinr_cont)
      fun w ↦ hmem_half x (ball_subset_closedBall hx) w)
  have hF'_cont : Continuous (fun w : E ↦ g₀ w • fderiv ℝ Φ (x₀ - WithLp.toLp 2 (0, w))) :=
    hg₀_cont.smul (hΦ'_cont.comp_continuous (continuous_const.sub hinr_cont)
      fun w ↦ hmem_half x₀ (mem_closedBall_self hr₀.le) w)
  have hF_int : Integrable (fun w : E ↦ g₀ w • Φ (x₀ - WithLp.toLp 2 (0, w))) volume :=
    (hF_cont x₀ (mem_ball_self hr₀)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀.snd (2 * x₀.fst))
        fun w hw ↦ by
          by_contra hnot
          have hz0 := hΦ_van _ (hmem_half x₀ (mem_closedBall_self hr₀.le) w)
            (hout x₀ (mem_ball_self hr₀) w hnot)
          exact hw (by simp [hz0]))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x w ↦ g₀ w • fderiv ℝ Φ (x - WithLp.toLp 2 (0, w)))
    (ball_mem_nhds x₀ hr₀) ?_ hF_int hF'_cont.aestronglyMeasurable ?_ hbound_int ?_
  · exact Filter.eventually_of_mem (ball_mem_nhds x₀ hr₀) fun x hx ↦
      (hF_cont x hx).aestronglyMeasurable
  · refine ae_of_all _ fun w x hx ↦ ?_
    by_cases hw : w ∈ K
    · simp only [bound, indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hg₀_bdd w) (hB (x, w) ⟨ball_subset_closedBall hx, hw⟩)
        (norm_nonneg _) hM0
    · simp only [bound, indicator_of_notMem hw]
      have hz0 := fderiv_eq_zero_of_lt_norm hΦ_van
        (hmem_half x (ball_subset_closedBall hx) w) (hout x hx w hw)
      simp [hz0]
  · refine ae_of_all _ fun w x hx ↦ ?_
    have hz := hmem_half x (ball_subset_closedBall hx) w
    have hdiff : HasFDerivAt Φ (fderiv ℝ Φ (x - WithLp.toLp 2 (0, w)))
        (x - WithLp.toLp 2 (0, w)) :=
      ((hΦ_cd.contDiffAt ((normalHalfSpace 0).isOpen.mem_nhds hz)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hcomp : HasFDerivAt (fun y ↦ Φ (y - WithLp.toLp 2 (0, w)))
        ((fderiv ℝ Φ (x - WithLp.toLp 2 (0, w))).comp (ContinuousLinearMap.id ℝ _)) x :=
      hdiff.comp x ((hasFDerivAt_id x).sub_const (WithLp.toLp 2 (0, w)))
    have hsmul : HasFDerivAt (fun y ↦ g₀ w • Φ (y - WithLp.toLp 2 (0, w)))
        (g₀ w • ((fderiv ℝ Φ (x - WithLp.toLp 2 (0, w))).comp (ContinuousLinearMap.id ℝ _)))
          x :=
      hcomp.const_smul (g₀ w)
    simpa only [ContinuousLinearMap.comp_id] using hsmul

private theorem integral_fderiv_mollifier_eq_zero {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {Φ : WithLp 2 (ℝ × E) → G} {c : G}
    (hΦ_cd : ContDiffOn ℝ 1 Φ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
    (hΦ_van : ∀ z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      z.fst < ‖z.snd‖ → Φ z = 0)
    (hΦ_const : ∀ x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      ∫ w : E, Φ (x - WithLp.toLp 2 (0, w)) = c)
    {x : WithLp 2 (ℝ × E)} (hx : x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :
    ∫ w : E, fderiv ℝ Φ (x - WithLp.toLp 2 (0, w)) = 0 := by
  have h1 := hasFDerivAt_mollifier_integral hΦ_cd hΦ_van (g₀ := fun _ ↦ (1 : ℝ)) (M := 1)
    continuous_const (fun _ ↦ by simp) hx
  have hev : (fun y ↦ ∫ w : E, (1 : ℝ) • Φ (y - WithLp.toLp 2 (0, w))) =ᶠ[𝓝 x] fun _ ↦ c :=
    Filter.eventually_of_mem ((normalHalfSpace 0).isOpen.mem_nhds hx) fun y hy ↦ by
      simpa only [one_smul] using hΦ_const y hy
  simpa only [one_smul] using h1.unique ((hasFDerivAt_const c x).congr_of_eventuallyEq hev)

private theorem norm_mollifier_integral_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (j : ℕ) {α : ℝ≥0} {Φ : WithLp 2 (ℝ × E) → G} {C H : ℝ} (hH : 0 ≤ H)
    (hΦ_cont : ContinuousOn Φ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
    (hΦ_van : ∀ z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      z.fst < ‖z.snd‖ → Φ z = 0)
    (hΦ_zero : ∀ x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      ∫ w : E, Φ (x - WithLp.toLp 2 (0, w)) = 0)
    (hΦ_bdd : ∀ z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      ‖Φ z‖ ≤ C * z.fst⁻¹ ^ (finrank ℝ E + j))
    {g₀ : E → ℝ} (hg₀_cont : Continuous g₀)
    (hg₀_hol : ∀ w₁ w₂, |g₀ w₁ - g₀ w₂| ≤ H * ‖w₁ - w₂‖ ^ (α : ℝ))
    {x : WithLp 2 (ℝ × E)} (hx : x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :
    ‖∫ w : E, g₀ w • Φ (x - WithLp.toLp 2 (0, w))‖ ≤
      C * (volume : Measure E).real (closedBall (0 : E) 1) * H * x.fst ^ ((α : ℝ) - (j : ℝ)) := by
  have hx0 : 0 < x.fst := (mem_normalHalfSpace 0 x).1 hx
  set B : Set E := closedBall x.snd x.fst
  have hmem : ∀ w : E,
      x - WithLp.toLp 2 (0, w) ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    fun w ↦ (mem_normalHalfSpace 0 _).2 (by change 0 < x.fst - (0 : ℝ); linarith)
  have hvan_out : ∀ w ∉ B, Φ (x - WithLp.toLp 2 (0, w)) = 0 := fun w hw ↦ by
    refine hΦ_van _ (hmem w) ?_
    have hgt : x.fst < ‖w - x.snd‖ := by simpa only [B, mem_closedBall_iff_norm, not_le] using hw
    simpa [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, norm_sub_rev] using hgt
  have hinr_cont : Continuous (fun w : E ↦ WithLp.toLp 2 ((0 : ℝ), w)) :=
    continuous_toLp_const_mk 0
  have hΦ_int : Integrable (fun w : E ↦ Φ (x - WithLp.toLp 2 (0, w))) volume :=
    (hΦ_cont.comp_continuous (continuous_const.sub hinr_cont) hmem).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x.snd x.fst)
        fun w hw ↦ by by_contra hnot; exact hw (hvan_out w hnot))
  have hsub_int : Integrable (fun w : E ↦ (g₀ w - g₀ x.snd) • Φ (x - WithLp.toLp 2 (0, w)))
      volume :=
    ((hg₀_cont.sub continuous_const).smul (hΦ_cont.comp_continuous
      (continuous_const.sub hinr_cont) hmem)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x.snd x.fst)
        fun w hw ↦ by by_contra hnot; exact hw (by simp [hvan_out w hnot]))
  have hshift : ∫ w : E, g₀ w • Φ (x - WithLp.toLp 2 (0, w)) =
      ∫ w : E, (g₀ w - g₀ x.snd) • Φ (x - WithLp.toLp 2 (0, w)) := by
    have hconst : ∫ w : E, g₀ x.snd • Φ (x - WithLp.toLp 2 (0, w)) = 0 := by
      rw [integral_smul, hΦ_zero x hx, smul_zero]
    have hadd : (fun w : E ↦ g₀ w • Φ (x - WithLp.toLp 2 (0, w))) =
        fun w ↦ (g₀ w - g₀ x.snd) • Φ (x - WithLp.toLp 2 (0, w)) +
          g₀ x.snd • Φ (x - WithLp.toLp 2 (0, w)) := by
      funext w; rw [sub_smul, sub_add_cancel]
    have hconst_int : Integrable (fun w : E ↦ g₀ x.snd • Φ (x - WithLp.toLp 2 (0, w))) volume :=
      hΦ_int.smul _
    rw [hadd, integral_add hsub_int hconst_int, hconst, add_zero]
  have hset : ∫ w : E, (g₀ w - g₀ x.snd) • Φ (x - WithLp.toLp 2 (0, w)) =
      ∫ w in B, (g₀ w - g₀ x.snd) • Φ (x - WithLp.toLp 2 (0, w)) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by simp [hvan_out w hw]).symm
  rw [hshift, hset]
  have hpt : ∀ w ∈ B, ‖(g₀ w - g₀ x.snd) • Φ (x - WithLp.toLp 2 (0, w))‖ ≤
      H * x.fst ^ (α : ℝ) * (C * x.fst⁻¹ ^ (finrank ℝ E + j)) := fun w hw ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    have hg_le : |g₀ w - g₀ x.snd| ≤ H * x.fst ^ (α : ℝ) :=
      (hg₀_hol w x.snd).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_iff_norm.mp hw) α.coe_nonneg) hH)
    have hΦ_le : ‖Φ (x - WithLp.toLp 2 (0, w))‖ ≤ C * x.fst⁻¹ ^ (finrank ℝ E + j) := by
      simpa [WithLp.sub_fst, WithLp.toLp_fst] using hΦ_bdd (x - WithLp.toLp 2 (0, w)) (hmem w)
    exact mul_le_mul hg_le hΦ_le (norm_nonneg _) (by positivity)
  have hvol : (volume : Measure E).real B =
      x.fst ^ finrank ℝ E * (volume : Measure E).real (closedBall (0 : E) 1) :=
    Measure.addHaar_real_closedBall' volume x.snd hx0.le
  calc ‖∫ w in B, (g₀ w - g₀ x.snd) • Φ (x - WithLp.toLp 2 (0, w))‖
      ≤ H * x.fst ^ (α : ℝ) * (C * x.fst⁻¹ ^ (finrank ℝ E + j)) * (volume : Measure E).real B :=
        norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top hpt
    _ = C * (volume : Measure E).real (closedBall (0 : E) 1) * H *
          (x.fst ^ (α : ℝ) * (x.fst⁻¹ ^ (finrank ℝ E + j) * x.fst ^ finrank ℝ E)) := by
        rw [hvol]; ring
    _ = C * (volume : Measure E).real (closedBall (0 : E) 1) * H *
          x.fst ^ ((α : ℝ) - (j : ℝ)) := by
        congr 1
        have hpow : x.fst⁻¹ ^ (finrank ℝ E + j) * x.fst ^ finrank ℝ E = x.fst ^ (-(j : ℝ)) := by
          rw [pow_add, mul_right_comm, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hx0.ne'),
            one_mul, inv_pow, Real.rpow_neg hx0.le, Real.rpow_natCast]
        rw [hpow, ← Real.rpow_add hx0, sub_eq_add_neg]

end HalfSpaceMollifierCore

section HolderBounds

/-- Uniform `C³` regularity, boundary approximation, and singular derivative estimates
`‖D^j (halfSpaceMollifierCore g₀) x‖ ≤ C_j H x.fst ^ (α - j)` (`j = 1, 2, 3`) for bounded
continuous `α`-Hölder boundary data `g₀ : E → ℝ` on `normalHalfSpace 0`. -/
theorem exists_halfSpaceMollifierCore_holder_bounds
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ {α : ℝ≥0} {g₀ : E → ℝ} {M H : ℝ}, 0 ≤ M → 0 ≤ H →
        Continuous g₀ → (∀ w, |g₀ w| ≤ M) →
        (∀ w₁ w₂, |g₀ w₁ - g₀ w₂| ≤ H * ‖w₁ - w₂‖ ^ (α : ℝ)) →
        ContDiffOn ℝ 2 (halfSpaceMollifierCore g₀)
          (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) ∧
        (∀ x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
          DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (halfSpaceMollifierCore g₀))) x) ∧
        (∀ x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
          |halfSpaceMollifierCore g₀ x| ≤ M) ∧
        (∀ x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
          |halfSpaceMollifierCore g₀ x - g₀ x.snd| ≤ H * x.fst ^ (α : ℝ)) ∧
        (∀ x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
          ‖fderiv ℝ (halfSpaceMollifierCore g₀) x‖ ≤ C₁ * H * x.fst ^ ((α : ℝ) - 1)) ∧
        (∀ x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
          ‖fderiv ℝ (fderiv ℝ (halfSpaceMollifierCore g₀)) x‖ ≤
            C₂ * H * x.fst ^ ((α : ℝ) - 2)) ∧
        (∀ x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (halfSpaceMollifierCore g₀))) x‖ ≤
            C₃ * H * x.fst ^ ((α : ℝ) - 3)) := by
  let Ω : Set (WithLp 2 (ℝ × E)) := (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  have hΩ_open : IsOpen Ω := (normalHalfSpace 0).isOpen
  have hcdΨ : ContDiffOn ℝ (4 : ℕ) (stdKernelProfile (E := E)) Ω := contDiffOn_stdKernelProfile
  have hΨ1_cd : ContDiffOn ℝ (3 : ℕ) (fderiv ℝ (stdKernelProfile (E := E))) Ω :=
    hcdΨ.fderiv_of_isOpen hΩ_open (by norm_num)
  have hΨ2_cd : ContDiffOn ℝ (2 : ℕ) (fderiv ℝ (fderiv ℝ (stdKernelProfile (E := E)))) Ω :=
    hΨ1_cd.fderiv_of_isOpen hΩ_open (by norm_num)
  have hΨ3_cd : ContDiffOn ℝ (1 : ℕ)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ (stdKernelProfile (E := E))))) Ω :=
    hΨ2_cd.fderiv_of_isOpen hΩ_open (by norm_num)
  have hΨ1_van : ∀ z ∈ Ω, z.fst < ‖z.snd‖ → fderiv ℝ (stdKernelProfile (E := E)) z = 0 :=
    fun z hz hgt ↦
      fderiv_eq_zero_of_lt_norm (fun _ hy ↦ stdKernelProfile_eq_zero_of_lt_norm hy) hz hgt
  have hΨ2_van : ∀ z ∈ Ω, z.fst < ‖z.snd‖ →
      fderiv ℝ (fderiv ℝ (stdKernelProfile (E := E))) z = 0 :=
    fun z hz hgt ↦ fderiv_eq_zero_of_lt_norm hΨ1_van hz hgt
  have hΨ3_van : ∀ z ∈ Ω, z.fst < ‖z.snd‖ →
      fderiv ℝ (fderiv ℝ (fderiv ℝ (stdKernelProfile (E := E)))) z = 0 :=
    fun z hz hgt ↦ fderiv_eq_zero_of_lt_norm hΨ2_van hz hgt
  have hΨ1_hom : ∀ {c : ℝ}, 0 < c → ∀ z ∈ Ω, fderiv ℝ (stdKernelProfile (E := E)) (c • z) =
      (c⁻¹ ^ (finrank ℝ E + 1)) • fderiv ℝ (stdKernelProfile (E := E)) z := fun hc z hz ↦
    fderiv_smul_of_homog (finrank ℝ E)
      (fun y hy ↦ (hcdΨ.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt (by norm_num))
      (fun hc' y _ ↦ stdKernelProfile_smul hc' y) hc hz
  have hΨ2_hom : ∀ {c : ℝ}, 0 < c → ∀ z ∈ Ω,
      fderiv ℝ (fderiv ℝ (stdKernelProfile (E := E))) (c • z) =
        (c⁻¹ ^ (finrank ℝ E + 2)) • fderiv ℝ (fderiv ℝ (stdKernelProfile (E := E))) z :=
    fun hc z hz ↦ fderiv_smul_of_homog (finrank ℝ E + 1)
      (fun y hy ↦ (hΨ1_cd.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt (by norm_num))
      hΨ1_hom hc hz
  have hΨ3_hom : ∀ {c : ℝ}, 0 < c → ∀ z ∈ Ω,
      fderiv ℝ (fderiv ℝ (fderiv ℝ (stdKernelProfile (E := E)))) (c • z) =
        (c⁻¹ ^ (finrank ℝ E + 3)) •
          fderiv ℝ (fderiv ℝ (fderiv ℝ (stdKernelProfile (E := E)))) z :=
    fun hc z hz ↦ fderiv_smul_of_homog (finrank ℝ E + 2)
      (fun y hy ↦ (hΨ2_cd.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt (by norm_num))
      hΨ2_hom hc hz
  obtain ⟨K₁, hK₁, hΨ1_bdd⟩ :=
    exists_homog_bound (finrank ℝ E + 1) hΨ1_cd.continuousOn hΨ1_van hΨ1_hom
  obtain ⟨K₂, hK₂, hΨ2_bdd⟩ :=
    exists_homog_bound (finrank ℝ E + 2) hΨ2_cd.continuousOn hΨ2_van hΨ2_hom
  obtain ⟨K₃, hK₃, hΨ3_bdd⟩ :=
    exists_homog_bound (finrank ℝ E + 3) hΨ3_cd.continuousOn hΨ3_van hΨ3_hom
  have hΨ_int_one : ∀ x ∈ Ω, ∫ w : E, stdKernelProfile (x - WithLp.toLp 2 (0, w)) = 1 :=
    fun x hx ↦ by
      have hx0 : 0 < x.fst := (mem_normalHalfSpace 0 x).1 hx
      rw [show (fun w : E ↦ stdKernelProfile (x - WithLp.toLp 2 (0, w))) =
          fun w ↦ stdSpatialKernel x w from
        funext fun w ↦ (stdSpatialKernel_eq_stdKernelProfile hx0 w).symm,
        integral_stdSpatialKernel_eq_one hx0]
  have hΨ1_zero : ∀ x ∈ Ω,
      ∫ w : E, fderiv ℝ (stdKernelProfile (E := E)) (x - WithLp.toLp 2 (0, w)) = 0 := fun _ hx ↦
    integral_fderiv_mollifier_eq_zero (hcdΨ.of_le (by norm_num))
      (fun _ hy ↦ stdKernelProfile_eq_zero_of_lt_norm hy) hΨ_int_one hx
  have hΨ2_zero : ∀ x ∈ Ω,
      ∫ w : E, fderiv ℝ (fderiv ℝ (stdKernelProfile (E := E))) (x - WithLp.toLp 2 (0, w)) = 0 :=
    fun _ hx ↦ integral_fderiv_mollifier_eq_zero (hΨ1_cd.of_le (by norm_num)) hΨ1_van hΨ1_zero hx
  have hΨ3_zero : ∀ x ∈ Ω, ∫ w : E, fderiv ℝ (fderiv ℝ (fderiv ℝ (stdKernelProfile (E := E))))
      (x - WithLp.toLp 2 (0, w)) = 0 :=
    fun _ hx ↦ integral_fderiv_mollifier_eq_zero (hΨ2_cd.of_le (by norm_num)) hΨ2_van hΨ2_zero hx
  set V₁ : ℝ := (volume : Measure E).real (closedBall (0 : E) 1)
  have hV₁ : 0 ≤ V₁ := ENNReal.toReal_nonneg
  refine ⟨K₁ * V₁, K₂ * V₁, K₃ * V₁, mul_nonneg hK₁ hV₁, mul_nonneg hK₂ hV₁,
    mul_nonneg hK₃ hV₁, fun {α g₀ M H} _ hH hg₀_cont hg₀_bdd hg₀_hol ↦ ?_⟩
  have hcore_eq : ∀ x ∈ Ω, halfSpaceMollifierCore g₀ x =
      ∫ w : E, g₀ w • stdKernelProfile (x - WithLp.toLp 2 (0, w)) := fun x hx ↦ by
    rw [halfSpaceMollifierCore_apply]
    congr 1; funext w
    rw [stdSpatialKernel_eq_stdKernelProfile ((mem_normalHalfSpace 0 x).1 hx) w, smul_eq_mul,
      mul_comm]
  have hD1 : ∀ x ∈ Ω, HasFDerivAt (halfSpaceMollifierCore g₀)
      (∫ w : E, g₀ w • fderiv ℝ (stdKernelProfile (E := E)) (x - WithLp.toLp 2 (0, w))) x :=
    fun x hx ↦ (hasFDerivAt_mollifier_integral (hcdΨ.of_le (by norm_num))
      (fun _ hy ↦ stdKernelProfile_eq_zero_of_lt_norm hy) hg₀_cont hg₀_bdd hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ_open.mem_nhds hx) hcore_eq)
  have hD2 : ∀ x ∈ Ω, HasFDerivAt (fderiv ℝ (halfSpaceMollifierCore g₀)) (∫ w : E, g₀ w •
      fderiv ℝ (fderiv ℝ (stdKernelProfile (E := E))) (x - WithLp.toLp 2 (0, w))) x :=
    fun x hx ↦ (hasFDerivAt_mollifier_integral (hΨ1_cd.of_le (by norm_num)) hΨ1_van
      hg₀_cont hg₀_bdd hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦ (hD1 y hy).fderiv)
  have hD3 : ∀ x ∈ Ω, HasFDerivAt (fderiv ℝ (fderiv ℝ (halfSpaceMollifierCore g₀)))
      (∫ w : E, g₀ w • fderiv ℝ (fderiv ℝ (fderiv ℝ (stdKernelProfile (E := E))))
        (x - WithLp.toLp 2 (0, w))) x :=
    fun x hx ↦ (hasFDerivAt_mollifier_integral (hΨ2_cd.of_le (by norm_num)) hΨ2_van
      hg₀_cont hg₀_bdd hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦ (hD2 y hy).fderiv)
  have hcd2 : ContDiffOn ℝ 2 (halfSpaceMollifierCore g₀) Ω := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen hΩ_open]
    refine ⟨fun x hx ↦ (hD1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen hΩ_open]
    refine ⟨fun x hx ↦ (hD2 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx ↦ (hD3 x hx).continuousAt.continuousWithinAt
  have hK_nonneg : ∀ x ∈ Ω, ∀ w : E, 0 ≤ stdSpatialKernel x w := fun x hx w ↦ by
    have hx0 : 0 < x.fst := (mem_normalHalfSpace 0 x).1 hx
    rw [stdSpatialKernel_eq_stdKernelProfile hx0 w]
    exact stdKernelProfile_nonneg
      ((mem_normalHalfSpace 0 _).2 (by change 0 < x.fst - (0 : ℝ); linarith))
  have hint_ker : ∀ x ∈ Ω, Integrable (fun w : E ↦ stdSpatialKernel x w) volume := fun x hx ↦ by
    simpa only [mul_one] using integrable_stdSpatialKernel_mul_of_continuous
      (g₀ := fun _ ↦ (1 : ℝ)) continuous_const ((mem_normalHalfSpace 0 x).1 hx)
  refine ⟨hcd2, fun x hx ↦ (hD3 x hx).differentiableAt, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; have hx0 : 0 < x.fst := (mem_normalHalfSpace 0 x).1 hx
    calc |halfSpaceMollifierCore g₀ x|
        = ‖∫ w : E, stdSpatialKernel x w * g₀ w‖ := by
          rw [halfSpaceMollifierCore_apply, Real.norm_eq_abs]
      _ ≤ ∫ w : E, ‖stdSpatialKernel x w * g₀ w‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w : E, M * stdSpatialKernel x w := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((hint_ker x hx).const_mul M) (ae_of_all _ fun w ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg x hx w), mul_comm]
          exact mul_le_mul_of_nonneg_right (hg₀_bdd w) (hK_nonneg x hx w)
      _ = M := by rw [integral_const_mul, integral_stdSpatialKernel_eq_one hx0, mul_one]
  · intro x hx; have hx0 : 0 < x.fst := (mem_normalHalfSpace 0 x).1 hx
    have hdiff : halfSpaceMollifierCore g₀ x - g₀ x.snd =
        ∫ w : E, stdSpatialKernel x w * (g₀ w - g₀ x.snd) := by
      have hconst : g₀ x.snd = ∫ w : E, stdSpatialKernel x w * g₀ x.snd := by
        rw [integral_mul_const, integral_stdSpatialKernel_eq_one hx0, one_mul]
      have hsub := integral_sub (integrable_stdSpatialKernel_mul_of_continuous hg₀_cont hx0)
        ((hint_ker x hx).mul_const (g₀ x.snd))
      conv_lhs => rw [halfSpaceMollifierCore_apply, hconst, ← hsub]
      congr 1; funext w; ring
    rw [hdiff, ← Real.norm_eq_abs]
    calc ‖∫ w : E, stdSpatialKernel x w * (g₀ w - g₀ x.snd)‖
        ≤ ∫ w : E, ‖stdSpatialKernel x w * (g₀ w - g₀ x.snd)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w : E, (H * x.fst ^ (α : ℝ)) * stdSpatialKernel x w := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((hint_ker x hx).const_mul _) (ae_of_all _ fun w ↦ ?_)
          dsimp only
          by_cases hw : w ∈ closedBall x.snd x.fst
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg x hx w), mul_comm]
            exact mul_le_mul_of_nonneg_right ((hg₀_hol w x.snd).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_iff_norm.mp hw) α.coe_nonneg)
              hH)) (hK_nonneg x hx w)
          · rw [stdSpatialKernel_eq_zero_of_notMem_closedBall hx0 hw, zero_mul, norm_zero, mul_zero]
      _ = H * x.fst ^ (α : ℝ) := by
          rw [integral_const_mul, integral_stdSpatialKernel_eq_one hx0, mul_one]
  · intro x hx; rw [(hD1 x hx).fderiv]
    simpa only [Nat.cast_one] using norm_mollifier_integral_le 1 hH
      hΨ1_cd.continuousOn hΨ1_van hΨ1_zero hΨ1_bdd hg₀_cont hg₀_hol hx
  · intro x hx; rw [(hD2 x hx).fderiv]
    simpa only [Nat.cast_ofNat] using norm_mollifier_integral_le 2 hH
      hΨ2_cd.continuousOn hΨ2_van hΨ2_zero hΨ2_bdd hg₀_cont hg₀_hol hx
  · intro x hx; rw [(hD3 x hx).fderiv]
    simpa only [Nat.cast_ofNat] using norm_mollifier_integral_le 3 hH
      hΨ3_cd.continuousOn hΨ3_van hΨ3_zero hΨ3_bdd hg₀_cont hg₀_hol hx

end HolderBounds

end PaperLib.Analysis.Convolution
