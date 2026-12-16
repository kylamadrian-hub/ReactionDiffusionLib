/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The Tau Ceti contributors
(TauCeti/Analysis/Sobolev/Local/Reflection.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weighted reflection across a hyperplane and weak derivatives (internal)

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `ℓ` a
continuous linear functional and `ν` a vector with `ℓ ν = 1`. The normal dilation
`hdil ℓ ν s y = y + ((s - 1) ℓ y) ν` multiplies the normal coordinate by `s`
(`ℓ (hdil s y) = s ℓ y`), fixes the hyperplane `{ℓ = 0}` and has determinant `s`.

For weights `d j` and negative nodes `s j`, the reflection (`hrefl`)
`g̃ y = g y` for `ℓ y ≥ 0`, `g̃ y = ∑ j, d j • g (hdil (s j) y)` for `ℓ y < 0`
only samples `g` on the upper half-space. This file proves:

* `integrable_hrefl`, `eLpNorm_hrefl_le`: integrability and the `L^p` bound by the norm of `g` on
  the upper half-space;
* `hasWeakLineDerivOn_hrefl_tangent`: if `g'` is the weak derivative of `g` in a tangential
  direction `v` (`ℓ v = 0`) on the upper part of an open set `O`, then the reflection of `g'` is
  the weak derivative of the reflection of `g` on `O` (any weights);
* `hasWeakLineDerivOn_hrefl_normal`: in the normal direction `ν`, if `∑ j, d j = 1`, the
  reflection of `g'` with the weights `d j * s j` is the weak derivative of the reflection of `g`.

The condition on `O` is that the dilations map its lower part into `O`. With one node `-1` and
weight `1` this is the even reflection; with nodes `(-1, -1/2)` and weights `(-3, 4)` it is the
second-order reflection of Hestenes and Lions. This is a port of Tau Ceti's planar version
(`TauCeti.HasWeakLineDerivOn.planarReflection_one`, `TauCeti.HasWeakLineDerivOn.planarReflection_I`
in `TauCeti.Analysis.Sobolev.Local.Reflection`) to a hyperplane of a finite-dimensional space.

## References

* See also R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003.
* See also L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.Bounded

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Normal dilations -/

section Dilation

variable (ℓ : E →L[ℝ] ℝ) (ν : E)

/-- The normal dilation `y ↦ y + ((s - 1) ℓ y) ν`: multiplies the normal coordinate `ℓ` by `s` when
`ℓ ν = 1`. -/
def hdil (s : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + ((s - 1) • ℓ).smulRight ν

variable {ℓ ν}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hdil_apply (s : ℝ) (y : E) : hdil ℓ ν s y = y + ((s - 1) * ℓ y) • ν := by
  simp [hdil]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ell_hdil (hℓν : ℓ ν = 1) (s : ℝ) (y : E) : ℓ (hdil ℓ ν s y) = s * ℓ y := by
  rw [hdil_apply, map_add, map_smul, hℓν, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hdil_of_eq_zero (s : ℝ) {y : E} (hy : ℓ y = 0) : hdil ℓ ν s y = y := by
  simp [hdil_apply, hy]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hdil_of_ker (s : ℝ) {v : E} (hv : ℓ v = 0) : hdil ℓ ν s v = v :=
  hdil_of_eq_zero s hv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hdil_nu (hℓν : ℓ ν = 1) (s : ℝ) : hdil ℓ ν s ν = s • ν := by
  rw [hdil_apply, hℓν, mul_one]
  module

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hdil_hdil (hℓν : ℓ ν = 1) (s t : ℝ) (y : E) :
    hdil ℓ ν s (hdil ℓ ν t y) = hdil ℓ ν (s * t) y := by
  rw [hdil_apply, ell_hdil hℓν, hdil_apply, hdil_apply]
  module

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hdil_one (y : E) : hdil ℓ ν 1 y = y := by
  simp [hdil_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hdil_inv_hdil (hℓν : ℓ ν = 1) {s : ℝ} (hs : s ≠ 0) (y : E) :
    hdil ℓ ν s⁻¹ (hdil ℓ ν s y) = y := by
  rw [hdil_hdil hℓν, inv_mul_cancel₀ hs, hdil_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hdil_hdil_inv (hℓν : ℓ ν = 1) {s : ℝ} (hs : s ≠ 0) (y : E) :
    hdil ℓ ν s (hdil ℓ ν s⁻¹ y) = y := by
  rw [hdil_hdil hℓν, mul_inv_cancel₀ hs, hdil_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The normal dilation as a continuous linear equivalence (`s ≠ 0`). -/
def hdilEquiv (hℓν : ℓ ν = 1) {s : ℝ} (hs : s ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (hdil ℓ ν s) (hdil ℓ ν s⁻¹) (hdil_inv_hdil hℓν hs)
    (hdil_hdil_inv hℓν hs)

omit [MeasurableSpace E] [BorelSpace E] in
theorem det_hdil (hℓν : ℓ ν = 1) (s : ℝ) :
    LinearMap.det (hdil ℓ ν s : E →ₗ[ℝ] E) = s := by
  have h : (hdil ℓ ν s : E →ₗ[ℝ] E) =
      LinearMap.transvection (((s - 1) • ℓ : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) ν := by
    ext y
    simp [hdil_apply, LinearMap.transvection.apply]
  rw [h, LinearMap.transvection.det]
  simp [hℓν]

omit [FiniteDimensional ℝ E] in
theorem measurableEmbedding_hdil (hℓν : ℓ ν = 1) {s : ℝ} (hs : s ≠ 0) :
    MeasurableEmbedding (hdil ℓ ν s) :=
  (hdilEquiv hℓν hs).toHomeomorph.measurableEmbedding

variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem map_hdil (hℓν : ℓ ν = 1) {s : ℝ} (hs : s ≠ 0) :
    Measure.map (hdil ℓ ν s) μ = ENNReal.ofReal |s⁻¹| • μ := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar μ
    (f := (hdil ℓ ν s : E →ₗ[ℝ] E)) (by rw [det_hdil hℓν]; exact hs)
  rw [det_hdil hℓν] at h
  exact h

/-- **Change of variables for a normal dilation** on a preimage. -/
theorem setIntegral_comp_hdil (hℓν : ℓ ν = 1) {s : ℝ} (hs : s ≠ 0) (f : E → F) (A : Set E) :
    ∫ y in hdil ℓ ν s ⁻¹' A, f (hdil ℓ ν s y) ∂μ = |s|⁻¹ • ∫ y in A, f y ∂μ := by
  have he := measurableEmbedding_hdil hℓν hs
  rw [← he.integral_map, ← he.restrict_map, map_hdil μ hℓν hs, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

omit [NormedSpace ℝ F] in
theorem integrableOn_comp_hdil_iff (hℓν : ℓ ν = 1) {s : ℝ} (hs : s ≠ 0) {f : E → F}
    {A : Set E} :
    IntegrableOn (fun y => f (hdil ℓ ν s y)) (hdil ℓ ν s ⁻¹' A) μ ↔ IntegrableOn f A μ := by
  have he := measurableEmbedding_hdil hℓν hs
  rw [IntegrableOn, IntegrableOn, ← Function.comp_def, ← he.integrable_map_iff, ← he.restrict_map,
    map_hdil μ hℓν hs, Measure.restrict_smul]
  exact integrable_smul_measure (by simp [hs]) ENNReal.ofReal_ne_top

omit [NormedSpace ℝ F] in
theorem eLpNorm_comp_hdil (hℓν : ℓ ν = 1) {s : ℝ} (hs : s ≠ 0) {p : ℝ≥0∞} (hp : p ≠ ⊤)
    {f : E → F} {A : Set E} (hf : AEStronglyMeasurable f (μ.restrict A)) :
    eLpNorm (fun y => f (hdil ℓ ν s y)) p (μ.restrict (hdil ℓ ν s ⁻¹' A)) =
      ENNReal.ofReal |s⁻¹| ^ (1 / p).toReal * eLpNorm f p (μ.restrict A) := by
  have he := measurableEmbedding_hdil hℓν hs
  have h1 := he.eLpNorm_map_measure (g := f) (p := p) (μ := μ.restrict (hdil ℓ ν s ⁻¹' A))
  rw [← he.restrict_map, map_hdil μ hℓν hs, Measure.restrict_smul,
    eLpNorm_smul_measure_of_ne_top hp _ _ hf] at h1
  rw [smul_eq_mul] at h1
  rw [h1]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem preimage_hdil_pos (hℓν : ℓ ν = 1) {s : ℝ} (hs : s < 0) :
    hdil ℓ ν s ⁻¹' {y | 0 < ℓ y} = {y | ℓ y < 0} := by
  ext y
  simp only [mem_preimage, mem_ofPred_eq, ell_hdil hℓν]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    nlinarith
  · intro h
    nlinarith

theorem measure_ell_eq_zero (hℓν : ℓ ν = 1) : μ {y | ℓ y = 0} = 0 := by
  have h : {y | ℓ y = 0} = ((LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) : Set E) := by
    ext y; simp
  rw [h]
  refine Measure.addHaar_submodule μ _ fun htop => ?_
  have : ν ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := htop ▸ Submodule.mem_top
  simp [hℓν] at this

theorem ae_neg_compl_eq_pos (hℓν : ℓ ν = 1) :
    ({y | ℓ y < 0}ᶜ : Set E) =ᵐ[μ] {y | 0 < ℓ y} := by
  have h0 := measure_ell_eq_zero μ hℓν
  refine (ae_eq_set).2 ⟨measure_mono_null (fun y hy => ?_) h0,
    measure_mono_null (fun y hy => ?_) h0⟩
  · simp only [Set.mem_sdiff, mem_compl_iff, mem_ofPred_eq, not_lt] at hy
    exact le_antisymm hy.2 hy.1
  · simp only [Set.mem_sdiff, mem_compl_iff, mem_ofPred_eq, not_lt, not_le] at hy
    exact absurd hy.1 (not_lt.2 hy.2.le)

end Dilation

/-! ### The reflection -/

section Reflection

variable {ℓ : E →L[ℝ] ℝ} {ν : E} {k : ℕ}

/-- The reflection of `g` across `{ℓ = 0}` with weights `d j` at the normal dilations by the nodes
`s j`: `g y` for `0 ≤ ℓ y`, and `∑ j, d j • g (hdil (s j) y)` for `ℓ y < 0`. -/
def hrefl (ℓ : E →L[ℝ] ℝ) (ν : E) {k : ℕ} (d s : Fin k → ℝ) (g : E → F) (y : E) : F :=
  if 0 ≤ ℓ y then g y else ∑ j, d j • g (hdil ℓ ν (s j) y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hrefl_of_nonneg (d s : Fin k → ℝ) (g : E → F) {y : E} (hy : 0 ≤ ℓ y) :
    hrefl ℓ ν d s g y = g y := by simp [hrefl, hy]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hrefl_of_neg (d s : Fin k → ℝ) (g : E → F) {y : E} (hy : ℓ y < 0) :
    hrefl ℓ ν d s g y = ∑ j, d j • g (hdil ℓ ν (s j) y) := by simp [hrefl, not_le.2 hy]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hrefl_eq_indicator (d s : Fin k → ℝ) (g : E → F) :
    hrefl ℓ ν d s g = {y | 0 ≤ ℓ y}.indicator g +
      {y | ℓ y < 0}.indicator (fun y => ∑ j, d j • g (hdil ℓ ν (s j) y)) := by
  funext y
  by_cases hy : 0 ≤ ℓ y
  · simp [hrefl_of_nonneg d s g hy, hy, not_lt.2 hy]
  · simp [hrefl_of_neg d s g (not_le.1 hy), hy, not_le.1 hy]

omit [FiniteDimensional ℝ E] in
theorem measurableSet_ell_nonneg : MeasurableSet {y : E | 0 ≤ ℓ y} :=
  measurableSet_le measurable_const ℓ.continuous.measurable

omit [FiniteDimensional ℝ E] in
theorem measurableSet_ell_neg : MeasurableSet {y : E | ℓ y < 0} :=
  measurableSet_lt ℓ.continuous.measurable measurable_const

omit [FiniteDimensional ℝ E] in
theorem measurableSet_ell_pos : MeasurableSet {y : E | 0 < ℓ y} :=
  measurableSet_lt measurable_const ℓ.continuous.measurable

variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem ae_nonneg_eq_pos (hℓν : ℓ ν = 1) :
    ({y | 0 ≤ ℓ y} : Set E) =ᵐ[μ] {y | 0 < ℓ y} := by
  have h : ({y | 0 ≤ ℓ y} : Set E) = {y | ℓ y < 0}ᶜ := by
    ext y; simp
  rw [h]
  exact ae_neg_compl_eq_pos μ hℓν

omit [NormedSpace ℝ F] in
theorem integrableOn_comp_hdil_neg (hℓν : ℓ ν = 1) {s : ℝ} (hs : s < 0) {g : E → F}
    (hg : IntegrableOn g {y | 0 < ℓ y} μ) :
    IntegrableOn (fun y => g (hdil ℓ ν s y)) {y | ℓ y < 0} μ := by
  rw [← preimage_hdil_pos hℓν hs]
  exact (integrableOn_comp_hdil_iff μ hℓν hs.ne).2 hg

theorem integrable_hrefl (hℓν : ℓ ν = 1) {d s : Fin k → ℝ} (hs : ∀ j, s j < 0) {g : E → F}
    (hg : IntegrableOn g {y | 0 < ℓ y} μ) : Integrable (hrefl ℓ ν d s g) μ := by
  rw [hrefl_eq_indicator]
  refine Integrable.add ?_ ?_
  · exact (integrable_indicator_iff (measurableSet_ell_nonneg (ℓ := ℓ))).2
      (hg.congr_set_ae (ae_nonneg_eq_pos μ hℓν))
  · refine (integrable_indicator_iff (measurableSet_ell_neg (ℓ := ℓ))).2 ?_
    exact integrable_finsetSum _ fun j _ =>
      (integrableOn_comp_hdil_neg μ hℓν (hs j) hg).smul (d j)

omit [NormedSpace ℝ F] in
theorem aestronglyMeasurable_comp_hdil_neg (hℓν : ℓ ν = 1) {s : ℝ} (hs : s < 0) {g : E → F}
    (hg : AEStronglyMeasurable g (μ.restrict {y | 0 < ℓ y})) :
    AEStronglyMeasurable (fun y => g (hdil ℓ ν s y)) (μ.restrict {y | ℓ y < 0}) := by
  have he := measurableEmbedding_hdil hℓν hs.ne
  rw [← preimage_hdil_pos hℓν hs]
  have h : AEStronglyMeasurable g (Measure.map (hdil ℓ ν s)
      (μ.restrict (hdil ℓ ν s ⁻¹' {y | 0 < ℓ y}))) := by
    rw [← he.restrict_map, map_hdil μ hℓν hs.ne, Measure.restrict_smul]
    exact hg.smul_measure _
  exact he.aestronglyMeasurable_map_iff.1 h

/-- **`L^p` bound for the reflection** by the norm on the upper half-space. -/
theorem eLpNorm_hrefl_le (hℓν : ℓ ν = 1) {d s : Fin k → ℝ} (hs : ∀ j, s j < 0) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {g : E → F}
    (hg : AEStronglyMeasurable g (μ.restrict {y | 0 < ℓ y})) :
    eLpNorm (hrefl ℓ ν d s g) p μ ≤
      (1 + ∑ j, ‖d j‖ₑ * ENNReal.ofReal |(s j)⁻¹| ^ (1 / p).toReal) *
        eLpNorm g p (μ.restrict {y | 0 < ℓ y}) := by
  have hres := Measure.restrict_congr_set (μ := μ) (ae_nonneg_eq_pos μ hℓν)
  have hcomp := fun j => aestronglyMeasurable_comp_hdil_neg μ hℓν (hs j) hg
  rw [hrefl_eq_indicator]
  refine (eLpNorm_add_le hp1).trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_ell_nonneg (ℓ := ℓ)).nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_ell_neg (ℓ := ℓ)).nullMeasurableSet, hres]
  have hsum : eLpNorm (fun y => ∑ j, d j • g (hdil ℓ ν (s j) y)) p
      (μ.restrict {y | ℓ y < 0}) ≤
      ∑ j, ‖d j‖ₑ * ENNReal.ofReal |(s j)⁻¹| ^ (1 / p).toReal *
        eLpNorm g p (μ.restrict {y | 0 < ℓ y}) := by
    have hfun : (fun y => ∑ j, d j • g (hdil ℓ ν (s j) y)) =
        ∑ j, fun y => d j • g (hdil ℓ ν (s j) y) := by
      funext y; simp [Finset.sum_apply]
    rw [hfun]
    refine (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun j _ => ?_)
    refine le_of_eq ?_
    rw [show (fun y => d j • g (hdil ℓ ν (s j) y)) = d j • (fun y => g (hdil ℓ ν (s j) y)) from
      rfl, eLpNorm_const_smul, ← preimage_hdil_pos hℓν (hs j),
      eLpNorm_comp_hdil μ hℓν (hs j).ne hp hg, mul_assoc]
  calc eLpNorm g p (μ.restrict {y | 0 < ℓ y}) +
        eLpNorm (fun y => ∑ j, d j • g (hdil ℓ ν (s j) y)) p (μ.restrict {y | ℓ y < 0})
      ≤ eLpNorm g p (μ.restrict {y | 0 < ℓ y}) +
        ∑ j, ‖d j‖ₑ * ENNReal.ofReal |(s j)⁻¹| ^ (1 / p).toReal *
          eLpNorm g p (μ.restrict {y | 0 < ℓ y}) := add_le_add le_rfl hsum
    _ = _ := by rw [add_mul, one_mul, Finset.sum_mul]

/-- **Splitting a pairing with the reflection.** Against a bounded continuous `f` with compact
support, the reflection pairs as `h` on the upper half-space plus, for each node, the pairing of
`h` with the undilated factor, weighted by the inverse Jacobian. -/
theorem integral_smul_hrefl (hℓν : ℓ ν = 1) {d s : Fin k → ℝ} (hs : ∀ j, s j < 0) {h : E → F}
    (hh : IntegrableOn h {y | 0 < ℓ y} μ) {f : E → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    ∫ y, f y • hrefl ℓ ν d s h y ∂μ = (∫ y in {y | 0 < ℓ y}, f y • h y ∂μ) +
      ∑ j, (d j * |s j|⁻¹) •
        ∫ w in {y | 0 < ℓ y}, f (hdil ℓ ν (s j)⁻¹ w) • h w ∂μ := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  have hbdd {f' : E → ℝ} (hf' : Continuous f') (hC' : ∀ y, ‖f' y‖ ≤ C) {h' : E → F}
      {A : Set E} (hh' : IntegrableOn h' A μ) : IntegrableOn (fun y => f' y • h' y) A μ :=
    hh'.bdd_smul C hf'.aestronglyMeasurable.restrict (Eventually.of_forall hC')
  have hint : Integrable (fun y => f y • hrefl ℓ ν d s h y) μ := by
    have h1 := hbdd hf hC (A := univ) (integrable_hrefl μ hℓν hs (d := d) hh).integrableOn
    rwa [integrableOn_univ] at h1
  have hcopy (j : Fin k) :
      ∫ y in {y | ℓ y < 0}, f y • h (hdil ℓ ν (s j) y) ∂μ =
        |s j|⁻¹ • ∫ w in {y | 0 < ℓ y}, f (hdil ℓ ν (s j)⁻¹ w) • h w ∂μ := by
    rw [← setIntegral_comp_hdil μ hℓν (hs j).ne, preimage_hdil_pos hℓν (hs j)]
    refine setIntegral_congr_fun (measurableSet_ell_neg (ℓ := ℓ)) fun y _ => ?_
    simp only [hdil_inv_hdil hℓν (hs j).ne]
  have hcopyint (j : Fin k) :
      IntegrableOn (fun y => f y • h (hdil ℓ ν (s j) y)) {y | ℓ y < 0} μ := by
    have hC' : ∀ w, ‖f (hdil ℓ ν (s j)⁻¹ w)‖ ≤ C := fun w => hC _
    have hu := hbdd (hf.comp (hdil ℓ ν (s j)⁻¹).continuous) hC' hh
    rw [← integrableOn_comp_hdil_iff μ hℓν (hs j).ne, preimage_hdil_pos hℓν (hs j)] at hu
    refine hu.congr_fun (fun y _ => ?_) (measurableSet_ell_neg (ℓ := ℓ))
    simp only [Function.comp_apply, hdil_inv_hdil hℓν (hs j).ne]
  rw [← integral_add_compl (measurableSet_ell_neg (ℓ := ℓ)) hint, add_comm]
  congr 1
  · rw [setIntegral_congr_set (ae_neg_compl_eq_pos μ hℓν)]
    refine setIntegral_congr_fun (measurableSet_ell_pos (ℓ := ℓ)) fun y hy => ?_
    rw [hrefl_of_nonneg _ _ _ (le_of_lt hy)]
  · rw [setIntegral_congr_fun (measurableSet_ell_neg (ℓ := ℓ)) fun y hy => by
      rw [hrefl_of_neg _ _ _ hy, Finset.smul_sum]]
    rw [integral_finsetSum _ fun j _ => ?_]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [smul_comm (f _) (d j)]
      rw [integral_smul, hcopy, smul_smul]
    · simp_rw [smul_comm (f _) (d j)]
      exact (hcopyint j).smul (d j)

end Reflection

/-! ### Integration by parts up to the hyperplane -/

section IBP

variable {ℓ : E →L[ℝ] ℝ} {ν : E}

/-- The upper part `O ∩ {ℓ > 0}` of an open set, as an open set. -/
def upperOpens (ℓ : E →L[ℝ] ℝ) (O : Opens E) : Opens E :=
  ⟨(O : Set E) ∩ {y | 0 < ℓ y}, O.isOpen.inter (isOpen_lt continuous_const ℓ.continuous)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem coe_upperOpens (O : Opens E) : (upperOpens ℓ O : Set E) = (O : Set E) ∩ {y | 0 < ℓ y} := rfl

/-- The boundary-layer cut-off: zero where `(m + 1) ℓ ≤ 1`, one where `(m + 1) ℓ ≥ 2`. -/
def hcut (ℓ : E →L[ℝ] ℝ) (m : ℕ) (y : E) : ℝ :=
  Real.smoothTransition (((m : ℝ) + 1) * ℓ y - 1)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_hcut (m : ℕ) : ContDiff ℝ ∞ (hcut ℓ m) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul ℓ.contDiff).sub contDiff_const)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasFDerivAt_hcut (m : ℕ) (y : E) :
    HasFDerivAt (hcut ℓ m)
      ((deriv Real.smoothTransition (((m : ℝ) + 1) * ℓ y - 1) * ((m : ℝ) + 1)) • ℓ) y := by
  have h1 : HasFDerivAt (fun y => ((m : ℝ) + 1) * ℓ y - 1) (((m : ℝ) + 1) • ℓ) y :=
    (ℓ.hasFDerivAt.const_mul ((m : ℝ) + 1)).sub_const 1
  have h2 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (((m : ℝ) + 1) * ℓ y - 1)) (((m : ℝ) + 1) * ℓ y - 1) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _ |>.hasDerivAt
  have h3 := h2.comp_hasFDerivAt y h1
  rw [smul_smul] at h3
  exact h3

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hcut_eq_zero {m : ℕ} {y : E} (hy : ((m : ℝ) + 1) * ℓ y ≤ 1) : hcut ℓ m y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hcut_eq_one {m : ℕ} {y : E} (hy : 2 ≤ ((m : ℝ) + 1) * ℓ y) : hcut ℓ m y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_hcut_le (m : ℕ) (y : E) : ‖hcut ℓ m y‖ ≤ 1 := by
  unfold hcut
  rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tsupport_hcut_subset (m : ℕ) : tsupport (hcut ℓ m) ⊆ {y | 0 < ℓ y} := by
  have hcl : IsClosed {y : E | 1 ≤ ((m : ℝ) + 1) * ℓ y} :=
    isClosed_le continuous_const (continuous_const.mul ℓ.continuous)
  have hsub : tsupport (hcut ℓ m) ⊆ {y : E | 1 ≤ ((m : ℝ) + 1) * ℓ y} := by
    refine closure_minimal (fun y hy => ?_) hcl
    by_contra h
    exact hy (hcut_eq_zero (le_of_lt (not_le.1 h)))
  intro y hy
  have h := hsub hy
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  exact pos_of_mul_pos_right (lt_of_lt_of_le one_pos h) hm.le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem eventually_hcut_arg {y : E} (hy : 0 < ℓ y) :
    ∀ᶠ m : ℕ in atTop, 1 < ((m : ℝ) + 1) * ℓ y - 1 := by
  have h : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * ℓ y - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hy)
  exact h.eventually_gt_atTop 1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A differentiable function vanishing on the hyperplane `{ℓ = 0}` is bounded by
`M ‖ν‖ ℓ` on the upper half-space, `M` a bound of its derivative. -/
theorem abs_le_of_eq_zero_on_hyperplane (hℓν : ℓ ν = 1) {M : ℝ} {χ : E → ℝ}
    (hχ : Differentiable ℝ χ) (hM : ∀ y, ‖fderiv ℝ χ y‖ ≤ M)
    (hχ0 : ∀ y, ℓ y = 0 → χ y = 0) {y : E} (hy : 0 ≤ ℓ y) :
    |χ y| ≤ M * ‖ν‖ * ℓ y := by
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
    (fun z _ => hχ z) (fun z _ => hM z) convex_univ (mem_univ (y - ℓ y • ν)) (mem_univ y)
  have h0 : ℓ (y - ℓ y • ν) = 0 := by simp [hℓν]
  rw [hχ0 _ h0, sub_zero, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hy,
    Real.norm_eq_abs] at hmv
  linarith

variable (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- **Integration by parts up to the hyperplane.** Let `g'` be a weak derivative of `g` in the
direction `v` on the upper part of `O`, with `g` and `g'` integrable on the upper half-space.
Then the integration-by-parts identity on the upper half-space holds against every smooth
compactly supported `χ` whose support meets `{0 ≤ ℓ}` inside `O`, provided `v` is tangent to the
hyperplane or `χ` vanishes on it. -/
theorem setIntegral_fderiv_smul_eq_neg (hℓν : ℓ ν = 1) {O : Opens E} {g g' : E → F} {v : E}
    (hgW : HasWeakLineDerivOn μ (upperOpens ℓ O) g g' v)
    (hg : IntegrableOn g {y | 0 < ℓ y} μ) (hg' : IntegrableOn g' {y | 0 < ℓ y} μ)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ∩ {y | 0 ≤ ℓ y} ⊆ O) (hv : ℓ v = 0 ∨ ∀ y, ℓ y = 0 → χ y = 0) :
    ∫ y in {y | 0 < ℓ y}, fderiv ℝ χ y v • g y ∂μ =
      -∫ y in {y | 0 < ℓ y}, χ y • g' y ∂μ := by
  set H := {y : E | 0 < ℓ y}
  have hHm : MeasurableSet H := (measurableSet_ell_pos (ℓ := ℓ))
  have hint {f : E → ℝ} {h : E → F} (hh : IntegrableOn h H μ) (hf : Continuous f)
      (hfc : HasCompactSupport f) : IntegrableOn (fun y => f y • h y) H μ := by
    obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
    exact hh.bdd_smul C hf.aestronglyMeasurable.restrict (Eventually.of_forall hC)
  have hdχ : Continuous fun y => fderiv ℝ χ y v :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdst : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  set D : ℕ → E → ℝ := fun m y => χ y *
    (deriv Real.smoothTransition (((m : ℝ) + 1) * ℓ y - 1) * (((m : ℝ) + 1) * ℓ v)) with hD
  have hDc (m : ℕ) : Continuous (D m) :=
    hχ.continuous.mul ((hdst.comp ((continuous_const.mul ℓ.continuous).sub
      continuous_const)).mul continuous_const)
  have I1 : IntegrableOn (fun y => fderiv ℝ χ y v • g y) H μ :=
    hint hg hdχ (hχc.fderiv_apply (𝕜 := ℝ) v)
  have I3 : IntegrableOn (fun y => χ y • g' y) H μ := hint hg' hχ.continuous hχc
  have I1' (m : ℕ) : IntegrableOn (fun y => (hcut ℓ m y * fderiv ℝ χ y v) • g y) H μ :=
    hint hg ((contDiff_hcut m).continuous.mul hdχ) (hχc.fderiv_apply (𝕜 := ℝ) v).mul_left
  have I2 (m : ℕ) : IntegrableOn (fun y => D m y • g y) H μ :=
    hint hg (hDc m) hχc.mul_right
  -- The weak derivative identity, tested against `hcut m * χ`.
  have key (m : ℕ) : (∫ y in H, (hcut ℓ m y * fderiv ℝ χ y v) • g y ∂μ) +
      ∫ y in H, D m y • g y ∂μ = -∫ y in H, (hcut ℓ m y * χ y) • g' y ∂μ := by
    have hθs : tsupport (hcut ℓ m * χ) ⊆ (upperOpens ℓ O : Set E) := by
      intro y hy
      have h1 := tsupport_hcut_subset m (tsupport_mul_subset_left hy)
      have h2 := tsupport_mul_subset_right hy
      exact ⟨hχO ⟨h2, le_of_lt (show 0 < ℓ y from h1)⟩, h1⟩
    let θ : 𝓓(upperOpens ℓ O, ℝ) :=
      ⟨hcut ℓ m * χ, (contDiff_hcut m).mul hχ, hχc.mul_left, hθs⟩
    have hθ := hgW.integral_lineDeriv_smul_eq_neg_integral_smul θ
    have hcoe : ((θ : 𝓓(upperOpens ℓ O, ℝ)) : E → ℝ) = hcut ℓ m * χ := by
      simp [θ, TestFunction.coe_mk]
    have hld (y : E) : lineDeriv ℝ (hcut ℓ m * χ) y v =
        hcut ℓ m y * fderiv ℝ χ y v + D m y := by
      rw [((hasFDerivAt_hcut m y).mul (hχ.differentiable (by simp) y).hasFDerivAt
        ).hasLineDerivAt v |>.lineDeriv]
      simp only [hD, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [hcoe, hld, Pi.mul_apply] at hθ
    have hzero (y : E) (hy : y ∉ H) : hcut ℓ m y = 0 ∧ D m y = 0 := by
      have hy' : ℓ y ≤ 0 := not_lt.1 hy
      have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have harg : ((m : ℝ) + 1) * ℓ y - 1 < 0 := by nlinarith
      refine ⟨hcut_eq_zero (by nlinarith), ?_⟩
      simp [hD, Real.smoothTransition.deriv_of_neg harg]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := H)
        (f := fun y => (hcut ℓ m y * fderiv ℝ χ y v + D m y) • g y)
        fun y hy => by simp [hzero y hy],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := H)
        (f := fun y => (hcut ℓ m y * χ y) • g' y) fun y hy => by simp [hzero y hy]] at hθ
    rw [← integral_add (I1' m) (I2 m)]
    simpa only [add_smul] using hθ
  -- Pass to the limit `m → ∞` in each of the three integrals.
  have hlimH {f : E → F} (hf : IntegrableOn f H μ) :
      Tendsto (fun m : ℕ => ∫ y in H, hcut ℓ m y • f y ∂μ) atTop (𝓝 (∫ y in H, f y ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖f y‖)
      (fun m => ((contDiff_hcut m).continuous.aestronglyMeasurable).smul
        hf.aestronglyMeasurable) hf.norm (fun m => Eventually.of_forall fun y => ?_)
      ((ae_restrict_iff' hHm).2 (Eventually.of_forall fun y hy => ?_))
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_hcut_le m y)
    · exact tendsto_const_nhds.congr' <| (eventually_hcut_arg hy).mono fun m hm => by
        change f y = hcut ℓ m y • f y
        rw [hcut_eq_one (by linarith), one_smul]
  have h1 := hlimH I1
  have h3 := hlimH I3
  simp only [smul_smul] at h1 h3
  have h2 : Tendsto (fun m : ℕ => ∫ y in H, D m y • g y ∂μ) atTop (𝓝 0) := by
    rcases hv with hv | hχ0
    · simp [hD, hv]
    obtain ⟨B, hB⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
    obtain ⟨M, hM⟩ :=
      (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hχc.fderiv (𝕜 := ℝ))
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hbound : Integrable (fun y => (2 * (B * (M * ‖ν‖) * |ℓ v|)) * ‖g y‖)
        (μ.restrict H) := hg.norm.const_mul _
    have hlim := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : F)) _
      (fun m => (I2 m).aestronglyMeasurable) hbound (fun m => ?_)
      ((ae_restrict_iff' hHm).2 (Eventually.of_forall fun y hy => ?_))
    · simpa using hlim
    · refine (ae_restrict_iff' hHm).2 (Eventually.of_forall fun y hy => ?_)
      have hy : 0 < ℓ y := hy
      have hb0 : 0 ≤ 2 * (B * (M * ‖ν‖) * |ℓ v|) * ‖g y‖ := by positivity
      by_cases h2 : 2 < ((m : ℝ) + 1) * ℓ y
      · simpa [hD, Real.smoothTransition.deriv_of_one_lt
          (by linarith : 1 < ((m : ℝ) + 1) * ℓ y - 1)] using hb0
      push Not at h2
      rw [norm_smul]
      have hχy := abs_le_of_eq_zero_on_hyperplane hℓν (hχ.differentiable (by simp)) hM hχ0
        hy.le
      have hBy : ‖deriv Real.smoothTransition (((m : ℝ) + 1) * ℓ y - 1)‖ ≤ B := hB _
      simp only [hD, norm_mul, Real.norm_eq_abs] at hBy ⊢
      have hm : |(m : ℝ) + 1| = (m : ℝ) + 1 := abs_of_pos (by positivity)
      rw [hm]
      calc |χ y| * (|deriv Real.smoothTransition (((m : ℝ) + 1) * ℓ y - 1)| *
            (((m : ℝ) + 1) * |ℓ v|)) * ‖g y‖
          ≤ (M * ‖ν‖ * ℓ y) * (B * (((m : ℝ) + 1) * |ℓ v|)) * ‖g y‖ := by gcongr
        _ = B * (M * ‖ν‖) * |ℓ v| * ‖g y‖ * (((m : ℝ) + 1) * ℓ y) := by ring
        _ ≤ B * (M * ‖ν‖) * |ℓ v| * ‖g y‖ * 2 := by gcongr
        _ = 2 * (B * (M * ‖ν‖) * |ℓ v|) * ‖g y‖ := by ring
    · have hy : 0 < ℓ y := hy
      exact tendsto_const_nhds.congr' <| (eventually_hcut_arg hy).mono fun m hm => by
        simp [hD, Real.smoothTransition.deriv_of_one_lt hm]
  have hlim := h1.add h2
  rw [add_zero] at hlim
  exact tendsto_nhds_unique (hlim.congr key) h3.neg

end IBP

/-! ### Weak gluing across the hyperplane -/

section Gluing

variable {ℓ : E →L[ℝ] ℝ} {ν : E} {k : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fderiv_comp_hdil_apply {φ : E → ℝ} (hφd : Differentiable ℝ φ) (c : ℝ) (w v : E) :
    fderiv ℝ (fun w => φ (hdil ℓ ν c w)) w v = fderiv ℝ φ (hdil ℓ ν c w) (hdil ℓ ν c v) := by
  have h := ((hφd (hdil ℓ ν c w)).hasFDerivAt.comp w (hdil ℓ ν c).hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Undoing a node dilation on a function supported in `O` gives a function whose support meets
`{0 ≤ ℓ}` inside `O`, when the dilations map the lower part of `O` into `O`. -/
theorem tsupport_comp_hdil_inv_subset (hℓν : ℓ ν = 1) {s : ℝ} (hs : s < 0) {O : Set E}
    (hO : ∀ y ∈ O, ℓ y < 0 → hdil ℓ ν s y ∈ O) {φ : E → ℝ} (hφO : tsupport φ ⊆ O) :
    tsupport (fun w => φ (hdil ℓ ν s⁻¹ w)) ∩ {y | 0 ≤ ℓ y} ⊆ O := by
  rintro w ⟨hw, hw0⟩
  have hw' := tsupport_comp_subset_preimage φ (hdil ℓ ν s⁻¹).continuous hw
  have hz := hφO hw'
  have hz0 : ℓ (hdil ℓ ν s⁻¹ w) ≤ 0 := by
    rw [ell_hdil hℓν]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.2 hs).le hw0
  rcases hz0.lt_or_eq with hz0 | hz0
  · have := hO _ hz hz0
    rwa [hdil_hdil_inv hℓν hs.ne] at this
  · have : w = hdil ℓ ν s (hdil ℓ ν s⁻¹ w) := (hdil_hdil_inv hℓν hs.ne w).symm
    rw [this, hdil_of_eq_zero (ν := ν) _ hz0]
    exact hz

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Weak gluing in a tangential direction.** If `g'` is the weak derivative of `g` in a
direction `v` tangent to the hyperplane (`ℓ v = 0`) on the upper part of `O`, with `g`, `g'`
integrable on the upper half-space, and the node dilations map the lower part of `O` into `O`,
then for every choice of weights the reflection of `g'` is the weak derivative of the reflection
of `g` in the direction `v` on `O`. -/
theorem hasWeakLineDerivOn_hrefl_tangent (hℓν : ℓ ν = 1) {s : Fin k → ℝ} (hs : ∀ j, s j < 0)
    {O : Opens E} (hO : ∀ y ∈ O, ℓ y < 0 → ∀ j, hdil ℓ ν (s j) y ∈ O) {g g' : E → F} {v : E}
    (hv : ℓ v = 0) (hgW : HasWeakLineDerivOn μ (upperOpens ℓ O) g g' v)
    (hg : IntegrableOn g {y | 0 < ℓ y} μ) (hg' : IntegrableOn g' {y | 0 < ℓ y} μ)
    (d : Fin k → ℝ) :
    HasWeakLineDerivOn μ O (hrefl ℓ ν d s g) (hrefl ℓ ν d s g') v := by
  have := hgW.completeSpace
  refine (hasWeakLineDerivOn_iff
    ((integrable_hrefl μ hℓν hs hg).locallyIntegrable.locallyIntegrableOn _)
    ((integrable_hrefl μ hℓν hs hg').locallyIntegrable.locallyIntegrableOn _)).2
      fun φ hφ hφc hφO => ?_
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hdφ : Continuous fun y => fderiv ℝ φ y v :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  simp_rw [(hφd _).lineDeriv_eq_fderiv]
  rw [integral_smul_hrefl μ hℓν hs hg hdφ (hφc.fderiv_apply (𝕜 := ℝ) v),
    integral_smul_hrefl μ hℓν hs hg' hφ.continuous hφc,
    setIntegral_fderiv_smul_eq_neg μ hℓν hgW hg hg' hφ hφc
      (fun y hy => hφO hy.1) (Or.inl hv)]
  rw [neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_neg]
  congr 1
  have hψ := setIntegral_fderiv_smul_eq_neg μ hℓν hgW hg hg'
    (hφ.comp (hdil ℓ ν (s j)⁻¹).contDiff)
    (hφc.comp_homeomorph (hdilEquiv hℓν (inv_ne_zero (hs j).ne)).toHomeomorph)
    (tsupport_comp_hdil_inv_subset hℓν (hs j) (fun y hy hy0 => hO y hy hy0 j) hφO) (Or.inl hv)
  simp only [Function.comp_def, fderiv_comp_hdil_apply hφd, hdil_of_ker _ hv] at hψ
  exact hψ

/-- **Weak gluing in the normal direction.** If `g'` is the weak derivative of `g` in the
direction `ν` on the upper part of `O`, with `g`, `g'` integrable on the upper half-space, the
node dilations map the lower part of `O` into `O`, and the weights sum to one, then the
reflection of `g'` with the weights `d j * s j` is the weak derivative of the reflection of `g` in
the direction `ν` on `O`. -/
theorem hasWeakLineDerivOn_hrefl_normal (hℓν : ℓ ν = 1) {s : Fin k → ℝ} (hs : ∀ j, s j < 0)
    {O : Opens E} (hO : ∀ y ∈ O, ℓ y < 0 → ∀ j, hdil ℓ ν (s j) y ∈ O) {g g' : E → F}
    (hgW : HasWeakLineDerivOn μ (upperOpens ℓ O) g g' ν)
    (hg : IntegrableOn g {y | 0 < ℓ y} μ) (hg' : IntegrableOn g' {y | 0 < ℓ y} μ)
    {d : Fin k → ℝ} (hd : ∑ j, d j = 1) :
    HasWeakLineDerivOn μ O (hrefl ℓ ν d s g) (hrefl ℓ ν (fun j => d j * s j) s g') ν := by
  have := hgW.completeSpace
  set H := {y : E | 0 < ℓ y}
  refine (hasWeakLineDerivOn_iff
    ((integrable_hrefl μ hℓν hs hg).locallyIntegrable.locallyIntegrableOn _)
    ((integrable_hrefl μ hℓν hs hg').locallyIntegrable.locallyIntegrableOn _)).2
      fun φ hφ hφc hφO => ?_
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hdφ : Continuous fun y => fderiv ℝ φ y ν :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint {f : E → ℝ} {h : E → F} (hh : IntegrableOn h H μ) (hf : Continuous f)
      (hfc : HasCompactSupport f) : IntegrableOn (fun y => f y • h y) H μ := by
    obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
    exact hh.bdd_smul C hf.aestronglyMeasurable.restrict (Eventually.of_forall hC)
  simp_rw [(hφd _).lineDeriv_eq_fderiv]
  rw [integral_smul_hrefl μ hℓν hs hg hdφ (hφc.fderiv_apply (𝕜 := ℝ) ν),
    integral_smul_hrefl μ hℓν hs hg' hφ.continuous hφc]
  simp only [show {y : E | 0 < ℓ y} = H from rfl]
  -- Each reflected copy of `∂_ν φ` is a multiple of `∂_ν` of the undilated test function, and
  -- integration by parts applies to `φ` minus that test function, which vanishes on `{ℓ = 0}`.
  have hcopy (j : Fin k) :
      (d j * |s j|⁻¹) • ∫ w in H, fderiv ℝ φ (hdil ℓ ν (s j)⁻¹ w) ν • g w ∂μ =
        -(d j • ((∫ y in H, fderiv ℝ φ y ν • g y ∂μ) + (∫ y in H, φ y • g' y ∂μ) -
            ∫ w in H, φ (hdil ℓ ν (s j)⁻¹ w) • g' w ∂μ)) := by
    set c := s j
    have hc : c < 0 := hs j
    set ψ : E → ℝ := fun w => φ (hdil ℓ ν c⁻¹ w) with hψdef
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp (hdil ℓ ν c⁻¹).contDiff
    have hψc : HasCompactSupport ψ :=
      hφc.comp_homeomorph (hdilEquiv hℓν (inv_ne_zero hc.ne)).toHomeomorph
    have hψO := tsupport_comp_hdil_inv_subset hℓν hc (fun y hy hy0 => hO y hy hy0 j) hφO
    have hdψ (w : E) : fderiv ℝ ψ w ν = c⁻¹ * fderiv ℝ φ (hdil ℓ ν c⁻¹ w) ν := by
      rw [hψdef, fderiv_comp_hdil_apply hφd, hdil_nu hℓν, map_smul, smul_eq_mul]
    have hχ : ContDiff ℝ ∞ fun w => φ w - ψ w := hφ.sub hψ
    have hχc : HasCompactSupport fun w => φ w - ψ w := hφc.sub hψc
    have hχO : tsupport (fun w => φ w - ψ w) ∩ {y | 0 ≤ ℓ y} ⊆ O := by
      rintro w ⟨hw, hw0⟩
      have hw' : w ∈ tsupport φ ∪ tsupport ψ :=
        closure_minimal ((Function.support_sub _ _).trans
          (union_subset_union (subset_tsupport _) (subset_tsupport _)))
          ((isClosed_tsupport _).union (isClosed_tsupport _)) hw
      rcases hw' with hw' | hw'
      · exact hφO hw'
      · exact hψO ⟨hw', hw0⟩
    have hχ0 (y : E) (hy : ℓ y = 0) : φ y - ψ y = 0 := by
      simp [hψdef, hdil_of_eq_zero _ hy]
    have hIBP := setIntegral_fderiv_smul_eq_neg μ hℓν hgW hg hg' hχ hχc hχO (Or.inr hχ0)
    have hdχ (w : E) : fderiv ℝ (fun w => φ w - ψ w) w ν = fderiv ℝ φ w ν - fderiv ℝ ψ w ν := by
      rw [fderiv_fun_sub (hφd w) (hψ.differentiable (by simp) w)]
      rfl
    have hdψc : Continuous fun y => fderiv ℝ ψ y ν :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have iA : IntegrableOn (fun y => fderiv ℝ φ y ν • g y) H μ :=
      hint hg hdφ (hφc.fderiv_apply (𝕜 := ℝ) ν)
    have iP : IntegrableOn (fun y => fderiv ℝ ψ y ν • g y) H μ :=
      hint hg hdψc (hψc.fderiv_apply (𝕜 := ℝ) ν)
    have iB : IntegrableOn (fun y => φ y • g' y) H μ := hint hg' hφ.continuous hφc
    have iQ : IntegrableOn (fun y => ψ y • g' y) H μ := hint hg' hψ.continuous hψc
    simp only [hdχ, sub_smul] at hIBP
    rw [integral_sub iA iP, integral_sub iB iQ] at hIBP
    have hc0 : c ≠ 0 := hc.ne
    have hcoef : d j * |c|⁻¹ * c = -d j := by
      rw [abs_of_neg hc]
      field_simp
    have hscale : (fun w => fderiv ℝ φ (hdil ℓ ν c⁻¹ w) ν • g w) =
        fun w => c • (fderiv ℝ ψ w ν • g w) := by
      funext w
      rw [hdψ, smul_smul]
      field_simp
    have hP : ∫ y in H, fderiv ℝ ψ y ν • g y ∂μ =
        (∫ y in H, fderiv ℝ φ y ν • g y ∂μ) + (∫ y in H, φ y • g' y ∂μ) -
          ∫ w in H, ψ w • g' w ∂μ := by
      rw [← sub_eq_zero, ← neg_eq_zero, ← add_eq_zero_iff_eq_neg.2 hIBP]
      abel
    rw [hscale, integral_smul, smul_smul, hcoef, hP, neg_smul]
  have hcoef' (j : Fin k) : d j * s j * |s j|⁻¹ = -d j := by
    have hc := hs j
    have hc0 := hc.ne
    rw [abs_of_neg hc]
    field_simp
  simp only [hcopy, hcoef', neg_smul, Finset.sum_neg_distrib, smul_sub, smul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul, hd, one_smul]
  abel

end Gluing

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end
