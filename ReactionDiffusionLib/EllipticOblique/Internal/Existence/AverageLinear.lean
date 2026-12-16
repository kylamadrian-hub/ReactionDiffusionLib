/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.Internal.Existence.Average

/-!
# Linearity of the weighted time average

`tavg` commutes with multiplication by functions of `x` (pointwise), and is additive almost
everywhere in `Ω` on `L_p(Q₀)`, `p ≥ 1`, when `Ω` has finite measure (the `t`-slices are then
integrable on `(0, 1)` for a.e. `x`).

## Main statements

* `tavg_mul_left`, `tavg_add_ae`, `tavg_sub_ae`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Exercise 5.2.3.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Existence

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal

variable {d : ℕ}

theorem tavg_mul_left (c : (Fin d → ℝ) → ℂ) (h : ℝ × (Fin d → ℝ) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tavg (fun z => c z.2 * h z) x = c (WithLp.ofLp x) * tavg h x := by
  simp only [tavg]
  rw [← integral_const_mul]
  congr 1
  funext t
  ring

/-- For `h ∈ L_p(Q₀)`, `p ≥ 1`, `|Ω| < ∞`: for a.e. `x ∈ Ω` the slice `t ↦ e^t h(t, x)` is
integrable on `(0, 1)`. -/
theorem ae_integrable_slice {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩ : volume Ω ≠ ∞) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)))) :
    ∀ᵐ x ∂(volume.restrict Ω), Integrable
      (fun t => (Real.exp t : ℂ) * h (t, WithLp.ofLp x)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  set S := Ioo (0 : ℝ) 1
  set Ω' : Set (Fin d → ℝ) := (WithLp.toLp 2) ⁻¹' Ω
  have hΩ' : MeasurableSet Ω' := (PiLp.volume_preserving_toLp (Fin d)).measurable hΩm
  have hvol : volume Ω' ≠ ∞ := by
    rwa [show Ω' = (WithLp.toLp 2) ⁻¹' Ω from rfl,
      (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hΩm.nullMeasurableSet]
  have hfin : IsFiniteMeasure ((volume.restrict S).prod (volume.restrict Ω')) := by
    have : IsFiniteMeasure (volume.restrict Ω') := isFiniteMeasure_restrict.2 hvol
    infer_instance
  have h1 : MemLp h p ((volume.restrict S).prod (volume.restrict Ω')) := by
    rw [← volume_restrict_Ioo_prod]
    exact hh.mono_measure (Measure.restrict_mono (Ioo_prod_subset_Q0 Ω) le_rfl)
  have h2 := (h1.integrable hp1).prod_left_ae
  have h3 : ∀ᵐ x ∂(volume.restrict Ω), Integrable (fun t => h (t, WithLp.ofLp x))
      (volume.restrict S) :=
    ((PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage hΩ').quasiMeasurePreserving.ae h2
  filter_upwards [h3] with x hx
  refine hx.bdd_mul (c := Real.exp 1) ?_ ?_
  · exact (Complex.continuous_ofReal.comp Real.continuous_exp).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le]
    exact Real.exp_le_exp.2 ht.2.le

theorem tavg_add_ae {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩ : volume Ω ≠ ∞) {h₁ h₂ : ℝ × (Fin d → ℝ) → ℂ}
    (h₁m : MemLp h₁ p (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))))
    (h₂m : MemLp h₂ p (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)))) :
    tavg (h₁ + h₂) =ᵐ[volume.restrict Ω] tavg h₁ + tavg h₂ := by
  filter_upwards [ae_integrable_slice hp1 hΩm hΩ h₁m, ae_integrable_slice hp1 hΩm hΩ h₂m]
    with x hx₁ hx₂
  simp only [tavg, Pi.add_apply, mul_add]
  exact integral_add hx₁ hx₂

theorem tavg_sub_ae {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩ : volume Ω ≠ ∞) {h₁ h₂ : ℝ × (Fin d → ℝ) → ℂ}
    (h₁m : MemLp h₁ p (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))))
    (h₂m : MemLp h₂ p (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)))) :
    tavg (h₁ - h₂) =ᵐ[volume.restrict Ω] tavg h₁ - tavg h₂ := by
  filter_upwards [ae_integrable_slice hp1 hΩm hΩ h₁m, ae_integrable_slice hp1 hΩm hΩ h₂m]
    with x hx₁ hx₂
  simp only [tavg, Pi.sub_apply, mul_sub]
  exact integral_sub hx₁ hx₂

end ReactionDiffusionLib.EllipticOblique.Existence

end
