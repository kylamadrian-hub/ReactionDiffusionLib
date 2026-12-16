/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.Internal.Existence.TimeDeriv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weighted time averages on `Q₀ = (0, ∞) × Ω`

For `h` on `ℝ × ℝ^d` let `tavg h (x) = ∫_0^1 e^t h(t, x) dt` (`x ∈ EuclideanSpace ℝ (Fin d)`).
The `L_p` bound `‖tavg h‖_{L_p(Ω)} ≤ e ‖h‖_{L_p(Q₀)}` (`eLpNorm_tavg_le`, `1 ≤ p < ∞`) follows
from `|∫_0^1 e^t h dt| ≤ e ∫_0^1 |h| dt`, Jensen's inequality on the probability space `(0, 1)`
and Tonelli. It is the estimate behind steps (i).3–(i).5 of the derivation
(existence part of `elliptic_obliqueRobin_W2p`): the averages of the `W^{1,2}_p` approximants of a
solution converge in `L_p(Ω)`.

## Main statements

* `tavg`, `eLpNorm_tavg_le`.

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

/-- The weighted time average `x ↦ ∫_0^1 e^t h(t, x) dt`. -/
noncomputable def tavg (h : ℝ × (Fin d → ℝ) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ t in Ioo (0 : ℝ) 1, (Real.exp t : ℂ) * h (t, WithLp.ofLp x)

instance isProbabilityMeasure_Ioo01 : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioo]⟩

/-- `|∫_0^1 e^t h dt| ≤ e ∫_0^1 |h| dt`. -/
theorem enorm_tavg_le (h : ℝ × (Fin d → ℝ) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖tavg h x‖ₑ ≤ ENNReal.ofReal (Real.exp 1) *
      ∫⁻ t in Ioo (0 : ℝ) 1, ‖h (t, WithLp.ofLp x)‖ₑ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  rw [eNorm_mul]
  gcongr
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ht.2.le)

/-- Jensen on `(0, 1)`: `(∫_0^1 f)^q ≤ ∫_0^1 f^q` for `q ≥ 1`. -/
theorem lintegral_Ioo01_rpow_le {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioo (0 : ℝ) 1))) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ t in Ioo (0 : ℝ) 1, f t) ^ q ≤ ∫⁻ t in Ioo (0 : ℝ) 1, f t ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le one_pos hq (volume.restrict (Ioo (0 : ℝ) 1))
    hf.aestronglyMeasurable
  simp only [eLpNorm', eNorm_eq_self, ENNReal.rpow_one, div_one] at h
  calc (∫⁻ t in Ioo (0 : ℝ) 1, f t) ^ q
      ≤ ((∫⁻ t in Ioo (0 : ℝ) 1, f t ^ q) ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow h hq0.le
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, f t ^ q := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

theorem Ioo_prod_subset_Q0 (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Ioo (0 : ℝ) 1 ×ˢ ((WithLp.toLp 2) ⁻¹' Ω) ⊆ parabolicCyl Ω ((0 : ℝ) : WithBot ℝ) :=
  fun _ hz => mem_Q0.2 ⟨hz.1.1, hz.2⟩

theorem volume_restrict_Ioo_prod (Ω' : Set (Fin d → ℝ)) :
    volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ω') =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω') := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- Transport of set integrals from `EuclideanSpace` to `Fin d → ℝ`. -/
theorem setLIntegral_ofLp {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω)
    {G : (Fin d → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x in Ω, G (WithLp.ofLp x) = ∫⁻ y in (WithLp.toLp 2) ⁻¹' Ω, G y := by
  have hΩ' : MeasurableSet ((WithLp.toLp 2) ⁻¹' Ω : Set (Fin d → ℝ)) :=
    (PiLp.volume_preserving_toLp (Fin d)).measurable hΩm
  rw [← lintegral_indicator hΩm, ← lintegral_indicator hΩ']
  rw [← (PiLp.volume_preserving_ofLp (Fin d)).lintegral_comp (hG.indicator hΩ')]
  rfl

/-- **`L_p` bound for the time average**, strongly measurable case. -/
theorem eLpNorm_tavg_le_of_stronglyMeasurable {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : StronglyMeasurable h) :
    eLpNorm (tavg h) p (volume.restrict Ω) ≤
      ENNReal.ofReal (Real.exp 1) * eLpNorm h p (volume.restrict
        (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set P := p.toReal with hP
  have hP1 : 1 ≤ P := by
    rw [hP]
    have := ENNReal.toReal_mono hp hp1
    simpa using this
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  set E := ENNReal.ofReal (Real.exp 1)
  set S := Ioo (0 : ℝ) 1
  set Ω' : Set (Fin d → ℝ) := (WithLp.toLp 2) ⁻¹' Ω
  have hΩ' : MeasurableSet Ω' := (PiLp.volume_preserving_toLp (Fin d)).measurable hΩm
  have hm : Measurable fun z => ‖h z‖ₑ ^ P := hh.measurable.eNorm.pow_const P
  have key : ∫⁻ x in Ω, ‖tavg h x‖ₑ ^ P ≤
      E ^ P * ∫⁻ z in parabolicCyl Ω ((0 : ℝ) : WithBot ℝ), ‖h z‖ₑ ^ P := by
    calc ∫⁻ x in Ω, ‖tavg h x‖ₑ ^ P
        ≤ ∫⁻ x in Ω, (E * ∫⁻ t in S, ‖h (t, WithLp.ofLp x)‖ₑ) ^ P :=
          lintegral_mono fun x => ENNReal.rpow_le_rpow (enorm_tavg_le h x) hP0.le
      _ = E ^ P * ∫⁻ x in Ω, (∫⁻ t in S, ‖h (t, WithLp.ofLp x)‖ₑ) ^ P := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le]
          exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hP0.le
            ENNReal.ofReal_ne_top)
      _ ≤ E ^ P * ∫⁻ x in Ω, ∫⁻ t in S, ‖h (t, WithLp.ofLp x)‖ₑ ^ P := by
          gcongr with x
          exact lintegral_Ioo01_rpow_le
            (hh.measurable.eNorm.comp measurable_prodMk_right).aemeasurable hP1
      _ = E ^ P * ∫⁻ y in Ω', ∫⁻ t in S, ‖h (t, y)‖ₑ ^ P := by
          congr 1
          exact setLIntegral_ofLp hΩm (hm.lintegral_prod_left'.comp measurable_id)
      _ = E ^ P * ∫⁻ z in S ×ˢ Ω', ‖h z‖ₑ ^ P := by
          rw [volume_restrict_Ioo_prod, lintegral_prod_symm _ hm.aemeasurable]
      _ ≤ E ^ P * ∫⁻ z in parabolicCyl Ω ((0 : ℝ) : WithBot ℝ), ‖h z‖ₑ ^ P := by
          gcongr
          exact Ioo_prod_subset_Q0 Ω
  have hmeas : StronglyMeasurable (tavg h) := by
    have hF : StronglyMeasurable (Function.uncurry fun (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) =>
        (Real.exp t : ℂ) * h (t, WithLp.ofLp x)) :=
      ((Complex.continuous_ofReal.comp Real.continuous_exp).comp
        continuous_snd).stronglyMeasurable.mul (hh.comp_measurable
          (measurable_snd.prodMk ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_fst)))
    exact hF.integral_prod_right
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hh.aestronglyMeasurable]
  calc (∫⁻ x in Ω, ‖tavg h x‖ₑ ^ P) ^ (1 / P)
      ≤ (E ^ P * ∫⁻ z in parabolicCyl Ω ((0 : ℝ) : WithBot ℝ), ‖h z‖ₑ ^ P) ^ (1 / P) :=
        ENNReal.rpow_le_rpow key (by positivity)
    _ = E * (∫⁻ z in parabolicCyl Ω ((0 : ℝ) : WithBot ℝ), ‖h z‖ₑ ^ P) ^ (1 / P) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hP0.ne', ENNReal.rpow_one]

/-- The time average depends only on the class of `h` in `L^0(Q₀)`. -/
theorem tavg_ae_congr {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω)
    {h h' : ℝ × (Fin d → ℝ) → ℂ}
    (he : h =ᵐ[volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))] h') :
    tavg h =ᵐ[volume.restrict Ω] tavg h' := by
  set S := Ioo (0 : ℝ) 1
  set Ω' : Set (Fin d → ℝ) := (WithLp.toLp 2) ⁻¹' Ω
  have hΩ' : MeasurableSet Ω' := (PiLp.volume_preserving_toLp (Fin d)).measurable hΩm
  have h1 : ∀ᵐ z ∂(volume.restrict S).prod (volume.restrict Ω'), h z = h' z := by
    rw [← volume_restrict_Ioo_prod]
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_prod_subset_Q0 Ω) he
  have h2 : ∀ᵐ z ∂(volume.restrict Ω').prod (volume.restrict S), h z.swap = h' z.swap :=
    (Measure.measurePreserving_swap.quasiMeasurePreserving).ae h1
  have h3 := Measure.ae_ae_of_ae_prod h2
  have h4 : ∀ᵐ x ∂(volume.restrict Ω), ∀ᵐ t ∂(volume.restrict S),
      h (t, WithLp.ofLp x) = h' (t, WithLp.ofLp x) :=
    ((PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage hΩ').quasiMeasurePreserving.ae h3
  filter_upwards [h4] with x hx
  refine integral_congr_ae ?_
  filter_upwards [hx] with t ht
  rw [ht]

/-- **`L_p` bound for the time average**: `‖tavg h‖_{L_p(Ω)} ≤ e ‖h‖_{L_p(Q₀)}`. -/
theorem eLpNorm_tavg_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : AEStronglyMeasurable h (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)))) :
    eLpNorm (tavg h) p (volume.restrict Ω) ≤
      ENNReal.ofReal (Real.exp 1) * eLpNorm h p (volume.restrict
        (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))) := by
  rw [eLpNorm_congr_ae (tavg_ae_congr hΩm hh.ae_eq_mk), eLpNorm_congr_ae hh.ae_eq_mk]
  exact eLpNorm_tavg_le_of_stronglyMeasurable hp1 hp hΩm hh.stronglyMeasurable_mk

end ReactionDiffusionLib.EllipticOblique.Existence

end
