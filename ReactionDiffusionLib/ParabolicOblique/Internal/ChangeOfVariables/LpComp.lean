/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# `L_p` bounds for compositions with an antilipschitz change of the space variables

For `Φ : ℝ^d → ℝ^d` antilipschitz with constant `L` (`|x − y| ≤ L |Φ x − Φ y|`, sup norm),
`|Φ⁻¹(A)| ≤ L^d |A|` (`volume_preimage_le_of_antilipschitz`, from the behaviour of the
`d`-dimensional Hausdorff measure, which is Lebesgue measure on `ℝ^d`). Hence for the map
`Ψ(t, x) = (t, Φ(x))` of `ℝ × ℝ^d` (`spaceMap Φ`), the push-forward of Lebesgue measure is
at most `L^d` times Lebesgue measure (`map_spaceMap_le`), and for any measurable `Ω`
`‖f ∘ Ψ‖_{L_p(Ψ⁻¹(Ω))} ≤ L^{d/p} ‖f‖_{L_p(Ω)}` (`eLpNorm_comp_spaceMap_le`).

No differentiability and no Jacobian is used. This is the measure-theoretic part of the
change of variables in `W^{1,2}_p` (Lemma T of the boundary-straightening argument).

## References

* See also L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  revised ed., CRC Press, 2015.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `|Φ⁻¹(A)| ≤ L^d |A|` for `Φ` antilipschitz with constant `L` on `ℝ^d`. -/
theorem volume_preimage_le_of_antilipschitz {Φ : (Fin d → ℝ) → Fin d → ℝ} {L : ℝ≥0}
    (hΦ : AntilipschitzWith L Φ) (s : Set (Fin d → ℝ)) :
    volume (Φ ⁻¹' s) ≤ (L : ℝ≥0∞) ^ (d : ℝ) * volume s := by
  have h := hΦ.hausdorffMeasure_preimage_le (d := ((Fintype.card (Fin d) : ℕ) : ℝ))
    (Nat.cast_nonneg _) s
  rw [hausdorffMeasure_pi_real] at h
  simpa using h

/-- The change of the space variables `Ψ(t, x) = (t, Φ(x))`. -/
def spaceMap (Φ : (Fin d → ℝ) → Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) :=
  (z.1, Φ z.2)

theorem measurable_spaceMap {Φ : (Fin d → ℝ) → Fin d → ℝ} (hΦ : Measurable Φ) :
    Measurable (spaceMap Φ) :=
  measurable_fst.prodMk (hΦ.comp measurable_snd)

/-- The push-forward of Lebesgue measure under `Ψ = (t, Φ)` is at most `L^d` times Lebesgue
measure. -/
theorem map_spaceMap_le {Φ : (Fin d → ℝ) → Fin d → ℝ} {L : ℝ≥0} (hΦm : Measurable Φ)
    (hΦ : AntilipschitzWith L Φ) :
    Measure.map (spaceMap Φ) volume ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) • (volume : Measure (ℝ × (Fin d → ℝ))) := by
  have hm := measurable_spaceMap hΦm
  have hC : (L : ℝ≥0∞) ^ (d : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply hm hs, smul_apply, smul_eq_mul, Measure.volume_eq_prod,
    Measure.prod_apply (hm hs), Measure.prod_apply hs, ← lintegral_const_mul' _ _ hC]
  refine lintegral_mono fun t => ?_
  have h := volume_preimage_le_of_antilipschitz hΦ (Prod.mk t ⁻¹' s)
  exact h

/-- `‖f ∘ Ψ‖_{L_p(Ψ⁻¹(Ω))} ≤ L^{d/p} ‖f‖_{L_p(Ω)}` for `Ψ = (t, Φ)`, `Φ` antilipschitz. -/
theorem eLpNorm_comp_spaceMap_le {Φ : (Fin d → ℝ) → Fin d → ℝ} {L : ℝ≥0}
    (hΦm : Measurable Φ) (hΦ : AntilipschitzWith L Φ) {Ω : Set (ℝ × (Fin d → ℝ))}
    (hΩ : MeasurableSet Ω) {p : ℝ≥0∞} (hp : p ≠ ∞) {f : ℝ × (Fin d → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    eLpNorm (fun z => f (spaceMap Φ z)) p (volume.restrict (spaceMap Φ ⁻¹' Ω)) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal * eLpNorm f p (volume.restrict Ω) := by
  have hm := measurable_spaceMap hΦm
  set C : ℝ≥0∞ := (L : ℝ≥0∞) ^ (d : ℝ)
  have hle : Measure.map (spaceMap Φ) (volume.restrict (spaceMap Φ ⁻¹' Ω)) ≤
      C • volume.restrict Ω := by
    rw [← Measure.restrict_map hm hΩ, ← Measure.restrict_smul]
    exact Measure.restrict_mono subset_rfl (map_spaceMap_le hΦm hΦ)
  have hf' : AEStronglyMeasurable f
      (Measure.map (spaceMap Φ) (volume.restrict (spaceMap Φ ⁻¹' Ω))) :=
    hf.mono_ac (Measure.absolutelyContinuous_of_le_smul hle)
  have e := eLpNorm_map_measure (p := p) hf' hm.aemeasurable
  rw [Function.comp_def] at e
  rw [← e]
  calc _ ≤ eLpNorm f p (C • volume.restrict Ω) := eLpNorm_mono_measure _ hle
    _ = _ := by rw [eLpNorm_smul_measure_of_ne_top hp _ _ hf, smul_eq_mul]

/-- `f ∈ L_p(Ω)` implies `f ∘ Ψ ∈ L_p(Ψ⁻¹(Ω))`. -/
theorem MemLp.comp_spaceMap {Φ : (Fin d → ℝ) → Fin d → ℝ} {L : ℝ≥0}
    (hΦm : Measurable Φ) (hΦ : AntilipschitzWith L Φ) {Ω : Set (ℝ × (Fin d → ℝ))}
    (hΩ : MeasurableSet Ω) {p : ℝ≥0∞} (hp : p ≠ ∞) {f : ℝ × (Fin d → ℝ) → ℂ}
    (hf : MemLp f p (volume.restrict Ω)) :
    MemLp (fun z => f (spaceMap Φ z)) p (volume.restrict (spaceMap Φ ⁻¹' Ω)) := by
  have hC : (L : ℝ≥0∞) ^ (d : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top
  exact (eLpNorm_comp_spaceMap_le hΦm hΦ hΩ hp hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hC)
      hf.eLpNorm_lt_top)

/-- `f` a.e. strongly measurable on `Ω` implies `f ∘ Ψ` a.e. strongly measurable on
`Ψ⁻¹(Ω)`. -/
theorem AEStronglyMeasurable.comp_spaceMap {Φ : (Fin d → ℝ) → Fin d → ℝ} {L : ℝ≥0}
    (hΦm : Measurable Φ) (hΦ : AntilipschitzWith L Φ) {Ω : Set (ℝ × (Fin d → ℝ))}
    (hΩ : MeasurableSet Ω) {f : ℝ × (Fin d → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    AEStronglyMeasurable (fun z => f (spaceMap Φ z)) (volume.restrict (spaceMap Φ ⁻¹' Ω)) := by
  have hm := measurable_spaceMap hΦm
  have hle : Measure.map (spaceMap Φ) (volume.restrict (spaceMap Φ ⁻¹' Ω)) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) • volume.restrict Ω := by
    rw [← Measure.restrict_map hm hΩ, ← Measure.restrict_smul]
    exact Measure.restrict_mono subset_rfl (map_spaceMap_le hΦm hΦ)
  exact (hf.mono_ac (Measure.absolutelyContinuous_of_le_smul hle)).comp_aemeasurable
    hm.aemeasurable

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
