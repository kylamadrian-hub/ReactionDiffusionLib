/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.GreenOp
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11Bound
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11Kernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Provider of Krylov, Lemma 2.2.11 (i)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_lemma_2_2_11_i`; exports
`ReactionDiffusionLib.Proof.krylov_lemma_2_2_11_i` with exactly the type of that statement.

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §2, p. 55: "**11. Lemma.** Let `λ > 0` and `p ∈ [1,∞)`. [...] (i) The operator `𝒢_λ`
is a bounded operator acting from `𝓛_p(ℝ^{d+1}_T)` into `𝓛_p(ℝ^{d+1}_T)` and its norm is not
greater than `λ^{−1}`."

Proof. `f` is replaced by the measurable function `g = 1_{ℝ^{d+1}_T} f̃`, where `f̃` is a
measurable representative of `f` on `ℝ^{d+1}_T`. At points of `ℝ^{d+1}_T` the integral (6) only
uses values of `f` on `ℝ^{d+1}_T`, and the change of variables `(r, y) ↦ (t + r, x − y)` preserves
Lebesgue measure, so the integrands for `f` and `g` agree almost everywhere and `𝒢_λ f = 𝒢_λ g`
on `ℝ^{d+1}_T`. For `g` the estimate on `ℝ^{d+1}` is
`ReactionDiffusionLib.Krylov.Lemma2211.lintegral_rpow_greenOp_le` (Jensen and Tonelli; Krylov's
proof, Remark 2.1.5, pp. 49–50, uses Minkowski's inequality instead).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Chapter 2, §2, Lemma 2.2.11.
-/

@[expose] public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory Set ReactionDiffusionLib.Krylov ReactionDiffusionLib.Krylov.Lemma2211
open scoped ENNReal

/-- **Krylov, Lemma 2.2.11 (i) (p. 55).** -/
theorem krylov_lemma_2_2_11_i (d : ℕ) {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p < ⊤)
    (T : WithBot ℝ) (f : ℝ × (Fin d → ℝ) → ℂ)
    (hf : MemLp f p (volume.restrict (halfSpace d T))) :
    (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
      Integrable (fun q : ℝ × (Fin d → ℝ) => (Real.exp (-(lam * q.1)) : ℂ) *
          (f (z.1 + q.1, z.2 - q.2) * (heatKernelP a z.1 (z.1 + q.1) q.2 : ℂ)))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ)))) ∧
    MemLp (greenOp a lam f) p (volume.restrict (halfSpace d T)) ∧
    eLpNorm (greenOp a lam f) p (volume.restrict (halfSpace d T)) ≤
      ENNReal.ofReal lam⁻¹ * eLpNorm f p (volume.restrict (halfSpace d T)) := by
  set H := halfSpace d T with hHdef
  set ν := (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ)) with hνdef
  have hH : MeasurableSet H := measurableSet_halfSpace d T
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hpr : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp'.ne hp
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le one_pos hpr
  -- a measurable representative vanishing off `ℝ^{d+1}_T`
  set g : ℝ × (Fin d → ℝ) → ℂ := H.indicator (hf.aestronglyMeasurable.mk f) with hgdef
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator hH
  have hfg : f =ᵐ[volume.restrict H] g := by
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk, ae_restrict_mem hH] with z h1 h2
    rw [hgdef, indicator_of_mem h2]
    exact h1
  have hfg' : ∀ᵐ w ∂(volume : Measure (ℝ × (Fin d → ℝ))), w ∈ H → f w = g w :=
    (ae_restrict_iff' hH).1 hfg
  -- the integrands for `f` and `g` agree a.e.
  have hνeq : ν = (volume : Measure (ℝ × (Fin d → ℝ))).restrict (Ioi 0 ×ˢ univ) := by
    rw [hνdef, ← Measure.restrict_univ (μ := (volume : Measure (Fin d → ℝ))),
      Measure.prod_restrict]
    rfl
  have hν : ν ≪ volume := by
    rw [hνeq]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hpos : ∀ᵐ q ∂ν, q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Fin d → ℝ)) := by
    rw [hνeq]
    exact ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)
  have hshift : ∀ z ∈ H, ∀ᵐ q ∂ν, f (z.1 + q.1, z.2 - q.2) = g (z.1 + q.1, z.2 - q.2) := by
    intro z hz
    have hmp : MeasurePreserving (fun q : ℝ × (Fin d → ℝ) => (z.1 + q.1, z.2 - q.2))
        volume volume :=
      (measurePreserving_add_left volume z.1).prod (Measure.measurePreserving_sub_left volume z.2)
    have h1 := hmp.quasiMeasurePreserving.ae hfg'
    filter_upwards [hν.ae_le h1, hpos] with q hq hq2
    exact hq (mem_halfSpace_add hz hq2.1 _)
  -- `𝒢_λ f = 𝒢_λ g` on `ℝ^{d+1}_T`
  have hgreen : ∀ z ∈ H, greenOp a lam f z = greenOp a lam g z := by
    intro z hz
    have h := Measure.ae_ae_of_ae_prod (hshift z hz)
    simp only [greenOp]
    refine integral_congr_ae ?_
    filter_upwards [h] with r hr
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hr] with y hy
    have hy' : f (z.1 + r, z.2 - y) = g (z.1 + r, z.2 - y) := hy
    simp only [hy']
  have hgreen_ae : greenOp a lam f =ᵐ[volume.restrict H] greenOp a lam g :=
    ae_restrict_of_forall_mem hH hgreen
  -- measurability of `𝒢_λ g`
  have hGm : StronglyMeasurable (greenOp a lam g) := by
    have hm : Measurable fun v : ((ℝ × (Fin d → ℝ)) × ℝ) × (Fin d → ℝ) =>
        g (v.1.1.1 + v.1.2, v.1.1.2 - v.2) * (heatKernelP a v.1.1.1 (v.1.1.1 + v.1.2) v.2 : ℂ) :=
      (hg.comp (f := fun v : ((ℝ × (Fin d → ℝ)) × ℝ) × (Fin d → ℝ) =>
        (v.1.1.1 + v.1.2, v.1.1.2 - v.2)) (by fun_prop)).mul (Complex.measurable_ofReal.comp
        ((measurable_heatKernelP ha hκ).comp
          (f := fun v : ((ℝ × (Fin d → ℝ)) × ℝ) × (Fin d → ℝ) =>
            ((v.1.1.1, v.1.1.1 + v.1.2), v.2)) (by fun_prop)))
    have hin := hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Fin d → ℝ)))
    have hout : StronglyMeasurable fun w : (ℝ × (Fin d → ℝ)) × ℝ =>
        (Real.exp (-(lam * w.2)) : ℂ) * ∫ y : Fin d → ℝ,
          g (w.1.1 + w.2, w.1.2 - y) * (heatKernelP a w.1.1 (w.1.1 + w.2) y : ℂ) :=
      (Complex.measurable_ofReal.comp (by fun_prop)).stronglyMeasurable.mul hin
    exact hout.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  -- the `𝓛_p` norms
  have hgfin : eLpNorm g p (volume.restrict H) < ∞ := by
    rw [← eLpNorm_congr_ae hfg]
    exact hf
  have hgH : ∫⁻ z, ‖g z‖ₑ ^ p.toReal = ∫⁻ z in H, ‖g z‖ₑ ^ p.toReal := by
    rw [← lintegral_indicator hH]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ H
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, show g z = 0 from indicator_of_notMem hz _, eNorm_zero,
        ENNReal.zero_rpow_of_pos hpr0]
  have hgint : ∫⁻ z, ‖g z‖ₑ ^ p.toReal < ∞ := by
    rw [hgH]
    exact lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp'.ne hgfin
  have hbound : eLpNorm (greenOp a lam f) p (volume.restrict H) ≤
      ENNReal.ofReal lam⁻¹ * eLpNorm f p (volume.restrict H) := by
    rw [eLpNorm_congr_ae hgreen_ae, eLpNorm_congr_ae hfg,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne hGm.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp'.ne hg.aestronglyMeasurable]
    calc (∫⁻ z in H, ‖greenOp a lam g z‖ₑ ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∫⁻ z, ‖greenOp a lam g z‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
      _ ≤ (ENNReal.ofReal lam⁻¹ ^ p.toReal * ∫⁻ z, ‖g z‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (lintegral_rpow_greenOp_le ha hκ hlam hg hpr) (by positivity)
      _ = ENNReal.ofReal lam⁻¹ * (∫⁻ z in H, ‖g z‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
            ENNReal.rpow_rpow_inv hpr0.ne', hgH]
  refine ⟨?_, hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf), hbound⟩
  -- a.e. integrability of the integrand
  have hae := ae_lintegral_integrand_lt_top ha hκ hlam hg hpr hgint
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hH] with z hz hzH
  have hint : Integrable (integrand a lam g z) ν :=
    ⟨((measurable_integrand ha hκ lam hg).comp (f := fun q => (z, q))
      (by fun_prop)).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 hz⟩
  refine hint.congr ?_
  filter_upwards [hshift z hzH] with q hq
  simp only [integrand, hq]

end ReactionDiffusionLib.Proof

end
