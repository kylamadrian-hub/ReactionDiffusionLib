/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.TraceSegment
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.TraceZero
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Segment estimates on space-time cylinders (internal)

Space-time version of the segment estimate `PrincipalEigen.lintegral_enorm_le_of_vanish`, used to
show that a function in `W̊^{0,1}_q` of a cylinder (spatial derivatives only), continuous up to
the lateral boundary, vanishes there (`TraceCyl.lean`). For a `C¹` function `Φ` on `ℝ^N × ℝ`
vanishing at the points `(y − Lν, t)`, `y ∈ S`, `t ∈ I`, the estimate is applied on each time
slice and integrated in time (Tonelli):
`∫_{S × I} |Φ| ≤ L Σᵢ ∫_{B × I} |∂ᵢΦ|` (`lintegral_cyl_le_of_vanish`). Its limit form for
`W̊^{0,1}_q` data is `eLpNorm_one_le_of_cyl`.

## Main statements

* `lintegral_cyl_le_of_vanish`
* `eLpNorm_one_le_of_cyl`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen
open scoped ENNReal

variable {n : ℕ}

/-- The spatial derivative of a time slice. -/
theorem fderiv_slice {Φ : EuclideanSpace ℝ (Fin n) × ℝ → ℂ} (hΦ : Differentiable ℝ Φ)
    (t : ℝ) (z v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => Φ (y, t)) z v = fderiv ℝ Φ (z, t) (v, 0) := by
  have h := ((hΦ (z, t)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z t)).fderiv
  rw [show (fun y => Φ (y, t)) = Φ ∘ fun e => (e, t) from rfl, h]
  simp

/-- **Space-time segment estimate.** If `Φ ∈ C¹(ℝ^N × ℝ)` vanishes at `(y − Lν, t)` for
`y ∈ S`, `t ∈ I`, and the segments `y + (s − L)ν`, `0 < s ≤ L`, `y ∈ S`, stay in `B`, then
`∫_{S × I} |Φ| ≤ L Σᵢ ∫_{B × I} |∂ᵢΦ|`. -/
theorem lintegral_cyl_le_of_vanish {Φ : EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (hΦ : ContDiff ℝ 1 Φ) {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    {S B : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ} (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hI : MeasurableSet I)
    (h0 : ∀ y ∈ S, ∀ t ∈ I, Φ (y + (-L) • ν, t) = 0)
    (hSB : ∀ y ∈ S, ∀ s ∈ Ioc 0 L, y + (s - L) • ν ∈ B) :
    ∫⁻ X in S ×ˢ I, ‖Φ X‖ₑ ≤
      ENNReal.ofReal L * ∑ i, ∫⁻ X in B ×ˢ I, ‖fderiv ℝ Φ X (EuclideanSpace.single i 1, 0)‖ₑ := by
  have hd : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  have hslice : ∀ t, ContDiff ℝ 1 fun y : EuclideanSpace ℝ (Fin n) => Φ (y, t) := fun t =>
    hΦ.comp (contDiff_id.prodMk contDiff_const)
  have hm : ∀ i, Measurable fun X : EuclideanSpace ℝ (Fin n) × ℝ =>
      ‖fderiv ℝ Φ X (EuclideanSpace.single i 1, 0)‖ₑ := fun i =>
    (((hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const).eNorm).measurable
  have hm0 : Measurable fun X : EuclideanSpace ℝ (Fin n) × ℝ => ‖Φ X‖ₑ :=
    hΦ.continuous.eNorm.measurable
  have hprod : ∀ (A : Set (EuclideanSpace ℝ (Fin n))),
      (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).restrict (A ×ˢ I) =
        (volume.restrict A).prod (volume.restrict I) := fun A => by
    rw [Measure.prod_restrict]; rfl
  rw [hprod S, lintegral_prod_symm' _ hm0]
  calc ∫⁻ t in I, ∫⁻ y in S, ‖Φ (y, t)‖ₑ
      ≤ ∫⁻ t in I, ENNReal.ofReal L *
          ∑ i, ∫⁻ z in B, ‖fderiv ℝ Φ (z, t) (EuclideanSpace.single i 1, 0)‖ₑ := by
        refine setLIntegral_mono' hI fun t ht => ?_
        have := lintegral_enorm_le_of_vanish (hslice t) hν hL hS hB
          (fun y hy => h0 y hy t ht) hSB
        simpa only [fderiv_slice hd] using this
    _ = ENNReal.ofReal L *
          ∑ i, ∫⁻ t in I, ∫⁻ z in B, ‖fderiv ℝ Φ (z, t) (EuclideanSpace.single i 1, 0)‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_finsetSum _ fun i _ => ?_
        exact ((hm i).lintegral_prod_left' (μ := volume.restrict B)).comp measurable_id
    _ = ENNReal.ofReal L *
          ∑ i, ∫⁻ X in B ×ˢ I, ‖fderiv ℝ Φ X (EuclideanSpace.single i 1, 0)‖ₑ := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hprod B, lintegral_prod_symm' _ (hm i)]

/-- On a set of finite measure `T ⊆ Ω`, the `L¹(T)` norm is bounded by the `L^q(Ω)` norm times
`|T|^{1 − 1/q}` (any measure space). -/
theorem eLpNorm_one_restrict_le' {α : Type*} [MeasurableSpace α] {μ : Measure α} {Ω T : Set α}
    (hTΩ : T ⊆ Ω) {q : ℝ≥0∞} (hq : 1 ≤ q) {f : α → ℂ}
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
    eLpNorm f 1 (μ.restrict T) ≤ eLpNorm f q (μ.restrict Ω) * μ T ^ (1 - 1 / q.toReal) := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict T) hq
    (hf.mono_measure (Measure.restrict_mono hTΩ le_rfl))
  rw [Measure.restrict_apply_univ] at h1
  simp only [ENNReal.toReal_one, div_one] at h1
  exact h1.trans (mul_le_mul_left (eLpNorm_mono_measure _ (Measure.restrict_mono hTΩ le_rfl)) _)

/-- **Limit form of the space-time segment estimate.** Let `h ∈ W̊^{0,1}_q(U)` with spatial
derivatives `Dh` and approximants `φ k ∈ C¹` supported in `U` (`φ k → h`,
`∂ᵢ φ k → Dh i` in `L^q(U)`). If the points `(y − Lν, t)`, `y ∈ S`, `t ∈ I`, are outside `U`,
`S × I ⊆ U`, and the segments `y + (s − L)ν` stay in `B`, then
`‖h‖_{L¹(S × I)} ≤ L Σᵢ ‖Dᵢh‖_{L¹((B × I) ∩ U)}`. -/
theorem eLpNorm_one_le_of_cyl {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : MeasurableSet U)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {h : EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    {Dh : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ} {φ : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (hh : MemLp h q (volume.restrict U)) (hDh : ∀ i, MemLp (Dh i) q (volume.restrict U))
    (hφ : ∀ k, ContDiff ℝ 1 (φ k) ∧ tsupport (φ k) ⊆ U)
    (h0 : Tendsto (fun k => eLpNorm (φ k - h) q (volume.restrict U)) atTop (𝓝 0))
    (h1 : ∀ i, Tendsto (fun k => eLpNorm (fun X =>
      fderiv ℝ (φ k) X (EuclideanSpace.single i 1, 0) - Dh i X) q (volume.restrict U)) atTop
        (𝓝 0))
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    {S B : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ} (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hI : MeasurableSet I) (hSU : S ×ˢ I ⊆ U)
    (hSfin : volume (S ×ˢ I) ≠ ∞) (hBfin : volume (B ×ˢ I) ≠ ∞)
    (hout : ∀ y ∈ S, ∀ t ∈ I, (y + (-L) • ν, t) ∉ U)
    (hSB : ∀ y ∈ S, ∀ s ∈ Ioc 0 L, y + (s - L) • ν ∈ B) :
    eLpNorm h 1 (volume.restrict (S ×ˢ I)) ≤
      ENNReal.ofReal L * ∑ i, eLpNorm (Dh i) 1 (volume.restrict ((B ×ˢ I) ∩ U)) := by
  set θ : ℝ := 1 - 1 / q.toReal with hθ
  have hθ0 : 0 ≤ θ := by
    rw [hθ, sub_nonneg]
    rcases eq_or_ne q ∞ with rfl | hqt
    · simp
    · have h2 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqt hq
      simpa using one_div_le_one_div_of_le zero_lt_one h2
  set BI := B ×ˢ I with hBI
  have hBIm : MeasurableSet BI := hB.prod hI
  have hBUfin : volume (BI ∩ U) ≠ ∞ :=
    (measure_mono inter_subset_left).trans_lt hBfin.lt_top |>.ne
  have hpowS : volume (S ×ˢ I) ^ θ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hθ0 hSfin
  have hpowB : volume (BI ∩ U) ^ θ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hθ0 hBUfin
  have hφc : ∀ k, Continuous (φ k) := fun k => (hφ k).1.continuous
  have hdc : ∀ k i, Continuous fun X => fderiv ℝ (φ k) X (EuclideanSpace.single i (1 : ℝ), 0) :=
    fun k i => (((hφ k).1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hk : ∀ k, eLpNorm h 1 (volume.restrict (S ×ˢ I)) ≤
      ENNReal.ofReal L * ∑ i, (eLpNorm (Dh i) 1 (volume.restrict (BI ∩ U)) +
        eLpNorm (fun X => fderiv ℝ (φ k) X (EuclideanSpace.single i 1, 0) - Dh i X) q
          (volume.restrict U) * volume (BI ∩ U) ^ θ) +
      eLpNorm (φ k - h) q (volume.restrict U) * volume (S ×ˢ I) ^ θ := by
    intro k
    have e1 : eLpNorm h 1 (volume.restrict (S ×ˢ I)) ≤
        eLpNorm (φ k) 1 (volume.restrict (S ×ˢ I)) +
          eLpNorm (φ k - h) 1 (volume.restrict (S ×ˢ I)) := by
      have := eLpNorm_sub_le (μ := volume.restrict (S ×ˢ I)) (f := φ k) (g := φ k - h) le_rfl
      rwa [sub_sub_cancel] at this
    have e2 : eLpNorm (φ k - h) 1 (volume.restrict (S ×ˢ I)) ≤
        eLpNorm (φ k - h) q (volume.restrict U) * volume (S ×ˢ I) ^ θ :=
      eLpNorm_one_restrict_le' hSU hq ((hφc k).aestronglyMeasurable.sub hh.aestronglyMeasurable)
    have e3 : eLpNorm (φ k) 1 (volume.restrict (S ×ˢ I)) ≤ ENNReal.ofReal L *
        ∑ i, ∫⁻ X in BI, ‖fderiv ℝ (φ k) X (EuclideanSpace.single i 1, 0)‖ₑ := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hφc k).aestronglyMeasurable]
      refine lintegral_cyl_le_of_vanish (hφ k).1 hν hL hS hB hI (fun y hy t ht => ?_) hSB
      exact image_eq_zero_of_notMem_tsupport fun hmem => hout y hy t ht ((hφ k).2 hmem)
    have e4 : ∀ i, ∫⁻ X in BI, ‖fderiv ℝ (φ k) X (EuclideanSpace.single i 1, 0)‖ₑ ≤
        eLpNorm (Dh i) 1 (volume.restrict (BI ∩ U)) +
          eLpNorm (fun X => fderiv ℝ (φ k) X (EuclideanSpace.single i 1, 0) - Dh i X) q
            (volume.restrict U) * volume (BI ∩ U) ^ θ := by
      intro i
      have hzero : ∀ X ∉ U, ‖fderiv ℝ (φ k) X (EuclideanSpace.single i 1, 0)‖ₑ = 0 :=
        fun X hX => by rw [fderiv_of_notMem_tsupport ℝ fun hmem => hX ((hφ k).2 hmem)]; simp
      have hBU : ∫⁻ X in BI, ‖fderiv ℝ (φ k) X (EuclideanSpace.single i 1, 0)‖ₑ =
          ∫⁻ X in BI ∩ U, ‖fderiv ℝ (φ k) X (EuclideanSpace.single i 1, 0)‖ₑ := by
        rw [← lintegral_inter_add_sdiff _ BI hU]
        have : ∫⁻ X in BI \ U, ‖fderiv ℝ (φ k) X (EuclideanSpace.single i 1, 0)‖ₑ = 0 := by
          rw [← lintegral_zero (μ := volume.restrict (BI \ U))]
          exact setLIntegral_congr_fun (hBIm.diff hU) fun X hX => hzero X hX.2
        rw [this, add_zero]
      rw [hBU, ← eLpNorm_one_eq_lintegral_eNorm (hdc k i).aestronglyMeasurable]
      have hsplit : (fun X => fderiv ℝ (φ k) X (EuclideanSpace.single i 1, 0)) =
          Dh i + fun X => fderiv ℝ (φ k) X (EuclideanSpace.single i 1, 0) - Dh i X := by
        funext X; simp
      rw [hsplit]
      refine (eLpNorm_add_le le_rfl).trans (add_le_add le_rfl ?_)
      exact eLpNorm_one_restrict_le' inter_subset_right hq
        ((hdc k i).aestronglyMeasurable.sub (hDh i).aestronglyMeasurable)
    calc eLpNorm h 1 (volume.restrict (S ×ˢ I))
        ≤ eLpNorm (φ k) 1 (volume.restrict (S ×ˢ I)) +
            eLpNorm (φ k - h) 1 (volume.restrict (S ×ˢ I)) := e1
      _ ≤ _ := by
        refine add_le_add (e3.trans ?_) e2
        gcongr with i
        exact e4 i
  have hlim : Tendsto (fun k => ENNReal.ofReal L * ∑ i, (eLpNorm (Dh i) 1
      (volume.restrict (BI ∩ U)) + eLpNorm (fun X => fderiv ℝ (φ k) X
        (EuclideanSpace.single i 1, 0) - Dh i X) q (volume.restrict U) *
          volume (BI ∩ U) ^ θ) +
      eLpNorm (φ k - h) q (volume.restrict U) * volume (S ×ˢ I) ^ θ) atTop
      (𝓝 (ENNReal.ofReal L * ∑ i, eLpNorm (Dh i) 1 (volume.restrict (BI ∩ U)))) := by
    have hsum : Tendsto (fun k => ∑ i, (eLpNorm (Dh i) 1 (volume.restrict (BI ∩ U)) +
        eLpNorm (fun X => fderiv ℝ (φ k) X (EuclideanSpace.single i 1, 0) - Dh i X) q
          (volume.restrict U) * volume (BI ∩ U) ^ θ)) atTop
        (𝓝 (∑ i, eLpNorm (Dh i) 1 (volume.restrict (BI ∩ U)))) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
        (tendsto_const_nhds (x := eLpNorm (Dh i) 1 (volume.restrict (BI ∩ U)))).add
          (ENNReal.Tendsto.mul_const (h1 i) (Or.inr hpowB))
      simpa using this
    have h2 := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal L) hsum
      (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.mul_const h0 (Or.inr hpowS))
    simpa using h2
  exact ge_of_tendsto' hlim hk

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end

end
