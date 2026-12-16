/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.SliceSplit
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Almost every slice of the half-space cylinder

`sliceIncl k s w = (t, x)` with `x^k = s` and the other coordinates of `x` given by `w = (t, y)`
(`y ∈ ℝ^d`) is the inclusion of the slice `{x^k = s}` of `ℝ × ℝ^{d+1}`. With
`Q = {t > T, x^k > 0}` and `H = ℝ^{d+1}_T` (in the `d`-dimensional variables `(t, y)`):
* `ae_slice_of_ae`: a property holding a.e. in `Q` holds, for a.e. `s > 0`, a.e. on the slice;
* `aestronglyMeasurable_slice`, `memLp_slice`: a.e. slice of an a.e. strongly measurable
  (resp. `L_p(Q)`) function is a.e. strongly measurable (resp. in `L_p(H)`);
* `lintegral_neumannCyl_slice_ae`: Fubini on slices for a.e. measurable `F ≥ 0`;
* `exists_subseq_ae_slice`: from finitely many sequences converging in `L_p(Q)` one extracts a
  common subsequence converging in `L_p(H)` on almost every slice.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal

variable {d : ℕ}

/-- The inclusion of the slice `{x^k = s}`: `(t, y) ↦ (t, Fin.insertNth k s y)`. -/
def sliceIncl (k : Fin (d + 1)) (s : ℝ) (w : ℝ × (Fin d → ℝ)) : ℝ × (Fin (d + 1) → ℝ) :=
  (w.1, Fin.insertNth k s w.2)

theorem sliceIncl_eq (k : Fin (d + 1)) (s : ℝ) (w : ℝ × (Fin d → ℝ)) :
    sliceIncl k s w = (sliceSplit k).symm (s, w) := rfl

theorem measurable_sliceIncl (k : Fin (d + 1)) (s : ℝ) : Measurable (sliceIncl k s) :=
  (sliceSplit k).symm.measurable.comp measurable_prodMk_left

theorem continuous_sliceIncl (k : Fin (d + 1)) (s : ℝ) : Continuous (sliceIncl k s) := by
  refine continuous_fst.prodMk (continuous_pi fun j => ?_)
  refine Fin.succAboveCases k ?_ (fun i => ?_) j
  · simp only [Fin.insertNth_apply_same]; exact continuous_const
  · simp only [Fin.insertNth_apply_succAbove]; exact (continuous_apply i).comp continuous_snd

theorem neumannCyl_eq_preimage (k : Fin (d + 1)) (T : WithBot ℝ) :
    neumannCyl k T = (sliceSplit k) ⁻¹' (Ioi 0 ×ˢ halfSpace d T) := by
  ext z
  simp [neumannCyl, halfSpace, sliceSplit_apply, and_comm]

theorem sliceIncl_mem {k : Fin (d + 1)} {T : WithBot ℝ} {s : ℝ} (hs : 0 < s)
    {w : ℝ × (Fin d → ℝ)} (hw : w ∈ halfSpace d T) : sliceIncl k s w ∈ neumannCyl k T :=
  ⟨hw, by simp [sliceIncl, hs]⟩

/-- `vol|_Q` is carried to `vol|_{(0,∞)} ⊗ vol|_H` by `sliceSplit`. -/
theorem measurePreserving_sliceSplit_restrict (k : Fin (d + 1)) (T : WithBot ℝ) :
    MeasurePreserving (sliceSplit k).symm
      (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (halfSpace d T)))
      (volume.restrict (neumannCyl k T)) := by
  have h := (measurePreserving_sliceSplit k).restrict_preimage_emb
    (sliceSplit k).measurableEmbedding (Ioi 0 ×ˢ halfSpace d T)
  have hv : (volume : Measure (ℝ × (ℝ × (Fin d → ℝ)))).restrict (Ioi 0 ×ˢ halfSpace d T) =
      ((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (halfSpace d T)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [← neumannCyl_eq_preimage, hv] at h
  exact h.symm _

/-- A property a.e. in `Q` holds, for a.e. `s > 0`, a.e. on the slice `{x^k = s}`. -/
theorem ae_slice_of_ae (k : Fin (d + 1)) (T : WithBot ℝ) {P : ℝ × (Fin (d + 1) → ℝ) → Prop}
    (h : ∀ᵐ z ∂volume.restrict (neumannCyl k T), P z) :
    ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi 0), ∀ᵐ w ∂volume.restrict (halfSpace d T),
      P (sliceIncl k s w) :=
  Measure.ae_ae_of_ae_prod
    ((measurePreserving_sliceSplit_restrict k T).quasiMeasurePreserving.ae h)

theorem aestronglyMeasurable_slice (k : Fin (d + 1)) (T : WithBot ℝ)
    {g : ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict (neumannCyl k T))) :
    ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi 0),
      AEStronglyMeasurable (fun w => g (sliceIncl k s w)) (volume.restrict (halfSpace d T)) := by
  filter_upwards [ae_slice_of_ae k T hg.ae_eq_mk] with s hs
  exact ⟨fun w => hg.mk g (sliceIncl k s w),
    hg.stronglyMeasurable_mk.comp_measurable (measurable_sliceIncl k s), hs⟩

/-- Fubini on slices for a.e. measurable `F ≥ 0`. -/
theorem lintegral_neumannCyl_slice_ae (k : Fin (d + 1)) (T : WithBot ℝ)
    {F : ℝ × (Fin (d + 1) → ℝ) → ℝ≥0∞} (hF : AEMeasurable F (volume.restrict (neumannCyl k T))) :
    ∫⁻ z in neumannCyl k T, F z =
      ∫⁻ s in Ioi 0, ∫⁻ w in halfSpace d T, F (sliceIncl k s w) := by
  rw [lintegral_congr_ae hF.ae_eq_mk, lintegral_neumannCyl_slice k T hF.measurable_mk]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_slice_of_ae k T hF.ae_eq_mk] with s hs
  exact lintegral_congr_ae (hs.mono fun w hw => hw.symm)

theorem aemeasurable_lintegral_slice (k : Fin (d + 1)) (T : WithBot ℝ)
    {F : ℝ × (Fin (d + 1) → ℝ) → ℝ≥0∞} (hF : AEMeasurable F (volume.restrict (neumannCyl k T))) :
    AEMeasurable (fun s => ∫⁻ w in halfSpace d T, F (sliceIncl k s w))
      ((volume : Measure ℝ).restrict (Ioi 0)) := by
  have hm : Measurable fun s => ∫⁻ w in halfSpace d T, hF.mk F (sliceIncl k s w) :=
    (hF.measurable_mk.comp (sliceSplit k).symm.measurable).lintegral_prod_right'
  refine ⟨_, hm, ?_⟩
  filter_upwards [ae_slice_of_ae k T hF.ae_eq_mk] with s hs
  exact lintegral_congr_ae hs

/-- From `∫_Q G_n → 0` one extracts indices `φ j` with `∫_H G_{φ j}(slice s) → 0` for a.e.
`s > 0`. -/
theorem exists_index_ae_slice_tendsto (k : Fin (d + 1)) (T : WithBot ℝ)
    {G : ℕ → ℝ × (Fin (d + 1) → ℝ) → ℝ≥0∞}
    (hG : ∀ n, AEMeasurable (G n) (volume.restrict (neumannCyl k T)))
    (h : Tendsto (fun n => ∫⁻ z in neumannCyl k T, G n z) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi 0),
      Tendsto (fun j => ∫⁻ w in halfSpace d T, G (φ j) (sliceIncl k s w)) atTop (𝓝 0) := by
  have hex : ∀ j : ℕ, ∃ n, ∫⁻ z in neumannCyl k T, G n z ≤ (2⁻¹ : ℝ≥0∞) ^ j := fun j =>
    ((ENNReal.tendsto_nhds_zero.1 h) _
      (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) j)).exists
  choose φ hφ using hex
  refine ⟨φ, ?_⟩
  set ψ : ℕ → ℝ → ℝ≥0∞ := fun j s => ∫⁻ w in halfSpace d T, G (φ j) (sliceIncl k s w)
  have hψm : ∀ j, AEMeasurable (ψ j) ((volume : Measure ℝ).restrict (Ioi 0)) := fun j =>
    aemeasurable_lintegral_slice k T (hG (φ j))
  have hsum : ∫⁻ s in Ioi 0, ∑' j, ψ j s ≠ ∞ := by
    rw [lintegral_tsum hψm]
    refine ne_top_of_le_ne_top (b := ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j) ?_ ?_
    · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
    · refine tsum_le_tsum fun j => ?_
      rw [← lintegral_neumannCyl_slice_ae k T (hG (φ j))]
      exact hφ j
  have hT : AEMeasurable (fun s => ∑' j, ψ j s) ((volume : Measure ℝ).restrict (Ioi 0)) := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact AEMeasurable.iSup fun n => Finset.aemeasurable_fun_sum _ fun j _ => hψm j
  filter_upwards [ae_lt_top' hT hsum] with s hs
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs.ne

theorem lintegral_eq_eLpNorm_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ = eLpNorm f p μ ^ p.toReal := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- **Common subsequence converging on almost every slice.** -/
theorem exists_subseq_ae_slice {ι : Type*} [Finite ι] (k : Fin (d + 1)) (T : WithBot ℝ)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) {f : ℕ → ι → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {F : ι → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hf : ∀ n c, AEStronglyMeasurable (f n c) (volume.restrict (neumannCyl k T)))
    (hF : ∀ c, AEStronglyMeasurable (F c) (volume.restrict (neumannCyl k T)))
    (h : ∀ c, Tendsto (fun n => eLpNorm (f n c - F c) p (volume.restrict (neumannCyl k T)))
      atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi 0), ∀ c,
      Tendsto (fun j => eLpNorm (fun w => f (φ j) c (sliceIncl k s w) - F c (sliceIncl k s w))
        p (volume.restrict (halfSpace d T))) atTop (𝓝 0) := by
  have := Fintype.ofFinite ι
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  set μQ := volume.restrict (neumannCyl k T)
  have hdm : ∀ n c, AEStronglyMeasurable (f n c - F c) μQ := fun n c => (hf n c).sub (hF c)
  set G : ℕ → ℝ × (Fin (d + 1) → ℝ) → ℝ≥0∞ := fun n z =>
    ∑ c, ‖(f n c - F c) z‖ₑ ^ p.toReal with hGdef
  have hGm : ∀ n, AEMeasurable (G n) μQ := fun n =>
    Finset.aemeasurable_fun_sum _ fun c _ => ((hdm n c).eNorm.pow_const _)
  have hGt : Tendsto (fun n => ∫⁻ z in neumannCyl k T, G n z) atTop (𝓝 0) := by
    have e : ∀ n, ∫⁻ z in neumannCyl k T, G n z =
        ∑ c, eLpNorm (f n c - F c) p μQ ^ p.toReal := fun n => by
      rw [hGdef, lintegral_finsetSum' _ fun c _ => ((hdm n c).eNorm.pow_const _)]
      exact Finset.sum_congr rfl fun c _ => lintegral_eq_eLpNorm_rpow hp0 hpt (hdm n c)
    simp_rw [e]
    have := tendsto_finsetSum Finset.univ fun c _ =>
      ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp (h c)
    simpa [ENNReal.zero_rpow_of_pos hq] using this
  obtain ⟨φ, hφ⟩ := exists_index_ae_slice_tendsto k T hGm hGt
  refine ⟨φ, ?_⟩
  have hsm : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi 0), ∀ n c,
      AEStronglyMeasurable (fun w => (f n c - F c) (sliceIncl k s w))
        (volume.restrict (halfSpace d T)) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun c => aestronglyMeasurable_slice k T (hdm n c)
  filter_upwards [hφ, hsm] with s hs hsm c
  have hle : ∀ j, ∫⁻ w in halfSpace d T, ‖(f (φ j) c - F c) (sliceIncl k s w)‖ₑ ^ p.toReal ≤
      ∫⁻ w in halfSpace d T, G (φ j) (sliceIncl k s w) := fun j =>
    lintegral_mono fun w => by
      rw [hGdef]
      exact Finset.single_le_sum (f := fun c => ‖(f (φ j) c - F c) (sliceIncl k s w)‖ₑ ^
        p.toReal) (fun _ _ => zero_le) (Finset.mem_univ c)
  have h1 : Tendsto (fun j => ∫⁻ w in halfSpace d T,
      ‖(f (φ j) c - F c) (sliceIncl k s w)‖ₑ ^ p.toReal) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) hle
  have h2 := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp h1
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h2
  refine h2.congr fun j => ?_
  simp only [Function.comp_apply]
  rw [show (fun w => f (φ j) c (sliceIncl k s w) - F c (sliceIncl k s w)) =
      fun w => (f (φ j) c - F c) (sliceIncl k s w) from rfl,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (hsm (φ j) c)]

/-- A.e. slice of an `L_p(Q)` function is in `L_p(H)`. -/
theorem memLp_slice (k : Fin (d + 1)) (T : WithBot ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    {g : ℝ × (Fin (d + 1) → ℝ) → ℂ} (hg : MemLp g p (volume.restrict (neumannCyl k T))) :
    ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi 0),
      MemLp (fun w => g (sliceIncl k s w)) p (volume.restrict (halfSpace d T)) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hm := hg.aestronglyMeasurable.eNorm.pow_const p.toReal
  have hfin : ∫⁻ s in Ioi 0, ∫⁻ w in halfSpace d T, ‖g (sliceIncl k s w)‖ₑ ^ p.toReal ≠ ∞ := by
    rw [← lintegral_neumannCyl_slice_ae k T hm,
      lintegral_eq_eLpNorm_rpow hp0 hpt hg.aestronglyMeasurable]
    exact ENNReal.rpow_ne_top_of_nonneg hq.le hg.eLpNorm_ne_top
  filter_upwards [ae_lt_top' (aemeasurable_lintegral_slice k T hm) hfin,
    aestronglyMeasurable_slice k T hg.aestronglyMeasurable] with s hs hsm
  have hlt : eLpNorm (fun w => g (sliceIncl k s w)) p (volume.restrict (halfSpace d T)) < ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hsm]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hs.ne
  exact hlt

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
