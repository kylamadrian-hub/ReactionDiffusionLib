/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.LogAvg
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus

/-!
# `w = exp ∫_0^1 log φ dt ∈ W^{2,q}(Ω)` (internal)

Continuation of `LogAvg`: under `LogAvgHyp`,

* `contOn_w`, `contOn_Dw`: `w` and `D_i w = w G1_i` are continuous on `Ω̄`;
* `hasLineDerivAt_w`: `D_i w` is the classical derivative of `w` in `Ω` (differentiation under the
  integral sign);
* `memLp_G2`: `G2_ij ∈ L^q(Ω)` for `1 ≤ q < ∞` (Jensen in time);
* `hasW2pWeakDerivs_w`: `w ∈ W^{2,q}(Ω)` with derivatives `Dw`, `D2w`, for `1 ≤ q < ∞`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti TopologicalSpace
  ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

namespace LogAvgHyp

variable {Ω : Set E} {O : Opens (E × ℝ)} {φ : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

theorem finite_restrict (h : LogAvgHyp Ω O φ Du uxx ut) :
    IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (h.bdd.prod (Metric.isBounded_Ioo 0 1)).measure_lt_top.ne

theorem measurableSet_cyl (h : LogAvgHyp Ω O φ Du uxx ut) :
    MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) :=
  h.isOpen.measurableSet.prod measurableSet_Ioo

theorem cyl_subset (_h : LogAvgHyp Ω O φ Du uxx ut) :
    Ω ×ˢ Ioo (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
  prod_mono subset_closure Ioo_subset_Icc_self

/-- `D_j (D_i φ / φ) ∈ L^q(Ω × (0, 1))`. -/
theorem memLp_ddlog (h : LogAvgHyp Ω O φ Du uxx ut) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ∞)
    (i j : Fin N) : MemLp (ddlog φ Du uxx i j) q (volume.restrict (Ω ×ˢ Ioo 0 1)) := by
  have := h.finite_restrict
  obtain ⟨C, hC⟩ := h.isCompact_closure.exists_bound_of_continuousOn h.cont_inv
  have hc2 : ContinuousOn (fun X => Du X (EuclideanSpace.single i 1) *
      (-Du X (EuclideanSpace.single j 1) / φ X ^ 2)) (closure Ω ×ˢ Icc 0 1) :=
    (h.contDi i).mul ((h.contDi j).neg.div (h.cont.pow 2) fun X hX =>
      pow_ne_zero 2 (h.pos X hX).ne')
  obtain ⟨C2, hC2⟩ := h.isCompact_closure.exists_bound_of_continuousOn hc2
  have hxx := h.memLp_xx q hq1 hq i j
  have h1 : MemLp (fun X => uxx i j X * (φ X)⁻¹) q (volume.restrict (Ω ×ˢ Ioo 0 1)) :=
    hxx.of_le_mul (c := C) (hxx.aestronglyMeasurable.mul
      ((h.cont_inv.mono h.cyl_subset).aestronglyMeasurable h.measurableSet_cyl))
      (ae_restrict_of_forall_mem h.measurableSet_cyl fun X hX => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC X (h.cyl_subset hX)) (norm_nonneg _))
  have h2 : MemLp (fun X => Du X (EuclideanSpace.single i 1) *
      (-Du X (EuclideanSpace.single j 1) / φ X ^ 2)) q (volume.restrict (Ω ×ˢ Ioo 0 1)) :=
    MemLp.of_bound ((hc2.mono h.cyl_subset).aestronglyMeasurable h.measurableSet_cyl) C2
      (ae_restrict_of_forall_mem h.measurableSet_cyl fun X hX => hC2 X (h.cyl_subset hX))
  exact h1.add h2

/-- Integrability of `D_i φ / φ` on `K × (0, 1)`. -/
theorem integrableOn_dlog (h : LogAvgHyp Ω O φ Du uxx ut) (i : Fin N) (K : Set E)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : IntegrableOn (dlog φ Du i) (K ×ˢ Ioo 0 1) := by
  have h1 := memLp_of_continuousOn_compact (hK.prod isCompact_Icc)
    ((h.cont_dlog i).mono (prod_mono (hKΩ.trans subset_closure) subset_rfl)) 1
  exact IntegrableOn.mono_set (memLp_one_iff_integrable.1 h1)
    (prod_mono subset_rfl Ioo_subset_Icc_self)

/-- Integrability of `D_j (D_i φ / φ)` on `K × (0, 1)`. -/
theorem integrableOn_ddlog (h : LogAvgHyp Ω O φ Du uxx ut) (i j : Fin N) (K : Set E)
    (_hK : IsCompact K) (hKΩ : K ⊆ Ω) : IntegrableOn (ddlog φ Du uxx i j) (K ×ˢ Ioo 0 1) :=
  IntegrableOn.mono_set (memLp_one_iff_integrable.1 (h.memLp_ddlog le_rfl ENNReal.one_ne_top i j))
    (prod_mono hKΩ subset_rfl)

/-- **The weak derivative of `G1_i`.** -/
theorem weak_G1 (h : LogAvgHyp Ω O φ Du uxx ut) (i j : Fin N) :
    HasWeakLineDerivOn volume ⟨Ω, h.isOpen⟩ (G1 φ Du i) (G2 φ Du uxx i j)
      (EuclideanSpace.single j 1) :=
  hasWeakLineDerivOn_timeAvg (Ω := ⟨Ω, h.isOpen⟩) h.hO.ge (h.weak_dlog i j)
    (h.integrableOn_dlog i) (h.integrableOn_ddlog i j)

/-- **`G2_ij ∈ L^q(Ω)`.** -/
theorem memLp_G2 (h : LogAvgHyp Ω O φ Du uxx ut) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ∞)
    (i j : Fin N) : MemLp (G2 φ Du uxx i j) q (volume.restrict Ω) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hW : MemLp (ddlog φ Du uxx i j) q
      ((volume.restrict Ω).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact h.memLp_ddlog hq1 hq i j
  convert memLp_timeAvg hq1 hq hW using 1
  funext x
  simp only [G2]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

theorem contOn_logAvg (h : LogAvgHyp Ω O φ Du uxx ut) : ContinuousOn (logAvg φ) (closure Ω) :=
  continuousOn_timeInt h.bdd.isCompact_closure h.cont_log

theorem contOn_w (h : LogAvgHyp Ω O φ Du uxx ut) : ContinuousOn (wAvg φ) (closure Ω) :=
  Real.continuous_exp.comp_continuousOn h.contOn_logAvg

theorem contOn_G1 (h : LogAvgHyp Ω O φ Du uxx ut) (i : Fin N) :
    ContinuousOn (G1 φ Du i) (closure Ω) :=
  continuousOn_timeInt h.bdd.isCompact_closure (h.cont_dlog i)

theorem contOn_Dw (h : LogAvgHyp Ω O φ Du uxx ut) (i : Fin N) :
    ContinuousOn (Dw φ Du i) (closure Ω) :=
  h.contOn_w.mul (h.contOn_G1 i)

theorem w_pos (_h : LogAvgHyp Ω O φ Du uxx ut) (x : E) : 0 < wAvg φ x := Real.exp_pos _

/-- **Classical derivative of `∫_0^1 log φ`.** -/
theorem hasLineDerivAt_logAvg (h : LogAvgHyp Ω O φ Du uxx ut) (i : Fin N) {x : E}
    (hx : x ∈ Ω) :
    HasLineDerivAt ℝ (logAvg φ) (G1 φ Du i x) x (EuclideanSpace.single i 1) := by
  refine hasLineDerivAt_timeInt (f := fun X => Real.log (φ X)) h.isOpen
    (h.cont_log.mono h.subset_closure_Icc) ((h.cont_dlog i).mono h.subset_closure_Icc)
    (fun X hX => ?_) hx
  have h1 := (h.hasFDeriv X hX).hasLineDerivAt (EuclideanSpace.single i (1 : ℝ))
  unfold HasLineDerivAt at h1 ⊢
  have hne : φ (X.1 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ), X.2) ≠ 0 := by
    simpa using (h.pos X (h.subset_closure_Icc hX)).ne'
  convert h1.log hne using 1
  simp [dlog]

/-- **Classical derivative of `w`.** -/
theorem hasLineDerivAt_w (h : LogAvgHyp Ω O φ Du uxx ut) (i : Fin N) {x : E} (hx : x ∈ Ω) :
    HasLineDerivAt ℝ (wAvg φ) (Dw φ Du i x) x (EuclideanSpace.single i 1) := by
  have h1 := h.hasLineDerivAt_logAvg i hx
  unfold HasLineDerivAt at h1 ⊢
  convert h1.exp using 1 <;> simp [Dw, wAvg]

theorem weak_w (h : LogAvgHyp Ω O φ Du uxx ut) (i : Fin N) :
    HasWeakLineDerivOn volume ⟨Ω, h.isOpen⟩ (wAvg φ) (Dw φ Du i) (EuclideanSpace.single i 1) :=
  hasWeakLineDerivOn_of_hasLineDerivAt
    ((h.contOn_w.mono subset_closure).locallyIntegrableOn h.isOpen.measurableSet)
    (((h.contOn_Dw i).mono subset_closure).locallyIntegrableOn h.isOpen.measurableSet)
    fun _ hx => h.hasLineDerivAt_w i hx

theorem weak_Dw (h : LogAvgHyp Ω O φ Du uxx ut) (i j : Fin N) :
    HasWeakLineDerivOn volume ⟨Ω, h.isOpen⟩ (Dw φ Du i) (D2w φ Du uxx i j)
      (EuclideanSpace.single j 1) := by
  have hK : ∀ {f : E → ℝ}, ContinuousOn f (closure Ω) →
      ∀ K, IsCompact K → K ⊆ Ω → MemLp f 2 (volume.restrict K) :=
    fun hf K hK hKΩ => memLp_of_continuousOn_compact' hK (hf.mono (hKΩ.trans subset_closure)) 2
  have h1 := (h.weak_w j).bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2)
    (q := 2) (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ENNReal.inv_two_add_inv_two]) (by norm_num [ENNReal.inv_two_add_inv_two])
    (by norm_num [ENNReal.inv_two_add_inv_two]) (h.weak_G1 i j) (hK h.contOn_w)
    (hK (h.contOn_Dw j)) (hK (h.contOn_G1 i))
    (fun K _ hKΩ => (h.memLp_G2 (by norm_num) (by norm_num) i j).mono_measure
      (Measure.restrict_mono hKΩ le_rfl))
  simp only [ContinuousLinearMap.mul_apply'] at h1
  exact h1

/-- **`w ∈ W^{2,q}(Ω)`.** -/
theorem hasW2pWeakDerivs_w (h : LogAvgHyp Ω O φ Du uxx ut) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hq : q ≠ ∞) : HasW2pWeakDerivs Ω q (wAvg φ) (Dw φ Du) (D2w φ Du uxx) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 h.bdd.measure_lt_top.ne
  have hbd : ∀ {f : E → ℝ}, ContinuousOn f (closure Ω) → MemLp f q (volume.restrict Ω) :=
    fun hf => (memLp_of_continuousOn_compact' h.bdd.isCompact_closure hf q).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  obtain ⟨C, hC⟩ := h.bdd.isCompact_closure.exists_bound_of_continuousOn h.contOn_w
  refine PrincipalEigen.hasW2pWeakDerivs_of_hasWeakLineDerivOn h.isOpen hq1 (hbd h.contOn_w)
    (fun i => hbd (h.contOn_Dw i)) (fun i j => ?_) h.weak_w h.weak_Dw
  have hG2 := h.memLp_G2 hq1 hq i j
  refine (hbd ((h.contOn_Dw j).mul (h.contOn_G1 i))).add (hG2.of_le_mul (c := C) ?_ ?_)
  · exact ((h.contOn_w.mono subset_closure).aestronglyMeasurable
      h.isOpen.measurableSet).mul hG2.aestronglyMeasurable
  · exact ae_restrict_of_forall_mem h.isOpen.measurableSet fun x hx => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg _)

/-- The weak Fréchet derivative of `φ` in space-time. -/
theorem weakF (h : LogAvgHyp Ω O φ Du uxx ut) :
    HasWeakFDerivOn volume O φ fun X =>
      (Du X).comp (ContinuousLinearMap.fst ℝ E ℝ) + ut X • ContinuousLinearMap.snd ℝ E ℝ := by
  have hOc := h.O_subset.trans h.subset_closure_Icc
  refine hasWeakFDerivOn_iff.2 fun v => ?_
  have hx : HasWeakLineDerivOn volume O φ (fun X => Du X v.1) (v.1, 0) :=
    hasWeakLineDerivOn_of_hasLineDerivAt
      ((h.cont.mono hOc).locallyIntegrableOn O.isOpen.measurableSet)
      (((h.contD.clm_apply continuousOn_const).mono hOc).locallyIntegrableOn
        O.isOpen.measurableSet)
      fun X hX => h.hasLineDerivAt (h.O_subset hX) v.1
  have h2 := hx.add_direction (h.weak_t.smul_direction v.2)
  convert h2 using 1
  · funext X
    simp [mul_comm]
  · ext <;> simp

/-- **The weak time derivative of `log φ`** is `φ_t / φ`. -/
theorem weak_log_t (h : LogAvgHyp Ω O φ Du uxx ut) :
    HasWeakLineDerivOn volume O (fun X => Real.log (φ X)) (fun X => ut X / φ X) (0, 1) := by
  have hOc := h.O_subset.trans h.subset_closure_Icc
  have hpos : ∀ X ∈ (O : Set (E × ℝ)), 0 < φ X := fun X hX => h.pos X (hOc hX)
  have h1 := (h.weakF.contDiffOn_comp (h.cont.mono hOc) isOpen_Ioi
    (Real.contDiffOn_log.mono fun y (hy : 0 < y) => hy.ne') hpos).hasWeakLineDerivOn (0, 1)
  refine h1.congr_ae_deriv (ae_restrict_of_forall_mem O.isOpen.measurableSet fun X hX => ?_)
  have hd := (Real.hasDerivAt_log (hpos X hX).ne').hasFDerivAt.fderiv
  simp [hd, div_eq_mul_inv]

/-- **`∫_0^1 φ_t / φ dt = 0`** for a.e. `x ∈ Ω` (periodicity of `log φ`). -/
theorem ae_integral_dt_log (h : LogAvgHyp Ω O φ Du uxx ut) :
    ∀ᵐ x, x ∈ Ω → ∫ t in (0 : ℝ)..1, ut (x, t) / φ (x, t) = 0 := by
  have := h.finite_restrict
  obtain ⟨C, hC⟩ := h.isCompact_closure.exists_bound_of_continuousOn h.cont_inv
  have ht := h.memLp_t
  have hLt : MemLp (fun X => ut X / φ X) 1 (volume.restrict (Ω ×ˢ Ioo 0 1)) :=
    ht.of_le_mul (c := C) ((ht.aestronglyMeasurable.mul
      ((h.cont_inv.mono h.cyl_subset).aestronglyMeasurable h.measurableSet_cyl)).congr
        (ae_of_all _ fun X => (div_eq_mul_inv _ _).symm))
      (ae_restrict_of_forall_mem h.measurableSet_cyl fun X hX => by
        rw [div_eq_mul_inv, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC X (h.cyl_subset hX)) (norm_nonneg _))
  refine ae_integral_timeDeriv_eq_zero (Ω := ⟨Ω, h.isOpen⟩) h.hO.ge h.weak_log_t
    (fun K hK hKΩ => ?_) (fun K _ hKΩ => ?_) (h.cont_log.mono h.subset_closure_Icc)
    fun x hx => by simp only [h.per x hx]
  · exact IntegrableOn.mono_set (memLp_one_iff_integrable.1
      (memLp_of_continuousOn_compact (hK.prod isCompact_Icc)
        (h.cont_log.mono (prod_mono (hKΩ.trans subset_closure) subset_rfl)) 1))
      (prod_mono subset_rfl Ioo_subset_Icc_self)
  · exact IntegrableOn.mono_set (memLp_one_iff_integrable.1 hLt) (prod_mono hKΩ subset_rfl)

end LogAvgHyp

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
