/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.LogAvgW2
public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.NeumannBounds
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.Comparison.Basic
import TauCeti.Analysis.Sobolev.Leibniz

/-!
# The spatial mass of the periodic eigenfunction (internal)

Lam–Lou, proof of Lemma 2.2.1 (p. 37): "integrate the equation" `φ_t − d Δφ − c φ = λ φ`,
`n · ∇φ = 0`, over `Ω`. For `φ` as in `LogAvgHyp` (with the equation a.e. and the Neumann
condition), the mass `Φ(t) = ∫_Ω φ(x, t) dx` has the weak derivative
`G(t) = ∫_Ω (c(x, t) + λ) φ(x, t) dx` on `(0, 1)` (`LogAvgHyp.hasWeakDeriv_mass`).

* Laplacian term: for smooth `χ`, `W_χ(x) = ∫_0^1 χ(t) φ(x, t) dt` lies in `W^{2,q}(Ω)` for every
  `q < ∞` and satisfies the Neumann condition, so Green's identity gives
  `∫_{Ω × (0, 1)} χ Δφ = ∫_Ω Δ W_χ = 0` (`LogAvgHyp.integral_chi_laplacian`).
* Time derivative: `χ φ` is periodic if `χ(0) = χ(1)`, so its weak time derivative has zero time
  average (`ae_integral_timeDeriv_eq_zero`), which gives
  `∫_{Ω × (0, 1)} χ′ φ = −∫_{Ω × (0, 1)} χ φ_t` (`LogAvgHyp.integral_chi_dt`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal NNReal ContDiff Distributions

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- `W_χ(x) = ∫_0^1 χ(t) φ(x, t) dt`. -/
@[expose] def wChi (χ : ℝ → ℝ) (φ : E × ℝ → ℝ) (x : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, χ t * φ (x, t)

/-- The first derivatives of `W_χ`. -/
@[expose] def dwChi (χ : ℝ → ℝ) (Du : E × ℝ → E →L[ℝ] ℝ) (i : Fin N) (x : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, χ t * Du (x, t) (EuclideanSpace.single i 1)

/-- The second weak derivatives of `W_χ`. -/
@[expose] def d2wChi (χ : ℝ → ℝ) (uxx : Fin N → Fin N → E × ℝ → ℝ) (i j : Fin N) (x : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, χ t * uxx i j (x, t)

/-- Fubini on `Ω × (0, 1)`, space outside. -/
theorem integral_cyl_space {Ω : Set E} {f : E × ℝ → ℝ}
    (hf : IntegrableOn f (Ω ×ˢ Ioo (0 : ℝ) 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, f X = ∫ x in Ω, ∫ t in (0 : ℝ)..1, f (x, t) := by
  have e : volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1) =
      (volume.restrict Ω).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [IntegrableOn, e] at hf
  rw [e, integral_prod f hf]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Fubini on `Ω × (0, 1)`, time outside. -/
theorem integral_cyl_time {Ω : Set E} {f : E × ℝ → ℝ}
    (hf : IntegrableOn f (Ω ×ˢ Ioo (0 : ℝ) 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, f X = ∫ t in Ioo (0 : ℝ) 1, ∫ x in Ω, f (x, t) := by
  have e : volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1) =
      (volume.restrict Ω).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [IntegrableOn, e] at hf
  rw [e, integral_prod_symm f hf]

/-- A function continuous on `Ω̄ × [0, 1]` is integrable on `Ω × (0, 1)`. -/
theorem integrableOn_cyl_of_continuousOn {Ω : Set E} (hΩb : Bornology.IsBounded Ω)
    {f : E × ℝ → ℝ} (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 1)) :
    IntegrableOn f (Ω ×ˢ Ioo (0 : ℝ) 1) :=
  (hf.integrableOn_compact (hΩb.isCompact_closure.prod isCompact_Icc)).mono_set
    (prod_mono subset_closure Ioo_subset_Icc_self)

/-- Multiplication by a continuous function of time preserves `L^q(Ω × (0, 1))`. -/
theorem memLp_chi_mul {Ω : Set E} (hΩ : MeasurableSet Ω) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {f : E × ℝ → ℝ} {q : ℝ≥0∞} (hf : MemLp f q (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1))) :
    MemLp (fun X => χ X.2 * f X) q (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hχ.continuousOn
  refine hf.of_le_mul (c := C)
    ((hχ.comp continuous_snd).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem (hΩ.prod measurableSet_Ioo) fun X hX => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ (Ioo_subset_Icc_self hX.2)) (norm_nonneg _)

/-- Continuity of spatial integrals in time. -/
theorem continuousOn_spaceInt {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {f : E × ℝ → ℝ} (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 1)) :
    ContinuousOn (fun t => ∫ x in Ω, f (x, t)) (Icc 0 1) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨M, hM⟩ := (hΩb.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hf
  refine continuousOn_of_dominated (bound := fun _ => M) (fun t ht => ?_)
    (fun t ht => ?_) (integrable_const _) ?_
  · exact (hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx =>
      ⟨subset_closure hx, ht⟩).aestronglyMeasurable hΩo.measurableSet
  · exact ae_restrict_of_forall_mem hΩo.measurableSet fun x hx =>
      hM (x, t) ⟨subset_closure hx, ht⟩
  · exact ae_restrict_of_forall_mem hΩo.measurableSet fun x hx =>
      hf.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨subset_closure hx, ht⟩

/-- The derivative of `X ↦ χ(X.2)` vanishes in spatial directions and is `χ′` in time. -/
theorem fderiv_chi_snd {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (X : E × ℝ) (w : E × ℝ) :
    fderiv ℝ (fun Y : E × ℝ => χ Y.2) X w = deriv χ X.2 * w.2 := by
  have hd : HasFDerivAt (fun Y : E × ℝ => χ Y.2)
      ((fderiv ℝ χ X.2).comp (ContinuousLinearMap.snd ℝ E ℝ)) X :=
    (hχ X.2).hasFDerivAt.comp X hasFDerivAt_snd
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    show deriv χ X.2 = fderiv ℝ χ X.2 1 from rfl, mul_comm, ← smul_eq_mul,
    ← map_smul, smul_eq_mul, mul_one]

namespace LogAvgHyp

variable {Ω : Set E} {O : Opens (E × ℝ)} {φ : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ} {χ : ℝ → ℝ}

theorem contOn_chi_mul (h : LogAvgHyp Ω O φ Du uxx ut) (hχ : Continuous χ) :
    ContinuousOn (fun X : E × ℝ => χ X.2 * φ X) (closure Ω ×ˢ Icc 0 1) :=
  (hχ.comp continuous_snd).continuousOn.mul h.cont

theorem contOn_chi_mul_D (h : LogAvgHyp Ω O φ Du uxx ut) (hχ : Continuous χ) (i : Fin N) :
    ContinuousOn (fun X : E × ℝ => χ X.2 * Du X (EuclideanSpace.single i 1))
      (closure Ω ×ˢ Icc 0 1) :=
  (hχ.comp continuous_snd).continuousOn.mul (h.contDi i)

theorem contOn_wChi (h : LogAvgHyp Ω O φ Du uxx ut) (hχ : Continuous χ) :
    ContinuousOn (wChi χ φ) (closure Ω) :=
  continuousOn_timeInt h.bdd.isCompact_closure (h.contOn_chi_mul hχ)

theorem contOn_dwChi (h : LogAvgHyp Ω O φ Du uxx ut) (hχ : Continuous χ) (i : Fin N) :
    ContinuousOn (dwChi χ Du i) (closure Ω) :=
  continuousOn_timeInt h.bdd.isCompact_closure (h.contOn_chi_mul_D hχ i)

/-- **Classical derivative of `W_χ`.** -/
theorem hasLineDerivAt_wChi (h : LogAvgHyp Ω O φ Du uxx ut) (hχ : Continuous χ) (i : Fin N)
    {x : E} (hx : x ∈ Ω) :
    HasLineDerivAt ℝ (wChi χ φ) (dwChi χ Du i x) x (EuclideanSpace.single i 1) := by
  refine hasLineDerivAt_timeInt (f := fun X => χ X.2 * φ X)
    (f' := fun X => χ X.2 * Du X (EuclideanSpace.single i 1)) h.isOpen
    ((h.contOn_chi_mul hχ).mono h.subset_closure_Icc)
    ((h.contOn_chi_mul_D hχ i).mono h.subset_closure_Icc) (fun X hX => ?_) hx
  have h1 := (h.hasFDeriv X hX).hasLineDerivAt (EuclideanSpace.single i (1 : ℝ))
  unfold HasLineDerivAt at h1 ⊢
  exact h1.const_mul (χ X.2)

theorem weak_wChi (h : LogAvgHyp Ω O φ Du uxx ut) (hχ : Continuous χ) (i : Fin N) :
    HasWeakLineDerivOn volume ⟨Ω, h.isOpen⟩ (wChi χ φ) (dwChi χ Du i)
      (EuclideanSpace.single i 1) :=
  hasWeakLineDerivOn_of_hasLineDerivAt
    (((h.contOn_wChi hχ).mono subset_closure).locallyIntegrableOn h.isOpen.measurableSet)
    (((h.contOn_dwChi hχ i).mono subset_closure).locallyIntegrableOn h.isOpen.measurableSet)
    fun _ hx => h.hasLineDerivAt_wChi hχ i hx

/-- The space-time weak derivative of `χ(t) Dᵢφ` in the direction `e_j`. -/
theorem weak_chi_xx (h : LogAvgHyp Ω O φ Du uxx ut) (hχ : ContDiff ℝ ∞ χ) (i j : Fin N) :
    HasWeakLineDerivOn volume O (fun X => χ X.2 * Du X (EuclideanSpace.single i 1))
      (fun X => χ X.2 * uxx i j X) (EuclideanSpace.single j 1, 0) := by
  have hg : ContDiff ℝ ∞ (fun X : E × ℝ => χ X.2) := hχ.comp contDiff_snd
  have h1 := (h.weak_xx i j).smul_contDiff hg
  refine (h1.congr_ae (Eventually.of_forall fun X => ?_)).congr_ae_deriv
    (Eventually.of_forall fun X => ?_)
  · simp only [smul_eq_mul, mul_comm]
  · simp only [fderiv_chi_snd (hχ.differentiable (by simp)), smul_eq_mul, mul_zero, zero_mul,
      zero_add, mul_comm]

theorem integrableOn_chi_xx (h : LogAvgHyp Ω O φ Du uxx ut) (hχ : Continuous χ)
    (i j : Fin N) : IntegrableOn (fun X => χ X.2 * uxx i j X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
  memLp_one_iff_integrable.1
    (memLp_chi_mul h.isOpen.measurableSet hχ (h.memLp_xx 1 le_rfl ENNReal.one_ne_top i j))

theorem weak_dwChi (h : LogAvgHyp Ω O φ Du uxx ut) (hχ : ContDiff ℝ ∞ χ) (i j : Fin N) :
    HasWeakLineDerivOn volume ⟨Ω, h.isOpen⟩ (dwChi χ Du i) (d2wChi χ uxx i j)
      (EuclideanSpace.single j 1) :=
  hasWeakLineDerivOn_timeAvg (Ω := ⟨Ω, h.isOpen⟩) h.hO.ge (h.weak_chi_xx hχ i j)
    (fun _ _ hKΩ => ((h.contOn_chi_mul_D hχ.continuous i).integrableOn_compact
      (h.bdd.isCompact_closure.prod isCompact_Icc)).mono_set
        (prod_mono (hKΩ.trans subset_closure) Ioo_subset_Icc_self))
    (fun _ _ hKΩ => (h.integrableOn_chi_xx hχ.continuous i j).mono_set
      (prod_mono hKΩ subset_rfl))

theorem memLp_d2wChi (h : LogAvgHyp Ω O φ Du uxx ut) (hχ : Continuous χ) {q : ℝ≥0∞}
    (hq1 : 1 ≤ q) (hq : q ≠ ⊤) (i j : Fin N) :
    MemLp (d2wChi χ uxx i j) q (volume.restrict Ω) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hW : MemLp (fun X => χ X.2 * uxx i j X) q
      ((volume.restrict Ω).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact memLp_chi_mul h.isOpen.measurableSet hχ (h.memLp_xx q hq1 hq i j)
  convert memLp_timeAvg hq1 hq hW using 1
  funext x
  simp only [d2wChi]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- **`W_χ ∈ W^{2,q}(Ω)`.** -/
theorem hasW2pWeakDerivs_wChi (h : LogAvgHyp Ω O φ Du uxx ut) (hχ : ContDiff ℝ ∞ χ)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ⊤) :
    HasW2pWeakDerivs Ω q (wChi χ φ) (dwChi χ Du) (d2wChi χ uxx) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 h.bdd.measure_lt_top.ne
  have hbd : ∀ {f : E → ℝ}, ContinuousOn f (closure Ω) → MemLp f q (volume.restrict Ω) :=
    fun hf => (memLp_of_continuousOn_compact' h.bdd.isCompact_closure hf q).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  exact PrincipalEigen.hasW2pWeakDerivs_of_hasWeakLineDerivOn h.isOpen hq1
    (hbd (h.contOn_wChi hχ.continuous)) (fun i => hbd (h.contOn_dwChi hχ.continuous i))
    (fun i j => h.memLp_d2wChi hχ.continuous hq1 hq i j) (h.weak_wChi hχ.continuous)
    (h.weak_dwChi hχ)

/-- **The Neumann condition for `W_χ`.** -/
theorem neumann_wChi (h : LogAvgHyp Ω O φ Du uxx ut) (hχ : Continuous χ)
    (hB : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) 1, Du (x, t) (inwardUnitNormal Ω x) = 0) :
    ∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * dwChi χ Du i x = 0 := by
  intro x hx
  have hxc : x ∈ closure Ω := frontier_subset_closure hx
  have hcont : ∀ i, IntervalIntegrable
      (fun t => χ t * Du (x, t) (EuclideanSpace.single i 1)) volume 0 1 := fun i =>
    ((h.contOn_chi_mul_D hχ i).comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht => ⟨hxc, ht⟩).intervalIntegrable_of_Icc zero_le_one
  have e1 : ∑ i, inwardUnitNormal Ω x i * dwChi χ Du i x =
      ∫ t in (0 : ℝ)..1, ∑ i, inwardUnitNormal Ω x i *
        (χ t * Du (x, t) (EuclideanSpace.single i 1)) := by
    rw [intervalIntegral.integral_finsetSum fun i _ => (hcont i).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, dwChi]
  have e2 : ∫ t in (0 : ℝ)..1, ∑ i, inwardUnitNormal Ω x i *
      (χ t * Du (x, t) (EuclideanSpace.single i 1)) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le zero_le_one] at ht
    have e3 : ∑ i, inwardUnitNormal Ω x i * (χ t * Du (x, t) (EuclideanSpace.single i 1)) =
        χ t * ∑ i, inwardUnitNormal Ω x i * Du (x, t) (EuclideanSpace.single i 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e3, Comparison.sum_mul_apply_single, hB x hx t ht, mul_zero]
  rw [e1, e2]
  simp

/-- **The Laplacian term**: `∫_{Ω × (0, 1)} χ(t) Δφ = 0`. -/
theorem integral_chi_laplacian (hΩ : IsSmoothConnectedDomain Ω)
    (h : LogAvgHyp Ω O φ Du uxx ut) (hχ : ContDiff ℝ ∞ χ)
    (hB : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) 1, Du (x, t) (inwardUnitNormal Ω x) = 0) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, χ X.2 * ∑ i, uxx i i X = 0 := by
  have hW : ∀ q : ℝ≥0∞, 1 < q → q < ⊤ →
      HasW2pWeakDerivs Ω q (wChi χ φ) (dwChi χ Du) (d2wChi χ uxx) :=
    fun q hq hq' => h.hasW2pWeakDerivs_wChi hχ hq.le hq'.ne
  have h0 := ParamDependence.integral_laplacian_eq_zero h.bdd (h.contOn_wChi hχ.continuous) hW
    (h.contOn_dwChi hχ.continuous) (h.neumann_wChi hχ.continuous hB)
    (ParamDependence.neumannGreen_of_isSmoothConnectedDomain hΩ)
  have hi : ∀ i, IntegrableOn (fun X => χ X.2 * uxx i i X) (Ω ×ˢ Ioo (0 : ℝ) 1) := fun i =>
    h.integrableOn_chi_xx hχ.continuous i i
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 h.bdd.measure_lt_top.ne
  have hd2 : ∀ i, Integrable (d2wChi χ uxx i i) (volume.restrict Ω) := fun i =>
    memLp_one_iff_integrable.1 (h.memLp_d2wChi hχ.continuous le_rfl ENNReal.one_ne_top i i)
  calc ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, χ X.2 * ∑ i, uxx i i X
      = ∑ i, ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, χ X.2 * uxx i i X := by
        simp only [Finset.mul_sum]
        exact integral_finsetSum _ fun i _ => hi i
    _ = ∑ i, ∫ x in Ω, d2wChi χ uxx i i x :=
        Finset.sum_congr rfl fun i _ => integral_cyl_space (hi i)
    _ = ∫ x in Ω, ∑ i, d2wChi χ uxx i i x := (integral_finsetSum _ fun i _ => hd2 i).symm
    _ = 0 := h0

/-- **Periodic time averages of `(χ φ)_t` vanish** (`χ(0) = χ(1)`). -/
theorem ae_integral_chi_dt (h : LogAvgHyp Ω O φ Du uxx ut) (hχ : ContDiff ℝ ∞ χ)
    (hχ01 : χ 0 = χ 1) :
    ∀ᵐ x, x ∈ Ω → ∫ t in (0 : ℝ)..1, (deriv χ t * φ (x, t) + χ t * ut (x, t)) = 0 := by
  have hg : ContDiff ℝ ∞ (fun X : E × ℝ => χ X.2) := hχ.comp contDiff_snd
  have hL : HasWeakLineDerivOn volume O (fun X => χ X.2 * φ X)
      (fun X => deriv χ X.2 * φ X + χ X.2 * ut X) (0, 1) := by
    have h1 := h.weak_t.smul_contDiff hg
    refine (h1.congr_ae (Eventually.of_forall fun X => ?_)).congr_ae_deriv
      (Eventually.of_forall fun X => ?_)
    · simp only [smul_eq_mul, mul_comm]
    · simp only [fderiv_chi_snd (hχ.differentiable (by simp)), smul_eq_mul, mul_one]
      ring
  have hχd : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hut : IntegrableOn (fun X => χ X.2 * ut X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    memLp_one_iff_integrable.1 (memLp_chi_mul h.isOpen.measurableSet hχ.continuous h.memLp_t)
  have hdφ : IntegrableOn (fun X => deriv χ X.2 * φ X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn h.bdd ((hχd.comp continuous_snd).continuousOn.mul h.cont)
  exact ae_integral_timeDeriv_eq_zero (Ω := ⟨Ω, h.isOpen⟩) h.hO.ge hL
    (fun _ _ hKΩ => (integrableOn_cyl_of_continuousOn h.bdd
      (h.contOn_chi_mul hχ.continuous)).mono_set (prod_mono hKΩ subset_rfl))
    (fun _ _ hKΩ => (hdφ.add hut).mono_set (prod_mono hKΩ subset_rfl))
    ((h.contOn_chi_mul hχ.continuous).mono h.subset_closure_Icc)
    (fun x hx => by simp only [hχ01, h.per x hx])

/-- **The time-derivative term**: `∫_{Ω × (0, 1)} χ′ φ = −∫_{Ω × (0, 1)} χ φ_t`. -/
theorem integral_chi_dt (h : LogAvgHyp Ω O φ Du uxx ut) (hχ : ContDiff ℝ ∞ χ)
    (hχ01 : χ 0 = χ 1) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, deriv χ X.2 * φ X =
      -∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, χ X.2 * ut X := by
  have hχd : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hi1 : IntegrableOn (fun X => deriv χ X.2 * φ X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn h.bdd ((hχd.comp continuous_snd).continuousOn.mul h.cont)
  have hi2 : IntegrableOn (fun X => χ X.2 * ut X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    memLp_one_iff_integrable.1 (memLp_chi_mul h.isOpen.measurableSet hχ.continuous h.memLp_t)
  have hsum := integral_cyl_space (hi1.add hi2)
  have h0 : ∫ x in Ω, ∫ t in (0 : ℝ)..1, (deriv χ t * φ (x, t) + χ t * ut (x, t)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    rw [EventuallyEq, ae_restrict_iff' h.isOpen.measurableSet]
    exact h.ae_integral_chi_dt hχ hχ01
  simp only [Pi.add_apply] at hsum
  rw [integral_add hi1 hi2] at hsum
  linarith

/-- **The mass identity**: `Φ(t) = ∫_Ω φ(x, t) dx` has the weak derivative
`G(t) = ∫_Ω (c(x, t) + λ) φ(x, t) dx` on `(0, 1)`. -/
theorem hasWeakDeriv_mass (hΩ : IsSmoothConnectedDomain Ω) (h : LogAvgHyp Ω O φ Du uxx ut)
    (hB : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) 1, Du (x, t) (inwardUnitNormal Ω x) = 0)
    {c : E × ℝ → ℝ} (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d lam : ℝ}
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * φ X = lam * φ X) :
    HasWeakLineDerivOn volume unitIoo (fun t => ∫ x in Ω, φ (x, t))
      (fun t => ∫ x in Ω, (c (x, t) + lam) * φ (x, t)) 1 := by
  have hΦc := continuousOn_spaceInt h.isOpen h.bdd h.cont
  have hgc : ContinuousOn (fun X : E × ℝ => (c X + lam) * φ X) (closure Ω ×ˢ Icc 0 1) :=
    (hcc.add continuousOn_const).mul h.cont
  have hGc := continuousOn_spaceInt h.isOpen h.bdd hgc
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    (hΦc.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo,
    (hGc.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo, fun χ => ?_⟩
  have hχ : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have hχs : tsupport (χ : ℝ → ℝ) ⊆ Ioo 0 1 := χ.tsupport_subset
  have hχ0 : ∀ t ∉ Ioo (0 : ℝ) 1, (χ : ℝ → ℝ) t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h' => ht (hχs h')
  have hχ'0 : ∀ t ∉ Ioo (0 : ℝ) 1, deriv (χ : ℝ → ℝ) t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h' => ht (hχs (tsupport_deriv_subset h'))
  have hχ01 : (χ : ℝ → ℝ) 0 = χ 1 := by
    rw [hχ0 0 (fun h' => lt_irrefl _ h'.1), hχ0 1 (fun h' => lt_irrefl _ h'.2)]
  have hld : ∀ t, lineDeriv ℝ (χ : ℝ → ℝ) t 1 = deriv (χ : ℝ → ℝ) t := fun t =>
    ((hχ.differentiable (by simp)) t).lineDeriv_eq_fderiv
  have hχd : Continuous (deriv (χ : ℝ → ℝ)) := hχ.continuous_deriv (by simp)
  have hi1 : IntegrableOn (fun X => deriv (χ : ℝ → ℝ) X.2 * φ X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn h.bdd ((hχd.comp continuous_snd).continuousOn.mul h.cont)
  have hiL : IntegrableOn (fun X => χ X.2 * ∑ i, uxx i i X) (Ω ×ˢ Ioo (0 : ℝ) 1) := by
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => h.integrableOn_chi_xx hχ.continuous i i
  have hiG : IntegrableOn (fun X => χ X.2 * ((c X + lam) * φ X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn h.bdd ((hχ.continuous.comp continuous_snd).continuousOn.mul
      hgc)
  -- the equation, tested with `χ`
  have hut : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, χ X.2 * ut X =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, χ X.2 * ((c X + lam) * φ X) := by
    have hae : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)), χ X.2 * ut X =
        d * (χ X.2 * ∑ i, uxx i i X) + χ X.2 * ((c X + lam) * φ X) := by
      filter_upwards [heq] with X hX
      rw [← Finset.mul_sum] at hX
      linear_combination (χ X.2) * hX
    rw [integral_congr_ae hae, integral_add (hiL.const_mul d) hiG, integral_const_mul,
      h.integral_chi_laplacian hΩ hχ hB, mul_zero, zero_add]
  have hL : ∫ t, lineDeriv ℝ (χ : ℝ → ℝ) t 1 • (∫ x in Ω, φ (x, t)) =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, deriv (χ : ℝ → ℝ) X.2 * φ X := by
    rw [integral_cyl_time hi1, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioo (0 : ℝ) 1) (fun t ht => by simp [hld, hχ'0 t ht])]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    simp only [hld, smul_eq_mul]
    rw [integral_const_mul]
  have hR : ∫ t, (χ : ℝ → ℝ) t • (∫ x in Ω, (c (x, t) + lam) * φ (x, t)) =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, χ X.2 * ((c X + lam) * φ X) := by
    rw [integral_cyl_time hiG, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioo (0 : ℝ) 1) (fun t ht => by simp [hχ0 t ht])]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    simp only [smul_eq_mul]
    rw [integral_const_mul]
  rw [hL, hR, h.integral_chi_dt hχ hχ01, hut]

end LogAvgHyp

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
