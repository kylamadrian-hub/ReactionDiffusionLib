/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.TimeSlice
public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.TimeInt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Group.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus

/-!
# The time average `w = exp ∫_0^1 log φ dt` is in `W^{2,q}` (internal)

Lam–Lou, proof of Lemma 2.2.5 (p. 39): for the principal eigenfunction `φ₁` of the periodic
problem (2.4), `w(x) = exp ∫_0^1 log φ₁(x, t) dt`. Under the hypotheses `LogAvgHyp` (a positive
function, continuous with continuous spatial gradient on `Ω̄ × [0, 1]`, with second spatial weak
derivatives in every `L^q(Ω × (0, 1))`), this file shows that `w ∈ W^{2,q}(Ω)` for every
`q ∈ [1, ∞)` (`hasW2pWeakDerivs_w`), with

* `D_i w = w G1_i`, `G1_i(x) = ∫_0^1 D_i φ / φ dt` (classical derivatives, continuous on `Ω̄`);
* `D_j D_i w = w (G1_i G1_j + G2_ij)`, `G2_ij(x) = ∫_0^1 (D_{ij} φ / φ − D_i φ D_j φ / φ²) dt`.

The second derivatives come from the space-time weak derivative of `D_i φ / φ` (product rule of
Tau Ceti, `HasWeakLineDerivOn.bilin_of_memLp`) and `hasWeakLineDerivOn_timeAvg`; no interior
`C^{2,1}` regularity of `φ` is used.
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

/-- Lebesgue measure on `ℝᴺ × ℝ` is an additive Haar measure. -/
theorem volume_isAddHaarMeasure_prod :
    (volume : Measure (E × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure E).prod (volume : Measure ℝ)).IsAddHaarMeasure

attribute [local instance] volume_isAddHaarMeasure_prod

/-- Hypotheses on the periodic eigenfunction used for its logarithmic time average. -/
structure LogAvgHyp (Ω : Set E) (O : Opens (E × ℝ)) (φ : E × ℝ → ℝ)
    (Du : E × ℝ → E →L[ℝ] ℝ) (uxx : Fin N → Fin N → E × ℝ → ℝ) (ut : E × ℝ → ℝ) : Prop where
  isOpen : IsOpen Ω
  bdd : Bornology.IsBounded Ω
  hO : (O : Set (E × ℝ)) = Ω ×ˢ Ioo 0 1
  cont : ContinuousOn φ (closure Ω ×ˢ Icc 0 1)
  pos : ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 < φ X
  contD : ContinuousOn Du (closure Ω ×ˢ Icc 0 1)
  hasFDeriv : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 1, HasFDerivAt (fun y => φ (y, X.2)) (Du X) X.1
  weak_xx : ∀ i j, HasWeakLineDerivOn volume O (fun X => Du X (EuclideanSpace.single i 1))
    (uxx i j) (EuclideanSpace.single j 1, 0)
  memLp_xx : ∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ∞ → ∀ i j,
    MemLp (uxx i j) q (volume.restrict (Ω ×ˢ Ioo 0 1))
  weak_t : HasWeakLineDerivOn volume O φ ut (0, 1)
  memLp_t : MemLp ut 1 (volume.restrict (Ω ×ˢ Ioo 0 1))
  per : ∀ x ∈ Ω, φ (x, 0) = φ (x, 1)

/-- `∫_0^1 log φ dt`. -/
@[expose] def logAvg (φ : E × ℝ → ℝ) (x : E) : ℝ := ∫ t in (0 : ℝ)..1, Real.log (φ (x, t))

/-- `w = exp ∫_0^1 log φ dt`. -/
@[expose] def wAvg (φ : E × ℝ → ℝ) (x : E) : ℝ := Real.exp (logAvg φ x)

/-- `D_i φ / φ`. -/
@[expose] def dlog (φ : E × ℝ → ℝ) (Du : E × ℝ → E →L[ℝ] ℝ) (i : Fin N) (X : E × ℝ) : ℝ :=
  Du X (EuclideanSpace.single i 1) / φ X

/-- The spatial weak derivative of `D_i φ / φ` in the direction `e_j`. -/
@[expose] def ddlog (φ : E × ℝ → ℝ) (Du : E × ℝ → E →L[ℝ] ℝ) (uxx : Fin N → Fin N → E × ℝ → ℝ)
    (i j : Fin N) (X : E × ℝ) : ℝ :=
  uxx i j X * (φ X)⁻¹ +
    Du X (EuclideanSpace.single i 1) * (-Du X (EuclideanSpace.single j 1) / φ X ^ 2)

/-- `G1_i = ∫_0^1 D_i φ / φ dt`. -/
@[expose] def G1 (φ : E × ℝ → ℝ) (Du : E × ℝ → E →L[ℝ] ℝ) (i : Fin N) (x : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, dlog φ Du i (x, t)

/-- `G2_ij = ∫_0^1 D_j (D_i φ / φ) dt`. -/
@[expose] def G2 (φ : E × ℝ → ℝ) (Du : E × ℝ → E →L[ℝ] ℝ) (uxx : Fin N → Fin N → E × ℝ → ℝ)
    (i j : Fin N) (x : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, ddlog φ Du uxx i j (x, t)

/-- The first derivatives of `w`. -/
@[expose] def Dw (φ : E × ℝ → ℝ) (Du : E × ℝ → E →L[ℝ] ℝ) (i : Fin N) (x : E) : ℝ :=
  wAvg φ x * G1 φ Du i x

/-- The second weak derivatives of `w`. -/
@[expose] def D2w (φ : E × ℝ → ℝ) (Du : E × ℝ → E →L[ℝ] ℝ) (uxx : Fin N → Fin N → E × ℝ → ℝ)
    (i j : Fin N) (x : E) : ℝ :=
  Dw φ Du j x * G1 φ Du i x + wAvg φ x * G2 φ Du uxx i j x

/-- A function continuous on a compact set is in every `L^p` on it. -/
theorem memLp_of_continuousOn_compact {K : Set (E × ℝ)} (hK : IsCompact K) {f : E × ℝ → ℝ}
    (hf : ContinuousOn f K) (p : ℝ≥0∞) : MemLp f p (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable hK.measurableSet) C
    (ae_restrict_of_forall_mem hK.measurableSet hC)

/-- The same on `ℝᴺ`. -/
theorem memLp_of_continuousOn_compact' {K : Set E} (hK : IsCompact K) {f : E → ℝ}
    (hf : ContinuousOn f K) (p : ℝ≥0∞) : MemLp f p (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable hK.measurableSet) C
    (ae_restrict_of_forall_mem hK.measurableSet hC)

namespace LogAvgHyp

variable {Ω : Set E} {O : Opens (E × ℝ)} {φ : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

theorem subset_closure_Icc (_h : LogAvgHyp Ω O φ Du uxx ut) :
    Ω ×ˢ Icc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
  prod_mono subset_closure subset_rfl

theorem O_subset (h : LogAvgHyp Ω O φ Du uxx ut) : (O : Set (E × ℝ)) ⊆ Ω ×ˢ Icc 0 1 := by
  rw [h.hO]; exact prod_mono subset_rfl Ioo_subset_Icc_self

theorem isCompact_closure (h : LogAvgHyp Ω O φ Du uxx ut) :
    IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) :=
  h.bdd.isCompact_closure.prod isCompact_Icc

theorem contDi (h : LogAvgHyp Ω O φ Du uxx ut) (i : Fin N) :
    ContinuousOn (fun X => Du X (EuclideanSpace.single i 1)) (closure Ω ×ˢ Icc 0 1) :=
  h.contD.clm_apply continuousOn_const

theorem cont_dlog (h : LogAvgHyp Ω O φ Du uxx ut) (i : Fin N) :
    ContinuousOn (dlog φ Du i) (closure Ω ×ˢ Icc 0 1) :=
  (h.contDi i).div h.cont fun X hX => (h.pos X hX).ne'

theorem cont_log (h : LogAvgHyp Ω O φ Du uxx ut) :
    ContinuousOn (fun X => Real.log (φ X)) (closure Ω ×ˢ Icc 0 1) :=
  h.cont.log fun X hX => (h.pos X hX).ne'

theorem cont_inv (h : LogAvgHyp Ω O φ Du uxx ut) :
    ContinuousOn (fun X => (φ X)⁻¹) (closure Ω ×ˢ Icc 0 1) :=
  h.cont.inv₀ fun X hX => (h.pos X hX).ne'

/-- The classical line derivative of `φ` in a spatial direction. -/
theorem hasLineDerivAt (h : LogAvgHyp Ω O φ Du uxx ut) {X : E × ℝ}
    (hX : X ∈ Ω ×ˢ Icc (0 : ℝ) 1) (v : E) :
    HasLineDerivAt ℝ φ (Du X v) X (v, 0) := by
  have h1 := (h.hasFDeriv X hX).hasLineDerivAt v
  unfold HasLineDerivAt at h1 ⊢
  convert h1 using 2 with s
  simp only
  congr 1
  ext <;> simp

/-- The space-time weak derivative of `1/φ` in a spatial direction. -/
theorem weak_inv (h : LogAvgHyp Ω O φ Du uxx ut) (j : Fin N) :
    HasWeakLineDerivOn volume O (fun X => (φ X)⁻¹)
      (fun X => -Du X (EuclideanSpace.single j 1) / φ X ^ 2)
      (EuclideanSpace.single j 1, 0) := by
  have hOc := h.O_subset.trans h.subset_closure_Icc
  refine hasWeakLineDerivOn_of_hasLineDerivAt
    ((h.cont_inv.mono hOc).locallyIntegrableOn O.isOpen.measurableSet)
    ((((h.contDi j).neg.div (h.cont.pow 2) fun X hX =>
      pow_ne_zero 2 (h.pos X hX).ne').mono hOc).locallyIntegrableOn O.isOpen.measurableSet)
    fun X hX => ?_
  have h1 := h.hasLineDerivAt (h.O_subset hX) (EuclideanSpace.single j 1)
  unfold HasLineDerivAt at h1 ⊢
  have hne : φ (X + (0 : ℝ) • (EuclideanSpace.single j (1 : ℝ), (0 : ℝ))) ≠ 0 := by
    simpa using (h.pos X (hOc hX)).ne'
  convert h1.inv hne using 1
  simp

/-- The space-time weak derivative of `D_i φ / φ` in the direction `e_j`. -/
theorem weak_dlog (h : LogAvgHyp Ω O φ Du uxx ut) (i j : Fin N) :
    HasWeakLineDerivOn volume O (dlog φ Du i) (ddlog φ Du uxx i j)
      (EuclideanSpace.single j 1, 0) := by
  have hOc := h.O_subset.trans h.subset_closure_Icc
  have hK : ∀ {f : E × ℝ → ℝ}, ContinuousOn f (closure Ω ×ˢ Icc 0 1) →
      ∀ K, IsCompact K → K ⊆ (O : Set (E × ℝ)) → MemLp f 2 (volume.restrict K) :=
    fun hf K hK hKO => memLp_of_continuousOn_compact hK (hf.mono (hKO.trans hOc)) 2
  have hxx : ∀ K, IsCompact K → K ⊆ (O : Set (E × ℝ)) → MemLp (uxx i j) 2 (volume.restrict K) :=
    fun K _ hKO => (h.memLp_xx 2 (by norm_num) (by norm_num) i j).mono_measure
      (Measure.restrict_mono (hKO.trans h.hO.le) le_rfl)
  have h1 := (h.weak_xx i j).bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2)
    (q := 2) (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ENNReal.inv_two_add_inv_two]) (by norm_num [ENNReal.inv_two_add_inv_two])
    (by norm_num [ENNReal.inv_two_add_inv_two]) (h.weak_inv j) (hK (h.contDi i)) hxx
    (hK h.cont_inv) (hK ((h.contDi j).neg.div (h.cont.pow 2) fun X hX =>
      pow_ne_zero 2 (h.pos X hX).ne'))
  simp only [ContinuousLinearMap.mul_apply'] at h1
  convert h1 using 1
  · funext X
    simp [dlog, div_eq_mul_inv]
  · rfl

end LogAvgHyp

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
