/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Coord
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev
public import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
public import Mathlib.MeasureTheory.Group.Prod
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Cylinder

/-!
# Krylov's `W^{1,2}_p` on a cylinder gives Chen's `W^{2,1}_p` (internal)

The sealed oblique parabolic theory (`ParabolicOblique.parabolic_obliqueRobin_ivp`) produces
solutions in Krylov's class `Krylov.IsW12pSobolev` on `(0, T) × Ω` (time first, complex valued,
limits in `L_p` of `C^{1,2}` functions with their classical derivatives), whereas Lam–Lou's strong
solutions use Chen's class `ParabolicEmbedding.IsW21pSobolev` on `Ω × (0, T]` (space first, weak
derivatives). This file proves the inclusion, with the same derivatives: each `C^{1,2}`
approximant has its classical derivatives as weak derivatives
(`TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt`), and weak derivatives pass to `L¹` limits
(`TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub`); `L_p` convergence on the bounded
cylinder gives `L¹` convergence.

## Main statements

* `hasWeakLineDerivOn_of_approx`: the limit step, on an open preimage `toTimeFirst ⁻¹' Q`.
* `isW21pSobolev_of_isW12pSobolev_cyl`: the bridge on `Ω × (0, T]`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology TauCeti ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal

variable {n : ℕ}

/-- Lebesgue measure on `ℝⁿ × ℝ` is an additive Haar measure (activated locally). -/
theorem volume_isAddHaarMeasure_eprod' :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
    (volume : Measure ℝ)).IsAddHaarMeasure

attribute [local instance] volume_isAddHaarMeasure_eprod'

/-- On a set of finite measure, `L_p` convergence (`p ≥ 1`) implies `L¹` convergence, in the
lower-integral form. -/
theorem tendsto_lintegral_of_tendsto_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → α → ℂ}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (h : Tendsto (fun k => eLpNorm (f k) p μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ x, ‖f k x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hθ : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by
      have h1 : (1 : ℝ≥0∞).toReal = 1 := by simp
      rw [h1, sub_nonneg]
      rcases eq_or_ne p ∞ with rfl | hpt
      · simp
      · have h2 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
        simpa using one_div_le_one_div_of_le zero_lt_one h2) (measure_ne_top μ univ)
  have hup := ENNReal.Tendsto.mul_const h (Or.inr hθ)
  rw [zero_mul] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => zero_le)
    fun k => ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm (hf k)]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hf k)

/-- **The limit step.** Let `Q` (time first) be measurable of finite measure with open preimage
`U = toTimeFirst ⁻¹' Q`. If the functions `W k`, `dW k` are continuous on `Q`, `dW k` is the line
derivative of `W k ∘ toTimeFirst` in the direction `e` at every point of `U`, and
`W k → w`, `dW k → dw` in `L_p(Q)`, `p ≥ 1`, then `dw ∘ toTimeFirst` is the weak derivative of
`w ∘ toTimeFirst` in the direction `e` on `U`. -/
theorem hasWeakLineDerivOn_of_approx {Q : Set (ℝ × (Fin n → ℝ))} (hQ : MeasurableSet Q)
    (hQfin : volume Q ≠ ∞) (hU : IsOpen (toTimeFirst ⁻¹' Q)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {e : EuclideanSpace ℝ (Fin n) × ℝ} {w dw : ℝ × (Fin n → ℝ) → ℂ}
    {W dW : ℕ → ℝ × (Fin n → ℝ) → ℂ}
    (hWc : ∀ k, ContinuousOn (W k) Q) (hdWc : ∀ k, ContinuousOn (dW k) Q)
    (hder : ∀ k, ∀ X ∈ toTimeFirst ⁻¹' Q,
      HasLineDerivAt ℝ (W k ∘ toTimeFirst) (dW k (toTimeFirst X)) X e)
    (hw : MemLp w p (volume.restrict Q)) (hdw : MemLp dw p (volume.restrict Q))
    (h1 : Tendsto (fun k => eLpNorm (W k - w) p (volume.restrict Q)) atTop (𝓝 0))
    (h2 : Tendsto (fun k => eLpNorm (dW k - dw) p (volume.restrict Q)) atTop (𝓝 0)) :
    HasWeakLineDerivOn volume ⟨toTimeFirst ⁻¹' Q, hU⟩ (w ∘ toTimeFirst) (dw ∘ toTimeFirst) e := by
  have hfin : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQfin
  have hUm : MeasurableSet (toTimeFirst ⁻¹' Q) := hU.measurableSet
  have hli : ∀ {f : ℝ × (Fin n → ℝ) → ℂ}, MemLp f p (volume.restrict Q) →
      LocallyIntegrableOn (f ∘ toTimeFirst) (toTimeFirst ⁻¹' Q) volume := fun hf =>
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((memLp_comp_toTimeFirst hQ hf).locallyIntegrable hp)
  have hcomp : ∀ {f : ℝ × (Fin n → ℝ) → ℂ}, ContinuousOn f Q →
      ContinuousOn (f ∘ toTimeFirst) (toTimeFirst ⁻¹' Q) := fun hf =>
    hf.comp continuous_toTimeFirst.continuousOn (mapsTo_preimage _ _)
  have hconv : ∀ {F : ℕ → ℝ × (Fin n → ℝ) → ℂ} {f : ℝ × (Fin n → ℝ) → ℂ},
      (∀ k, ContinuousOn (F k) Q) → MemLp f p (volume.restrict Q) →
      Tendsto (fun k => eLpNorm (F k - f) p (volume.restrict Q)) atTop (𝓝 0) →
      Tendsto (fun k => ∫⁻ X in toTimeFirst ⁻¹' Q, ‖(F k ∘ toTimeFirst) X -
        (f ∘ toTimeFirst) X‖ₑ) atTop (𝓝 0) := by
    intro F f hF hf hlim
    have hm : ∀ k, AEStronglyMeasurable (F k - f) (volume.restrict Q) := fun k =>
      ((hF k).aestronglyMeasurable hQ).sub hf.aestronglyMeasurable
    refine (tendsto_lintegral_of_tendsto_eLpNorm hp hm hlim).congr fun k => ?_
    have e1 := eLpNorm_one_eq_lintegral_eNorm (hm k)
    have e2 := eLpNorm_one_eq_lintegral_eNorm
      ((hm k).comp_measurePreserving (measurePreserving_toTimeFirst_restrict hQ))
    have e3 := eLpNorm_comp_toTimeFirst hQ (p := 1) (hm k)
    exact e1.symm.trans (e3.symm.trans e2)
  refine hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub (u := fun k => W k ∘ toTimeFirst)
    (u' := fun k => dW k ∘ toTimeFirst) (hli hw) (hli hdw) (fun k => ?_) (hconv hWc hw h1)
    (hconv hdWc hdw h2)
  exact hasWeakLineDerivOn_of_hasLineDerivAt ((hcomp (hWc k)).locallyIntegrableOn hUm)
    ((hcomp (hdWc k)).locallyIntegrableOn hUm) fun X hX => hder k X hX

/-- The open cylinder `Ω × (0, T)` as an element of `Opens`, equal to the interior of `Ω × (0, T]`
used by `IsW21pSobolev`. -/
theorem opens_interior_cyl {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (T : ℝ)
    (hU : IsOpen (toTimeFirst ⁻¹' (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}))) :
    (⟨interior (Ω ×ˢ Ioc 0 T), isOpen_interior⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n) × ℝ)) =
      ⟨toTimeFirst ⁻¹' (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}), hU⟩ := by
  ext1
  change interior (Ω ×ˢ Ioc 0 T) = toTimeFirst ⁻¹' (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
  rw [Bounded.interior_prod_Ioc hΩ, preimage_toTimeFirst_cyl]

/-- **Krylov ⇒ Chen on a cylinder.** Let `Ω` be open and bounded, `T > 0`, `1 ≤ q < ∞`. If
`u ∈ W^{1,2}_q((0, T) × Ω)` in Krylov's sense (time first, derivatives `ut`, `ux i`,
`uxx i j = D_j D_i u`), then in space-first coordinates `u ∈ W^{2,1}_q(Ω × (0, T])` in Chen's
sense with the same derivatives. -/
theorem isW21pSobolev_of_isW12pSobolev_cyl {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {q : ℝ} (hq : 1 ≤ q) {T : ℝ}
    {u ut : ℝ × (Fin n → ℝ) → ℂ} {ux : Fin n → ℝ × (Fin n → ℝ) → ℂ}
    {uxx : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ}
    (h : IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux
      uxx) :
    IsW21pSobolev q (Ω ×ˢ Ioc 0 T) (u ∘ toTimeFirst) (ut ∘ toTimeFirst)
      (fun i => ux i ∘ toTimeFirst) (fun i j => uxx i j ∘ toTimeFirst) := by
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin n → ℝ) | z.1 < T} with hQdef
  have hQ : MeasurableSet Q := measurableSet_cyl hΩ T
  have hpre : toTimeFirst ⁻¹' Q = Ω ×ˢ Ioo 0 T := preimage_toTimeFirst_cyl Ω T
  have hU : IsOpen (toTimeFirst ⁻¹' Q) := by rw [hpre]; exact hΩ.prod isOpen_Ioo
  have hQfin : volume Q ≠ ∞ := by
    have h1 : volume (toTimeFirst ⁻¹' Q) = volume Q :=
      measurePreserving_toTimeFirst.measure_preimage hQ.nullMeasurableSet
    rw [← h1, hpre, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by simp)
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq
  have hmeas : (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).restrict (Ω ×ˢ Ioc 0 T) =
      volume.restrict (toTimeFirst ⁻¹' Q) := by
    rw [← Bounded.restrict_interior_prod_Ioc hΩ, Bounded.interior_prod_Ioc hΩ, hpre]
  have hO := opens_interior_cyl hΩ T hU
  obtain ⟨hu, hut, hux, huxx, v, vt, vx, vxx, hC, -, hv, hvt, hvx, hvxx⟩ := h
  have hML : ∀ {f : ℝ × (Fin n → ℝ) → ℂ}, MemLp f (ENNReal.ofReal q) (volume.restrict Q) →
      MemLp (f ∘ toTimeFirst) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T)) :=
    fun hf => by rw [hmeas]; exact memLp_comp_toTimeFirst hQ hf
  refine ⟨hML hu, fun i => hML (hux i), fun i j => hML (huxx i j), hML hut, fun i => ?_,
    fun i j => ?_, ?_⟩
  · rw [hO]
    exact hasWeakLineDerivOn_of_approx hQ hQfin hU hp1 (fun k => (hC k).2.2.2.1.2.1)
      (fun k => ((hC k).2.2.2.2.2.1 i).2.1)
      (fun k X hX => hasLineDerivAt_space_of_hasDerivAt i ((hC k).2.1 i _ hX)) hu (hux i) hv
      (hvx i)
  · rw [hO]
    exact hasWeakLineDerivOn_of_approx hQ hQfin hU hp1 (fun k => ((hC k).2.2.2.2.2.1 i).2.1)
      (fun k => ((hC k).2.2.2.2.2.2 i j).2.1)
      (fun k X hX => hasLineDerivAt_space_of_hasDerivAt j ((hC k).2.2.1 i j _ hX)) (hux i)
      (huxx i j) (hvx i) (hvxx i j)
  · rw [hO]
    exact hasWeakLineDerivOn_of_approx hQ hQfin hU hp1 (fun k => (hC k).2.2.2.1.2.1)
      (fun k => (hC k).2.2.2.2.1.2.1)
      (fun k X hX => hasLineDerivAt_time_of_hasDerivAt ((hC k).1 _ hX)) hu hut hv hvt

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end

end
