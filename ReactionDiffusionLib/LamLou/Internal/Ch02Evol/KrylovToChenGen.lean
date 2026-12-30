/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.KrylovToChen

/-!
# Krylov's `W^{1,2}_q` on a larger set ⇒ Chen's `W^{2,1}_q(Ω × (s, T])` (internal)

A variant of `isW21pSobolev_of_isW12pSobolev_cyl` with an arbitrary initial time `s` and a
Krylov tuple given on any set `Q'` containing the time-first cylinder `(s, T) × Ω`. It is used
for zero extensions to negative times (Krylov's `W̊^{1,2}_q`, given on `(−∞, T) × Ω`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.isW21pSobolev_of_isW12pSobolev_sub`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology TauCeti ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal

variable {n : ℕ}

/-- The time-first cylinder `(s, T) × Ω`. -/
def cylST (Ω : Set (EuclideanSpace ℝ (Fin n))) (s T : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {z | s < z.1 ∧ z.1 < T ∧ WithLp.toLp 2 z.2 ∈ Ω}

theorem preimage_toTimeFirst_cylST (Ω : Set (EuclideanSpace ℝ (Fin n))) (s T : ℝ) :
    toTimeFirst ⁻¹' cylST Ω s T = Ω ×ˢ Ioo s T := by
  ext X
  simp only [cylST, mem_preimage, mem_ofPred_eq, toTimeFirst, WithLp.toLp_ofLp, mem_prod,
    mem_Ioo]
  tauto

theorem measurableSet_cylST {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (s T : ℝ) :
    MeasurableSet (cylST Ω s T) := by
  have : cylST Ω s T = {z : ℝ × (Fin n → ℝ) | s < z.1 ∧ z.1 < T} ∩
      (fun z : ℝ × (Fin n → ℝ) => WithLp.toLp 2 z.2) ⁻¹' Ω := by
    ext z
    simp only [cylST, mem_ofPred_eq, mem_inter_iff, mem_preimage]
    tauto
  rw [this]
  refine MeasurableSet.inter ?_ (hΩ.measurableSet.preimage ?_)
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  · exact ((PiLp.continuous_toLp 2 _).comp continuous_snd).measurable

theorem interior_prod_Ioc_gen {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (s T : ℝ) :
    interior (Ω ×ˢ Ioc s T) = Ω ×ˢ Ioo s T := by
  rw [interior_prod_eq, hΩ.interior_eq, interior_Ioc]

theorem restrict_prod_Ioc_eq_Ioo {Ω : Set (EuclideanSpace ℝ (Fin n))} (s T : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).restrict (Ω ×ˢ Ioc s T) =
      volume.restrict (Ω ×ˢ Ioo s T) := by
  refine Measure.restrict_congr_set ?_
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · refine measure_mono_null (t := univ ×ˢ {T}) ?_ ?_
    · rintro ⟨x, t⟩ ⟨⟨hx, ht0, htT⟩, hno⟩
      refine ⟨mem_univ x, ?_⟩
      by_contra hne
      exact hno ⟨hx, ht0, lt_of_le_of_ne htT hne⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  · rw [show Ω ×ˢ Ioo s T \ Ω ×ˢ Ioc s T = ∅ from
      sdiff_eq_empty.2 (prod_mono le_rfl Ioo_subset_Ioc_self), measure_empty]

/-- `L_p` convergence on `Q'` implies `L_p` convergence on a subset. -/
theorem tendsto_eLpNorm_mono {Q Q' : Set (ℝ × (Fin n → ℝ))} (hQ : Q ⊆ Q') {p : ℝ≥0∞}
    {f : ℕ → ℝ × (Fin n → ℝ) → ℂ}
    (h : Tendsto (fun k => eLpNorm (f k) p (volume.restrict Q')) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (f k) p (volume.restrict Q)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => eLpNorm_mono_measure _ (Measure.restrict_mono hQ le_rfl)

/-- **Krylov on `Q' ⊇ (s, T) × Ω` ⇒ Chen on `Ω × (s, T]`**, same derivatives (space-first). -/
theorem isW21pSobolev_of_isW12pSobolev_sub {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {q : ℝ} (hq : 1 ≤ q) {s T : ℝ}
    {Q' : Set (ℝ × (Fin n → ℝ))} (hQ' : cylST Ω s T ⊆ Q')
    {u ut : ℝ × (Fin n → ℝ) → ℂ} {ux : Fin n → ℝ × (Fin n → ℝ) → ℂ}
    {uxx : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ}
    (h : IsW12pSobolev (ENNReal.ofReal q) Q' u ut ux uxx) :
    IsW21pSobolev q (Ω ×ˢ Ioc s T) (u ∘ toTimeFirst) (ut ∘ toTimeFirst)
      (fun i => ux i ∘ toTimeFirst) (fun i j => uxx i j ∘ toTimeFirst) := by
  set Q := cylST Ω s T with hQdef
  have hQ : MeasurableSet Q := measurableSet_cylST hΩ s T
  have hpre : toTimeFirst ⁻¹' Q = Ω ×ˢ Ioo s T := preimage_toTimeFirst_cylST Ω s T
  have hU : IsOpen (toTimeFirst ⁻¹' Q) := by rw [hpre]; exact hΩ.prod isOpen_Ioo
  have hQfin : volume Q ≠ ∞ := by
    have h1 : volume (toTimeFirst ⁻¹' Q) = volume Q :=
      measurePreserving_toTimeFirst.measure_preimage hQ.nullMeasurableSet
    rw [← h1, hpre, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by simp)
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq
  have hmeas : (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).restrict (Ω ×ˢ Ioc s T) =
      volume.restrict (toTimeFirst ⁻¹' Q) := by
    rw [restrict_prod_Ioc_eq_Ioo, hpre]
  have hO : (⟨interior (Ω ×ˢ Ioc s T), isOpen_interior⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n) × ℝ)) = ⟨toTimeFirst ⁻¹' Q, hU⟩ := by
    ext1
    change interior (Ω ×ˢ Ioc s T) = toTimeFirst ⁻¹' Q
    rw [interior_prod_Ioc_gen hΩ, hpre]
  obtain ⟨hu, hut, hux, huxx, v, vt, vx, vxx, hC, -, hv, hvt, hvx, hvxx⟩ := h
  have hmono : (volume : Measure (ℝ × (Fin n → ℝ))).restrict Q ≤ volume.restrict Q' :=
    Measure.restrict_mono hQ' le_rfl
  have hML : ∀ {f : ℝ × (Fin n → ℝ) → ℂ}, MemLp f (ENNReal.ofReal q) (volume.restrict Q') →
      MemLp (f ∘ toTimeFirst) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc s T)) :=
    fun hf => by rw [hmeas]; exact memLp_comp_toTimeFirst hQ (hf.mono_measure hmono)
  have hM : ∀ {f : ℝ × (Fin n → ℝ) → ℂ}, MemLp f (ENNReal.ofReal q) (volume.restrict Q') →
      MemLp f (ENNReal.ofReal q) (volume.restrict Q) := fun hf => hf.mono_measure hmono
  refine ⟨hML hu, fun i => hML (hux i), fun i j => hML (huxx i j), hML hut, fun i => ?_,
    fun i j => ?_, ?_⟩
  · rw [hO]
    exact hasWeakLineDerivOn_of_approx hQ hQfin hU hp1
      (fun k => (hC k).2.2.2.1.2.1.mono hQ')
      (fun k => ((hC k).2.2.2.2.2.1 i).2.1.mono hQ')
      (fun k X hX => hasLineDerivAt_space_of_hasDerivAt i ((hC k).2.1 i _ (hQ' hX))) (hM hu)
      (hM (hux i)) (tendsto_eLpNorm_mono hQ' hv) (tendsto_eLpNorm_mono hQ' (hvx i))
  · rw [hO]
    exact hasWeakLineDerivOn_of_approx hQ hQfin hU hp1
      (fun k => ((hC k).2.2.2.2.2.1 i).2.1.mono hQ')
      (fun k => ((hC k).2.2.2.2.2.2 i j).2.1.mono hQ')
      (fun k X hX => hasLineDerivAt_space_of_hasDerivAt j ((hC k).2.2.1 i j _ (hQ' hX)))
      (hM (hux i)) (hM (huxx i j)) (tendsto_eLpNorm_mono hQ' (hvx i))
      (tendsto_eLpNorm_mono hQ' (hvxx i j))
  · rw [hO]
    exact hasWeakLineDerivOn_of_approx hQ hQfin hU hp1
      (fun k => (hC k).2.2.2.1.2.1.mono hQ')
      (fun k => (hC k).2.2.2.2.1.2.1.mono hQ')
      (fun k X hX => hasLineDerivAt_time_of_hasDerivAt ((hC k).1 _ (hQ' hX))) (hM hu) (hM hut)
      (tendsto_eLpNorm_mono hQ' hv) (tendsto_eLpNorm_mono hQ' hvt)

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end
