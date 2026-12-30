/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.LiftOps
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.ZeroExt

/-!
# Lifts on longer time intervals (internal)

A `C^{1,2}` witness on `(0, T) × Ω` vanishing for `t > τ₁`, `τ₁ < T`, is a witness on
`(0, T') × Ω` for every `T' ≥ T` (`isC12BarWitness_top`). Consequently a lift can be extended
to any longer interval after the time cut-off (`IsLift.extend`), and the liftable initial values
increase with the interval: `liftSet Ω β γ q T ≤ liftSet Ω β γ q T'` (`liftSet_mono`).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T T' τ₁ : ℝ}

theorem cyl_inter_lt (hTT : T ≤ T') :
    (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T'}) ∩ {z : ℝ × (Fin d → ℝ) | z.1 < T} =
      parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T} := by
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, lt_of_lt_of_le h3 hTT⟩, h3⟩

/-- Top extension of a bounded continuous function with continuous extension, vanishing for
`t > τ₁`, `τ₁ < T ≤ T'`. -/
theorem isBddContExtendsToClosure_top (hτ : τ₁ < T) (hTT : T ≤ T') {g : ℝ × (Fin d → ℝ) → ℂ}
    (hvan : ∀ z : ℝ × (Fin d → ℝ), τ₁ < z.1 → g z = 0)
    (hg : IsBddContExtendsToClosure (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) g) :
    IsBddContExtendsToClosure (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T'}) g := by
  obtain ⟨⟨D, hD⟩, hgc, G, hGc, hGe⟩ := hg
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin d → ℝ) | z.1 < T} with hQ
  set Q' := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin d → ℝ) | z.1 < T'} with hQ'
  set L := {z : ℝ × (Fin d → ℝ) | z.1 < T} with hL
  set U := {z : ℝ × (Fin d → ℝ) | τ₁ < z.1} with hU
  have hQQ : Q' ∩ L = Q := cyl_inter_lt hTT
  have hLo : IsOpen L := isOpen_lt continuous_fst continuous_const
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hcov : ∀ z : ℝ × (Fin d → ℝ), z ∈ U ∨ z ∈ L := fun z => by
    rcases lt_or_ge τ₁ z.1 with h | h
    · exact Or.inl h
    · exact Or.inr (show z.1 < T by linarith)
  have hclL : closure Q' ∩ L ⊆ closure Q := by
    rw [← hQQ, inter_comm, inter_comm Q']
    exact hLo.inter_closure
  have hG0 : ∀ z ∈ closure Q, τ₁ < z.1 → G z = 0 := by
    have h1 : EqOn G (fun _ => 0) (Q ∩ U) := fun z hz => by
      rw [hGe hz.1]; exact hvan z hz.2
    have h2 := h1.of_subset_closure (hGc.mono inter_subset_left) continuousOn_const
      (inter_subset_inter_left _ subset_closure) (by
        rw [inter_comm, inter_comm Q]; exact hUo.inter_closure)
    exact fun z hz hzt => h2 ⟨hz, hzt⟩
  set G' : ℝ × (Fin d → ℝ) → ℂ := fun z => if τ₁ < z.1 then 0 else G z with hG'
  have hG'G : EqOn G' G (closure Q) := fun z hz => by
    simp only [hG']
    split_ifs with h
    · exact (hG0 z hz h).symm
    · rfl
  have hG'0 : ∀ z : ℝ × (Fin d → ℝ), τ₁ < z.1 → G' =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [hUo.mem_nhds hz] with y hy
    simp only [hG', show τ₁ < y.1 from hy, ite_true]
  have hg0 : ∀ z : ℝ × (Fin d → ℝ), τ₁ < z.1 → g =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [hUo.mem_nhds hz] with y hy using hvan y hy
  refine ⟨⟨max D 0, fun z hz => ?_⟩, fun z hz => ?_, G', fun z hz => ?_, fun z hz => ?_⟩
  · rcases hcov z with h | h
    · rw [hvan z h, norm_zero]; exact le_max_right _ _
    · exact (hD z (hQQ ▸ ⟨hz, h⟩)).trans (le_max_left _ _)
  · rcases hcov z with h | h
    · exact (ContinuousAt.congr (f := fun _ => (0 : ℂ)) continuousAt_const
        (hg0 z h).symm).continuousWithinAt
    · have hzQ : z ∈ Q := hQQ ▸ ⟨hz, h⟩
      refine (hgc z hzQ).mono_of_mem_nhdsWithin ?_
      rw [← hQQ]
      exact inter_mem_nhdsWithin Q' (hLo.mem_nhds h)
  · rcases hcov z with h | h
    · exact (ContinuousAt.congr (f := fun _ => (0 : ℂ)) continuousAt_const
        (hG'0 z h).symm).continuousWithinAt
    · have hzQ : z ∈ closure Q := hclL ⟨hz, h⟩
      have h1 : ContinuousWithinAt G' (closure Q) z :=
        (hGc z hzQ).congr (fun y hy => hG'G hy) (hG'G hzQ)
      refine h1.mono_of_mem_nhdsWithin ?_
      filter_upwards [inter_mem_nhdsWithin (closure Q') (hLo.mem_nhds h),
        self_mem_nhdsWithin] with y hy _
      exact hclL hy
  · rcases hcov z with h | h
    · rw [hvan z h]
      simp only [hG', show τ₁ < z.1 from h, ite_true]
    · have hzQ : z ∈ Q := hQQ ▸ ⟨hz, h⟩
      rw [hG'G (subset_closure hzQ), hGe hzQ]

/-- Top extension of a `C^{1,2}` witness vanishing for `t > τ₁`. -/
theorem isC12BarWitness_top (hτ : τ₁ < T) (hTT : T ≤ T') {w wt : ℝ × (Fin d → ℝ) → ℂ}
    {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hvan : ∀ z : ℝ × (Fin d → ℝ), τ₁ < z.1 →
      w z = 0 ∧ wt z = 0 ∧ (∀ i, wx i z = 0) ∧ ∀ i j, wxx i j z = 0)
    (hw : IsC12BarWitness (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) w wt wx wxx) :
    IsC12BarWitness (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T'}) w wt wx wxx := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
  have hQQ := cyl_inter_lt (Ω := Ω) hTT
  have hcov : ∀ z : ℝ × (Fin d → ℝ), τ₁ < z.1 ∨ z.1 < T := fun z => by
    rcases lt_or_ge τ₁ z.1 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  refine ⟨fun z hz => ?_, fun i z hz => ?_, fun i j z hz => ?_,
    isBddContExtendsToClosure_top hτ hTT (fun z h => (hvan z h).1) h4,
    isBddContExtendsToClosure_top hτ hTT (fun z h => (hvan z h).2.1) h5,
    fun i => isBddContExtendsToClosure_top hτ hTT (fun z h => (hvan z h).2.2.1 i) (h6 i),
    fun i j => isBddContExtendsToClosure_top hτ hTT (fun z h => (hvan z h).2.2.2 i j) (h7 i j)⟩
  · rcases hcov z with h | h
    · rw [(hvan z h).2.1]
      refine (hasDerivAt_const z.1 (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds h] with s hs
      exact (hvan (s, z.2) hs).1
    · exact h1 z (hQQ ▸ ⟨hz, h⟩)
  · rcases hcov z with h | h
    · rw [(hvan z h).2.2.1 i]
      refine (hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      exact (hvan _ (show τ₁ < (z.1, Function.update z.2 i s).1 from h)).1
    · exact h2 i z (hQQ ▸ ⟨hz, h⟩)
  · rcases hcov z with h | h
    · rw [(hvan z h).2.2.2 i j]
      refine (hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      exact (hvan _ (show τ₁ < (z.1, Function.update z.2 j s).1 from h)).2.2.1 i
    · exact h3 i j z (hQQ ▸ ⟨hz, h⟩)

/-- A function continuous on `A × I` and vanishing for `t > τ₁` (`τ₁ < T`) is continuous on
`A × I'` if `I' ∩ (−∞, T) ⊆ I`. -/
theorem continuousOn_top {E : Type*} [TopologicalSpace E] {A : Set E} {I I' : Set ℝ}
    (hI : ∀ t ∈ I', t < T → t ∈ I) (hτ : τ₁ < T) {f : E × ℝ → ℂ}
    (hf : ContinuousOn f (A ×ˢ I)) (hvan : ∀ X : E × ℝ, τ₁ < X.2 → f X = 0) :
    ContinuousOn f (A ×ˢ I') := by
  intro X hX
  rcases lt_or_ge τ₁ X.2 with h | h
  · refine (ContinuousAt.congr (f := fun _ => (0 : ℂ)) continuousAt_const ?_).continuousWithinAt
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with Y hY
    exact (hvan Y hY).symm
  · have hXT : X.2 < T := by linarith
    refine (hf X ⟨hX.1, hI _ hX.2 hXT⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [inter_mem_nhdsWithin (A ×ˢ I')
      ((isOpen_lt continuous_snd continuous_const).mem_nhds hXT), self_mem_nhdsWithin]
      with Y hY _
    exact ⟨hY.1.1, hI _ hY.1.2 hY.2⟩

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {γ : ℝ × (Fin N → ℝ) → ℝ} {q : ℝ}

/-- **Extension of a cut-off lift to a longer interval.** -/
theorem IsLift.extend (hΩ : IsOpen Ω) (hT : 0 < T) (hTT : T ≤ T') {v vt : ℝ × (Fin N → ℝ) → ℂ}
    {vx : Fin N → ℝ × (Fin N → ℝ) → ℂ} {vxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ}
    {V : EuclideanSpace ℝ (Fin N) × ℝ → ℂ} (h : IsLift Ω β γ q T v vt vx vxx V) :
    IsLift Ω β γ q T' (fun z => (cutDown T z.1 : ℂ) * v z)
      (fun z => (cutDown T z.1 : ℂ) * vt z + ((deriv (cutDown T) z.1 : ℝ) : ℂ) * v z)
      (fun i z => (cutDown T z.1 : ℂ) * vx i z) (fun i j z => (cutDown T z.1 : ℂ) * vxx i j z)
      (fun X => (cutDown T X.2 : ℂ) * V X) := by
  have h' := h.cutoff hΩ hT
  have hτ : T / 8 < T := by linarith
  have hη0 : ∀ t, T / 8 < t → cutDown T t = 0 := fun t ht => cutDown_of_ge hT ht.le
  have hdη0 : ∀ t, T / 8 < t → deriv (cutDown T) t = 0 := fun t ht => by
    have : cutDown T =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [eventually_gt_nhds ht] with s hs using hη0 s hs
    rw [this.deriv_eq, deriv_const]
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T} with hQ
  set Q' := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T'} with hQ'
  have hQm : MeasurableSet Q := measurableSet_cyl hΩ T
  have hQ'm : MeasurableSet Q' := measurableSet_cyl hΩ T'
  have hQQ' : Q ⊆ Q' := fun z hz => ⟨hz.1, lt_of_lt_of_le hz.2 hTT⟩
  have hres : (volume.restrict Q').restrict Q = volume.restrict Q := by
    rw [Measure.restrict_restrict hQm, inter_eq_left.2 hQQ']
  have hind : ∀ F : ℝ × (Fin N → ℝ) → ℂ, (∀ z : ℝ × (Fin N → ℝ), T / 8 < z.1 → F z = 0) →
      F =ᵐ[volume.restrict Q'] Q.indicator F := fun F hF => by
    refine (ae_restrict_iff' hQ'm).2 (Eventually.of_forall fun z hz => ?_)
    by_cases hzT : z.1 < T
    · rw [indicator_of_mem (show z ∈ Q from ⟨hz.1, hzT⟩)]
    · rw [indicator_of_notMem (fun h : z ∈ Q => hzT h.2), hF z (by push Not at hzT; linarith)]
  have hE : ∀ F : ℝ × (Fin N → ℝ) → ℂ, (∀ z : ℝ × (Fin N → ℝ), T / 8 < z.1 → F z = 0) →
      ∀ p : ℝ≥0∞, eLpNorm F p (volume.restrict Q') = eLpNorm F p (volume.restrict Q) :=
    fun F hF p => by
      rw [eLpNorm_congr_ae (hind F hF),
        eLpNorm_indicator_eq_eLpNorm_restrict hQm.nullMeasurableSet, hres]
  have hM : ∀ {F : ℝ × (Fin N → ℝ) → ℂ}, (∀ z : ℝ × (Fin N → ℝ), T / 8 < z.1 → F z = 0) →
      ∀ {p : ℝ≥0∞}, MemLp F p (volume.restrict Q) → MemLp F p (volume.restrict Q') :=
    fun hF p hm => by
      refine MemLp.ae_eq (hind _ hF).symm ?_
      exact (memLp_indicator_iff_restrict hQm.nullMeasurableSet).2 (by rw [hres]; exact hm)
  obtain ⟨hu1, hu2, hu3, hu4, w, wt, wx, wxx, hv, hvL, hc1, hc2, hc3, hc4⟩ := h.sob
  obtain ⟨C, hC⟩ := exists_cutDown_bound hT
  have hm := contDiff_cutDown T
  have hmc := hm.continuous
  have hdc : Continuous (deriv (cutDown T)) := hm.continuous_deriv (by simp)
  have hC1 : ∀ z ∈ Q, |cutDown T z.1| ≤ C := fun z _ => (hC z.1).1
  have hC2 : ∀ z ∈ Q, |deriv (cutDown T) z.1| ≤ C := fun z _ => (hC z.1).2
  have v1 : ∀ (F : ℝ × (Fin N → ℝ) → ℂ) (z : ℝ × (Fin N → ℝ)), T / 8 < z.1 →
      (cutDown T z.1 : ℂ) * F z = 0 := fun F z hz => by simp [hη0 z.1 hz]
  have v2 : ∀ (F G : ℝ × (Fin N → ℝ) → ℂ) (z : ℝ × (Fin N → ℝ)), T / 8 < z.1 →
      (cutDown T z.1 : ℂ) * F z + ((deriv (cutDown T) z.1 : ℝ) : ℂ) * G z = 0 :=
    fun F G z hz => by simp [hη0 z.1 hz, hdη0 z.1 hz]
  have M1 := fun {f : ℝ × (Fin N → ℝ) → ℂ} (hf : MemLp f (ENNReal.ofReal q) (volume.restrict Q))
    => IVP.memLp_timeMul hQm hmc hC1 hf
  have M2 := fun {f : ℝ × (Fin N → ℝ) → ℂ} (hf : MemLp f (ENNReal.ofReal q) (volume.restrict Q))
    => IVP.memLp_timeMul hQm hdc hC2 hf
  have hsob : IsW12pSobolev (ENNReal.ofReal q) Q' (fun z => (cutDown T z.1 : ℂ) * v z)
      (fun z => (cutDown T z.1 : ℂ) * vt z + ((deriv (cutDown T) z.1 : ℝ) : ℂ) * v z)
      (fun i z => (cutDown T z.1 : ℂ) * vx i z)
      (fun i j z => (cutDown T z.1 : ℂ) * vxx i j z) := by
    refine ⟨hM (v1 _) (M1 hu1), hM (v2 _ _) ((M1 hu2).add (M2 hu1)),
      fun i => hM (v1 _) (M1 (hu3 i)), fun i j => hM (v1 _) (M1 (hu4 i j)),
      fun n z => (cutDown T z.1 : ℂ) * w n z,
      fun n z => (cutDown T z.1 : ℂ) * wt n z + ((deriv (cutDown T) z.1 : ℝ) : ℂ) * w n z,
      fun n i z => (cutDown T z.1 : ℂ) * wx n i z,
      fun n i j z => (cutDown T z.1 : ℂ) * wxx n i j z,
      fun n => isC12BarWitness_top hτ hTT
        (fun z hz => ⟨v1 _ z hz, v2 _ _ z hz, fun i => v1 _ z hz, fun i j => v1 _ z hz⟩)
        (IVP.IsC12BarWitness.timeMul hm (fun z _ => hC z.1) (hv n)),
      fun n => ⟨hM (v1 _) (M1 (hvL n).1), hM (v2 _ _) ((M1 (hvL n).2.1).add (M2 (hvL n).1)),
        fun i => hM (v1 _) (M1 ((hvL n).2.2.1 i)),
        fun i j => hM (v1 _) (M1 ((hvL n).2.2.2 i j))⟩, ?_, ?_, fun i => ?_, fun i j => ?_⟩
    · refine (IVP.tendsto_timeMul hQm hmc hC1 hc1).congr fun n => (hE _ (fun z hz => ?_) _).symm
      simp [hη0 z.1 hz]
    · refine (tendsto_eLpNorm_add_sub_add (IVP.tendsto_timeMul hQm hmc hC1 hc2)
        (IVP.tendsto_timeMul hQm hdc hC2 hc1)).congr fun n => (hE _ (fun z hz => ?_) _).symm
      simp [hη0 z.1 hz, hdη0 z.1 hz]
    · refine (IVP.tendsto_timeMul hQm hmc hC1 (hc3 i)).congr fun n =>
        (hE _ (fun z hz => ?_) _).symm
      simp [hη0 z.1 hz]
    · refine (IVP.tendsto_timeMul hQm hmc hC1 (hc4 i j)).congr fun n =>
        (hE _ (fun z hz => ?_) _).symm
      simp [hη0 z.1 hz]
  have hSm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) T) := hΩ.measurableSet.prod measurableSet_Ioo
  have hSm' : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) T') := hΩ.measurableSet.prod measurableSet_Ioo
  obtain ⟨G, hGc, hG0, hGa⟩ := h.bc
  refine ⟨hsob, continuousOn_top (I := Icc 0 T) (I' := Icc 0 T')
    (fun t ht htT => ⟨ht.1, htT.le⟩) hτ h'.cont
    (fun X hX => by simp [hη0 X.2 hX]), ?_, fun X => (cutDown T X.2 : ℂ) * G X, ?_, ?_, ?_⟩
  · have h1 := (ae_restrict_iff' hSm).1 h'.ae
    refine (ae_restrict_iff' hSm').2 (h1.mono fun X hX hXS => ?_)
    by_cases hXT : X.2 < T
    · exact hX ⟨hXS.1, hXS.2.1, hXT⟩
    · push Not at hXT
      simp [toTimeFirst, hη0 X.2 (by linarith)]
  · refine continuousOn_top (I := Ioo 0 T) (I' := Ioo 0 T') (fun t ht htT => ⟨ht.1, htT⟩) hτ
      (((Complex.continuous_ofReal.comp (hmc.comp continuous_snd)).continuousOn).mul hGc)
      (fun X hX => by simp [hη0 X.2 hX])
  · intro X hX
    by_cases hXT : X.2 < T
    · simp [hG0 X ⟨hX.1, hX.2.1, hXT⟩]
    · push Not at hXT
      simp [hη0 X.2 (by linarith)]
  · have h1 := (ae_restrict_iff' hSm).1 hGa
    refine (ae_restrict_iff' hSm').2 (h1.mono fun X hX hXS => ?_)
    by_cases hXT : X.2 < T
    · have := hX ⟨hXS.1, hXS.2.1, hXT⟩
      simp only [Function.comp_apply] at this ⊢
      rw [← this, mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by simp only [toTimeFirst]; ring
      · simp only [toTimeFirst]; ring
    · push Not at hXT
      simp [toTimeFirst, hη0 X.2 (by linarith)]

/-- **Liftable initial values increase with the interval.** -/
theorem liftSet_mono (hΩ : IsOpen Ω) (hT : 0 < T) (hTT : T ≤ T') :
    liftSet Ω β γ q T ≤ liftSet Ω β γ q T' := fun u₀ hu₀ => by
  obtain ⟨v, vt, vx, vxx, V, hL, hV0⟩ := mem_liftSet.1 hu₀
  exact mem_liftSet.2 ⟨_, _, _, _, _, hL.extend hΩ hT hTT, fun x => by
    rw [IsLift.cutoff_zero hT, hV0 x]⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end
