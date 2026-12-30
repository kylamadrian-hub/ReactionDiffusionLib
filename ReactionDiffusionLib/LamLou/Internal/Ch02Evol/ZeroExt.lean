/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.IsW12pZeroInitial
public import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.Gauge
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.KrylovToChenGen

/-!
# Zero initial value after a time cut-off (internal)

If `u ∈ W^{1,2}_p((0, T) × Ω)` and `m` is a smooth function of time with `m, m'` bounded and
`m = 0` on `(−∞, τ₀)`, `τ₀ > 0`, then `m(t) u ∈ W̊^{1,2}_p((0, T) × Ω)` in Krylov's sense
(Definition 2.5.1: the extension by zero to `t ≤ 0` is in `W^{1,2}_p((−∞, T) × Ω)`):
`isW12pZeroInitial_timeMul`. This is the input of the zero-initial estimate (A)(ii) in the
interior-in-time estimate.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.isW12pZeroInitial_timeMul`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal

variable {d : ℕ}

/-- The cylinder `(−∞, T) × Ω` meets `{t > 0}` in `(0, T) × Ω`. -/
theorem cylBot_inter_halfSpace (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    (parabolicCyl Ω ⊥ ∩ {z | z.1 < T}) ∩ halfSpace d (0 : ℝ) =
      parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T} := by
  ext z
  simp only [parabolicCyl, halfSpace, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨-, h1⟩, h2⟩, h3⟩
    exact ⟨⟨h3, h1⟩, h2⟩
  · rintro ⟨⟨h3, h1⟩, h2⟩
    exact ⟨⟨⟨WithBot.bot_lt_coe _, h1⟩, h2⟩, h3⟩

section
variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {T τ₀ : ℝ}

theorem isOpen_halfSpace0 : IsOpen (halfSpace d (0 : ℝ)) := by
  have : halfSpace d (0 : ℝ) = {z : ℝ × (Fin d → ℝ) | 0 < z.1} := by
    ext z
    exact WithBot.coe_lt_coe
  rw [this]
  exact isOpen_lt continuous_const continuous_fst

theorem lt_or_mem_halfSpace (hτ₀ : 0 < τ₀) (z : ℝ × (Fin d → ℝ)) :
    z.1 < τ₀ ∨ z ∈ halfSpace d (0 : ℝ) := by
  rcases lt_or_ge z.1 τ₀ with h | h
  · exact Or.inl h
  · exact Or.inr (show ((0 : ℝ) : WithBot ℝ) < (z.1 : WithBot ℝ) from
      WithBot.coe_lt_coe.2 (by linarith))

theorem indicator_eq_zero_of_lt {f : ℝ × (Fin d → ℝ) → ℂ}
    (hf : ∀ z : ℝ × (Fin d → ℝ), z.1 < τ₀ → f z = 0) {z : ℝ × (Fin d → ℝ)} (hz : z.1 < τ₀) :
    (halfSpace d (0 : ℝ)).indicator f z = 0 := by
  by_cases hzH : z ∈ halfSpace d (0 : ℝ)
  · rw [indicator_of_mem hzH, hf z hz]
  · rw [indicator_of_notMem hzH]

/-- A function vanishing for `t < τ₀` (`τ₀ > 0`), bounded, continuous and extending continuously
to the closure of `(0, T) × Ω`: its zero extension has the same properties on `(−∞, T) × Ω`. -/
theorem isBddContExtendsToClosure_indicator (hτ₀ : 0 < τ₀) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hvan : ∀ z : ℝ × (Fin d → ℝ), z.1 < τ₀ → g z = 0)
    (hg : IsBddContExtendsToClosure (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) g) :
    IsBddContExtendsToClosure (parabolicCyl Ω ⊥ ∩ {z | z.1 < T})
      ((halfSpace d (0 : ℝ)).indicator g) := by
  obtain ⟨⟨D, hD⟩, hgc, G, hGc, hGe⟩ := hg
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin d → ℝ) | z.1 < T} with hQ
  set Q' := parabolicCyl Ω ⊥ ∩ {z : ℝ × (Fin d → ℝ) | z.1 < T} with hQ'
  set H := halfSpace d (0 : ℝ) with hH
  have hQQ : Q' ∩ H = Q := cylBot_inter_halfSpace Ω T
  have hQH : Q ⊆ H := fun z hz => (hQQ ▸ hz : z ∈ Q' ∩ H).2
  have hHo : IsOpen H := isOpen_halfSpace0
  have hLo : IsOpen {z : ℝ × (Fin d → ℝ) | z.1 < τ₀} := isOpen_lt continuous_fst continuous_const
  have hclH : closure Q' ∩ H ⊆ closure Q := by
    rw [← hQQ, inter_comm, inter_comm Q']
    exact hHo.inter_closure
  -- `G = 0` on `closure Q ∩ {t < τ₀}`
  have hG0 : ∀ z ∈ closure Q, z.1 < τ₀ → G z = 0 := by
    have h1 : EqOn G (fun _ => 0) (Q ∩ {z | z.1 < τ₀}) := fun z hz => by
      rw [hGe hz.1]; exact hvan z hz.2
    have h2 := h1.of_subset_closure (hGc.mono inter_subset_left) continuousOn_const
      (inter_subset_inter_left _ subset_closure) (by
        rw [inter_comm, inter_comm Q]; exact hLo.inter_closure)
    exact fun z hz hzt => h2 ⟨hz, hzt⟩
  set G' : ℝ × (Fin d → ℝ) → ℂ := fun z => if z.1 < τ₀ then 0 else G z with hG'
  have hG'G : EqOn G' G (closure Q) := fun z hz => by
    simp only [hG']
    split_ifs with h
    · exact (hG0 z hz h).symm
    · rfl
  have hG'0 : ∀ z : ℝ × (Fin d → ℝ), z.1 < τ₀ → G' =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [hLo.mem_nhds hz] with y hy
    simp only [hG', ite_eq_left (show y.1 < τ₀ from hy)]
  refine ⟨⟨max D 0, fun z hz => ?_⟩, fun z hz => ?_, G', fun z hz => ?_, fun z hz => ?_⟩
  · by_cases hzH : z ∈ H
    · rw [indicator_of_mem hzH]
      exact (hD z (hQQ ▸ ⟨hz, hzH⟩)).trans (le_max_left _ _)
    · rw [indicator_of_notMem hzH, norm_zero]
      exact le_max_right _ _
  · rcases lt_or_mem_halfSpace hτ₀ z with h | hzH
    · refine (ContinuousAt.congr (f := fun _ => (0 : ℂ)) continuousAt_const ?_).continuousWithinAt
      filter_upwards [hLo.mem_nhds h] with y hy
      exact (indicator_eq_zero_of_lt hvan hy).symm
    · have hzQ : z ∈ Q := hQQ ▸ ⟨hz, hzH⟩
      have h1 : ContinuousWithinAt (H.indicator g) Q z :=
        (hgc z hzQ).congr (fun y hy => indicator_of_mem (hQH hy) g) (indicator_of_mem hzH g)
      refine h1.mono_of_mem_nhdsWithin ?_
      rw [← hQQ]
      exact inter_mem_nhdsWithin Q' (hHo.mem_nhds hzH)
  · rcases lt_or_mem_halfSpace hτ₀ z with h | hzH
    · exact (ContinuousAt.congr (f := fun _ => (0 : ℂ)) continuousAt_const
        (hG'0 z h).symm).continuousWithinAt
    · have hzQ : z ∈ closure Q := hclH ⟨hz, hzH⟩
      have h1 : ContinuousWithinAt G' (closure Q) z :=
        (hGc z hzQ).congr (fun y hy => hG'G hy) (hG'G hzQ)
      refine h1.mono_of_mem_nhdsWithin ?_
      filter_upwards [inter_mem_nhdsWithin (closure Q') (hHo.mem_nhds hzH),
        self_mem_nhdsWithin] with y hy _
      exact hclH hy
  · rcases lt_or_mem_halfSpace hτ₀ z with h | hzH
    · rw [indicator_eq_zero_of_lt hvan h]
      simp only [hG', h, ite_true]
    · have hzQ : z ∈ Q := hQQ ▸ ⟨hz, hzH⟩
      rw [indicator_of_mem hzH, hG'G (subset_closure hzQ), hGe hzQ]

/-- The zero extension of a `C^{1,2}` witness vanishing for `t < τ₀` is a witness on
`(−∞, T) × Ω`. -/
theorem isC12BarWitness_indicator (hτ₀ : 0 < τ₀) {w wt : ℝ × (Fin d → ℝ) → ℂ}
    {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hvan : ∀ z : ℝ × (Fin d → ℝ), z.1 < τ₀ →
      w z = 0 ∧ wt z = 0 ∧ (∀ i, wx i z = 0) ∧ ∀ i j, wxx i j z = 0)
    (hw : IsC12BarWitness (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) w wt wx wxx) :
    IsC12BarWitness (parabolicCyl Ω ⊥ ∩ {z | z.1 < T}) ((halfSpace d (0 : ℝ)).indicator w)
      ((halfSpace d (0 : ℝ)).indicator wt) (fun i => (halfSpace d (0 : ℝ)).indicator (wx i))
      (fun i j => (halfSpace d (0 : ℝ)).indicator (wxx i j)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
  set H := halfSpace d (0 : ℝ) with hH
  have hQQ := cylBot_inter_halfSpace Ω T
  have hHo : IsOpen H := isOpen_halfSpace0
  have hline : ∀ (z : ℝ × (Fin d → ℝ)) (y : Fin d → ℝ), z ∈ H → (z.1, y) ∈ H := fun z y h => h
  refine ⟨fun z hz => ?_, fun i z hz => ?_, fun i j z hz => ?_,
    isBddContExtendsToClosure_indicator hτ₀ (fun z h => (hvan z h).1) h4,
    isBddContExtendsToClosure_indicator hτ₀ (fun z h => (hvan z h).2.1) h5,
    fun i => isBddContExtendsToClosure_indicator hτ₀ (fun z h => (hvan z h).2.2.1 i) (h6 i),
    fun i j => isBddContExtendsToClosure_indicator hτ₀ (fun z h => (hvan z h).2.2.2 i j)
      (h7 i j)⟩
  · rcases lt_or_mem_halfSpace hτ₀ z with h | hzH
    · rw [indicator_eq_zero_of_lt (fun y hy => (hvan y hy).2.1) h]
      refine (hasDerivAt_const z.1 (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds h] with s hs
      exact indicator_eq_zero_of_lt (fun y hy => (hvan y hy).1) (z := (s, z.2)) hs
    · have hzQ : z ∈ parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T} := hQQ ▸ ⟨hz, hzH⟩
      have hz0 : (0 : ℝ) < z.1 := WithBot.coe_lt_coe.1 hzH
      rw [indicator_of_mem hzH]
      refine (h1 z hzQ).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hz0] with s hs
      exact indicator_of_mem (show ((0 : ℝ) : WithBot ℝ) < (s : WithBot ℝ) from
        WithBot.coe_lt_coe.2 hs) w
  · beta_reduce
    by_cases hzH : z ∈ H
    · have hzQ : z ∈ parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T} := hQQ ▸ ⟨hz, hzH⟩
      rw [indicator_of_mem hzH]
      refine (h2 i z hzQ).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      exact indicator_of_mem (hline z _ hzH) w
    · rw [indicator_of_notMem hzH]
      refine (hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      exact indicator_of_notMem (show (z.1, Function.update z.2 i s) ∉ H from fun h => hzH h) w
  · beta_reduce
    by_cases hzH : z ∈ H
    · have hzQ : z ∈ parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T} := hQQ ▸ ⟨hz, hzH⟩
      rw [indicator_of_mem hzH]
      refine (h3 i j z hzQ).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      exact indicator_of_mem (hline z _ hzH) (wx i)
    · rw [indicator_of_notMem hzH]
      refine (hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      exact indicator_of_notMem (show (z.1, Function.update z.2 j s) ∉ H from fun h => hzH h)
        (wx i)

/-- **Zero initial value after a time cut-off.** See the module docstring. -/
theorem isW12pZeroInitial_timeMul {p : ℝ≥0∞} (hΩ : IsOpen Ω) {C : ℝ} (hτ₀ : 0 < τ₀)
    {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) (hm0 : ∀ t < τ₀, m t = 0)
    (hC : ∀ t, |m t| ≤ C ∧ |deriv m t| ≤ C)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux uxx) :
    IsW12pZeroInitial p Ω T (fun z => (m z.1 : ℂ) * u z)
      (fun z => (m z.1 : ℂ) * ut z + ((deriv m z.1 : ℝ) : ℂ) * u z)
      (fun i z => (m z.1 : ℂ) * ux i z) (fun i j z => (m z.1 : ℂ) * uxx i j z) := by
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin d → ℝ) | z.1 < T} with hQ
  set Q' := parabolicCyl Ω ⊥ ∩ {z : ℝ × (Fin d → ℝ) | z.1 < T} with hQ'
  set H := halfSpace d (0 : ℝ) with hH
  have hQm : MeasurableSet Q := by
    have : Q = cylST Ω 0 T := by
      ext z
      simp only [hQ, cylST, parabolicCyl, halfSpace, mem_inter_iff, mem_ofPred_eq]
      rw [show ((0 : ℝ) : WithBot ℝ) < (z.1 : WithBot ℝ) ↔ 0 < z.1 from WithBot.coe_lt_coe]
      tauto
    rw [this]; exact measurableSet_cylST hΩ 0 T
  have hHm : MeasurableSet H := isOpen_halfSpace0.measurableSet
  have hres : (volume.restrict Q').restrict H = volume.restrict Q := by
    rw [Measure.restrict_restrict hHm, inter_comm, cylBot_inter_halfSpace]
  have hE : ∀ f : ℝ × (Fin d → ℝ) → ℂ,
      eLpNorm (H.indicator f) p (volume.restrict Q') = eLpNorm f p (volume.restrict Q) :=
    fun f => by rw [eLpNorm_indicator_eq_eLpNorm_restrict hHm.nullMeasurableSet, hres]
  have hM : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, MemLp f p (volume.restrict Q) →
      MemLp (H.indicator f) p (volume.restrict Q') := fun hf =>
    (memLp_indicator_iff_restrict hHm.nullMeasurableSet).2 (by rw [hres]; exact hf)
  have hT : ∀ {f : ℕ → ℝ × (Fin d → ℝ) → ℂ} {F : ℝ × (Fin d → ℝ) → ℂ},
      Tendsto (fun n => eLpNorm (f n - F) p (volume.restrict Q)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (H.indicator (f n) - H.indicator F) p (volume.restrict Q'))
        atTop (𝓝 0) := fun {f F} h => by
    refine h.congr fun n => ?_
    rw [← hE]
    congr 1
    ext z
    simp only [Pi.sub_apply]
    by_cases hz : z ∈ H
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz]
  have hdm0 : ∀ t < τ₀, deriv m t = 0 := fun t ht => by
    have h : m =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds ht] with s hs using hm0 s hs
    rw [h.deriv_eq, deriv_const]
  have hTu := IVP.IsW12pSobolev.timeMul hQm hm (fun z _ => hC z.1) hu
  refine ⟨hTu, ?_⟩
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, hc1, hc2, hc3, hc4⟩ := hu
  obtain ⟨hw1, hw2, hw3, hw4, -⟩ := hTu
  have hmc := hm.continuous
  have hdc : Continuous (deriv m) := hm.continuous_deriv (by simp)
  have hC1 : ∀ z ∈ Q, |m z.1| ≤ C := fun z _ => (hC z.1).1
  have hC2 : ∀ z ∈ Q, |deriv m z.1| ≤ C := fun z _ => (hC z.1).2
  have M1 := fun {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict Q)) =>
    IVP.memLp_timeMul hQm hmc hC1 hf
  have M2 := fun {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict Q)) =>
    IVP.memLp_timeMul hQm hdc hC2 hf
  refine ⟨hM hw1, hM hw2, fun i => hM (hw3 i), fun i j => hM (hw4 i j),
    fun n => H.indicator fun z => (m z.1 : ℂ) * v n z,
    fun n => H.indicator fun z => (m z.1 : ℂ) * vt n z + ((deriv m z.1 : ℝ) : ℂ) * v n z,
    fun n i => H.indicator fun z => (m z.1 : ℂ) * vx n i z,
    fun n i j => H.indicator fun z => (m z.1 : ℂ) * vxx n i j z,
    fun n => isC12BarWitness_indicator hτ₀ (fun z hz => ?_)
      (IVP.IsC12BarWitness.timeMul hm (fun z _ => hC z.1) (hv n)),
    fun n => ⟨hM (M1 (hvL n).1), hM ((M1 (hvL n).2.1).add (M2 (hvL n).1)),
      fun i => hM (M1 ((hvL n).2.2.1 i)), fun i j => hM (M1 ((hvL n).2.2.2 i j))⟩,
    hT (IVP.tendsto_timeMul hQm hmc hC1 hc1),
    hT (tendsto_eLpNorm_add_sub_add (IVP.tendsto_timeMul hQm hmc hC1 hc2)
      (IVP.tendsto_timeMul hQm hdc hC2 hc1)),
    fun i => hT (IVP.tendsto_timeMul hQm hmc hC1 (hc3 i)),
    fun i j => hT (IVP.tendsto_timeMul hQm hmc hC1 (hc4 i j))⟩
  simp [hm0 z.1 hz, hdm0 z.1 hz]

end

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end
