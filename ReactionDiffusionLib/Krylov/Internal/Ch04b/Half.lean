/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Est7

/-!
# Theorem 4.3.8(i) on `ℝ^{d+1}_T`, given the estimate for test functions

Krylov, GSM 96, proof of Theorem 4.3.8 (pp. 110–111): "In the case `T > −∞`, take
`f ∈ 𝓛_p(ℝ^{d+1}_T)`, introduce `g(t,x) = f(t,x)` for `t > T` and `g(t,x) = 0` for `t ≤ T`, and
solve the equation `Lv + v_t − λv = g` in `W^{1,2}_p(ℝ^{d+1})`. Obviously
`v ∈ W^{1,2}_p(ℝ^{d+1}_T)` and this proves the existence assertion in (i). Uniqueness will follow
from estimate (7), to prove which we take a `u ∈ W^{1,2}_p(ℝ^{d+1}_T)`, define `f` as in (10), and
introduce `g` and `v` as above. Then according to the result for the case `T = −∞`, estimate (7)
holds with `v` in place of `u` on the left. It only remains to observe that [...] for almost all
`(t,x)` with `t > T`, `v(t,x) = u(t,x)`."

Krylov's identification `v = u` on `ℝ^{d+1}_T` (through Lemma 2.2.11) is replaced here by the
uniqueness on `ℝ^{d+1}_T` that follows from the dissipativity estimate (9) on `ℝ^{d+1}_T`
(`dissip_W12p`). The result is `part_i_of_testEst`: Theorem 4.3.8(i) for every `p` for which the
estimate of Theorem 4.3.7(i) holds for test functions (`TestEst d κ p`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

theorem _root_.ReactionDiffusionLib.Krylov.IsBddContExtendsToClosure.mono
    {Ω Ω' : Set (ℝ × (Fin d → ℝ))}
    {g : ℝ × (Fin d → ℝ) → ℂ} (h : IsBddContExtendsToClosure Ω g) (hs : Ω' ⊆ Ω) :
    IsBddContExtendsToClosure Ω' g := by
  obtain ⟨⟨C, hC⟩, hc, G, hG, hGe⟩ := h
  exact ⟨⟨C, fun z hz => hC z (hs hz)⟩, hc.mono hs, G, hG.mono (closure_mono hs), hGe.mono hs⟩

theorem _root_.ReactionDiffusionLib.Krylov.IsC12BarWitness.mono
    {Ω Ω' : Set (ℝ × (Fin d → ℝ))} {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (h : IsC12BarWitness Ω v vt vx vxx) (hs : Ω' ⊆ Ω) : IsC12BarWitness Ω' v vt vx vxx :=
  ⟨fun z hz => h.1 z (hs hz), fun i z hz => h.2.1 i z (hs hz),
    fun i j z hz => h.2.2.1 i j z (hs hz), h.2.2.2.1.mono hs, h.2.2.2.2.1.mono hs,
    fun i => (h.2.2.2.2.2.1 i).mono hs, fun i j => (h.2.2.2.2.2.2 i j).mono hs⟩

/-- **Restriction**: `u ∈ W^{1,2}_p(Ω)` implies `u ∈ W^{1,2}_p(Ω')` for `Ω' ⊆ Ω`. -/
theorem _root_.ReactionDiffusionLib.Krylov.IsW12pSobolev.mono
    {p : ℝ≥0∞} {Ω Ω' : Set (ℝ × (Fin d → ℝ))}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    (hs : Ω' ⊆ Ω) : IsW12pSobolev p Ω' u ut ux uxx := by
  obtain ⟨h1, h2, h3, h4, v, vt, vx, vxx, hv, hvL, c1, c2, c3, c4⟩ := hu
  have hle : volume.restrict Ω' ≤ volume.restrict Ω := Measure.restrict_mono hs le_rfl
  have sq : ∀ {F : ℕ → ℝ × (Fin d → ℝ) → ℂ},
      Tendsto (fun n => eLpNorm (F n) p (volume.restrict Ω)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (F n) p (volume.restrict Ω')) atTop (𝓝 0) := fun h =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun _ => eLpNorm_mono_measure _ hle
  exact ⟨h1.mono_measure hle, h2.mono_measure hle, fun i => (h3 i).mono_measure hle,
    fun i j => (h4 i j).mono_measure hle, v, vt, vx, vxx, fun n => (hv n).mono hs,
    fun n => ⟨(hvL n).1.mono_measure hle, (hvL n).2.1.mono_measure hle,
      fun i => ((hvL n).2.2.1 i).mono_measure hle,
      fun i j => ((hvL n).2.2.2 i j).mono_measure hle⟩, sq c1, sq c2, fun i => sq (c3 i),
    fun i j => sq (c4 i j)⟩

variable {κ : ℝ}

/-- **Uniqueness on `ℝ^{d+1}_T`**: two solutions of `Lu + u_t − λu = f` in `W^{1,2}_p(ℝ^{d+1}_T)`
coincide a.e. (from (9) on `ℝ^{d+1}_T`). -/
theorem ae_eq_of_solutionsP (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞)
    {T : WithBot ℝ} {f : ℝ × (Fin d → ℝ) → ℂ}
    {u ut u' ut' : ℝ × (Fin d → ℝ) → ℂ} {ux ux' : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx uxx' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx)
    (hu' : IsW12pSobolev p (halfSpace d T) u' ut' ux' uxx')
    (hf : ∀ᵐ z ∂(volume.restrict (halfSpace d T)), modelOp a uxx z + ut z - (lam : ℂ) * u z = f z)
    (hf' : ∀ᵐ z ∂(volume.restrict (halfSpace d T)),
      modelOp a uxx' z + ut' z - (lam : ℂ) * u' z = f z) :
    u =ᵐ[volume.restrict (halfSpace d T)] u' := by
  have hd := dissip_W12p hκ ha hlam hp hpt (hu.sub hu')
  have h0 : eLpNorm (fun z => modelOp a (uxx - uxx') z + (ut - ut') z - (lam : ℂ) * (u - u') z) p
      (volume.restrict (halfSpace d T)) = 0 := by
    rw [eLpNorm_eq_zero_iff (zero_lt_one.trans hp).ne']
    filter_upwards [hf, hf'] with z h1 h2
    simp only [Pi.sub_apply, modelOp_sub, Pi.zero_apply]
    rw [← sub_eq_zero.2 (h1.trans h2.symm)]
    ring
  rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hd
  have h3 := hd.resolve_left (by simpa using hlam)
  rw [eLpNorm_eq_zero_iff (zero_lt_one.trans hp).ne'] at h3
  filter_upwards [h3] with z hz
  simpa [sub_eq_zero] using hz

theorem halfSpace_subset_bot (T : WithBot ℝ) : halfSpace d T ⊆ halfSpace d ⊥ := by
  rw [halfSpace_bot]; exact subset_univ _

/-- **Theorem 4.3.8(i), given `TestEst d κ p`.** -/
theorem part_i_of_testEst (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p) (hpt : p < ∞)
    (hT : TestEst d κ p) :
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ lam : ℝ, 0 < lam → ∀ T : WithBot ℝ,
        (∀ f : ℝ × (Fin d → ℝ) → ℂ, MemLp f p (volume.restrict (halfSpace d T)) →
          ∃ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx ∧
            (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
              modelOp a uxx z + ut z - (lam : ℂ) * u z = f z) ∧
            ∀ u' ut' ux' uxx', IsW12pSobolev p (halfSpace d T) u' ut' ux' uxx' →
              (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
                modelOp a uxx' z + ut' z - (lam : ℂ) * u' z = f z) →
              u' =ᵐ[volume.restrict (halfSpace d T)] u) ∧
        ∀ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx →
          eLpNorm ut p (volume.restrict (halfSpace d T)) +
              eLpNorm (hessNorm uxx) p (volume.restrict (halfSpace d T)) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict (halfSpace d T)) ≤
            (N : ℝ≥0∞) * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
              (volume.restrict (halfSpace d T)) := by
  have hpt' : p ≠ ∞ := hpt.ne
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨N, hN⟩ := est7_whole hκ hp hpt' hT
  refine ⟨N, fun a ha lam hlam T => ?_⟩
  set μT := volume.restrict (halfSpace d T)
  have hΩm : MeasurableSet (halfSpace d T) := measurableSet_halfSpace d T
  -- solving on `ℝ^{d+1}` with the extension by zero
  have hsolve : ∀ f : ℝ × (Fin d → ℝ) → ℂ, MemLp f p μT →
      ∃ u ut ux uxx, IsW12pSobolev p (halfSpace d ⊥) u ut ux uxx ∧
        (∀ᵐ z ∂(volume.restrict (halfSpace d ⊥)),
          modelOp a uxx z + ut z - (lam : ℂ) * u z = (halfSpace d T).indicator f z) := by
    intro f hf
    have hF : MemLp ((halfSpace d T).indicator f) p (volume.restrict (halfSpace d ⊥)) :=
      ((memLp_indicator_iff_restrict hΩm.nullMeasurableSet).2 hf).mono_measure
        Measure.restrict_le_self
    exact solv_whole hκ hp hpt' hT hlam ha hF
  have hrestr : ∀ {f : ℝ × (Fin d → ℝ) → ℂ} {u ut : ℝ × (Fin d → ℝ) → ℂ}
      {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ},
      (∀ᵐ z ∂(volume.restrict (halfSpace d ⊥)),
        modelOp a uxx z + ut z - (lam : ℂ) * u z = (halfSpace d T).indicator f z) →
      ∀ᵐ z ∂μT, modelOp a uxx z + ut z - (lam : ℂ) * u z = f z := by
    intro f u ut uxx h
    rw [volume_restrict_halfSpace_bot] at h
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hΩm] with z h1 h2
    rw [h1, indicator_of_mem h2]
  refine ⟨fun f hf => ?_, fun u ut ux uxx hu => ?_⟩
  · obtain ⟨U, Ut, Ux, Uxx, hU, hUeq⟩ := hsolve f hf
    have hU' := hU.mono (halfSpace_subset_bot T)
    exact ⟨U, Ut, Ux, Uxx, hU', hrestr hUeq, fun u' ut' ux' uxx' hu' heq' =>
      ae_eq_of_solutionsP hκ.1 ha hlam hp hpt' hu' hU' heq' (hrestr hUeq)⟩
  · set g := fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z
    have hg : MemLp g p μT := by
      refine (eLpNorm_heatP_le ha hκ.1 lam hp.le rfl (u := u) (ut := ut) (ux := ux)
        fun i j => (hu.2.2.2.1 i j).aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top (by finiteness) ?_)
      simp only [w12pNorm]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hu.1, hu.2.1⟩,
        ENNReal.sum_lt_top.2 fun i _ => hu.2.2.1 i⟩,
        ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ => hu.2.2.2.1 i j⟩
    obtain ⟨V, Vt, Vx, Vxx, hV, hVeq⟩ := hsolve g hg
    have hV' := hV.mono (halfSpace_subset_bot T)
    have heq : V =ᵐ[μT] u := ae_eq_of_solutionsP hκ.1 ha hlam hp hpt' hV' hu (hrestr hVeq)
      (Eventually.of_forall fun z => rfl)
    obtain ⟨e2, -, e4⟩ := IsW12pSobolev.ae_eq hp.le (isOpen_halfSpace d T)
      (hV'.congr_ae heq EventuallyEq.rfl (fun _ => EventuallyEq.rfl) fun _ _ => EventuallyEq.rfl)
      hu
    have eH : hessNorm Vxx =ᵐ[μT] hessNorm uxx := by
      filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => e4 i j] with z hz
      simp only [hessNorm, hz]
    have hle : μT ≤ volume.restrict (halfSpace d ⊥) :=
      Measure.restrict_mono (halfSpace_subset_bot T) le_rfl
    have hest := hN a ha lam hlam V Vt Vx Vxx hV
    have eG : eLpNorm (fun z => modelOp a Vxx z + Vt z - (lam : ℂ) * V z) p
        (volume.restrict (halfSpace d ⊥)) = eLpNorm g p μT := by
      rw [eLpNorm_congr_ae hVeq, volume_restrict_halfSpace_bot,
        eLpNorm_indicator_eq_eLpNorm_restrict hΩm.nullMeasurableSet]
    rw [eG] at hest
    refine le_trans ?_ hest
    rw [← eLpNorm_congr_ae e2, ← eLpNorm_congr_ae eH, ← eLpNorm_congr_ae heq]
    gcongr

end ReactionDiffusionLib.Krylov.Ch04b

end
