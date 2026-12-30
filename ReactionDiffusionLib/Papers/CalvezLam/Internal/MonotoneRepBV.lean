/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.MonotoneRep
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Theorem 9, Steps #2–#3: the right-continuous representative of `I` is non-decreasing

Calvez–Lam (arXiv:1809.05317v1), Section 4 (pp. 13–14): "We start by choosing the
right-continuous representative of `I` without loss of generality", Step #2 ("`I(t−) ≤ I(t+)` for
all `t`") and Step #3.

`exists_monotoneOn_ae_eq`: let `I` have bounded variation on `(0, T)` and let `ℓ(i, x)` be
continuous and strictly increasing in `i`. If for every `t ∈ (0, T)` there is a point `z(t)` with
`∫ₜ^{t′} ℓ(I(s), z(t)) ds ≥ 0` for `t′ > t` (4.1) and
`∫_{t−h}^{t} ℓ(I(s), z(t)) ds ≤ η h` for small `h` (Step #1), then `I` agrees a.e. on `(0, T)`
with a function that is non-decreasing on `(0, T)` (its right limit).
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology

/-- **Steps #2–#3 of Theorem 9.** -/
theorem exists_monotoneOn_ae_eq {X : Type*} {I : ℝ → ℝ} {T : ℝ}
    (hI : BoundedVariationOn I (Ioo 0 T)) (ℓ : ℝ → X → ℝ) (hℓc : ∀ x, Continuous fun i ↦ ℓ i x)
    (hℓm : ∀ x, StrictMono fun i ↦ ℓ i x) (z : ℝ → X)
    (hint : ∀ t ∈ Ioo 0 T, ∀ a b, 0 < a → a ≤ b → b < T →
      IntervalIntegrable (fun s ↦ ℓ (I s) (z t)) volume a b)
    (hA : ∀ t ∈ Ioo 0 T, ∀ t' ∈ Ioo t T, 0 ≤ ∫ s in t..t', ℓ (I s) (z t))
    (hB : ∀ t ∈ Ioo 0 T, ∀ η > 0, ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, 0 < t - h ∧
      ∫ s in (t - h)..t, ℓ (I s) (z t) ≤ η * h) :
    ∃ J : ℝ → ℝ, MonotoneOn J (Ioo 0 T) ∧ I =ᵐ[volume.restrict (Ioo 0 T)] J := by
  choose Il hIl using fun t ↦ hI.exists_tendsto_left t
  choose Ir hIr using fun t ↦ hI.exists_tendsto_right t
  have El : ∀ t, ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → s < T → s < t → t - δ < s →
      |I s - Il t| < ε := fun t ε hε ↦ by
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hIl t) ε hε
    exact ⟨δ, hδ, fun s h0 hT hst hs ↦ by
      have := h (x := s) ⟨⟨h0, hT⟩, hst⟩ (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith)
      rwa [Real.dist_eq] at this⟩
  have Er : ∀ t, ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → s < T → t < s → s < t + δ →
      |I s - Ir t| < ε := fun t ε hε ↦ by
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hIr t) ε hε
    exact ⟨δ, hδ, fun s h0 hT hst hs ↦ by
      have := h (x := s) ⟨⟨h0, hT⟩, hst⟩ (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith)
      rwa [Real.dist_eq] at this⟩
  have hnr : ∀ s ∈ Ioo 0 T, (𝓝[Ioo 0 T ∩ Ioi s] s).NeBot := fun s hs ↦ by
    rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs))]
    infer_instance
  have LB : ∀ s ∈ Ioo 0 T, ∀ c ε δ' : ℝ, 0 < δ' →
      (∀ s', 0 < s' → s' < T → s < s' → s' < s + δ' → |I s' - c| ≤ ε) → |Ir s - c| ≤ ε :=
    fun s hs c ε δ' hδ' h ↦ by
      have := hnr s hs
      refine le_of_tendsto ((hIr s).sub_const c).abs ?_
      filter_upwards [inter_mem_nhdsWithin (Ioo 0 T ∩ Ioi s)
        (Iio_mem_nhds (show s < s + δ' by linarith))] with s' h1
      exact h s' h1.1.1.1 h1.1.1.2 h1.1.2 h1.2
  have hR2 : ∀ t ∈ Ioo 0 T, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), s < T →
      |Ir s - Ir t| ≤ ε := fun t ht ε hε ↦ by
    obtain ⟨δ, hδ, h⟩ := Er t ε hε
    exact ⟨δ, hδ, fun s hs hsT ↦ LB s ⟨ht.1.trans hs.1, hsT⟩ (Ir t) ε (t + δ - s)
      (by linarith [hs.2]) fun s' h0 hT h1 h2 ↦ (h s' h0 hT (hs.1.trans h1) (by linarith)).le⟩
  have hR1 : ∀ t ∈ Ioo 0 T, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo (t - δ) t, 0 < s →
      |Ir s - Il t| ≤ ε := fun t ht ε hε ↦ by
    obtain ⟨δ, hδ, h⟩ := El t ε hε
    exact ⟨δ, hδ, fun s hs hs0 ↦ LB s ⟨hs0, hs.2.trans ht.2⟩ (Il t) ε (t - s)
      (by linarith [hs.2]) fun s' h0 hT h1 h2 ↦
        (h s' h0 hT (by linarith) (by linarith [hs.1])).le⟩
  have hae : ∀ᵐ s ∂volume.restrict (Ioo 0 T), I s = Ir s := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
    filter_upwards [hI.locallyBoundedVariationOn.ae_differentiableWithinAt_of_mem] with s hs hmem
    have := hnr s hmem
    exact tendsto_nhds_unique ((hs hmem).continuousWithinAt.tendsto.mono_left
      (nhdsWithin_mono _ inter_subset_left)) (hIr s)
  have hP : ∀ t ∈ Ioo 0 T, ∀ t' ∈ Ioo t T, (∀ s ∈ Ioo t t', Ir s ≤ Il t) →
      ∀ s ∈ Ioo t t', Ir s = Il t := by
    intro t ht t' ht' hle
    -- Step 1: `ℓ(I(t−), z(t)) ≤ 0`
    have ha : ℓ (Il t) (z t) ≤ 0 := by
      by_contra hpos
      rw [not_le] at hpos
      obtain ⟨ρ, hρ, hcont⟩ := Metric.continuousAt_iff.mp ((hℓc (z t)).continuousAt (x := Il t))
        (ℓ (Il t) (z t) / 2) (half_pos hpos)
      obtain ⟨δ, hδ, hEl⟩ := El t ρ hρ
      obtain ⟨h₀, hh₀, hBt⟩ := hB t ht (ℓ (Il t) (z t) / 4) (by positivity)
      set h : ℝ := min (min δ h₀) t / 2 with hh
      have hmin : 0 < min (min δ h₀) t := lt_min (lt_min hδ hh₀) ht.1
      have hhpos : 0 < h := by positivity
      have hhδ : h < δ := by linarith [(min_le_left (min δ h₀) t).trans (min_le_left δ h₀)]
      have hhh₀ : h < h₀ := by linarith [(min_le_left (min δ h₀) t).trans (min_le_right δ h₀)]
      have hht : h < t := by linarith [min_le_right (min δ h₀) t]
      obtain ⟨-, hup⟩ := hBt h ⟨hhpos, hhh₀⟩
      have hlow : ∫ _ in (t - h)..t, ℓ (Il t) (z t) / 2 ≤ ∫ s in (t - h)..t, ℓ (I s) (z t) :=
        intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) intervalIntegrable_const
          (hint t ht (t - h) t (by linarith) (by linarith) ht.2) fun s hs ↦ by
            have h1 := hcont (x := I s) (by
              rw [Real.dist_eq]
              exact hEl s (by linarith [hs.1]) (hs.2.trans ht.2) hs.2 (by linarith [hs.1]))
            rw [Real.dist_eq] at h1
            linarith [(abs_lt.mp h1).1]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hlow
      nlinarith
    -- the integral identity
    have htt' : t ≤ t' := ht'.1.le
    have hi := hint t ht t t' ht.1 htt' ht'.2
    have h0 := hA t ht t' ht'
    set G : ℝ → ℝ := fun s ↦ ℓ (Il t) (z t) - ℓ (I s) (z t) with hG
    have hsubT : Ioc t t' ⊆ Ioo 0 T := fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.trans_lt ht'.2⟩
    have hae' : ∀ᵐ s ∂volume.restrict (Ioc t t'), I s = Ir s ∧ s ∈ Ioo t t' := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hsubT hae
      have h2 : ∀ᵐ s ∂volume.restrict (Ioc t t'), s ≠ t' :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t'))
      filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioc] with s hs hne hmem
      exact ⟨hs, hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    have hGnn : 0 ≤ᵐ[volume.restrict (Ioc t t')] G := by
      filter_upwards [hae'] with s hs
      have h1 : ℓ (I s) (z t) ≤ ℓ (Il t) (z t) :=
        (hℓm (z t)).monotone (hs.1 ▸ hle s hs.2)
      simp only [hG, Pi.zero_apply]
      linarith
    have hGi : IntervalIntegrable G volume t t' := intervalIntegrable_const.sub hi
    have hGint : (∫ s in t..t', G s) ≤ 0 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
        intervalIntegral.integral_const, smul_eq_mul]
      nlinarith [sub_nonneg.mpr htt']
    rw [intervalIntegral.integral_of_le htt'] at hGint
    have hz := (setIntegral_eq_zero_iff_of_nonneg_ae hGnn
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le htt').mp hGi)).mp
      (le_antisymm hGint (integral_nonneg_of_ae hGnn))
    have hIrae : ∀ᵐ s ∂volume.restrict (Ioc t t'), Ir s = Il t := by
      filter_upwards [hz, hae'] with s hs hIs
      have h1 : ℓ (I s) (z t) = ℓ (Il t) (z t) := by
        have : G s = 0 := hs
        simp only [hG] at this
        linarith
      rw [← hIs.1]
      exact (hℓm (z t)).injective h1
    -- from almost everywhere to everywhere, by right-continuity
    intro s hs
    by_contra hne
    have hεpos : 0 < |Ir s - Il t| / 2 := by
      have := abs_pos.mpr (sub_ne_zero.mpr hne)
      positivity
    obtain ⟨δ, hδ, hδJ⟩ := hR2 s ⟨ht.1.trans hs.1, hs.2.trans ht'.2⟩ _ hεpos
    have hnull : volume ({s' | ¬Ir s' = Il t} ∩ Ioc t t') = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Ioc]
      exact ae_iff.mp hIrae
    have hsub : Ioo s (min (s + δ) t') ⊆ {s' | ¬Ir s' = Il t} ∩ Ioc t t' := fun s' hs' ↦ by
      have h1 := hδJ s' ⟨hs'.1, hs'.2.trans_le (min_le_left _ _)⟩
        ((hs'.2.trans_le (min_le_right _ _)).trans ht'.2)
      refine ⟨fun heq ↦ ?_, hs.1.trans hs'.1, (hs'.2.trans_le (min_le_right _ _)).le⟩
      rw [heq, abs_sub_comm] at h1
      linarith
    have h3 := measure_mono_null hsub hnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
    linarith [lt_min (show s < s + δ by linarith) hs.2]
  exact ⟨Ir, monotoneOn_of_forall_eq_of_le hR2 hR1 hP, hae⟩

end CalvezLam.Internal
