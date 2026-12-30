/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm1Weights
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Theorem 1: `I₁ = I₂` almost everywhere near the initial time

Calvez–Lam (arXiv:1809.05317v1), proof of Theorem 1 (pp. 12–13): from (3.2), (3.4), (3.6) and
Lemma 8, "`λ sup_{t∈(0,t₁)} |∫₀ᵗ μ(s) ds| ≤ (λ/2) sup_{s∈(0,t₁)} |∫₀ˢ μ(τ) dτ|`. This implies
`∫₀ᵗ μ(s) ds = 0` for all `t ∈ [0, t₁]`. Hence, `μ(t) = 0` almost everywhere on `(0, t₁)`."

`exists_ae_eq_near_zero`: under the hypotheses of Theorem 1 there is `t₁ ∈ (0, T)` with
`I₁ = I₂` a.e. on `(0, t₁)`. The integration by parts against `∂φ/∂s` is replaced by
`exists_abs_integral_mul_sub_le`, applied at a maximum point of `|∫₀ᵗ μ|` on `[0, t₁]`.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {H : ℝ → 𝔼 → 𝔼 → ℝ} {g : 𝔼 → ℝ} {T : ℝ} {I₁ I₂ : ℝ → ℝ}

/-- The variation bound of the weights tends to `0` at `0⁺`. -/
theorem tendsto_mul_eVariationOn_add (hT : 0 < T) (hI₁ : BoundedVariationOn I₁ (Ioo 0 T))
    (hI₂ : BoundedVariationOn I₂ (Ioo 0 T)) (C : ℝ≥0) :
    Tendsto (fun t ↦ (C : ℝ≥0∞) * (eVariationOn I₁ (Ioo 0 t) + eVariationOn I₂ (Ioo 0 t) +
      ENNReal.ofReal t)) (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_eVariationOn_Ioo_zero hT hI₁
  have h2 := tendsto_eVariationOn_Ioo_zero hT hI₂
  have h3 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [ENNReal.ofReal_zero] at this
  have h4 := ENNReal.Tendsto.const_mul ((h1.add h2).add h3)
    (Or.inr (ENNReal.coe_ne_top (r := C)))
  simpa using h4

/-- **Theorem 1 near the initial time.** -/
theorem exists_ae_eq_near_zero (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2))
    (hH1 : SatisfiesH1 H) (hL2 : SatisfiesL2 (lagrangian H)) (hL3 : SatisfiesL3 (lagrangian H))
    (hL4 : SatisfiesL4 (lagrangian H)) (hg : SatisfiesG g) (hT : 0 < T)
    (hI₁ : BoundedVariationOn I₁ (Ioo 0 T)) (hI₂ : BoundedVariationOn I₂ (Ioo 0 T))
    (hV₁ : ∀ t ∈ Ioo 0 T, (∀ x, 0 ≤ variationalSolution (lagrangian H) I₁ g t x) ∧
      ∃ x, variationalSolution (lagrangian H) I₁ g t x = 0)
    (hV₂ : ∀ t ∈ Ioo 0 T, (∀ x, 0 ≤ variationalSolution (lagrangian H) I₂ g t x) ∧
      ∃ x, variationalSolution (lagrangian H) I₂ g t x = 0) :
    ∃ t₁ ∈ Ioo 0 T, I₁ =ᵐ[volume.restrict (Ioo 0 t₁)] I₂ := by
  obtain ⟨lam₁, hl₁, Cv₁, hw₁⟩ := exists_weight_of_pair hH hH1 hL2 hL3 hL4 hg hI₁ hI₂
    (fun t ht ↦ (hV₁ t ht).1) (fun t ht ↦ (hV₂ t ht).2)
  obtain ⟨lam₂, hl₂, Cv₂, hw₂⟩ := exists_weight_of_pair hH hH1 hL2 hL3 hL4 hg hI₂ hI₁
    (fun t ht ↦ (hV₂ t ht).1) (fun t ht ↦ (hV₁ t ht).2)
  set lam : ℝ := min lam₁ lam₂ with hlam
  have hlampos : 0 < lam := lt_min hl₁ hl₂
  have hq : (0 : ℝ≥0∞) < ENNReal.ofReal (lam / 4) := ENNReal.ofReal_pos.mpr (by positivity)
  have he1 := (tendsto_order.1 (tendsto_mul_eVariationOn_add hT hI₁ hI₂ Cv₁)).2 _ hq
  have he2 := (tendsto_order.1 (tendsto_mul_eVariationOn_add hT hI₂ hI₁ Cv₂)).2 _ hq
  obtain ⟨t₁, ⟨hb1, hb2⟩, ht₁⟩ := ((he1.and he2).and (Ioo_mem_nhdsGT hT)).exists
  -- `μ = I₂ − I₁` and its primitive
  obtain ⟨J₁, -, hIJ₁⟩ := exists_mem_Ioo_of_boundedVariationOn hI₁
  obtain ⟨J₂, -, hIJ₂⟩ := exists_mem_Ioo_of_boundedVariationOn hI₂
  set μ : ℝ → ℝ := fun s ↦ I₂ s - I₁ s with hμ
  have hμb : ∀ s ∈ Ioo 0 T, |μ s| ≤ J₁ + J₂ := fun s hs ↦ by
    have h1 := hIJ₁ s hs
    have h2 := hIJ₂ s hs
    rw [abs_le]
    constructor <;> simp only [hμ] <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hμi : ∀ t ∈ Ico 0 T, IntervalIntegrable μ volume 0 t := fun t ht ↦ by
    have hsub : Ioc 0 t ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    refine (intervalIntegrable_const (c := J₁ + J₂)).mono_fun' ?_ ?_
    · rw [uIoc_of_le ht.1]
      exact (((aemeasurable_of_boundedVariationOn hI₂).sub
        (aemeasurable_of_boundedVariationOn hI₁)).mono_measure
          (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable
    · rw [uIoc_of_le ht.1]
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦
        hμb s (hsub hs))
  have ht₁' : t₁ ∈ Ico 0 T := ⟨ht₁.1.le, ht₁.2⟩
  set M : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, μ r with hM
  have hMc : ContinuousOn M (Icc 0 t₁) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t₁) (μ := volume)
      (f := μ) (by
        rw [uIcc_of_le ht₁.1.le]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁.1.le).mp (hμi t₁ ht₁'))
    rwa [uIcc_of_le ht₁.1.le] at this
  obtain ⟨ts, hts, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, ht₁.1.le⟩⟩ hMc.abs
  have hmax' : ∀ s ∈ Icc 0 t₁, |M s| ≤ |M ts| := fun s hs ↦ hmax hs
  have hMts : M ts = 0 := by
    rcases hts.1.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact intervalIntegral.integral_same
    by_contra hne
    have habs : 0 < |M ts| := abs_pos.mpr hne
    have htsT : ts ∈ Ioo 0 T := ⟨hpos, hts.2.trans_lt ht₁.2⟩
    have hmono : ∀ {Ia Ib : ℝ → ℝ} (C : ℝ≥0),
        (C : ℝ≥0∞) * (eVariationOn Ia (Ioo 0 ts) + eVariationOn Ib (Ioo 0 ts) +
          ENNReal.ofReal ts) ≤ C * (eVariationOn Ia (Ioo 0 t₁) + eVariationOn Ib (Ioo 0 t₁) +
          ENNReal.ofReal t₁) := fun {Ia Ib} C ↦ by
      have hs : Ioo 0 ts ⊆ Ioo 0 t₁ := Ioo_subset_Ioo_right hts.2
      gcongr
      · exact eVariationOn.mono _ hs
      · exact eVariationOn.mono _ hs
      · exact hts.2
    obtain ⟨φ₁, hφ₁l, hφ₁v, hφ₁i⟩ := hw₁ ts htsT
    obtain ⟨φ₂, hφ₂l, hφ₂v, hφ₂i⟩ := hw₂ ts htsT
    have hv₁ := hφ₁v.trans_lt ((hmono Cv₁).trans_lt hb1)
    have hv₂ := hφ₂v.trans_lt ((hmono Cv₂).trans_lt hb2)
    have hbv₁ : BoundedVariationOn φ₁ (Ioo 0 ts) := hv₁.ne_top
    have hbv₂ : BoundedVariationOn φ₂ (Ioo 0 ts) := hv₂.ne_top
    have hr₁ : (eVariationOn φ₁ (Ioo 0 ts)).toReal ≤ lam / 4 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hv₁.le
    have hr₂ : (eVariationOn φ₂ (Ioo 0 ts)).toReal ≤ lam / 4 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hv₂.le
    have hμts := hμi ts ⟨hpos.le, htsT.2⟩
    have hB : ∀ s ∈ Ioo 0 ts, |μ s| ≤ J₁ + J₂ := fun s hs ↦ hμb s ⟨hs.1, hs.2.trans htsT.2⟩
    have hS : ∀ s ∈ Icc 0 ts, |∫ r in (0 : ℝ)..s, μ r| ≤ |M ts| := fun s hs ↦
      hmax' s ⟨hs.1, hs.2.trans hts.2⟩
    have hε : 0 < lam * |M ts| / 4 := by positivity
    obtain ⟨c₁, hc₁, hibp₁⟩ := exists_abs_integral_mul_sub_le hpos hbv₁ hμts hB hS hε
    obtain ⟨c₂, hc₂, hibp₂⟩ := exists_abs_integral_mul_sub_le hpos hbv₂ hμts hB hS hε
    have hint₁ : (∫ s in (0 : ℝ)..ts, φ₁ s * μ s) ≤ 0 := by
      have h1 : (∫ s in (0 : ℝ)..ts, φ₁ s * μ s) = -∫ s in (0 : ℝ)..ts, φ₁ s * (I₁ s - I₂ s) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun s _ ↦ by simp only [hμ]; ring
      rw [h1]
      linarith
    have hl1 : lam ≤ φ₁ c₁ := (min_le_left _ _).trans (hφ₁l c₁ hc₁)
    have hl2 : lam ≤ φ₂ c₂ := (min_le_right _ _).trans (hφ₂l c₂ hc₂)
    have hi1 := abs_le.mp hibp₁
    have hi2 := abs_le.mp hibp₂
    have hp1 := mul_le_mul_of_nonneg_right hr₁ habs.le
    have hp2 := mul_le_mul_of_nonneg_right hr₂ habs.le
    rcases lt_or_gt_of_ne hne with hneg | hposM
    · have h1 : |M ts| = -M ts := abs_of_neg hneg
      have h2 : φ₂ c₂ * M ts ≤ lam * M ts := mul_le_mul_of_nonpos_right hl2 hneg.le
      have h3 : (∫ s in (0 : ℝ)..ts, φ₂ s * μ s) ≥ 0 := hφ₂i
      nlinarith
    · have h1 : |M ts| = M ts := abs_of_pos hposM
      have h2 : lam * M ts ≤ φ₁ c₁ * M ts := mul_le_mul_of_nonneg_right hl1 hposM.le
      nlinarith
  have hM0 : ∀ s ∈ Icc 0 t₁, M s = 0 := fun s hs ↦ by
    have := hmax' s hs
    rw [hMts, abs_zero] at this
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  refine ⟨t₁, ht₁, (ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
  filter_upwards [(hμi t₁ ht₁').ae_hasDerivAt_integral] with s hs hmem
  have hsm : s ∈ uIcc 0 t₁ := by
    rw [uIcc_of_le ht₁.1.le]
    exact ⟨hmem.1.le, hmem.2.le⟩
  have hd : HasDerivAt M (μ s) s := hs hsm 0 left_mem_uIcc
  have hz : M =ᶠ[𝓝 s] fun _ ↦ 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with r hr
    exact hM0 r ⟨hr.1.le, hr.2.le⟩
  have h0 : μ s = 0 := hd.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hz)
  simp only [hμ] at h0
  linarith

end CalvezLam.Internal
