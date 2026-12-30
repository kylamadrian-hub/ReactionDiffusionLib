/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Integrated form of the differential inequalities `m′ + S ≤ 0`, `m′ + S ≥ 0` in `𝒟′(a, b)`

The viscosity inequalities of Calvez–Lam (arXiv:1809.05317v1), Definition 13 (A.5)
"`m′(t) + sup_{y ∈ 𝔐(t)} H(I(t), y, dₓφ(y)) ≥ 0` in `𝒟′(0, T)`", and of Lions–Perthame (9), are
stated in the sense of distributions. For a continuous `m` and a locally integrable `S` they are
equivalent to their integrated forms; this file proves the implications used later:

* `sub_le_neg_integral_of_forall_integral_le`: if `∫ S ψ ≤ ∫ m ψ′` for all nonnegative test
  functions `ψ` on `(a, b)`, then `m(t₂) − m(t₁) ≤ −∫_{t₁}^{t₂} S` for `a < t₁ ≤ t₂ < b`;
* `neg_integral_le_sub_of_forall_integral_le`: if `∫ m ψ′ ≤ ∫ S ψ` for all such `ψ`, then
  `−∫_{t₁}^{t₂} S ≤ m(t₂) − m(t₁)`.

The proof integrates by parts against the absolutely continuous primitive of `S` and applies the
monotone du Bois-Reymond lemma to `m + ∫ S`.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- A compact subset of `(a, b)` lies in `(α, β)` for some `a < α < β < b`, where `[α, β]` may be
required to contain two given points of `(a, b)`. -/
theorem exists_Ioo_of_isCompact_subset_Ioo {K : Set ℝ} {a b t₁ t₂ : ℝ} (hK : IsCompact K)
    (hKab : K ⊆ Ioo a b) (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) :
    ∃ α β : ℝ, a < α ∧ α < β ∧ β < b ∧ K ⊆ Ioo α β ∧ t₁ ∈ Icc α β ∧ t₂ ∈ Icc α β := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open isOpen_Ioo hKab
  have hKδ : ∀ x ∈ K, a + δ < x ∧ x < b - δ := fun x hx ↦ by
    have h1 : x - δ ∈ Ioo a b := hsub (Metric.closedBall_subset_cthickening hx δ (by
      rw [Metric.mem_closedBall, Real.dist_eq]
      simp [abs_of_pos hδ]))
    have h2 : x + δ ∈ Ioo a b := hsub (Metric.closedBall_subset_cthickening hx δ (by
      rw [Metric.mem_closedBall, Real.dist_eq]
      simp [abs_of_pos hδ]))
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  refine ⟨min (a + δ) ((a + min t₁ t₂) / 2), max (b - δ) ((b + max t₁ t₂) / 2), ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact lt_min (by linarith) (by linarith [lt_min ht₁.1 ht₂.1])
  · refine lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le ?_ (le_max_right _ _))
    linarith [min_le_left t₁ t₂, le_max_left t₁ t₂, ht₁.1, ht₁.2]
  · exact max_lt (by linarith) (by linarith [max_lt ht₁.2 ht₂.2])
  · exact fun x hx ↦ ⟨lt_of_le_of_lt (min_le_left _ _) (hKδ x hx).1,
      lt_of_lt_of_le (hKδ x hx).2 (le_max_left _ _)⟩
  · exact ⟨(min_le_right _ _).trans (by linarith [min_le_left t₁ t₂, ht₁.1]),
      le_trans (by linarith [le_max_left t₁ t₂, ht₁.2]) (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (by linarith [min_le_right t₁ t₂, ht₂.1]),
      le_trans (by linarith [le_max_right t₁ t₂, ht₂.2]) (le_max_right _ _)⟩

/-- **Integrated form of `m′ + S ≤ 0` in `𝒟′(a, b)`.** -/
theorem sub_le_neg_integral_of_forall_integral_le {m S : ℝ → ℝ} {a b : ℝ}
    (hm : ContinuousOn m (Ioo a b)) (hS : LocallyIntegrableOn S (Ioo a b))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b →
      (∀ t, 0 ≤ ψ t) → ∫ t, S t * ψ t ≤ ∫ t, m t * deriv ψ t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) (h12 : t₁ ≤ t₂) :
    m t₂ - m t₁ ≤ -∫ t in t₁..t₂, S t := by
  have hint : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, IntervalIntegrable S volume x y := fun x hx y hy ↦
    intervalIntegrable_iff.mpr ((hS.integrableOn_compact_subset
      (ordConnected_Ioo.uIcc_subset hx hy) isCompact_uIcc).mono_set uIoc_subset_uIcc)
  set P : ℝ → ℝ := fun t ↦ ∫ s in t₁..t, S s with hP
  have hPac : ∀ α ∈ Ioo a b, ∀ β ∈ Ioo a b, t₁ ∈ uIcc α β →
      AbsolutelyContinuousOnInterval P α β := fun α hα β hβ hmem ↦
    (hint α hα β hβ).absolutelyContinuousOnInterval_intervalIntegral hmem
  have hPcont : ContinuousOn P (Ioo a b) := fun x hx ↦ by
    obtain ⟨α, β, hα, hαβ, hβ, -, h1, h2⟩ := exists_Ioo_of_isCompact_subset_Ioo
      (isCompact_singleton (x := x)) (singleton_subset_iff.mpr hx) ht₁
      (show (a + x) / 2 ∈ Ioo a b from ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩)
    obtain ⟨α', β', hα', hαβ', hβ', hK', h1', -⟩ := exists_Ioo_of_isCompact_subset_Ioo
      (isCompact_singleton (x := x)) (singleton_subset_iff.mpr hx) ht₁ ht₁
    have hx' : x ∈ Ioo α' β' := hK' rfl
    have hac := hPac α' ⟨hα', hαβ'.trans hβ'⟩ β' ⟨hα'.trans hαβ', hβ'⟩
      (by rw [uIcc_of_le hαβ'.le]; exact h1')
    have hc := hac.continuousOn
    rw [uIcc_of_le hαβ'.le] at hc
    exact (hc.continuousAt (Icc_mem_nhds hx'.1 hx'.2)).continuousWithinAt
  have hanti : MonotoneOn (fun t ↦ -(m t + P t)) (Ioo a b) := by
    refine ContinuousOn.monotoneOn_of_integral_deriv_mul_nonpos (hm.add hPcont).neg
      fun ψ hψ hsupp hψ0 ↦ ?_
    have hcs : HasCompactSupport ψ := IsCompact.of_isClosed_subset isCompact_Icc
      (isClosed_tsupport ψ) (hsupp.trans Ioo_subset_Icc_self)
    obtain ⟨α, β, hα, hαβ, hβ, hK, h1, -⟩ := exists_Ioo_of_isCompact_subset_Ioo hcs hsupp ht₁ ht₁
    have hαm : α ∈ Ioo a b := ⟨hα, hαβ.trans hβ⟩
    have hβm : β ∈ Ioo a b := ⟨hα.trans hαβ, hβ⟩
    have hIcc : Icc α β ⊆ Ioo a b := fun x hx ↦ ⟨hα.trans_le hx.1, hx.2.trans_lt hβ⟩
    have hψα : ψ α = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ lt_irrefl α (hK hmem).1
    have hψβ : ψ β = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ lt_irrefl β (hK hmem).2
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
    have hdψ : Continuous (deriv ψ) := hψ1.continuous_deriv le_rfl
    have hsub : ∀ f : ℝ → ℝ, Function.support (fun t ↦ deriv ψ t * f t) ⊆ Ioc α β :=
        fun f t ht ↦ by
      have h2 : deriv ψ t ≠ 0 := fun h0 ↦ ht (by simp [h0])
      have h3 : t ∈ tsupport (deriv ψ) := subset_tsupport _ h2
      have h4 := hK (tsupport_deriv_subset h3)
      exact ⟨h4.1, h4.2.le⟩
    have hsubψ : ∀ f : ℝ → ℝ, Function.support (fun t ↦ f t * ψ t) ⊆ Ioc α β := fun f t ht ↦ by
      have h2 : ψ t ≠ 0 := fun h0 ↦ ht (by simp [h0])
      have h4 := hK (subset_tsupport _ h2)
      exact ⟨h4.1, h4.2.le⟩
    -- integration by parts for the primitive of `S`
    have hψac : AbsolutelyContinuousOnInterval ψ α β :=
      (hψ1.contDiffOn.absolutelyContinuousOnInterval)
    have hibp := (hPac α hαm β hβm
      (by rw [uIcc_of_le hαβ.le]; exact h1)).integral_mul_deriv_eq_deriv_mul hψac
    rw [hψα, hψβ, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
    have hderivP : (∫ t in α..β, deriv P t * ψ t) = ∫ t in α..β, S t * ψ t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(hint α hαm β hβm).ae_hasDerivAt_integral] with t ht hmem
      rw [(ht (uIoc_subset_uIcc hmem) t₁ (by rw [uIcc_of_le hαβ.le]; exact h1)).deriv]
    rw [hderivP] at hibp
    -- pass to integrals over `ℝ`
    have e1 : (∫ t, deriv ψ t * -(m t + P t)) = ∫ t in α..β, deriv ψ t * -(m t + P t) :=
      (intervalIntegral.integral_eq_integral_of_support_subset (hsub _)).symm
    have e2 : (∫ t, S t * ψ t) = ∫ t in α..β, S t * ψ t :=
      (intervalIntegral.integral_eq_integral_of_support_subset (hsubψ _)).symm
    have e3 : (∫ t, m t * deriv ψ t) = ∫ t in α..β, m t * deriv ψ t :=
      (intervalIntegral.integral_eq_integral_of_support_subset fun t ht ↦
        hsub m (by simpa [mul_comm] using ht)).symm
    have hmi : IntervalIntegrable (fun t ↦ m t * deriv ψ t) volume α β :=
      ((hm.mono hIcc).mul hdψ.continuousOn).intervalIntegrable_of_Icc hαβ.le
    have hPi : IntervalIntegrable (fun t ↦ P t * deriv ψ t) volume α β :=
      ((hPcont.mono hIcc).mul hdψ.continuousOn).intervalIntegrable_of_Icc hαβ.le
    have e4 : (∫ t in α..β, deriv ψ t * -(m t + P t)) =
        -(∫ t in α..β, m t * deriv ψ t) - ∫ t in α..β, P t * deriv ψ t := by
      have e5 : (∫ t in α..β, deriv ψ t * -(m t + P t)) =
          ∫ t in α..β, (-(m t * deriv ψ t) - P t * deriv ψ t) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      have hmi' : IntervalIntegrable (fun t ↦ -(m t * deriv ψ t)) volume α β := hmi.neg
      rw [e5, intervalIntegral.integral_sub hmi' hPi, intervalIntegral.integral_neg]
    have h5 := h ψ hψ hcs hsupp hψ0
    rw [e1, e4, hibp]
    rw [e2, e3] at h5
    linarith
  have h6 := hanti ht₁ ht₂ h12
  have h7 : P t₁ = 0 := intervalIntegral.integral_same
  simp only [h7, add_zero] at h6
  change -(m t₁) ≤ -(m t₂ + ∫ s in t₁..t₂, S s) at h6
  linarith

/-- **Integrated form of `m′ + S ≥ 0` in `𝒟′(a, b)`.** -/
theorem neg_integral_le_sub_of_forall_integral_le {m S : ℝ → ℝ} {a b : ℝ}
    (hm : ContinuousOn m (Ioo a b)) (hS : LocallyIntegrableOn S (Ioo a b))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b →
      (∀ t, 0 ≤ ψ t) → ∫ t, m t * deriv ψ t ≤ ∫ t, S t * ψ t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) (h12 : t₁ ≤ t₂) :
    -(∫ t in t₁..t₂, S t) ≤ m t₂ - m t₁ := by
  have h1 := sub_le_neg_integral_of_forall_integral_le (m := fun t ↦ -m t) (S := fun t ↦ -S t)
    hm.neg hS.neg (fun ψ hψ hcs hsupp hψ0 ↦ by
      have h2 := h ψ hψ hcs hsupp hψ0
      simp only [neg_mul, integral_neg]
      linarith) ht₁ ht₂ h12
  rw [intervalIntegral.integral_neg] at h1
  linarith

end CalvezLam.Internal
