/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.PoincareSmooth

/-!
# Lam–Lou, Lemma 2.2.10: two auxiliary estimates (internal)

Lam–Lou, proof of Lemma 2.2.10 (pp. 43–44).

* `ode_bound`: the scalar step (2.22)–(2.23). If `m′ = g m + r` on `(0, 1)`, `m(1) = m(0) ≥ 0`,
  `|g| ≤ B` and `∫_0^1 g ≤ −δ < 0`, then `|m| ≤ K ∫_0^1 |r|` on `[0, 1]` with `K` depending only
  on `B` and `δ`. (The book argues by contradiction along a sequence `d_k → ∞`; here the bound is
  explicit.)
* `exists_poincare_C1`: Poincaré's inequality (Problem 2.4.5) for functions in `C¹(Ω̄)` on a
  smooth bounded connected domain, from the Tau Ceti `W^{1,2}` form
  (`ParamDependence.exists_w1pPoincare_of_isSmoothConnectedDomain`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open scoped NNReal ENNReal Gradient

/-- **The scalar step of Lemma 2.2.10**: if `m′ = g m + r` on `(0, 1)`, `m(1) = m(0) ≥ 0`,
`|g| ≤ B` and `∫_0^1 g ≤ −δ` with `δ > 0`, then
`|m(t)| ≤ e^{2B} (1/(e^δ − 1) + 1) ∫_0^1 |r|` on `[0, 1]`. -/
theorem ode_bound {m g r : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hr : ContinuousOn r (Icc 0 1))
    (hmd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt m (g t * m t + r t) t)
    (hper : m 1 = m 0) (hm0 : 0 ≤ m 0) {B : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ B)
    {δ : ℝ} (hδ : 0 < δ) (hgi : ∫ t in (0 : ℝ)..1, g t ≤ -δ) :
    ∀ t ∈ Icc (0 : ℝ) 1, |m t| ≤
      Real.exp (2 * B) * (1 / (Real.exp δ - 1) + 1) * ∫ t in (0 : ℝ)..1, |r t| := by
  set P : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s with hP
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one))
  have hPd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt P (g t) t := fun t ht =>
    hg.integral_hasDerivAt_of_mem_Ioo ht
  have hPc : ContinuousOn P (Icc 0 1) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
      (f := g) (by rw [uIcc_of_le zero_le_one]; exact hg.integrableOn_Icc)
    rwa [uIcc_of_le zero_le_one] at h1
  have hPb : ∀ t ∈ Icc (0 : ℝ) 1, |P t| ≤ B := fun t ht => by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := B)
      (f := g) fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact hB s ⟨hs.1.le, hs.2.trans ht.2⟩
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
    calc |P t| ≤ B * t := h1
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left ht.2 hB0
      _ = B := mul_one B
  set ρ : ℝ → ℝ := fun t => m t * Real.exp (-P t) with hρ
  set f : ℝ → ℝ := fun t => r t * Real.exp (-P t) with hf
  have hfc : ContinuousOn f (Icc 0 1) := hr.mul (Real.continuous_exp.comp_continuousOn hPc.neg)
  have hρd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ρ (f t) t := fun t ht => by
    have h1 := (hmd t ht).mul (hPd t ht).neg.exp
    convert h1 using 1
    simp only [hf, Pi.neg_apply]
    ring
  have hρc : ContinuousOn ρ (Icc 0 1) := hm.mul (Real.continuous_exp.comp_continuousOn hPc.neg)
  set R : ℝ := ∫ t in (0 : ℝ)..1, |r t| with hR
  -- `ρ(t) − ρ(0) = ∫_0^t f`, and `|∫_0^t f| ≤ e^B R`
  have hftc : ∀ t ∈ Icc (0 : ℝ) 1, ρ t - ρ 0 = ∫ s in (0 : ℝ)..t, f s := fun t ht =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hρc.mono
      (Icc_subset_Icc_right ht.2)) (fun s hs => hρd s ⟨hs.1, hs.2.trans_le ht.2⟩)
      ((hfc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)).symm
  have hrc : ContinuousOn (fun t => |r t|) (Icc 0 1) := hr.abs
  have hfb : ∀ t ∈ Icc (0 : ℝ) 1, |∫ s in (0 : ℝ)..t, f s| ≤ Real.exp B * R := fun t ht => by
    have h1 : |∫ s in (0 : ℝ)..t, f s| ≤ ∫ s in (0 : ℝ)..t, |f s| :=
      intervalIntegral.abs_integral_le_integral_abs ht.1
    have h2 : ∫ s in (0 : ℝ)..t, |f s| ≤ ∫ s in (0 : ℝ)..t, Real.exp B * |r s| := by
      refine intervalIntegral.integral_mono_on ht.1
        ((hfc.mono (Icc_subset_Icc_right ht.2)).abs.intervalIntegrable_of_Icc ht.1)
        (((hrc.mono (Icc_subset_Icc_right ht.2)).const_smul (Real.exp B)).intervalIntegrable_of_Icc
          ht.1) fun s hs => ?_
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      simp only [hf, abs_mul, Real.abs_exp]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hPb s hs')).1]))
        (abs_nonneg _)
    have h3 : ∫ s in (0 : ℝ)..t, Real.exp B * |r s| ≤ Real.exp B * R := by
      rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ => abs_nonneg _) (hrc.intervalIntegrable_of_Icc zero_le_one)
    linarith
  -- the bound on `m(0)`
  have hP0 : P 0 = 0 := by simp [hP]
  have hR0 : 0 ≤ R := intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  have hed : 0 < Real.exp δ - 1 := by linarith [Real.add_one_lt_exp hδ.ne']
  have hm0b : m 0 ≤ Real.exp B * R / (Real.exp δ - 1) := by
    have h1 := hftc 1 (right_mem_Icc.2 zero_le_one)
    have h2 := (abs_le.1 (hfb 1 (right_mem_Icc.2 zero_le_one))).2
    simp only [hρ, hper, hP0, neg_zero, Real.exp_zero, mul_one] at h1
    have h3 : Real.exp δ ≤ Real.exp (-P 1) := Real.exp_le_exp.2 (by simp only [hP]; linarith)
    have h4 : m 0 * (Real.exp δ - 1) ≤ Real.exp B * R := by nlinarith
    rwa [le_div_iff₀ hed]
  intro t ht
  have h1 := hftc t ht
  simp only [hρ, hP0, neg_zero, Real.exp_zero, mul_one] at h1
  have hmt : m t = Real.exp (P t) * (m 0 + ∫ s in (0 : ℝ)..t, f s) := by
    rw [← h1, add_sub_cancel, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      mul_one]
  rw [hmt, abs_mul, Real.abs_exp]
  have h2 : |m 0 + ∫ s in (0 : ℝ)..t, f s| ≤ Real.exp B * R / (Real.exp δ - 1) +
      Real.exp B * R := (abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg hm0]; exact hm0b)
        (hfb t ht))
  have h3 : Real.exp (P t) ≤ Real.exp B := Real.exp_le_exp.2 (le_of_abs_le (hPb t ht))
  calc Real.exp (P t) * |m 0 + ∫ s in (0 : ℝ)..t, f s|
      ≤ Real.exp B * (Real.exp B * R / (Real.exp δ - 1) + Real.exp B * R) :=
        mul_le_mul h3 h2 (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * B) * (1 / (Real.exp δ - 1) + 1) * R := by
        rw [two_mul, Real.exp_add]
        field_simp

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Poincaré's inequality for `C¹(Ω̄)` functions** on a smooth bounded connected domain:
`∫_Ω (u − ū)² ≤ C ∫_Ω |∇u|²`. -/
theorem exists_poincare_C1 {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E → ℝ) (Du : E → E →L[ℝ] ℝ), ContinuousOn u (closure Ω) →
      ContinuousOn Du (closure Ω) → (∀ x ∈ Ω, HasFDerivAt u (Du x) x) →
      ∫ x in Ω, (u x - ⨍ y in Ω, u y) ^ 2 ≤
        C * ∫ x in Ω, ∑ i, (Du x (EuclideanSpace.single i 1)) ^ 2 := by
  obtain ⟨C, hC, hP⟩ := ParamDependence.exists_w1pPoincare_of_isSmoothConnectedDomain hΩ
  refine ⟨C ^ 2, sq_nonneg _, fun u Du huc hDuc hD => ?_⟩
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hfd : ∀ x ∈ Ω, fderiv ℝ u x = Du x := fun x hx => (hD x hx).fderiv
  have hC1 : ContDiffOn ℝ 1 u Ω := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩo]
    refine ⟨fun x hx => (hD x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.2 ((hDuc.mono subset_closure).congr hfd)
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hgrad : ∀ x ∈ Ω, ∀ i, (∇ u x) i = Du x (EuclideanSpace.single i 1) := fun x hx i => by
    rw [← ParamDependence.fderiv_single_eq_gradient, hfd x hx]
  have hgn : ∀ x ∈ Ω, ‖∇ u x‖ ^ 2 = ∑ i, (Du x (EuclideanSpace.single i 1)) ^ 2 := fun x hx => by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [hgrad x hx i]
  have hu2 : MemLp u 2 (volume.restrict Ω) := by
    obtain ⟨M, hM⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn huc
    exact MemLp.of_bound ((huc.mono subset_closure).aestronglyMeasurable hΩo.measurableSet) M
      (ae_restrict_of_forall_mem hΩo.measurableSet fun x hx => hM x (subset_closure hx))
  have hgc : ContinuousOn (∇ u) Ω := by
    have h1 := hC1.continuousOn_fderiv_of_isOpen hΩo le_rfl
    exact ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn h1)
  have hg2 : MemLp (∇ u) 2 (volume.restrict Ω) := by
    obtain ⟨M, hM⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hDuc
    refine MemLp.of_bound (hgc.aestronglyMeasurable hΩo.measurableSet) M
      ((ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx => ?_))
    have e : ∇ u x = (InnerProductSpace.toDual ℝ E).symm (Du x) := by
      rw [gradient, hfd x hx]
    rw [e, LinearIsometryEquiv.norm_map]
    exact hM x (subset_closure hx)
  obtain ⟨U, hUv, hUg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (Omega := (⟨Ω, hΩo⟩ : TopologicalSpace.Opens E)) (p := 2) hC1 hu2 hg2
  have hP' := hP U
  have hUv' : (W1p.value U : E → ℝ) =ᵐ[volume.restrict Ω] u := hUv
  have hUg' : (W1p.gradient U : E → E) =ᵐ[volume.restrict Ω] ∇ u := hUg
  have havg : ⨍ y in Ω, W1p.value U y = ⨍ y in Ω, u y := by
    rw [setAverage_eq, setAverage_eq, integral_congr_ae hUv']
  have e1 : eLpNorm (fun x => W1p.value U x - ⨍ y in Ω, W1p.value U y) 2 (volume.restrict Ω) =
      eLpNorm (fun x => u x - ⨍ y in Ω, u y) 2 (volume.restrict Ω) := by
    rw [havg]
    exact eLpNorm_congr_ae (hUv'.mono fun x hx => by simp only [hx])
  have e2 : ‖W1p.gradient U‖ₑ = eLpNorm (∇ u) 2 (volume.restrict Ω) := by
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae hUg'
  rw [e1, e2] at hP'
  have hsq := ParamDependence.integral_sq_le_of_eLpNorm_le hC (hu2.sub (memLp_const _)) hg2 hP'
  rwa [setIntegral_congr_fun hΩo.measurableSet fun x hx => hgn x hx] at hsq

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
