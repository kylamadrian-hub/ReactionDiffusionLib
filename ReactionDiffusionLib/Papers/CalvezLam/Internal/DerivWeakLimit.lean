/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Topology.Algebra.Monoid
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weak convergence of the derivatives of uniformly Lipschitz curves

If the curves `fₙ : ℝ → ℝᵈ` are `C`-Lipschitz and converge pointwise on `[0, t]` to a
`C`-Lipschitz curve `f₀`, then `∫₀ᵗ w · (ḟₙ − ḟ₀) → 0` for every integrable `w`
(`tendsto_integral_inner_deriv_sub`). This is the step behind the lower semicontinuity of the
action `γ ↦ ∫₀ᵗ L(I(s), γ(s), γ̇(s)) ds` on curves with a common Lipschitz bound (existence of
minimising curves for (1.4); Section 2 of Calvez–Lam (arXiv:1809.05317v1, p. 7) works with "any
minimizing curve `γ` in (1.4)").

The proof approximates `w` in `L¹` by a continuous function and the continuous function by a
step function, for which the integral is a finite sum of increments of `fₙ − f₀`.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

/-- A bounded measurable curve is interval integrable. -/
theorem intervalIntegrable_of_norm_le {u : ℝ → 𝔼} {M a b : ℝ} (hum : Measurable u)
    (hu : ∀ s, ‖u s‖ ≤ M) : IntervalIntegrable u volume a b :=
  (intervalIntegrable_const (c := M)).mono_fun' hum.aestronglyMeasurable
    (Eventually.of_forall hu)

/-- `s ↦ g(s) · u(s)` is interval integrable for `g` continuous and `u` bounded measurable. -/
theorem intervalIntegrable_inner_of_norm_le {g u : ℝ → 𝔼} {M a b : ℝ} (hg : Continuous g)
    (hum : Measurable u) (hu : ∀ s, ‖u s‖ ≤ M) :
    IntervalIntegrable (fun s ↦ ⟪g s, u s⟫_ℝ) volume a b := by
  have h1 : IntervalIntegrable (fun s ↦ ‖g s‖ * M) volume a b :=
    (hg.norm.mul continuous_const).intervalIntegrable a b
  refine h1.mono_fun' (hg.measurable.inner hum).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)
  beta_reduce
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hu s) (norm_nonneg _))

/-- On an interval where `g` oscillates by at most `ε`, `∫ g · u` differs from
`g(a) · ∫ u` by at most `ε M (b − a)`. -/
theorem abs_integral_inner_sub_inner_integral_le {g u : ℝ → 𝔼} {a b ε M : ℝ} (hab : a ≤ b)
    (hg : Continuous g) (hum : Measurable u) (hu : ∀ s, ‖u s‖ ≤ M)
    (hosc : ∀ s ∈ Icc a b, ‖g s - g a‖ ≤ ε) :
    |(∫ s in a..b, ⟪g s, u s⟫_ℝ) - ⟪g a, ∫ s in a..b, u s⟫_ℝ| ≤ ε * M * (b - a) := by
  have hui : IntervalIntegrable u volume a b := intervalIntegrable_of_norm_le hum hu
  have e1 : ⟪g a, ∫ s in a..b, u s⟫_ℝ = ∫ s in a..b, ⟪g a, u s⟫_ℝ := by
    simpa using ((innerSL ℝ (g a)).intervalIntegral_comp_comm hui).symm
  rw [e1, ← intervalIntegral.integral_sub (intervalIntegrable_inner_of_norm_le hg hum hu)
    (intervalIntegrable_inner_of_norm_le continuous_const hum hu)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := ε * M)
    (f := fun s ↦ ⟪g s, u s⟫_ℝ - ⟪g a, u s⟫_ℝ) (fun s hs ↦ by
      rw [uIoc_of_le hab] at hs
      rw [← inner_sub_left, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hosc s ⟨hs.1.le, hs.2⟩) (hu s)
        (norm_nonneg _) ((norm_nonneg _).trans (hosc s ⟨hs.1.le, hs.2⟩))))
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h

/-- Step-function approximation of `∫₀ᵗ g · u` along a partition on whose intervals `g`
oscillates by at most `ε`. -/
theorem abs_integral_inner_le_of_partition {g u : ℝ → 𝔼} {t ε M : ℝ} {N : ℕ} {a : ℕ → ℝ}
    (ha : Monotone a) (ha0 : a 0 = 0) (haN : a N = t) (hg : Continuous g) (hum : Measurable u)
    (hu : ∀ s, ‖u s‖ ≤ M)
    (hosc : ∀ k < N, ∀ s ∈ Icc (a k) (a (k + 1)), ‖g s - g (a k)‖ ≤ ε) :
    |∫ s in (0 : ℝ)..t, ⟪g s, u s⟫_ℝ| ≤
      ε * M * t + ∑ k ∈ Finset.range N, ‖g (a k)‖ * ‖∫ s in a k..a (k + 1), u s‖ := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N)
    (f := fun s ↦ ⟪g s, u s⟫_ℝ) (μ := volume)
    (fun k _ ↦ intervalIntegrable_inner_of_norm_le hg hum hu)
  rw [ha0, haN] at hsum
  rw [← hsum]
  have hpiece : ∀ k ∈ Finset.range N, |∫ s in a k..a (k + 1), ⟪g s, u s⟫_ℝ| ≤
      ε * M * (a (k + 1) - a k) + ‖g (a k)‖ * ‖∫ s in a k..a (k + 1), u s‖ := fun k hk ↦ by
    have h1 := abs_integral_inner_sub_inner_integral_le (ha k.le_succ) hg hum hu
      (hosc k (Finset.mem_range.mp hk))
    have h2 := abs_real_inner_le_norm (g (a k)) (∫ s in a k..a (k + 1), u s)
    have h3 := abs_sub_abs_le_abs_sub (∫ s in a k..a (k + 1), ⟪g s, u s⟫_ℝ)
      ⟪g (a k), ∫ s in a k..a (k + 1), u s⟫_ℝ
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpiece).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub, ha0, haN, sub_zero]

section Lipschitz

variable {C : ℝ≥0} {f : ℕ → ℝ → 𝔼} {f₀ : ℝ → 𝔼} {t : ℝ}

/-- The difference of the derivatives of two `C`-Lipschitz curves is bounded by `2C`. -/
theorem norm_deriv_sub_deriv_le {f₁ f₂ : ℝ → 𝔼} (h₁ : LipschitzWith C f₁)
    (h₂ : LipschitzWith C f₂) (s : ℝ) : ‖deriv f₁ s - deriv f₂ s‖ ≤ 2 * C := by
  have := norm_sub_le (deriv f₁ s) (deriv f₂ s)
  linarith [norm_deriv_le_of_lipschitz (x₀ := s) h₁, norm_deriv_le_of_lipschitz (x₀ := s) h₂]

/-- The integral of `ḟ₁ − ḟ₂` over `[a, b]`, for Lipschitz curves. -/
theorem integral_deriv_sub_deriv {f₁ f₂ : ℝ → 𝔼} (h₁ : LipschitzWith C f₁)
    (h₂ : LipschitzWith C f₂) (a b : ℝ) :
    ∫ s in a..b, (deriv f₁ s - deriv f₂ s) = (f₁ b - f₁ a) - (f₂ b - f₂ a) := by
  have ac₁ : AbsolutelyContinuousOnInterval f₁ a b :=
    h₁.lipschitzOnWith.absolutelyContinuousOnInterval
  have ac₂ : AbsolutelyContinuousOnInterval f₂ a b :=
    h₂.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [intervalIntegral.integral_sub ac₁.intervalIntegrable_deriv_of_finiteDimensional
    ac₂.intervalIntegrable_deriv_of_finiteDimensional,
    ac₁.integral_deriv_eq_sub_of_finiteDimensional,
    ac₂.integral_deriv_eq_sub_of_finiteDimensional]

/-- Weak convergence of the derivatives, tested against a continuous function. -/
theorem tendsto_integral_inner_deriv_sub_of_continuous {g : ℝ → 𝔼} (ht : 0 ≤ t)
    (hf : ∀ n, LipschitzWith C (f n)) (hf₀ : LipschitzWith C f₀)
    (hlim : ∀ s ∈ Icc 0 t, Tendsto (fun n ↦ f n s) atTop (𝓝 (f₀ s))) (hg : Continuous g) :
    Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, ⟪g s, deriv (f n) s - deriv f₀ s⟫_ℝ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := 2 * C with hM
  have hM0 : 0 ≤ M := by positivity
  have hum : ∀ n, Measurable fun s ↦ deriv (f n) s - deriv f₀ s := fun n ↦
    (measurable_deriv _).sub (measurable_deriv _)
  have hu : ∀ n s, ‖deriv (f n) s - deriv f₀ s‖ ≤ M := fun n s ↦
    norm_deriv_sub_deriv_le (hf n) hf₀ s
  set ε₁ : ℝ := ε / (2 * (M * t + 1)) with hε₁
  have hε₁pos : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hg.continuousOn (s := Icc 0 t))) ε₁ hε₁pos
  set N : ℕ := ⌈t / δ⌉₊ + 1 with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
  have htN : t / N < δ := by
    have h1 : t / δ < N := by
      rw [hN]
      push_cast
      linarith [Nat.le_ceil (t / δ)]
    rw [div_lt_iff₀ hδ] at h1
    rw [div_lt_iff₀ hNpos]
    linarith [mul_comm (N : ℝ) δ]
  set a : ℕ → ℝ := fun k ↦ t * k / N with ha
  have hamono : Monotone a := fun i j hij ↦ by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    change t * (i : ℝ) / N ≤ t * j / N
    gcongr
  have ha0 : a 0 = 0 := by simp [ha]
  have haN : a N = t := by
    change t * (N : ℝ) / N = t
    field_simp
  have hamem : ∀ k ≤ N, a k ∈ Icc 0 t := fun k hk ↦
    ⟨by rw [← ha0]; exact hamono (Nat.zero_le k), by rw [← haN]; exact hamono hk⟩
  have hstep : ∀ k, a (k + 1) - a k = t / N := fun k ↦ by
    change t * ((k + 1 : ℕ) : ℝ) / N - t * k / N = t / N
    push_cast
    field_simp
    ring
  have hosc : ∀ k < N, ∀ s ∈ Icc (a k) (a (k + 1)), ‖g s - g (a k)‖ ≤ ε₁ := fun k hk s hs ↦ by
    have hsmem : s ∈ Icc 0 t := ⟨(hamem k hk.le).1.trans hs.1, hs.2.trans (hamem (k + 1) hk).2⟩
    have hdist : dist s (a k) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hstep k, hs.2]
    have := hgδ s hsmem (a k) (hamem k hk.le) hdist
    rw [dist_eq_norm] at this
    exact this.le
  -- the finite sum of increments tends to zero
  have hS : Tendsto (fun n ↦ ∑ k ∈ Finset.range N, ‖g (a k)‖ *
      ‖(f n (a (k + 1)) - f n (a k)) - (f₀ (a (k + 1)) - f₀ (a k))‖) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ k ∈ Finset.range N, ‖g (a k)‖ *
        ‖(f₀ (a (k + 1)) - f₀ (a k)) - (f₀ (a (k + 1)) - f₀ (a k))‖ := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have h1 := (hlim _ (hamem (k + 1) hk')).sub (hlim _ (hamem k hk'.le))
    exact ((h1.sub_const _).norm).const_mul _
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hS (ε / 2) (half_pos hε)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have h1 := abs_integral_inner_le_of_partition hamono ha0 haN hg (hum n) (hu n) hosc
  simp only [integral_deriv_sub_deriv (hf n) hf₀] at h1
  have h2 := hn₀ n hn
  rw [Real.dist_eq, sub_zero] at h2 ⊢
  have h3 : ε₁ * M * t < ε / 2 := by
    have h4 : ε₁ * M * t = ε / 2 * (M * t / (M * t + 1)) := by
      rw [hε₁]
      field_simp
    have h5 : M * t / (M * t + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    rw [h4]
    nlinarith [half_pos hε]
  linarith [le_abs_self (∑ k ∈ Finset.range N, ‖g (a k)‖ *
    ‖(f n (a (k + 1)) - f n (a k)) - (f₀ (a (k + 1)) - f₀ (a k))‖)]

/-- **Weak convergence of the derivatives** of `C`-Lipschitz curves converging pointwise on
`[0, t]`: `∫₀ᵗ w · (ḟₙ − ḟ₀) → 0` for every integrable `w`. -/
theorem tendsto_integral_inner_deriv_sub {w : ℝ → 𝔼} (ht : 0 ≤ t)
    (hf : ∀ n, LipschitzWith C (f n)) (hf₀ : LipschitzWith C f₀)
    (hlim : ∀ s ∈ Icc 0 t, Tendsto (fun n ↦ f n s) atTop (𝓝 (f₀ s)))
    (hw : IntervalIntegrable w volume 0 t) :
    Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, ⟪w s, deriv (f n) s - deriv f₀ s⟫_ℝ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := 2 * C with hM
  have hM0 : 0 ≤ M := by positivity
  have hum : ∀ n, Measurable fun s ↦ deriv (f n) s - deriv f₀ s := fun n ↦
    (measurable_deriv _).sub (measurable_deriv _)
  have hu : ∀ n s, ‖deriv (f n) s - deriv f₀ s‖ ≤ M := fun n s ↦
    norm_deriv_sub_deriv_le (hf n) hf₀ s
  have hwI : Integrable ((Ioc 0 t).indicator w) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hw)
  obtain ⟨g, -, hgw, hg, hgI⟩ := hwI.exists_hasCompactSupport_integral_sub_le
    (show 0 < ε / (2 * (M + 1)) by positivity)
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_integral_inner_deriv_sub_of_continuous ht hf hf₀ hlim hg) (ε / 2) (half_pos hε)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have h2 := hn₀ n hn
  rw [Real.dist_eq, sub_zero] at h2 ⊢
  have hwint : IntervalIntegrable (fun s ↦ ⟪w s, deriv (f n) s - deriv f₀ s⟫_ℝ) volume 0 t := by
    refine (hw.norm.mul_const M).mono_fun'
      (hw.def'.aestronglyMeasurable.inner (hum n).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ?_)
    beta_reduce
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hu n s) (norm_nonneg _))
  have hgint := intervalIntegrable_inner_of_norm_le (a := 0) (b := t) hg (hum n) (hu n)
  have hdiff : (∫ s in (0 : ℝ)..t, ⟪w s, deriv (f n) s - deriv f₀ s⟫_ℝ) -
      ∫ s in (0 : ℝ)..t, ⟪g s, deriv (f n) s - deriv f₀ s⟫_ℝ =
      ∫ s in Ioc 0 t, ⟪w s - g s, deriv (f n) s - deriv f₀ s⟫_ℝ := by
    rw [← intervalIntegral.integral_sub hwint hgint, intervalIntegral.integral_of_le ht]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp only [inner_sub_left])
  have hbound : Integrable (fun s ↦ M * ‖(Ioc 0 t).indicator w s - g s‖) volume :=
    (hwI.sub hgI).norm.const_mul M
  have h3 : |∫ s in Ioc 0 t, ⟪w s - g s, deriv (f n) s - deriv f₀ s⟫_ℝ| ≤ ε / 2 := by
    have h4 : ‖∫ s in Ioc 0 t, ⟪w s - g s, deriv (f n) s - deriv f₀ s⟫_ℝ‖ ≤
        ∫ s in Ioc 0 t, M * ‖(Ioc 0 t).indicator w s - g s‖ :=
      norm_integral_le_of_norm_le hbound.integrableOn
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ by
          rw [indicator_of_mem hs, Real.norm_eq_abs, mul_comm]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hu n s) (norm_nonneg _))))
    have h5 : ∫ s in Ioc 0 t, M * ‖(Ioc 0 t).indicator w s - g s‖ ≤
        ∫ s, M * ‖(Ioc 0 t).indicator w s - g s‖ :=
      setIntegral_le_integral hbound (Eventually.of_forall fun s ↦ by positivity)
    have h5' : ∫ s, M * ‖(Ioc 0 t).indicator w s - g s‖ =
        M * ∫ s, ‖(Ioc 0 t).indicator w s - g s‖ := integral_const_mul _ _
    have h6 : M * ∫ s, ‖(Ioc 0 t).indicator w s - g s‖ ≤ M * (ε / (2 * (M + 1))) :=
      mul_le_mul_of_nonneg_left hgw hM0
    have h7 : M * (ε / (2 * (M + 1))) ≤ ε / 2 := by
      have h8 : M * (ε / (2 * (M + 1))) = ε / 2 * (M / (M + 1)) := by
        field_simp
      have h9 : M / (M + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      rw [h8]
      nlinarith [half_pos hε]
    rw [Real.norm_eq_abs] at h4
    linarith
  have h10 := abs_add_le
    ((∫ s in (0 : ℝ)..t, ⟪w s, deriv (f n) s - deriv f₀ s⟫_ℝ) -
      ∫ s in (0 : ℝ)..t, ⟪g s, deriv (f n) s - deriv f₀ s⟫_ℝ)
    (∫ s in (0 : ℝ)..t, ⟪g s, deriv (f n) s - deriv f₀ s⟫_ℝ)
  rw [sub_add_cancel, hdiff] at h10
  linarith

end Lipschitz

end CalvezLam.Internal
