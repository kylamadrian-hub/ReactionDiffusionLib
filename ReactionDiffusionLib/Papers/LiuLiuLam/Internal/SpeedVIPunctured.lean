/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVIBasic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# One-point values of `R` are irrelevant for sub-solutions

Internal lemmas for Q. Liu, S. Liu,
K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three species*
(arXiv:1910.04217v2), Definition 2.1, p. 12. The coefficient `𝓡` of (1.9) takes at the single
point `c₂` a value below both one-sided limits; the lemmas here show that the sub-solution test
holds with the punctured envelope `liminf R (𝓝[≠] s₀)`.

* `IsSpeedSub.eventually_ge`: a sub-solution lies above a cone at a point where it is positive;
* `IsSpeedSub.test_punctured`: the sub-solution inequality with `liminf R (𝓝[≠] s₀)`;
* `IsSpeedSub.congr_punctured`: a sub-solution for `R` is one for every locally bounded `R'`
  equal to `R` on punctured neighbourhoods.

The proof is by testing only (no a.e. calculus): if the punctured inequality failed at `s₀`, a
test function bent by `A η arctan ((s - s₀)/η)` would have a maximum at a nearby point
`s₁ ≠ s₀`, on the side where the slopes it produces violate the inequality.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set

variable {d : ℝ} {R : ℝ → ℝ} {Ω : Set ℝ} {ρ φ : ℝ → ℝ} {s₀ : ℝ}

/-- **Cone below a positive sub-solution**: if `0 < ρ s₀`, then `ρ s₀ - K |s - s₀| ≤ ρ s` near
`s₀`. -/
theorem IsSpeedSub.eventually_ge (h : IsSpeedSub d R Ω ρ) (hd : 0 < d) (hΩ : IsOpen Ω)
    (hR : LocBdd R Ω) (hs₀ : s₀ ∈ Ω) (hpos : 0 < ρ s₀) :
    ∃ K, ∀ᶠ s in 𝓝 s₀, ρ s₀ - K * |s - s₀| ≤ ρ s := by
  obtain ⟨M, hM⟩ := hR s₀ hs₀
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (Filter.Eventually.and (hΩ.mem_nhds hs₀) hM)
  set r := ε / 4 with hr
  have hr0 : 0 < r := by positivity
  have hW : Icc (s₀ - 2 * r) (s₀ + 2 * r) ⊆ Metric.ball s₀ ε := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  obtain ⟨S₀, hS₀⟩ := ((h.1.mono fun s hs => (hball (hW hs)).1).bddAbove_of_isCompact
    isCompact_Icc)
  set S := max S₀ 0
  set K := max 1 (max (S / r) ((|s₀| + 2 * r + |M| + 1) / d)) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKS : S ≤ K * r := by
    have : S / r ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    rwa [div_le_iff₀ hr0] at this
  have hKd : |s₀| + 2 * r + |M| + 1 ≤ d * K := by
    have : (|s₀| + 2 * r + |M| + 1) / d ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hd] at this
    linarith
  refine ⟨K, ?_⟩
  have hev : ∀ᶠ x in 𝓝 s₀, x ∈ Ioo (s₀ - r) (s₀ + r) ∧ K * |x - s₀| < ρ s₀ := by
    have h1 : Ioo (s₀ - r) (s₀ + r) ∈ 𝓝 s₀ := Ioo_mem_nhds (by linarith) (by linarith)
    have h2 : ∀ᶠ x in 𝓝 s₀, K * |x - s₀| < ρ s₀ := by
      have hc : Continuous fun x => K * |x - s₀| := by fun_prop
      exact hc.continuousAt (x := s₀) |>.eventually (eventually_lt_nhds (by simpa using hpos))
    exact Filter.inter_mem h1 h2
  filter_upwards [hev] with x ⟨hx, hxK⟩
  have hsub : Icc (x - r) (x + r) ⊆ Icc (s₀ - 2 * r) (s₀ + 2 * r) := by
    intro s hs; constructor <;> linarith [hs.1, hs.2, hx.1, hx.2]
  have hbound := h.le_max_add_mul_abs (x := x) (r := r) (K := K) (M := |M|) (S := S) hr0.le
    (by linarith) (fun s hs => (hball (hW (hsub hs))).1)
    (fun s hs => (hS₀ ⟨s, hsub hs, rfl⟩).trans (le_max_left _ _))
    (fun s hs => by
      have hsW : s ∈ Metric.ball s₀ ε := hW (hsub (Ioo_subset_Icc_self hs))
      have hnb : ∀ᶠ y in 𝓝 s, |R y| ≤ |M| :=
        Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hsW) fun y hy =>
          (hball hy).2.trans (le_abs_self M)
      exact le_liminf_of_abs_le hnb (hnb.mono fun y hy => neg_le_of_abs_le hy))
    hKS (by
      have hx' : |x| ≤ |s₀| + r := by
        have := abs_sub_abs_le_abs_sub x s₀
        have : |x - s₀| < r := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
        linarith
      nlinarith [abs_nonneg M])
    s₀ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have habs : |s₀ - x| = |x - s₀| := abs_sub_comm _ _
  rw [habs] at hbound
  have hmax : 0 < max (ρ x) 0 := by linarith
  have : max (ρ x) 0 = ρ x := by
    rcases le_total (ρ x) 0 with h0 | h0
    · rw [max_eq_right h0] at hmax; exact absurd hmax (lt_irrefl _)
    · exact max_eq_left h0
  linarith

/-- The bending function `A η arctan ((s - s₀)/η)`. -/
noncomputable def bend (A η s₀ : ℝ) (s : ℝ) : ℝ := A * η * Real.arctan ((s - s₀) / η)

theorem contDiff_bend (A η s₀ : ℝ) : ContDiff ℝ 1 (bend A η s₀) := by
  unfold bend
  exact contDiff_const.mul (Real.contDiff_arctan.comp ((contDiff_id.sub contDiff_const).div_const
    η))

theorem hasDerivAt_bend (A η s₀ s : ℝ) :
    HasDerivAt (bend A η s₀) (A * η * (1 / (1 + ((s - s₀) / η) ^ 2) * (1 / η))) s := by
  unfold bend
  have h1 : HasDerivAt (fun s => (s - s₀) / η) (1 / η) s := by
    simpa using ((hasDerivAt_id s).sub_const s₀).div_const η
  exact ((Real.hasDerivAt_arctan _).comp s h1).const_mul (A * η)

theorem deriv_bend_nonneg {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (s₀ s : ℝ) :
    0 ≤ deriv (bend A η s₀) s := by
  rw [(hasDerivAt_bend A η s₀ s).deriv]
  positivity

theorem bend_le {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (s₀ s : ℝ) :
    bend A η s₀ s ≤ A * η * (Real.pi / 2) := by
  unfold bend
  exact mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le (by positivity)

theorem neg_le_bend {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (s₀ s : ℝ) :
    -(A * η * (Real.pi / 2)) ≤ bend A η s₀ s := by
  unfold bend
  have := mul_le_mul_of_nonneg_left (Real.neg_pi_div_two_lt_arctan ((s - s₀) / η)).le
    (by positivity : 0 ≤ A * η)
  linarith

/-- **Maximum moved to the right**: under a cone bound for `ρ` and a Lipschitz bound for `φ`
on `[s₀, s₀ + h]`, a bent test function `ψ` with `ψ' ≤ φ' + 2h` touches `ρ` from above at some
`s₁ ∈ (s₀, s₀ + h)`. -/
theorem exists_right_max {K C h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hφ : ContDiff ℝ 1 φ) (husc : UpperSemicontinuousOn ρ (Icc s₀ (s₀ + h)))
    (hmax : ∀ s ∈ Icc s₀ (s₀ + h), ρ s - φ s ≤ ρ s₀ - φ s₀)
    (hcone : ∀ s ∈ Icc s₀ (s₀ + h), ρ s₀ - K * (s - s₀) ≤ ρ s)
    (hlip : ∀ s ∈ Icc s₀ (s₀ + h), φ s ≤ φ s₀ + C * (s - s₀)) :
    ∃ s₁ ψ, s₀ < s₁ ∧ s₁ < s₀ + h ∧ ContDiff ℝ 1 ψ ∧
      (∀ᶠ s in 𝓝 s₁, ρ s - ψ s ≤ ρ s₁ - ψ s₁) ∧ deriv ψ s₁ ≤ deriv φ s₁ + 2 * h ∧
      ρ s₀ + φ s₁ - φ s₀ - h ^ 2 ≤ ρ s₁ := by
  set A := 2 * (K + C + 1) with hA
  have hA0 : 0 < A := by positivity
  set η := h ^ 2 / (4 * A) with hη
  have hη0 : 0 < η := by positivity
  have hAη : A * η = h ^ 2 / 4 := by rw [hη]; field_simp
  have hηh : η ≤ h := by
    rw [hη, div_le_iff₀ (by positivity)]
    nlinarith
  have hη1 : η ≤ 1 := hηh.trans hh1
  set ψ : ℝ → ℝ := fun s => φ s + (s - s₀) ^ 2 - bend A η s₀ s with hψ
  have hψc : ContDiff ℝ 1 ψ :=
    (hφ.add ((contDiff_id.sub contDiff_const).pow 2)).sub (contDiff_bend A η s₀)
  set F : ℝ → ℝ := fun s => ρ s + -ψ s with hF
  have hFusc : UpperSemicontinuousOn F (Icc s₀ (s₀ + h)) :=
    husc.add (hψc.continuous.neg.continuousOn.upperSemicontinuousOn)
  obtain ⟨s₁, hs₁, hFmax⟩ := hFusc.exists_isMaxOn ⟨s₀, left_mem_Icc.2 (by linarith)⟩
    isCompact_Icc
  have hbend0 : bend A η s₀ s₀ = 0 := by simp [bend]
  have hF0 : F s₀ = ρ s₀ - φ s₀ := by simp [hF, hψ, hbend0]; ring
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  -- value at the right end
  have hFh : F (s₀ + h) ≤ ρ s₀ - φ s₀ - h ^ 2 / 2 := by
    have h1 := hmax (s₀ + h) (right_mem_Icc.2 (by linarith))
    have h2 := bend_le hA0.le hη0 s₀ (s₀ + h)
    simp only [hF, hψ, add_sub_cancel_left]
    have : A * η * (Real.pi / 2) ≤ h ^ 2 / 2 := by rw [hAη]; nlinarith
    nlinarith
  -- value at `s₀ + η`
  have hsη : s₀ + η ∈ Icc s₀ (s₀ + h) := ⟨by linarith, by linarith⟩
  have hFη : ρ s₀ - φ s₀ < F (s₀ + η) := by
    have h1 := hcone _ hsη
    have h2 := hlip _ hsη
    have hb : bend A η s₀ (s₀ + η) = A * η * (Real.pi / 4) := by
      simp only [bend, add_sub_cancel_left, div_self hη0.ne', Real.arctan_one]
    simp only [hF, hψ, hb]
    simp only [add_sub_cancel_left] at h1 h2
    have : (K + C + 1) * η < A * η * (Real.pi / 4) := by
      rw [hA]; nlinarith
    nlinarith
  have hFs₁ : F (s₀ + η) ≤ F s₁ := hFmax hsη
  have hne0 : s₁ ≠ s₀ := by rintro rfl; linarith
  have hneh : s₁ ≠ s₀ + h := by rintro rfl; have := pow_pos hh 2; linarith
  have hlt0 : s₀ < s₁ := lt_of_le_of_ne hs₁.1 (Ne.symm hne0)
  have hlth : s₁ < s₀ + h := lt_of_le_of_ne hs₁.2 hneh
  refine ⟨s₁, ψ, hlt0, hlth, hψc, ?_, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds hlt0 hlth] with s hs
    have := hFmax (Ioo_subset_Icc_self hs)
    simp only [mem_ofPred_eq, hF] at this
    linarith
  · have hd : HasDerivAt ψ (deriv φ s₁ + 2 * (s₁ - s₀) ^ 1 * 1 -
        deriv (bend A η s₀) s₁) s₁ := by
      have h1 : HasDerivAt φ (deriv φ s₁) s₁ := ((hφ.differentiable one_ne_zero) s₁).hasDerivAt
      have h2 : HasDerivAt (fun s => (s - s₀) ^ 2) (2 * (s₁ - s₀) ^ 1 * 1) s₁ := by
        simpa using ((hasDerivAt_id s₁).sub_const s₀).fun_pow 2
      have h3 := ((contDiff_bend A η s₀).differentiable one_ne_zero s₁).hasDerivAt
      exact (h1.add h2).sub h3
    rw [hd.deriv]
    have := deriv_bend_nonneg hA0.le hη0 s₀ s₁
    simp only [pow_one, mul_one]
    linarith
  · have h1 : F s₀ ≤ F s₁ := hFmax (left_mem_Icc.2 (by linarith))
    rw [hF0] at h1
    have h2 := bend_le hA0.le hη0 s₀ s₁
    have : A * η * (Real.pi / 2) ≤ h ^ 2 := by rw [hAη]; nlinarith
    simp only [hF, hψ] at h1
    nlinarith [sq_nonneg (s₁ - s₀)]

/-- **Maximum moved to the left**: mirror image of `exists_right_max`, with `ψ' ≥ φ' - 2h`. -/
theorem exists_left_max {K C h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hφ : ContDiff ℝ 1 φ) (husc : UpperSemicontinuousOn ρ (Icc (s₀ - h) s₀))
    (hmax : ∀ s ∈ Icc (s₀ - h) s₀, ρ s - φ s ≤ ρ s₀ - φ s₀)
    (hcone : ∀ s ∈ Icc (s₀ - h) s₀, ρ s₀ - K * (s₀ - s) ≤ ρ s)
    (hlip : ∀ s ∈ Icc (s₀ - h) s₀, φ s ≤ φ s₀ + C * (s₀ - s)) :
    ∃ s₁ ψ, s₀ - h < s₁ ∧ s₁ < s₀ ∧ ContDiff ℝ 1 ψ ∧
      (∀ᶠ s in 𝓝 s₁, ρ s - ψ s ≤ ρ s₁ - ψ s₁) ∧ deriv φ s₁ - 2 * h ≤ deriv ψ s₁ ∧
      ρ s₀ + φ s₁ - φ s₀ - h ^ 2 ≤ ρ s₁ := by
  set A := 2 * (K + C + 1) with hA
  have hA0 : 0 < A := by positivity
  set η := h ^ 2 / (4 * A) with hη
  have hη0 : 0 < η := by positivity
  have hAη : A * η = h ^ 2 / 4 := by rw [hη]; field_simp
  have hηh : η ≤ h := by
    rw [hη, div_le_iff₀ (by positivity)]
    nlinarith
  have hη1 : η ≤ 1 := hηh.trans hh1
  set ψ : ℝ → ℝ := fun s => φ s + (s - s₀) ^ 2 + bend A η s₀ s with hψ
  have hψc : ContDiff ℝ 1 ψ :=
    (hφ.add ((contDiff_id.sub contDiff_const).pow 2)).add (contDiff_bend A η s₀)
  set F : ℝ → ℝ := fun s => ρ s + -ψ s with hF
  have hFusc : UpperSemicontinuousOn F (Icc (s₀ - h) s₀) :=
    husc.add (hψc.continuous.neg.continuousOn.upperSemicontinuousOn)
  obtain ⟨s₁, hs₁, hFmax⟩ := hFusc.exists_isMaxOn ⟨s₀, right_mem_Icc.2 (by linarith)⟩
    isCompact_Icc
  have hbend0 : bend A η s₀ s₀ = 0 := by simp [bend]
  have hF0 : F s₀ = ρ s₀ - φ s₀ := by simp [hF, hψ, hbend0]; ring
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hFh : F (s₀ - h) ≤ ρ s₀ - φ s₀ - h ^ 2 / 2 := by
    have h1 := hmax (s₀ - h) (left_mem_Icc.2 (by linarith))
    have h2 := neg_le_bend hA0.le hη0 s₀ (s₀ - h)
    simp only [hF, hψ, sub_sub_cancel_left, neg_sq]
    have : A * η * (Real.pi / 2) ≤ h ^ 2 / 2 := by rw [hAη]; nlinarith
    nlinarith
  have hsη : s₀ - η ∈ Icc (s₀ - h) s₀ := ⟨by linarith, by linarith⟩
  have hFη : ρ s₀ - φ s₀ < F (s₀ - η) := by
    have h1 := hcone _ hsη
    have h2 := hlip _ hsη
    have hb : bend A η s₀ (s₀ - η) = -(A * η * (Real.pi / 4)) := by
      simp only [bend, sub_sub_cancel_left, neg_div, div_self hη0.ne', Real.arctan_neg,
        Real.arctan_one]
      ring
    simp only [hF, hψ, hb, sub_sub_cancel_left, neg_sq]
    simp only [sub_sub_cancel] at h1 h2
    have : (K + C + 1) * η < A * η * (Real.pi / 4) := by
      rw [hA]; nlinarith
    nlinarith
  have hFs₁ : F (s₀ - η) ≤ F s₁ := hFmax hsη
  have hne0 : s₁ ≠ s₀ := by rintro rfl; linarith
  have hneh : s₁ ≠ s₀ - h := by rintro rfl; have := pow_pos hh 2; linarith
  have hlt0 : s₁ < s₀ := lt_of_le_of_ne hs₁.2 hne0
  have hlth : s₀ - h < s₁ := lt_of_le_of_ne hs₁.1 (Ne.symm hneh)
  refine ⟨s₁, ψ, hlth, hlt0, hψc, ?_, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds hlth hlt0] with s hs
    have := hFmax (Ioo_subset_Icc_self hs)
    simp only [mem_ofPred_eq, hF] at this
    linarith
  · have hd : HasDerivAt ψ (deriv φ s₁ + 2 * (s₁ - s₀) ^ 1 * 1 +
        deriv (bend A η s₀) s₁) s₁ := by
      have h1 : HasDerivAt φ (deriv φ s₁) s₁ := ((hφ.differentiable one_ne_zero) s₁).hasDerivAt
      have h2 : HasDerivAt (fun s => (s - s₀) ^ 2) (2 * (s₁ - s₀) ^ 1 * 1) s₁ := by
        simpa using ((hasDerivAt_id s₁).sub_const s₀).fun_pow 2
      have h3 := ((contDiff_bend A η s₀).differentiable one_ne_zero s₁).hasDerivAt
      exact (h1.add h2).add h3
    rw [hd.deriv]
    have := deriv_bend_nonneg hA0.le hη0 s₀ s₁
    simp only [pow_one, mul_one]
    linarith
  · have h1 : F s₀ ≤ F s₁ := hFmax (right_mem_Icc.2 (by linarith))
    rw [hF0] at h1
    have h2 := neg_le_bend hA0.le hη0 s₀ s₁
    have : A * η * (Real.pi / 2) ≤ h ^ 2 := by rw [hAη]; nlinarith
    simp only [hF, hψ] at h1
    nlinarith [sq_nonneg (s₁ - s₀)]

theorem mul_ge_neg_of_le {a b δ : ℝ} (ha : a ≤ δ) (hb : b ≤ 0) :
    a * b ≥ -(δ * |b|) := by
  rw [abs_of_nonpos hb]
  rcases le_total a 0 with h | h
  · nlinarith
  · nlinarith

/-- **Sub-solution test with the punctured envelope**: if `ρ - φ` has a
local maximum at `s₀ ∈ Ω` and `0 < ρ s₀`, then
`ρ s₀ - s₀ φ'(s₀) + d φ'(s₀)² + liminf R (𝓝[≠] s₀) ≤ 0`. -/
theorem IsSpeedSub.test_punctured (h : IsSpeedSub d R Ω ρ) (hd : 0 < d) (hΩ : IsOpen Ω)
    (hR : LocBdd R Ω) (hφ : ContDiff ℝ 1 φ) (hs₀ : s₀ ∈ Ω)
    (hmax : ∀ᶠ s in 𝓝 s₀, ρ s - φ s ≤ ρ s₀ - φ s₀) (hpos : 0 < ρ s₀) :
    ρ s₀ - s₀ * deriv φ s₀ + d * deriv φ s₀ ^ 2 + liminf R (𝓝[≠] s₀) ≤ 0 := by
  set q := deriv φ s₀ with hq
  obtain ⟨M, hM⟩ := hR s₀ hs₀
  have hMp : ∀ᶠ s in 𝓝[≠] s₀, |R s| ≤ M := nhdsWithin_le_nhds hM
  set L := liminf R (𝓝[≠] s₀) with hL
  by_contra hG
  push Not at hG
  set G := ρ s₀ - s₀ * q + d * q ^ 2 + L with hGdef
  set B := |2 * d * q - s₀| with hB
  set δ := G / (4 * (B + 1)) with hδ
  have hB0 : 0 ≤ B := abs_nonneg _
  have hδ0 : 0 < δ := by positivity
  have hδB : δ * B ≤ G / 4 := by
    have h1 : δ * (B + 1) = G / 4 := by rw [hδ]; field_simp
    nlinarith
  have hLev : ∀ᶠ s in 𝓝[≠] s₀, L - G / 8 < R s :=
    eventually_lt_of_lt_liminf (by linarith)
      (isBoundedUnder_of_eventually_ge (hMp.mono fun _ hs => neg_le_of_abs_le hs))
  obtain ⟨K₀, hK₀⟩ := h.eventually_ge hd hΩ hR hs₀ hpos
  set K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  have hderiv : ∀ᶠ s in 𝓝 s₀, |deriv φ s - q| < δ / 2 := by
    have hc := (hφ.continuous_deriv le_rfl).continuousAt (x := s₀)
    have := hc.eventually (Metric.ball_mem_nhds q (by positivity : 0 < δ / 2))
    filter_upwards [this] with s hs
    rwa [Real.dist_eq] at hs
  have hall : ∀ᶠ s in 𝓝 s₀, s ∈ Ω ∧ ρ s - φ s ≤ ρ s₀ - φ s₀ ∧ ρ s₀ - K₀ * |s - s₀| ≤ ρ s ∧
      |deriv φ s - q| < δ / 2 ∧ |R s| ≤ M ∧ (s ≠ s₀ → L - G / 8 < R s) := by
    filter_upwards [hΩ.mem_nhds hs₀, hmax, hK₀, hderiv, hM, eventually_nhdsWithin_iff.1 hLev]
      with s h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hall
  have hP : ∀ s, |s - s₀| < ε → s ∈ Ω ∧ ρ s - φ s ≤ ρ s₀ - φ s₀ ∧
      ρ s₀ - K * |s - s₀| ≤ ρ s ∧ |deriv φ s - q| < δ / 2 ∧ |R s| ≤ M ∧
      (s ≠ s₀ → L - G / 8 < R s) := by
    intro s hs
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hεP (by rwa [Real.dist_eq])
    refine ⟨h1, h2, ?_, h4, h5, h6⟩
    have : K₀ * |s - s₀| ≤ K * |s - s₀| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    linarith
  set C := |q| + δ / 2 with hC
  have hC0 : 0 ≤ C := by positivity
  set E := |q| + δ + 1 with hE
  have hE0 : 0 < E := by positivity
  set w := min (ε / 2) (min 1 (min (δ / 4) (min (G / (8 * E)) (ρ s₀ / (2 * E))))) with hh
  have hh0 : 0 < w := by positivity
  have hhε : w ≤ ε / 2 := min_le_left _ _
  have hh1 : w ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hhδ : w ≤ δ / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhG : w * E ≤ G / 8 := by
    have : w ≤ G / (8 * E) := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hhρ : w * E < ρ s₀ := by
    have : w ≤ ρ s₀ / (2 * E) := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hCw : ∀ s₁, |s₁ - s₀| < w → C * |s₁ - s₀| + w ^ 2 ≤ w * E := by
    intro s₁ hs₁
    have h1 : C * |s₁ - s₀| ≤ C * w := mul_le_mul_of_nonneg_left hs₁.le hC0
    have h2 : w ^ 2 ≤ w * 1 := by rw [sq]; exact mul_le_mul_of_nonneg_left hh1 hh0.le
    have h3 : w * (C + 1) ≤ w * E :=
      mul_le_mul_of_nonneg_left (by rw [hC, hE]; linarith) hh0.le
    have h4 : C * w + w * 1 = w * (C + 1) := by ring
    linarith
  have hIcc : ∀ s ∈ Icc (s₀ - w) (s₀ + w), |s - s₀| < ε := by
    intro s hs; rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
  -- Lipschitz bound for `φ` on `[s₀ - w, s₀ + w]`
  have hφlip : ∀ s ∈ Icc (s₀ - w) (s₀ + w), |φ s - φ s₀| ≤ C * |s - s₀| := by
    intro s hs
    have := (convex_Icc (s₀ - w) (s₀ + w)).norm_image_sub_le_of_norm_deriv_le
      (f := φ) (C := C) (x := s₀) (fun x _ => (hφ.differentiable one_ne_zero) x)
      (fun x hx => by
        have h4 := (hP x (hIcc x hx)).2.2.2.1
        rw [Real.norm_eq_abs]
        have := abs_sub_abs_le_abs_sub (deriv φ x) q
        rw [hC]; linarith)
      ⟨by linarith, by linarith⟩ hs
    simpa [Real.norm_eq_abs] using this
  have hsub : Icc (s₀ - w) (s₀ + w) ⊆ Ω := fun s hs => (hP s (hIcc s hs)).1
  have halg : ∀ s₁ p, |s₁ - s₀| < w → s₁ ≠ s₀ → (s₁ - s₀) * p ≤ w * E →
      (p - q) * (2 * d * q - s₀) ≥ -(δ * B) → ρ s₀ - C * |s₁ - s₀| - w ^ 2 ≤ ρ s₁ →
      L - G / 8 ≤ liminf R (𝓝 s₁) →
      ρ s₁ - s₁ * p + d * p ^ 2 + liminf R (𝓝 s₁) ≤ 0 → False := by
    intro s₁ p hs₁ _ htp hpq hρ₁ hlim htest
    have hCh := hCw s₁ hs₁
    have hexp : ρ s₀ - s₁ * p + d * p ^ 2 + L =
        G + d * (p - q) ^ 2 + (p - q) * (2 * d * q - s₀) - (s₁ - s₀) * p := by
      rw [hGdef]; ring
    have hdq : 0 ≤ d * (p - q) ^ 2 := mul_nonneg hd.le (sq_nonneg _)
    linarith
  have hlimR : ∀ s₁, |s₁ - s₀| < w → s₁ ≠ s₀ → L - G / 8 ≤ liminf R (𝓝 s₁) := by
    intro s₁ hs₁ hne
    have hnb : ∀ᶠ s in 𝓝 s₁, |s - s₀| < ε ∧ s ≠ s₀ := by
      have h1 : ∀ᶠ s in 𝓝 s₁, |s - s₀| < ε := by
        have hc : Continuous fun s => |s - s₀| := by fun_prop
        exact hc.continuousAt.eventually (eventually_lt_nhds (by linarith))
      exact h1.and (eventually_ne_nhds hne)
    exact le_liminf_of_abs_le (hnb.mono fun s hs => (hP s hs.1).2.2.2.2.1)
      (hnb.mono fun s hs => ((hP s hs.1).2.2.2.2.2 hs.2).le)
  rcases le_total (2 * d * q - s₀) 0 with hsign | hsign
  · -- slopes produced on the right are `≤ q + δ`
    obtain ⟨s₁, ψ, h1, h2, hψc, hloc, hderψ, hρ₁⟩ := exists_right_max (K := K) (C := C) hh0 hh1
      hK hC0 hφ (h.1.mono fun s hs => hsub ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs => (hP s (hIcc s ⟨by linarith [hs.1], hs.2⟩)).2.1)
      (fun s hs => by
        have := (hP s (hIcc s ⟨by linarith [hs.1], hs.2⟩)).2.2.1
        rwa [abs_of_nonneg (by linarith [hs.1])] at this)
      (fun s hs => by
        have := hφlip s ⟨by linarith [hs.1], hs.2⟩
        rw [abs_of_nonneg (by linarith [hs.1] : 0 ≤ s - s₀)] at this
        linarith [le_abs_self (φ s - φ s₀)])
    have hs₁h : |s₁ - s₀| < w := by rw [abs_lt]; constructor <;> linarith
    have hne : s₁ ≠ s₀ := ne_of_gt h1
    have hd₁ := (hP s₁ (by linarith)).2.2.2.1
    have hp : deriv ψ s₁ - q ≤ δ := by
      have := (abs_lt.1 hd₁).2; linarith
    have hρ₁' : ρ s₀ - C * |s₁ - s₀| - w ^ 2 ≤ ρ s₁ := by
      have := hφlip s₁ ⟨by linarith, by linarith⟩
      have := neg_abs_le (φ s₁ - φ s₀); linarith
    have hpos₁ : 0 < ρ s₁ := by
      have := hCw s₁ hs₁h
      linarith
    have htest := h.test hψc (hsub ⟨by linarith, by linarith⟩) hloc hpos₁
    refine halg s₁ (deriv ψ s₁) hs₁h hne ?_ ?_ hρ₁' (hlimR s₁ hs₁h hne) htest
    · have hpE : deriv ψ s₁ ≤ E := by
        have := le_abs_self q; rw [hE]; linarith
      have : 0 ≤ s₁ - s₀ := by linarith
      calc (s₁ - s₀) * deriv ψ s₁ ≤ (s₁ - s₀) * E := mul_le_mul_of_nonneg_left hpE this
        _ ≤ w * E := mul_le_mul_of_nonneg_right (by linarith) hE0.le
    · rw [hB]; exact mul_ge_neg_of_le hp hsign
  · -- slopes produced on the left are `≥ q - δ`
    obtain ⟨s₁, ψ, h1, h2, hψc, hloc, hderψ, hρ₁⟩ := exists_left_max (K := K) (C := C) hh0 hh1
      hK hC0 hφ (h.1.mono fun s hs => hsub ⟨hs.1, by linarith [hs.2]⟩)
      (fun s hs => (hP s (hIcc s ⟨hs.1, by linarith [hs.2]⟩)).2.1)
      (fun s hs => by
        have := (hP s (hIcc s ⟨hs.1, by linarith [hs.2]⟩)).2.2.1
        rwa [abs_of_nonpos (by linarith [hs.2]), neg_sub] at this)
      (fun s hs => by
        have := hφlip s ⟨hs.1, by linarith [hs.2]⟩
        rw [abs_of_nonpos (by linarith [hs.2] : s - s₀ ≤ 0), neg_sub] at this
        linarith [le_abs_self (φ s - φ s₀)])
    have hs₁h : |s₁ - s₀| < w := by rw [abs_lt]; constructor <;> linarith
    have hne : s₁ ≠ s₀ := ne_of_lt h2
    have hd₁ := (hP s₁ (by linarith)).2.2.2.1
    have hp : -δ ≤ deriv ψ s₁ - q := by
      have := (abs_lt.1 hd₁).1; linarith
    have hρ₁' : ρ s₀ - C * |s₁ - s₀| - w ^ 2 ≤ ρ s₁ := by
      have := hφlip s₁ ⟨by linarith, by linarith⟩
      have := neg_abs_le (φ s₁ - φ s₀); linarith
    have hpos₁ : 0 < ρ s₁ := by
      have := hCw s₁ hs₁h
      linarith
    have htest := h.test hψc (hsub ⟨by linarith, by linarith⟩) hloc hpos₁
    refine halg s₁ (deriv ψ s₁) hs₁h hne ?_ ?_ hρ₁' (hlimR s₁ hs₁h hne) htest
    · have hpE : -E ≤ deriv ψ s₁ := by
        have := neg_abs_le q; rw [hE]; linarith
      have : 0 ≤ s₀ - s₁ := by linarith
      have h3 : (s₀ - s₁) * (-E) ≤ (s₀ - s₁) * deriv ψ s₁ := mul_le_mul_of_nonneg_left hpE this
      have h4 : (s₀ - s₁) * E ≤ w * E := mul_le_mul_of_nonneg_right (by linarith) hE0.le
      nlinarith
    · rw [hB]
      have := mul_ge_neg_of_le (δ := δ) (a := -(deriv ψ s₁ - q))
        (b := -(2 * d * q - s₀)) (by linarith) (by linarith)
      rw [abs_neg] at this
      linarith [neg_mul_neg (deriv ψ s₁ - q) (2 * d * q - s₀)]

/-- **One-point values of `R` are irrelevant**: a sub-solution for `R`
is a sub-solution for every `R'` that is locally bounded and equal to `R` on a punctured
neighbourhood of every point of `Ω`. -/
theorem IsSpeedSub.congr_punctured {R' : ℝ → ℝ} (h : IsSpeedSub d R Ω ρ) (hd : 0 < d)
    (hΩ : IsOpen Ω) (hR : LocBdd R Ω) (hR' : LocBdd R' Ω)
    (heq : ∀ s₀ ∈ Ω, ∀ᶠ s in 𝓝[≠] s₀, R s = R' s) : IsSpeedSub d R' Ω ρ := by
  refine ⟨h.1, fun φ hφ s₀ hs₀ hstrict hpos => ?_⟩
  have hmax : ∀ᶠ s in 𝓝 s₀, ρ s - φ s ≤ ρ s₀ - φ s₀ := by
    obtain ⟨δ, hδ, hδ'⟩ := hstrict
    filter_upwards [hΩ.mem_nhds hs₀, Metric.ball_mem_nhds s₀ hδ] with s hsΩ hsb
    rcases eq_or_ne s s₀ with rfl | hne
    · exact le_rfl
    · rw [Metric.mem_ball, Real.dist_eq] at hsb
      exact (hδ' s hsΩ hsb hne).le
  have key := h.test_punctured hd hΩ hR hφ hs₀ hmax hpos
  obtain ⟨M, hM⟩ := hR' s₀ hs₀
  have hle : liminf R' (𝓝 s₀) ≤ liminf R (𝓝[≠] s₀) := by
    rw [liminf_congr (heq s₀ hs₀)]
    have hMp : ∀ᶠ s in 𝓝[≠] s₀, |R' s| ≤ M := nhdsWithin_le_nhds hM
    exact liminf_le_liminf_of_le nhdsWithin_le_nhds
      (isBoundedUnder_of_eventually_ge (hM.mono fun _ hs => neg_le_of_abs_le hs))
      (isCoboundedUnder_ge_of_eventually_le _ (hMp.mono fun _ hs => (le_abs_self _).trans hs))
  linarith

end LiuLiuLam.Internal
