/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.MildSolvesEquationAE
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.MovingFrameTimeLip

/-!
# Mild solutions of the Cauchy problem: source form and time regularity in the fixed frame

* `cauchy_isWholeLineMild`: a mild solution of the Cauchy problem is a whole-line mild solution
  (`IsWholeLineMild`) with the bounded measurable source `cutoffReaction g s n`.
* `cauchy_timeLipschitz`: a mild solution is Lipschitz in time in the fixed frame on `(a, B) × ℝ`,
  `a > 0` (from `mild_movingFrame_timeLip`, the Lipschitz bound in the moving frame, and the bound
  on `n_x`).
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory

/-- A mild solution of the Cauchy problem is a whole-line mild solution of `u_t − u_xx = Q` on
`(0, B)` with the bounded measurable source `Q = cutoffReaction g s n`. -/
lemma cauchy_isWholeLineMild {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0)) (hn₀ : Measurable n₀)
    (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1) (hn : IsMildSolution g s n₀ n) (B : ℝ) :
    IsWholeLineMild n (cutoffReaction g s n) 0 B 1 := by
  obtain ⟨-, -, hFm, hFM⟩ := cutoffReaction_props hg hg01 hs hn
  refine ⟨hFm, hFM, hn.continuousOn.mono (prod_mono Ioo_subset_Ioi_self Subset.rfl),
    fun t ht x => ?_, fun t₁ T x h1 h2 _ => ?_⟩
  · rw [abs_of_nonneg (hn.nonneg t x ht.1)]; exact hn.le_one t x ht.1
  · exact cauchy_duhamel_restart hg hg01 hs hn₀ hn₀01 hn h1 h2 x

/-- **A mild solution of the Cauchy problem is Lipschitz in time in the fixed frame**, on
`(a, B) × ℝ` for `a > 0`. -/
theorem cauchy_timeLipschitz {g s s' n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hsd : ∀ t, 0 < t → HasDerivAt s (s' t) t)
    (hsl : ∀ b : ℝ, ∃ L : NNReal, LipschitzOnWith L s' (Ioc 0 b))
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1) (hn : IsMildSolution g s n₀ n)
    {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ t ∈ Ioo a B, ∀ t' ∈ Ioo a B, ∀ x,
      |n (t', x) - n (t, x)| ≤ Λ * |t' - t| := by
  by_cases hB : a < B
  swap
  · exact ⟨0, le_rfl, fun t ht => absurd (ht.1.trans ht.2) hB⟩
  have hB0 : 0 < B := ha.trans hB
  obtain ⟨L, hL⟩ := hsl B
  have hL0 : (0:ℝ) ≤ L := L.coe_nonneg
  have hL' : ∀ t ∈ Ioc 0 B, ∀ t' ∈ Ioc 0 B, |s' t - s' t'| ≤ L * |t - t'| := fun t ht t' ht' => by
    have := hL.dist_le_mul t ht t' ht'
    rwa [Real.dist_eq, Real.dist_eq] at this
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = |s' B| + L * B := ⟨_, rfl⟩
  have hS : ∀ t ∈ Ioc 0 B, |s' t| ≤ S := fun t ht => by
    have h1 := hL' t ht B ⟨hB0, le_rfl⟩
    have h2 : |t - B| ≤ B := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h3 : |s' t| ≤ |s' B| + |s' t - s' B| := by
      have := abs_add_le (s' B) (s' t - s' B)
      rwa [add_sub_cancel] at this
    have h4 := mul_le_mul_of_nonneg_left h2 hL0
    rw [hSdef]; linarith
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS B ⟨hB0, le_rfl⟩)
  have hmild := cauchy_isWholeLineMild hg hg01 hs hn₀ hn₀01 hn B
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = 2 * 1 / Real.sqrt (a / 2) + 4 * 1 * Real.sqrt (a / 2) :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hPdef]; positivity
  have hxlip : ∀ t ∈ Ioo a B, ∀ x y, |n (t, x) - n (t, y)| ≤ P * |x - y| := by
    intro t ht x y
    have hd := fun z => wholeLineMild_hasDerivAt_space hmild (t := t) (T := a / 2) (by positivity)
      (by linarith [ht.1]) ht.2 z
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z => n (t, z))
      (f' := fun z => deriv (fun z => n (t, z)) z) (C := P)
      (fun z _ => (hd z).1.hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs, hPdef]; exact (hd z).2) (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs] using h
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 16 * (193 + 2 * S + L) * (1 + 1 / a) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have key : ∀ t ∈ Ioo a B, ∀ h, 0 < h → t + h < B → ∀ x,
      |n (t + h, x) - n (t, x)| ≤ (K + P * S) * h := by
    intro t ht h hh hth x
    have ht0 : 0 < t := ha.trans ht.1
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = s (t + h) - s t := ⟨_, rfl⟩
    have hδ : |δ| ≤ S * h := by
      have := shift_lipschitz_of_deriv_le hsd hS (a := t) (b := t + h) ht0 (by linarith) hth.le
      rwa [show t + h - t = h by ring, ← hδdef] at this
    have hm := mild_movingFrame_timeLip hg hg01 hs hsd hn₀ hn₀01 hn hL0 hS hL' hh t
        (x - δ) ht0 hth.le
    unfold movingTimeIncr at hm
    rw [← hδdef, sub_add_cancel] at hm
    have hx := hxlip t ht (x - δ) x
    rw [show x - δ - x = -δ by ring, abs_neg] at hx
    have h1 : 16 * (193 + 2 * S + L) * (1 + 1 / t) * h ≤ K * h := by
      have h5 : 1 / t ≤ 1 / a := one_div_le_one_div_of_le ha ht.1.le
      have hc : (0:ℝ) ≤ 16 * (193 + 2 * S + L) := by positivity
      have h6 := mul_le_mul_of_nonneg_left (show 1 + 1 / t ≤ 1 + 1 / a by linarith) hc
      rw [hKdef]
      exact mul_le_mul_of_nonneg_right h6 hh.le
    have h2 : P * |δ| ≤ P * S * h := by
      have := mul_le_mul_of_nonneg_left hδ hP0
      linarith
    have e : n (t + h, x) - n (t, x) =
        (n (t + h, x) - n (t, x - δ)) + (n (t, x - δ) - n (t, x)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  refine ⟨K + P * S, by positivity, fun t ht t' ht' x => ?_⟩
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · have h1 := key t ht (t' - t) (by linarith) (by linarith [ht'.2]) x
    rw [show t + (t' - t) = t' by ring] at h1
    rwa [abs_of_pos (by linarith : 0 < t' - t)]
  · rw [heq]; simp
  · have h1 := key t' ht' (t - t') (by linarith) (by linarith [ht.2]) x
    rw [show t' + (t - t') = t by ring] at h1
    rw [abs_sub_comm, abs_of_neg (by linarith : t' - t < 0)]
    linarith

end ReactionDiffusionLib.Cauchy
