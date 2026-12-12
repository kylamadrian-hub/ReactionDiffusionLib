/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.MovingFrameTimeLipStep

/-!
# Mild solutions are Lipschitz in time in the moving frame

`movingTimeIncr s n h t x = n(t + h, x + s(t + h) − s(t)) − n(t, x)` is the time increment of `n` in
the frame moving with the shift. Main result, `mild_movingFrame_timeLip`: for a mild solution, if
`|s'| ≤ S` and `s'` is `L`-Lipschitz on `(0, B]`, then for `h > 0`, `t > 0`, `t + h ≤ B`,
`|movingTimeIncr s n h t x| ≤ 16 (193 + 2S + L) (1 + 1/t) h`.

Proof: iterate `mild_movingFrame_timeLip_step`. For small times (`tl_small_time`) the step is taken
from `t/2` to `t`, and the quantity `sup t |movingTimeIncr|` absorbs its own contribution; for
larger times (`tl_large_time`) the step has length `1/8`.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory

/-- The time increment in the moving frame. -/
@[expose] noncomputable def movingTimeIncr (s : ℝ → ℝ) (n : ℝ × ℝ → ℝ) (h t x : ℝ) : ℝ :=
  n (t + h, x + (s (t + h) - s t)) - n (t, x)

private lemma tlD_abs_le_one {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ}
    (hn : IsMildSolution g s n₀ n) {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) (x : ℝ) : |movingTimeIncr s n h t x| ≤ 1 := by
  have a0 := hn.nonneg (t + h) (x + (s (t + h) - s t)) (by linarith)
  have a1 := hn.le_one (t + h) (x + (s (t + h) - s t)) (by linarith)
  have b0 := hn.nonneg t x ht
  have b1 := hn.le_one t x ht
  unfold movingTimeIncr
  rw [abs_le]; constructor <;> linarith

/-- **Small times**: `t |movingTimeIncr(t, x)| ≤ 2 (193 + 2S + L) h` for `0 < t ≤ 1/4`. -/
private theorem tl_small_time {g s s' n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hsd : ∀ t, 0 < t → HasDerivAt s (s' t) t)
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1) (hn : IsMildSolution g s n₀ n)
    {B S L : ℝ} (hL0 : 0 ≤ L) (hS : ∀ t ∈ Ioc 0 B, |s' t| ≤ S)
    (hL : ∀ t ∈ Ioc 0 B, ∀ t' ∈ Ioc 0 B, |s' t - s' t'| ≤ L * |t - t'|)
    {h : ℝ} (hh : 0 < h) :
    ∀ t x, 0 < t → t ≤ 1 / 4 → t + h ≤ B →
      t * |movingTimeIncr s n h t x| ≤ 2 * (193 + 2 * S + L) * h := by
  set A : Set ℝ :=
      {w | ∃ t x, 0 < t ∧ t ≤ 1 / 4 ∧ t + h ≤ B ∧ w = t * |movingTimeIncr s n h t x|} with hA
  have hbdd : BddAbove A := ⟨1, by
    rintro w ⟨t, x, ht, ht4, -, rfl⟩
    nlinarith [tlD_abs_le_one hn hh ht x, abs_nonneg (movingTimeIncr s n h t x)]⟩
  set W : ℝ := sSup A with hW
  have hWmem : ∀ t x, 0 < t → t ≤ 1 / 4 → t + h ≤ B → t * |movingTimeIncr s n h t x| ≤ W :=
    fun t x ht ht4 htB => le_csSup hbdd ⟨t, x, ht, ht4, htB, rfl⟩
  have hkey : ∀ t x, 0 < t → t ≤ 1 / 4 → t + h ≤ B →
      t * |movingTimeIncr s n h t x| ≤ (193 + 2 * S + L) * h + W / 2 := by
    intro t x ht ht4 htB
    have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS B ⟨by linarith, le_rfl⟩)
    have hW0 : 0 ≤ W := (mul_nonneg ht.le (abs_nonneg _)).trans (hWmem t x ht ht4 htB)
    have hstep :=
        mild_movingFrame_timeLip_step hg hg01 hs hsd hn₀ hn₀01 hn hL0 hS hL
        (t₁ := t / 2) (T := t / 2)
      (h := h) (by positivity) (by positivity) hh (by linarith) (e := fun _ => 2 * W / t)
      intervalIntegrable_const (by
        intro σ hσ ζ
        have hτ : 0 < t / 2 + σ := by linarith [hσ.1]
        have hm := hWmem (t / 2 + σ) ζ hτ (by linarith [hσ.2]) (by linarith [hσ.2])
        have hnn := mul_nonneg hσ.1.le (abs_nonneg (movingTimeIncr s n h (t / 2 + σ) ζ))
        change |movingTimeIncr s n h (t / 2 + σ) ζ| ≤ 2 * W / t
        rw [le_div_iff₀ ht]
        nlinarith) x
    rw [show t / 2 + t / 2 = t by ring, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      show t / 2 * (2 * W / t) = W by field_simp] at hstep
    have hstep' : |movingTimeIncr s n h t x| ≤
        (96 / (t / 2) + 2 * S / Real.sqrt (t / 2) + 1 + 2 * L * (t / 2) * Real.sqrt (t / 2)) * h +
          2 * W := hstep
    set r : ℝ := Real.sqrt (t / 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hrr : r * r = t / 2 := Real.mul_self_sqrt (by positivity)
    have hr2 : r ≤ 1 / 2 := by
      rw [hr, Real.sqrt_le_left (by norm_num)]; linarith
    have e1 : t * (96 / (t / 2)) = 192 := by field_simp; norm_num
    have e2 : t * (2 * S / r) = 4 * S * r := by
      have : t = 2 * (r * r) := by linarith
      rw [this]; field_simp; ring
    have e3 : t * (2 * L * (t / 2) * r) ≤ L := by
      have h1 : t * t ≤ 1 := by nlinarith
      have h2 : t * t * r ≤ 1 * 1 := mul_le_mul h1 (by linarith) hr0.le (by norm_num)
      have : t * (2 * L * (t / 2) * r) = L * (t * t * r) := by ring
      rw [this]; nlinarith
    have e4 : 4 * S * r ≤ 2 * S := by nlinarith
    have hA' : t * (96 / (t / 2) + 2 * S / r + 1 + 2 * L * (t / 2) * r) ≤ 193 + 2 * S + L := by
      have : t * (96 / (t / 2) + 2 * S / r + 1 + 2 * L * (t / 2) * r) =
          t * (96 / (t / 2)) + t * (2 * S / r) + t + t * (2 * L * (t / 2) * r) := by ring
      rw [this, e1, e2]; linarith
    calc t * |movingTimeIncr s n h t x|
        ≤ t * ((96 / (t / 2) + 2 * S / r + 1 + 2 * L * (t / 2) * r) * h + 2 * W) :=
          mul_le_mul_of_nonneg_left hstep' ht.le
      _ = t * (96 / (t / 2) + 2 * S / r + 1 + 2 * L * (t / 2) * r) * h + t * (2 * W) := by ring
      _ ≤ (193 + 2 * S + L) * h + W / 2 := by
          refine add_le_add (mul_le_mul_of_nonneg_right hA' hh.le) ?_
          nlinarith
  intro t x ht ht4 htB
  have hne : A.Nonempty := ⟨_, t, x, ht, ht4, htB, rfl⟩
  have hWle : W ≤ (193 + 2 * S + L) * h + W / 2 := by
    refine csSup_le hne ?_
    rintro w ⟨t', x', ht', ht4', htB', rfl⟩
    exact hkey t' x' ht' ht4' htB'
  have := hWmem t x ht ht4 htB
  linarith

/-- **Larger times**: `|movingTimeIncr(t, x)| ≤ 16 (193 + 2S + L) h` for `t ≥ 1/8`. -/
private theorem tl_large_time {g s s' n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hsd : ∀ t, 0 < t → HasDerivAt s (s' t) t)
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1) (hn : IsMildSolution g s n₀ n)
    {B S L : ℝ} (hL0 : 0 ≤ L) (hS : ∀ t ∈ Ioc 0 B, |s' t| ≤ S)
    (hL : ∀ t ∈ Ioc 0 B, ∀ t' ∈ Ioc 0 B, |s' t - s' t'| ≤ L * |t - t'|)
    {h : ℝ} (hh : 0 < h) :
    ∀ t x, 1 / 8 ≤ t → t + h ≤ B → |movingTimeIncr s n h t x| ≤ 16 * (193 + 2 * S + L) * h := by
  set K : ℝ := 193 + 2 * S + L with hK
  set A : Set ℝ := {w | ∃ t x, 1 / 8 ≤ t ∧ t + h ≤ B ∧ w = |movingTimeIncr s n h t x|} with hA
  have hbdd : BddAbove A := ⟨1, by
    rintro w ⟨t, x, ht, -, rfl⟩
    exact tlD_abs_le_one hn hh (by linarith) x⟩
  set M : ℝ := sSup A with hM
  have hMmem : ∀ t x, 1 / 8 ≤ t → t + h ≤ B → |movingTimeIncr s n h t x| ≤ M :=
    fun t x ht htB => le_csSup hbdd ⟨t, x, ht, htB, rfl⟩
  have hsmall := tl_small_time hg hg01 hs hsd hn₀ hn₀01 hn hL0 hS hL hh
  have hkey : ∀ t x, 1 / 8 ≤ t → t + h ≤ B →
      |movingTimeIncr s n h t x| ≤ max (16 * K * h) (12 * K * h + M / 4) := by
    intro t x ht htB
    have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS B ⟨by linarith, le_rfl⟩)
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    rcases le_or_gt t (1 / 4) with ht4 | ht4
    · refine le_max_of_le_left ?_
      have h1 := hsmall t x (by linarith) ht4 htB
      have h2 : (1 / 8 : ℝ) * |movingTimeIncr s n h t x| ≤ t * |movingTimeIncr s n h t x| :=
        mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      rw [← hK] at h1
      linarith
    · refine le_max_of_le_right ?_
      have hstep :=
          mild_movingFrame_timeLip_step hg hg01 hs hsd hn₀ hn₀01 hn hL0 hS hL (t₁ := t - 1 / 8)
        (T := 1 / 8) (h := h) (by linarith) (by norm_num) hh (by linarith) (e := fun _ => M)
        intervalIntegrable_const (by
          intro σ hσ ζ
          exact hMmem (t - 1 / 8 + σ) ζ (by linarith [hσ.1]) (by linarith [hσ.2])) x
      rw [show t - 1 / 8 + 1 / 8 = t by ring, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero] at hstep
      have hstep' : |movingTimeIncr s n h t x| ≤
          (96 / (1 / 8) + 2 * S / Real.sqrt (1 / 8) + 1 + 2 * L * (1 / 8) * Real.sqrt (1 / 8)) * h +
            2 * (1 / 8 * M) := hstep
      set r : ℝ := Real.sqrt (1 / 8) with hr
      have hr0 : 0 < r := Real.sqrt_pos.2 (by norm_num)
      have hr2 : r ≤ 1 / 2 := by
        rw [hr, Real.sqrt_le_left (by norm_num)]; norm_num
      have hr3 : 1 / 3 ≤ r := by
        rw [hr]; exact Real.le_sqrt_of_sq_le (by norm_num)
      have e2 : 2 * S / r ≤ 6 * S := by
        rw [div_le_iff₀ hr0]; nlinarith
      have e3 : 2 * L * (1 / 8) * r ≤ L := by nlinarith
      have hA' : 96 / (1 / 8) + 2 * S / r + 1 + 2 * L * (1 / 8) * r ≤ 12 * K := by
        rw [hK]; norm_num; linarith
      calc |movingTimeIncr s n h t x|
          ≤ (96 / (1 / 8) + 2 * S / r + 1 + 2 * L * (1 / 8) * r) * h + 2 * (1 / 8 * M) := hstep'
        _ ≤ 12 * K * h + M / 4 := by
            have := mul_le_mul_of_nonneg_right hA' hh.le
            linarith
  intro t x ht htB
  have hne : A.Nonempty := ⟨_, t, x, ht, htB, rfl⟩
  have hMle : M ≤ max (16 * K * h) (12 * K * h + M / 4) := by
    refine csSup_le hne ?_
    rintro w ⟨t', x', ht', htB', rfl⟩
    exact hkey t' x' ht' htB'
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS B ⟨by linarith, le_rfl⟩)
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hM16 : M ≤ 16 * K * h := by
    rcases le_max_iff.1 hMle with h1 | h1
    · exact h1
    · have : 0 ≤ K * h := mul_nonneg hK0 hh.le
      linarith
  exact (hMmem t x ht htB).trans hM16

/-- **Mild solutions are Lipschitz in time in the moving frame.** -/
theorem mild_movingFrame_timeLip {g s s' n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (hs : ContinuousOn s (Ioi 0))
    (hsd : ∀ t, 0 < t → HasDerivAt s (s' t) t)
    (hn₀ : Measurable n₀) (hn₀01 : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ 1) (hn : IsMildSolution g s n₀ n)
    {B S L : ℝ} (hL0 : 0 ≤ L) (hS : ∀ t ∈ Ioc 0 B, |s' t| ≤ S)
    (hL : ∀ t ∈ Ioc 0 B, ∀ t' ∈ Ioc 0 B, |s' t - s' t'| ≤ L * |t - t'|)
    {h : ℝ} (hh : 0 < h) (t x : ℝ) (ht : 0 < t) (htB : t + h ≤ B) :
    |movingTimeIncr s n h t x| ≤ 16 * (193 + 2 * S + L) * (1 + 1 / t) * h := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS B ⟨by linarith, le_rfl⟩)
  have hK0 : 0 ≤ 193 + 2 * S + L := by positivity
  have hKh : 0 ≤ (193 + 2 * S + L) * h := mul_nonneg hK0 hh.le
  rcases le_or_gt (1 / 8) t with h8 | h8
  · have h1 := tl_large_time hg hg01 hs hsd hn₀ hn₀01 hn hL0 hS hL hh t x h8 htB
    have h2 : 0 ≤ 1 / t := by positivity
    calc |movingTimeIncr s n h t x| ≤ 16 * ((193 + 2 * S + L) * h) * 1 := by linarith
      _ ≤ 16 * ((193 + 2 * S + L) * h) * (1 + 1 / t) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 16 * (193 + 2 * S + L) * (1 + 1 / t) * h := by ring
  · have h1 := tl_small_time hg hg01 hs hsd hn₀ hn₀01 hn hL0 hS hL hh t x ht (by linarith) htB
    have h2 : |movingTimeIncr s n h t x| ≤ 2 * (193 + 2 * S + L) * h / t := by
      rw [le_div_iff₀ ht]; linarith
    calc |movingTimeIncr s n h t x| ≤ 2 * (193 + 2 * S + L) * h / t := h2
      _ = 2 * ((193 + 2 * S + L) * h) * (1 / t) := by ring
      _ ≤ 16 * ((193 + 2 * S + L) * h) * (1 + 1 / t) := by
          have h3 : 0 ≤ 1 / t := by positivity
          nlinarith
      _ = 16 * (193 + 2 * S + L) * (1 + 1 / t) * h := by ring

end ReactionDiffusionLib.Cauchy
