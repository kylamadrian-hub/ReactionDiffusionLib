/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.DuhamelComPrinFromZero
public import ReactionDiffusionLib.Foundations.SharedDefs.ShiftSolutionDuhamel

/-!
# Comparison, uniqueness and bounds for `IsShiftSolution`

For a solution `n` of `n_t − n_xx = n(g(x − s(t)) − n)` in the class `IsShiftSolution`
(measurable, nonnegative, bounded, Duhamel formula), with `g` bounded measurable and `s` measurable:

* `shiftSolution_duhamel_data`: the cut-off solution `posTime.indicator n` and reaction
  `shiftF g s n` are measurable, bounded, and satisfy the Duhamel formula of
  `mild_comparison_from_zero`;
* `shift_comparison`: ordered environments and data give ordered solutions;
* `shift_unique`: the solution is unique on `t > 0`;
* `shift_le_of_le`: `n ≤ m` when `n₀ ≤ m` and `g ≤ m`;
* `measurable_shiftS`: the shift `s(t) = 𝔰 t − η ln(1 + t)` is measurable.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory

/-- The region `t > 0`. -/
@[expose] def posTime : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ

/-- The reaction term `n(g(x − s(t)) − n)`, cut off to `0` for `t ≤ 0`. -/
@[expose] noncomputable def shiftF (g s : ℝ → ℝ) (n : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  posTime.indicator n q * (g (q.2 - (Ioi (0 : ℝ)).indicator s q.1) - posTime.indicator n q)

theorem mem_posTime {q : ℝ × ℝ} : q ∈ posTime ↔ 0 < q.1 := by simp [posTime]

theorem measurableSet_posTime : MeasurableSet posTime := measurableSet_Ioi.prod MeasurableSet.univ

theorem posTime_indicator_of_pos {n : ℝ × ℝ → ℝ} {t : ℝ} (ht : 0 < t) (x : ℝ) :
    posTime.indicator n (t, x) = n (t, x) :=
  Set.indicator_of_mem (mem_posTime.2 ht) _

private theorem shiftF_of_pos {g s : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {t : ℝ} (ht : 0 < t) (z : ℝ) :
    shiftF g s n (t, z) = n (t, z) * (g (z - s t) - n (t, z)) := by
  unfold shiftF
  rw [posTime_indicator_of_pos ht, Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]

/-- **The data of `mild_comparison_from_zero`** for a solution in the class `IsShiftSolution`. -/
theorem shiftSolution_duhamel_data {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {C : ℝ} (hg : Measurable g)
    (hgC : ∀ y, |g y| ≤ C) (hs : Measurable s) (hn : IsShiftSolution g s n₀ n) :
    ∃ N, 0 ≤ N ∧ Measurable (posTime.indicator n) ∧
      (∀ q, 0 ≤ posTime.indicator n q ∧ posTime.indicator n q ≤ N) ∧
      Measurable (shiftF g s n) ∧ (∀ q, |shiftF g s n q| ≤ N * (C + N)) ∧
      ∀ t x, 0 < t → posTime.indicator n (t, x) = heatConv t n₀ x + duhamelTerm
          (shiftF g s n) t x := by
  obtain ⟨hnm, hn0, ⟨M, hM⟩, hD⟩ := hn
  set N := max M 0 with hN
  have hN0 : 0 ≤ N := le_max_right _ _
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hgC 0)
  have hmb : ∀ q, 0 ≤ posTime.indicator n q ∧ posTime.indicator n q ≤ N := by
    intro q
    by_cases hq : q ∈ posTime
    · rw [Set.indicator_of_mem hq]
      have := mem_posTime.1 hq
      exact ⟨hn0 q.1 q.2 this, (hM q.1 q.2 this).trans (le_max_left _ _)⟩
    · rw [Set.indicator_of_notMem hq]; exact ⟨le_rfl, hN0⟩
  have hmm : Measurable (posTime.indicator n) := hnm.indicator measurableSet_posTime
  have hrm : Measurable ((Ioi (0 : ℝ)).indicator s) := hs.indicator measurableSet_Ioi
  refine ⟨N, hN0, hmm, hmb, ?_, fun q => ?_, fun t x ht => ?_⟩
  · unfold shiftF; fun_prop
  · have h1 := hmb q
    have h2 := abs_le.1 (hgC (q.2 - (Ioi (0 : ℝ)).indicator s q.1))
    unfold shiftF
    rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · rw [posTime_indicator_of_pos ht, hD t x ht]
    unfold heatConv duhamelTerm
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le ht.le] at hτ
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [shiftF_of_pos hτ.1]

/-- **Comparison** in the class `IsShiftSolution`: ordered environments
`g₁(x − s₁(t)) ≤ g₂(x − s₂(t))` and ordered data `n₀₁ ≤ n₀₂` give `n₁ ≤ n₂` for `t > 0`. -/
theorem shift_comparison {g₁ s₁ n₀₁ g₂ s₂ n₀₂ : ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → ℝ} {C : ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hg₁C : ∀ y, |g₁ y| ≤ C)
    (hg₂C : ∀ y, |g₂ y| ≤ C) (hs₁ : Measurable s₁) (hs₂ : Measurable s₂)
    (hn₀₁ : Measurable n₀₁) (hn₀₂ : Measurable n₀₂) (hn₀₁C : ∀ x, |n₀₁ x| ≤ C)
    (hn₀₂C : ∀ x, |n₀₂ x| ≤ C)
    (hn₁ : IsShiftSolution g₁ s₁ n₀₁ n₁) (hn₂ : IsShiftSolution g₂ s₂ n₀₂ n₂)
    (hg : ∀ t x, 0 < t → g₁ (x - s₁ t) ≤ g₂ (x - s₂ t)) (h₀ : ∀ x, n₀₁ x ≤ n₀₂ x) :
    ∀ t x, 0 < t → n₁ (t, x) ≤ n₂ (t, x) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hg₁C 0)
  obtain ⟨N₁, hN₁, hm₁m, hm₁b, hF₁m, hF₁b, hD₁⟩ := shiftSolution_duhamel_data hg₁ hg₁C hs₁ hn₁
  obtain ⟨N₂, hN₂, hm₂m, hm₂b, hF₂m, hF₂b, hD₂⟩ := shiftSolution_duhamel_data hg₂ hg₂C hs₂ hn₂
  set N := N₁ + N₂ with hN
  set B := C + N + N * (C + N) with hB
  have hB0 : 0 ≤ B := by positivity
  have hmM : ∀ (m : ℝ × ℝ → ℝ) (Nm : ℝ), Nm ≤ N → (∀ q, 0 ≤ m q ∧ m q ≤ Nm) →
      ∀ q, |m q| ≤ B := by
    intro m Nm hNm h q
    rw [abs_of_nonneg (h q).1]
    have : 0 ≤ N * (C + N) := by positivity
    linarith [(h q).2]
  have hFM : ∀ (F : ℝ × ℝ → ℝ) (Nm : ℝ), 0 ≤ Nm → Nm ≤ N → (∀ q, |F q| ≤ Nm * (C + Nm)) →
      ∀ q, |F q| ≤ B := by
    intro F Nm h0 hNm h q
    have : Nm * (C + Nm) ≤ N * (C + N) := by
      apply mul_le_mul hNm (by linarith) (by positivity) (by positivity)
    linarith [h q]
  have hCB : C ≤ B := by
    have : 0 ≤ N * (C + N) := by positivity
    linarith
  have hcmp := mild_comparison_from_zero (u₁ := posTime.indicator n₁) (u₂ := posTime.indicator n₂)
    (F₁ := shiftF g₁ s₁ n₁) (F₂ := shiftF g₂ s₂ n₂) (M := B) (L := C + 2 * N)
    (K := 2 * C + 2 * N)
    hm₁m (hmM _ N₁ (by linarith) hm₁b) hm₂m (hmM _ N₂ (by linarith) hm₂b)
    hn₀₁ (fun z => (hn₀₁C z).trans hCB) hn₀₂ (fun z => (hn₀₂C z).trans hCB)
    hF₁m (hFM _ N₁ hN₁ (by linarith) hF₁b) hF₂m (hFM _ N₂ hN₂ (by linarith) hF₂b) hD₁ hD₂ h₀
    (by positivity) (by positivity) (by
      intro τ z hτ
      rw [shiftF_of_pos hτ, shiftF_of_pos hτ, posTime_indicator_of_pos hτ,
          posTime_indicator_of_pos hτ]
      have hG := hg τ z hτ
      have hG₂ := abs_le.1 (hg₂C (z - s₂ τ))
      have a := hm₁b (τ, z)
      have b := hm₂b (τ, z)
      rw [posTime_indicator_of_pos hτ] at a b
      have hstep : n₁ (τ, z) * (g₁ (z - s₁ τ) - n₁ (τ, z)) ≤
          n₁ (τ, z) * (g₂ (z - s₂ τ) - n₁ (τ, z)) :=
        mul_le_mul_of_nonneg_left (by linarith) a.1
      rcases le_total (n₂ (τ, z)) (n₁ (τ, z)) with h12 | h12
      · rw [max_eq_left (by linarith)]
        nlinarith
      · rw [max_eq_right (by linarith)]
        nlinarith)
  intro t x ht
  have := hcmp t x ht
  rwa [posTime_indicator_of_pos ht, posTime_indicator_of_pos ht] at this

/-- **Uniqueness** in the class `IsShiftSolution`, for `g` bounded measurable and `s` measurable. -/
theorem shift_unique {g s n₀ : ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → ℝ} {C : ℝ} (hg : Measurable g)
    (hgC : ∀ y, |g y| ≤ C) (hs : Measurable s) (hn₀ : Measurable n₀) (hn₀C : ∀ x, |n₀ x| ≤ C)
    (hn₁ : IsShiftSolution g s n₀ n₁) (hn₂ : IsShiftSolution g s n₀ n₂) :
    ∀ t x, 0 < t → n₁ (t, x) = n₂ (t, x) := fun t x ht =>
  le_antisymm
    (shift_comparison hg hg hgC hgC hs hs hn₀ hn₀ hn₀C hn₀C hn₁ hn₂ (fun _ _ _ => le_rfl)
      (fun _ => le_rfl) t x ht)
    (shift_comparison hg hg hgC hgC hs hs hn₀ hn₀ hn₀C hn₀C hn₂ hn₁ (fun _ _ _ => le_rfl)
      (fun _ => le_rfl) t x ht)

/-- A constant `m` satisfies the Duhamel formula with zero source. -/
theorem const_duhamel (m : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    m = heatConv t (fun _ => m) x + duhamelTerm (fun _ => 0) t x := by
  unfold heatConv duhamelTerm
  simp only [mul_zero, integral_zero, intervalIntegral.integral_zero, add_zero]
  rw [integral_mul_const, Heat.integral_heatKernel_sub ht, one_mul]

/-- **Upper bound** for `IsShiftSolution`: `n ≤ m` for `t > 0` when `0 ≤ n₀ ≤ m` and `g ≤ m`. -/
theorem shift_le_of_le {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ} {C m : ℝ} (hg : Measurable g)
    (hgC : ∀ y, |g y| ≤ C) (hs : Measurable s) (hn₀ : Measurable n₀)
    (hn₀m : ∀ x, 0 ≤ n₀ x ∧ n₀ x ≤ m) (hgm : ∀ y, g y ≤ m)
    (hn : IsShiftSolution g s n₀ n) : ∀ t x, 0 < t → n (t, x) ≤ m := by
  have hm0 : 0 ≤ m := le_trans (hn₀m 0).1 (hn₀m 0).2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hgC 0)
  obtain ⟨N, hN, hmm, hmb, hFm, hFb, hD⟩ := shiftSolution_duhamel_data hg hgC hs hn
  set B := m + C + N + N * (C + N) with hB
  have hB0 : 0 ≤ N * (C + N) := by positivity
  have hcmp := mild_comparison_from_zero (u₁ := posTime.indicator n) (u₂ := fun _ => m)
    (F₁ := shiftF g s n) (F₂ := fun _ => 0) (u₀₁ := n₀) (u₀₂ := fun _ => m) (M := B)
    (L := N) (K := N) hmm (fun q => by rw [abs_of_nonneg (hmb q).1]; linarith [(hmb q).2])
    measurable_const (fun _ => by rw [abs_of_nonneg hm0]; linarith) hn₀
    (fun z => by rw [abs_of_nonneg (hn₀m z).1]; linarith [(hn₀m z).2]) measurable_const
    (fun _ => by rw [abs_of_nonneg hm0]; linarith) hFm (fun q => by linarith [hFb q])
    measurable_const (fun _ => by rw [abs_zero]; positivity) hD (fun t x ht => const_duhamel m ht x)
    (fun z => (hn₀m z).2) hN hN (by
      intro τ z hτ
      rw [shiftF_of_pos hτ, posTime_indicator_of_pos hτ]
      have a := hmb (τ, z)
      rw [posTime_indicator_of_pos hτ] at a
      have hg' := hgm (z - s τ)
      have h1 : n (τ, z) * (g (z - s τ) - n (τ, z)) ≤ n (τ, z) * (m - n (τ, z)) :=
        mul_le_mul_of_nonneg_left (by linarith) a.1
      rcases le_total m (n (τ, z)) with h | h
      · rw [max_eq_left (by linarith)]
        nlinarith
      · rw [max_eq_right (by linarith)]
        nlinarith)
  intro t x ht
  have := hcmp t x ht
  rwa [posTime_indicator_of_pos ht] at this

/-- The shift `s(t) = 𝔰 t − η ln(1 + t)` is measurable. -/
theorem measurable_shiftS (𝔰 η : ℝ) : Measurable (shiftS 𝔰 η) := by
  unfold shiftS; fun_prop

end ReactionDiffusionLib.Cauchy
