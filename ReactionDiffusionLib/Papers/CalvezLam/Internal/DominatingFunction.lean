/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A `C¹` function vanishing near a point and dominating a locally bounded function far away

The test functions of the time-measurable viscosity inequalities (Lions–Perthame (9);
Calvez–Lam (arXiv:1809.05317v1), Definition 13) are functions `φ ∈ C¹(ℝᵈ)` of the space
variable for which the extremum of `u(t, ·) − φ` is attained in a fixed ball. To localise such a
test function near a point `x₀` one adds a `C¹` function `χ ≥ 0` with `χ = 0` on `B̄(x₀, δ)` and
`χ ≥ B` outside `B(x₀, 2δ)`, where `B` is a given locally bounded function
(`exists_contDiff_dominating`). The construction is radial, `χ(y) = θ(|y − x₀|²)`, with `θ` a
twice iterated primitive of a monotone step function (`exists_contDiff_dominating_real`).
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology

/-- If `f ≥ 0` on `[0, c]` and `f ≥ k` on `[a, b] ⊆ [0, c]`, then `∫₀ᶜ f ≥ (b − a) k`. -/
theorem mul_le_integral_of_le {f : ℝ → ℝ} {a b c k : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ∀ x y, IntervalIntegrable f volume x y) (h0 : ∀ r ∈ Icc 0 c, 0 ≤ f r)
    (hk : ∀ r ∈ Icc a b, k ≤ f r) : (b - a) * k ≤ ∫ r in (0 : ℝ)..c, f r := by
  have h1 : 0 ≤ ∫ r in (0 : ℝ)..a, f r := intervalIntegral.integral_nonneg ha fun r hr ↦
    h0 r ⟨hr.1, hr.2.trans (hab.trans hbc)⟩
  have h2 : 0 ≤ ∫ r in b..c, f r := intervalIntegral.integral_nonneg hbc fun r hr ↦
    h0 r ⟨(ha.trans hab).trans hr.1, hr.2⟩
  have h3 : ∫ _ in a..b, k ≤ ∫ r in a..b, f r :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const (hf a b) hk
  rw [intervalIntegral.integral_const, smul_eq_mul] at h3
  have h4 := intervalIntegral.integral_add_adjacent_intervals (hf 0 a) (hf a b)
  have h5 := intervalIntegral.integral_add_adjacent_intervals (hf 0 b) (hf b c)
  linarith

/-- For a nondecreasing sequence `N ≥ 0` there is `θ ∈ C¹(ℝ)`, `θ ≥ 0`, with `θ = 0` on
`(−∞, δ]` and `θ(s) ≥ N(⌈s⌉)` for `s ≥ 4δ`. -/
theorem exists_contDiff_dominating_real {δ : ℝ} (hδ : 0 < δ) {N : ℕ → ℝ} (hN : Monotone N)
    (hN0 : ∀ k, 0 ≤ N k) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ 1 θ ∧ (∀ s, 0 ≤ θ s) ∧ (∀ s ≤ δ, θ s = 0) ∧
      ∀ s, 4 * δ ≤ s → N ⌈s⌉₊ ≤ θ s := by
  set ν : ℝ → ℝ := fun ρ ↦ if ρ ≤ δ then 0 else N ⌈2 * ρ⌉₊ / δ ^ 2 with hν
  have hν0 : ∀ ρ, 0 ≤ ν ρ := fun ρ ↦ by
    simp only [hν]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hN0 _) (by positivity)
  have hνmono : Monotone ν := fun ρ ρ' h ↦ by
    simp only [hν]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact div_nonneg (hN0 _) (by positivity)
    · exact absurd (h.trans h2) h1
    · exact div_le_div_of_nonneg_right (hN (Nat.ceil_mono (by linarith))) (by positivity)
  have hνi : ∀ x y, IntervalIntegrable ν volume x y := fun x y ↦ hνmono.intervalIntegrable
  have hνzero : ∀ ρ ≤ δ, ν ρ = 0 := fun ρ hρ ↦ by simp [hν, hρ]
  set ν₁ : ℝ → ℝ := fun r ↦ ∫ ρ in (0 : ℝ)..r, ν ρ with hν₁
  have hν₁c : Continuous ν₁ := intervalIntegral.continuous_primitive hνi 0
  have hν₁zero : ∀ r ≤ δ, ν₁ r = 0 := fun r hr ↦ by
    have h1 : ∀ ρ ∈ uIcc 0 r, ν ρ = 0 := fun ρ hρ ↦
      hνzero ρ (hρ.2.trans (max_le hδ.le hr))
    simp only [hν₁]
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_zero]
  have hν₁0 : ∀ r, 0 ≤ ν₁ r := fun r ↦ by
    rcases le_total r 0 with hr | hr
    · rw [hν₁zero r (hr.trans hδ.le)]
    · exact intervalIntegral.integral_nonneg hr fun ρ _ ↦ hν0 ρ
  have hν₁i : ∀ x y, IntervalIntegrable ν₁ volume x y := fun x y ↦ hν₁c.intervalIntegrable x y
  set θ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, ν₁ r with hθ
  have hθd : ∀ s, HasDerivAt θ (ν₁ s) s := fun s ↦
    (hν₁c.integral_hasStrictDerivAt 0 s).hasDerivAt
  refine ⟨θ, contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hθd s).differentiableAt, ?_⟩, fun s ↦ ?_,
    fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have h1 : deriv θ = ν₁ := funext fun s ↦ (hθd s).deriv
    rw [h1]
    exact hν₁c
  · rcases le_total s 0 with hs | hs
    · have h1 : ∀ r ∈ uIcc 0 s, ν₁ r = 0 := fun r hr ↦
        hν₁zero r (hr.2.trans (max_le hδ.le (hs.trans hδ.le)))
      simp only [hθ]
      rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_zero]
    · exact intervalIntegral.integral_nonneg hs fun r _ ↦ hν₁0 r
  · have h1 : ∀ r ∈ uIcc 0 s, ν₁ r = 0 := fun r hr ↦
      hν₁zero r (hr.2.trans (max_le hδ.le hs))
    simp only [hθ]
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_zero]
  · have hs0 : 0 < s := by linarith
    have hνs : ν (s / 2) = N ⌈s⌉₊ / δ ^ 2 := by
      have h1 : ¬ s / 2 ≤ δ := by linarith
      simp only [hν, h1, ite_false]
      rw [show 2 * (s / 2) = s by ring]
    have h1 : ∀ r ∈ Icc (3 * s / 4) s, s / 4 * ν (s / 2) ≤ ν₁ r := fun r hr ↦ by
      have h2 := mul_le_integral_of_le (f := ν) (a := s / 2) (b := 3 * s / 4) (c := r)
        (k := ν (s / 2)) (by linarith) (by linarith) hr.1 hνi (fun ρ _ ↦ hν0 ρ)
        (fun ρ hρ ↦ hνmono hρ.1)
      have h3 : 3 * s / 4 - s / 2 = s / 4 := by ring
      rw [h3] at h2
      exact h2
    have h2 := mul_le_integral_of_le (f := ν₁) (a := 3 * s / 4) (b := s) (c := s)
      (k := s / 4 * ν (s / 2)) (by linarith) (by linarith) le_rfl hν₁i (fun r _ ↦ hν₁0 r) h1
    have h3 : (s - 3 * s / 4) * (s / 4 * ν (s / 2)) = s ^ 2 / (16 * δ ^ 2) * N ⌈s⌉₊ := by
      rw [hνs]
      field_simp
      ring
    rw [h3] at h2
    have h4 : 1 ≤ s ^ 2 / (16 * δ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact (le_mul_of_one_le_left (hN0 _) h4).trans h2

/-- **A `C¹` dominating function.** For a function `B` that is bounded above on every ball
centred at `x₀`, there is `χ ∈ C¹(E)`, `χ ≥ 0`, with `χ = 0` on `B̄(x₀, δ)` and `χ ≥ B` outside
`B(x₀, 2δ)`. -/
theorem exists_contDiff_dominating {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₀ : E) {δ : ℝ} (hδ : 0 < δ) {B : E → ℝ}
    (hB : ∀ r : ℝ, ∃ M : ℝ, ∀ y, ‖y - x₀‖ ≤ r → B y ≤ M) :
    ∃ χ : E → ℝ, ContDiff ℝ 1 χ ∧ (∀ y, 0 ≤ χ y) ∧ (∀ y, ‖y - x₀‖ ≤ δ → χ y = 0) ∧
      ∀ y, 2 * δ ≤ ‖y - x₀‖ → B y ≤ χ y := by
  choose M hM using fun k : ℕ ↦ hB (Real.sqrt k)
  set N : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), |M j| with hN
  have hNmono : Monotone N := fun i j hij ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ abs_nonneg _
  have hN0 : ∀ k, 0 ≤ N k := fun k ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMN : ∀ k, M k ≤ N k := fun k ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j ↦ |M j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  obtain ⟨θ, hθ, hθ0, hθz, hθN⟩ := exists_contDiff_dominating_real (δ := δ ^ 2) (by positivity)
    hNmono hN0
  refine ⟨fun y ↦ θ (‖y - x₀‖ ^ 2), hθ.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ),
    fun y ↦ hθ0 _, fun y hy ↦ hθz _ (pow_le_pow_left₀ (norm_nonneg _) hy 2), fun y hy ↦ ?_⟩
  have h1 : 4 * δ ^ 2 ≤ ‖y - x₀‖ ^ 2 := by nlinarith [norm_nonneg (y - x₀)]
  have h2 : ‖y - x₀‖ ≤ Real.sqrt (⌈‖y - x₀‖ ^ 2⌉₊ : ℝ) :=
    Real.le_sqrt_of_sq_le (Nat.le_ceil _)
  exact ((hM _ y h2).trans (hMN _)).trans (hθN _ h1)

end CalvezLam.Internal
