/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ValueBasic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Confinement of curves of bounded action (Lemma 6, Step #1)

Calvez–Lam (arXiv:1809.05317v1), Lemma 6, Step #1 (p. 8): from (L3), "we deduce a non-optimal
`W^{1,1}` estimate `∫₀ᵗ |γ̇(s)| ds ≤ Ct + ∫₀ᵗ L(I(s), x, 0) ds + g(x) − g(γ(0))` […]
Furthermore, we deduce from `g ≥ 0` that `γ̇` belongs to `L¹(0, t)`, so that
`‖γ(s)‖_{L^∞(0,t)} ≤ C'_K` provided `(t, x) ∈ (0, T) × B(0, K)`."

The estimates are proved for every admissible curve whose action is bounded by a given constant
(in particular for near-minimisers), not only for minimisers.

## Main results

* `CalvezLam.Internal.exists_abs_integral_const_le`: `|∫₀ᵗ L(I(s), x, 0) ds| ≤ C₀ t` for
  `|x| ≤ K`
* `CalvezLam.Internal.variationalSolution_le_add_mul`: `V(t, x) ≤ g(x) + C₀ t` for `|x| ≤ K`
* `CalvezLam.Internal.exists_bound_of_action_le`: length and sup bounds for curves of bounded
  action ending in `B(0, K)`
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {L : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {g : 𝔼 → ℝ} {T : ℝ}

/-- The displacement of an absolutely continuous curve on `[a, b]` is at most the length. -/
theorem norm_sub_le_integral_norm_deriv_of_le {γ : ℝ → 𝔼} {a b : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ‖γ b - γ a‖ ≤ ∫ s in a..b, ‖deriv γ s‖ := by
  rw [← hγ.integral_deriv_eq_sub_of_finiteDimensional]
  exact intervalIntegral.norm_integral_le_integral_norm hab

/-- `|∫₀ᵗ L(I(s), x, 0) ds| ≤ C₀ t` uniformly for `t ∈ [0, T)` and `|x| ≤ K`. -/
theorem exists_abs_integral_const_le
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hI : BoundedVariationOn I (Ioo 0 T)) (K : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t ∈ Ico 0 T, ∀ x : 𝔼, ‖x‖ ≤ K →
      |∫ s in (0 : ℝ)..t, L (I s) x 0| ≤ C₀ * t := by
  obtain ⟨J, -, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  have hcomp : IsCompact (Icc (-J) J ×ˢ (Metric.closedBall (0 : 𝔼) K ×ˢ ({0} : Set 𝔼))) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod isCompact_singleton)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hL.continuousOn
  refine ⟨|C|, abs_nonneg C, fun t ht x hx ↦ ?_⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := |C|)
    (f := fun s ↦ L (I s) x 0) (fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs
      have hsI := hIJ s ⟨hs.1, hs.2.trans_lt ht.2⟩
      exact (hC (I s, x, 0) ⟨⟨hsI.1.le, hsI.2.le⟩, by simpa using hx, rfl⟩).trans
        (le_abs_self C))
  rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h

/-- `V(t, x) ≤ g(x) + C₀ t` uniformly for `t ∈ [0, T)` and `|x| ≤ K`. -/
theorem variationalSolution_le_add_mul
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hI : BoundedVariationOn I (Ioo 0 T)) (K : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ g : 𝔼 → ℝ, ∀ t ∈ Ico 0 T, ∀ x : 𝔼, ‖x‖ ≤ K →
      variationalSolution L I g t x ≤ ((g x + C₀ * t : ℝ) : EReal) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_abs_integral_const_le hL hI K
  refine ⟨C₀, hC₀, fun g t ht x hx ↦ (variationalSolution_le_const hL hI ht x).trans ?_⟩
  rw [EReal.coe_le_coe_iff]
  linarith [le_abs_self (∫ s in (0 : ℝ)..t, L (I s) x 0), h t ht x hx]

/-- **Lemma 6, Step #1.** Curves of action at most `M` ending in `B(0, K)` at a time
`t ∈ [0, T)` have length and sup norm bounded by a constant depending only on `K`, `M`. -/
theorem exists_bound_of_action_le (hL3 : SatisfiesL3 L) (hI : BoundedVariationOn I (Ioo 0 T))
    (hg : ∀ x, 0 ≤ g x) (K M : ℝ) :
    ∃ K' : ℝ, ∀ t ∈ Ico 0 T, ∀ γ : ℝ → 𝔼, AbsolutelyContinuousOnInterval γ 0 t →
      IntervalIntegrable (fun s ↦ L (I s) (γ s) (deriv γ s)) volume 0 t → ‖γ t‖ ≤ K →
      (∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + g (γ 0) ≤ M →
      (∫ s in (0 : ℝ)..t, ‖deriv γ s‖) ≤ K' ∧ ∀ r ∈ Icc 0 t, ‖γ r‖ ≤ K' := by
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  obtain ⟨CΘ, -, Θ, hΘ, hΘs, hLb⟩ := hL3 J hJ
  obtain ⟨C, hC⟩ := mul_integral_norm_deriv_sub_le_action hΘ hΘs hLb hIJ 1
  refine ⟨|K| + M + |C| * T, fun t ht γ hγ hint hK hM ↦ ?_⟩
  have h1 := hC t ht γ hγ hint
  have h2 : C * t ≤ |C| * T :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg C))
  have hlen : (∫ s in (0 : ℝ)..t, ‖deriv γ s‖) ≤ M + |C| * T := by linarith [hg (γ 0)]
  refine ⟨by linarith [abs_nonneg K], fun r hr ↦ ?_⟩
  have hmem : r ∈ uIcc 0 t := by rw [uIcc_of_le ht.1]; exact hr
  have hd : IntervalIntegrable (fun s ↦ ‖deriv γ s‖) volume 0 t :=
    hγ.intervalIntegrable_deriv_of_finiteDimensional.norm
  have h3 := norm_sub_le_integral_norm_deriv_of_le hr.2
    (hγ.mono (uIcc_subset_uIcc hmem right_mem_uIcc))
  have h4 := intervalIntegral.integral_add_adjacent_intervals
    (hd.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem))
    (hd.mono_set (uIcc_subset_uIcc hmem right_mem_uIcc))
  have h5 : 0 ≤ ∫ s in (0 : ℝ)..r, ‖deriv γ s‖ :=
    intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ norm_nonneg _
  have h6 : ‖γ r‖ ≤ ‖γ t‖ + ‖γ t - γ r‖ := by
    have := norm_sub_le (γ t) (γ t - γ r)
    simpa using this
  linarith [le_abs_self K]

end CalvezLam.Internal
