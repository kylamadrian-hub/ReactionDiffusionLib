/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ValueBasic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Dynamic programming for the variational solution (1.4)

The two halves of the dynamic programming principle for
`V(t, x) = inf {∫₀ᵗ L(I(s), γ(s), γ̇(s)) ds + g(γ(0))}`, for `0 ≤ s ≤ t`:

* `variationalSolution_le_glue`: an admissible curve on `[0, s]` followed by an absolutely
  continuous curve `η` on `[s, t]` is admissible on `[0, t]`, so that
  `V(t, η(t)) ≤ ∫₀ˢ L(I, γ, γ̇) + g(γ(0)) + ∫ₛᵗ L(I, η, η̇)`;
* `variationalSolution_le_add_of_eq`: hence `V(t, η(t)) ≤ V(s, η(s)) + ∫ₛᵗ L(I, η, η̇)` where the
  values are finite;
* `variationalSolution_restrict_le`: the restriction to `[0, s]` of a curve admissible on
  `[0, t]` is admissible, so that `V(s, γ(s)) + ∫ₛᵗ L(I, γ, γ̇) ≤ ∫₀ᵗ L(I, γ, γ̇) + g(γ(0))`.

No assumption on `L`, `I`, `g` is needed.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {L : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {g : 𝔼 → ℝ} {s t : ℝ} {γ η : ℝ → 𝔼}

/-- The curve equal to `γ` on `(−∞, s]` and to `η` on `(s, ∞)`. -/
@[expose] noncomputable def glue (s : ℝ) (γ η : ℝ → 𝔼) (r : ℝ) : 𝔼 := if r ≤ s then γ r else η r

theorem glue_of_le {r : ℝ} (h : r ≤ s) : glue s γ η r = γ r := by simp [glue, h]

theorem glue_of_lt {r : ℝ} (h : s < r) : glue s γ η r = η r := by simp [glue, not_le.mpr h]

theorem deriv_glue_of_lt {r : ℝ} (h : r < s) : deriv (glue s γ η) r = deriv γ r :=
  Filter.EventuallyEq.deriv_eq (by
    filter_upwards [Iio_mem_nhds h] with q hq
    exact glue_of_le (le_of_lt hq))

theorem deriv_glue_of_gt {r : ℝ} (h : s < r) : deriv (glue s γ η) r = deriv η r :=
  Filter.EventuallyEq.deriv_eq (by
    filter_upwards [Ioi_mem_nhds h] with q hq
    exact glue_of_lt hq)

/-- Gluing two absolutely continuous curves that agree at the junction. -/
theorem absolutelyContinuousOnInterval_glue (hs : 0 ≤ s) (hst : s ≤ t)
    (hγ : AbsolutelyContinuousOnInterval γ 0 s) (hη : AbsolutelyContinuousOnInterval η s t)
    (hjoin : γ s = η s) : AbsolutelyContinuousOnInterval (glue s γ η) 0 t :=
  AbsolutelyContinuousOnInterval.trans (c := s)
    (hγ.congr fun r hr ↦ by
      rw [uIcc_of_le hs] at hr
      exact (glue_of_le hr.2).symm)
    (hη.congr fun r hr ↦ by
      rw [uIcc_of_le hst] at hr
      rcases hr.1.eq_or_lt with rfl | h
      · rw [glue_of_le le_rfl, hjoin]
      · exact (glue_of_lt h).symm)

/-- **Dynamic programming, first half (curve form).** -/
theorem variationalSolution_le_glue (hs : 0 ≤ s) (hst : s ≤ t)
    (hγ : AbsolutelyContinuousOnInterval γ 0 s)
    (hγint : IntervalIntegrable (fun r ↦ L (I r) (γ r) (deriv γ r)) volume 0 s)
    (hη : AbsolutelyContinuousOnInterval η s t)
    (hηint : IntervalIntegrable (fun r ↦ L (I r) (η r) (deriv η r)) volume s t)
    (hjoin : γ s = η s) :
    variationalSolution L I g t (η t) ≤
      (((∫ r in (0 : ℝ)..s, L (I r) (γ r) (deriv γ r)) + g (γ 0) +
        ∫ r in s..t, L (I r) (η r) (deriv η r) : ℝ) : EReal) := by
  have e1 : EqOn (fun r ↦ L (I r) (γ r) (deriv γ r))
      (fun r ↦ L (I r) (glue s γ η r) (deriv (glue s γ η) r)) (uIoo 0 s) := fun r hr ↦ by
    rw [uIoo_of_le hs] at hr
    simp only [glue_of_le hr.2.le, deriv_glue_of_lt hr.2]
  have e2 : EqOn (fun r ↦ L (I r) (η r) (deriv η r))
      (fun r ↦ L (I r) (glue s γ η r) (deriv (glue s γ η) r)) (uIoo s t) := fun r hr ↦ by
    rw [uIoo_of_le hst] at hr
    simp only [glue_of_lt hr.1, deriv_glue_of_gt hr.1]
  have hint1 := hγint.congr_uIoo e1
  have hint2 := hηint.congr_uIoo e2
  have hend : glue s γ η t = η t := by
    rcases hst.eq_or_lt with rfl | h
    · rw [glue_of_le le_rfl, hjoin]
    · exact glue_of_lt h
  have h := variationalSolution_le (L := L) (I := I) (g := g)
    (absolutelyContinuousOnInterval_glue hs hst hγ hη hjoin) hend (hint1.trans hint2)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    ← intervalIntegral.integral_congr_uIoo e1, ← intervalIntegral.integral_congr_uIoo e2,
    glue_of_le hs] at h
  refine h.trans_eq ?_
  congr 1
  ring

/-- **Dynamic programming, first half**: `V(t, η(t)) ≤ V(s, η(s)) + ∫ₛᵗ L(I, η, η̇)`, where both
values are finite. -/
theorem variationalSolution_le_add_of_eq (hs : 0 ≤ s) (hst : s ≤ t)
    (hη : AbsolutelyContinuousOnInterval η s t)
    (hηint : IntervalIntegrable (fun r ↦ L (I r) (η r) (deriv η r)) volume s t) {a b : ℝ}
    (ha : variationalSolution L I g t (η t) = (a : EReal))
    (hb : variationalSolution L I g s (η s) = (b : EReal)) :
    a ≤ b + ∫ r in s..t, L (I r) (η r) (deriv η r) := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : variationalSolution L I g s (η s) <
      ((a - ∫ r in s..t, L (I r) (η r) (deriv η r) : ℝ) : EReal) := by
    rw [hb, EReal.coe_lt_coe_iff]
    linarith
  simp only [variationalSolution, iInf_lt_iff] at h1
  obtain ⟨γ, hγ, hlt'⟩ := h1
  rw [EReal.coe_lt_coe_iff] at hlt'
  have h2 := variationalSolution_le_glue (L := L) (I := I) (g := g) hs hst hγ.1 hγ.2.2 hη hηint
    hγ.2.1
  rw [ha, EReal.coe_le_coe_iff] at h2
  linarith

/-- **Dynamic programming, second half (curve form)**: along a curve admissible on `[0, t]`,
`V(s, γ(s)) ≤ ∫₀ˢ L(I, γ, γ̇) + g(γ(0))` for `0 ≤ s ≤ t`. -/
theorem variationalSolution_restrict_le (hs : 0 ≤ s) (hst : s ≤ t)
    (hγ : AbsolutelyContinuousOnInterval γ 0 t)
    (hγint : IntervalIntegrable (fun r ↦ L (I r) (γ r) (deriv γ r)) volume 0 t) :
    variationalSolution L I g s (γ s) ≤
      (((∫ r in (0 : ℝ)..s, L (I r) (γ r) (deriv γ r)) + g (γ 0) : ℝ) : EReal) :=
  variationalSolution_le
    (hγ.mono (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le (hs.trans hst)]; exact ⟨hs, hst⟩)))
    rfl
    (hγint.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le (hs.trans hst)]; exact ⟨hs, hst⟩)))

/-- **Dynamic programming, second half**: `b + ∫ₛᵗ L(I, γ, γ̇) ≤ ∫₀ᵗ L(I, γ, γ̇) + g(γ(0))` for
`b = V(s, γ(s))` finite. -/
theorem add_le_action_of_eq (hs : 0 ≤ s) (hst : s ≤ t)
    (hγ : AbsolutelyContinuousOnInterval γ 0 t)
    (hγint : IntervalIntegrable (fun r ↦ L (I r) (γ r) (deriv γ r)) volume 0 t) {b : ℝ}
    (hb : variationalSolution L I g s (γ s) = (b : EReal)) :
    b + ∫ r in s..t, L (I r) (γ r) (deriv γ r) ≤
      (∫ r in (0 : ℝ)..t, L (I r) (γ r) (deriv γ r)) + g (γ 0) := by
  have hmem : s ∈ uIcc 0 t := by rw [uIcc_of_le (hs.trans hst)]; exact ⟨hs, hst⟩
  have h1 := variationalSolution_restrict_le (L := L) (I := I) (g := g) hs hst hγ hγint
  rw [hb, EReal.coe_le_coe_iff] at h1
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hγint.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem))
    (hγint.mono_set (uIcc_subset_uIcc hmem right_mem_uIcc))
  linarith

end CalvezLam.Internal
