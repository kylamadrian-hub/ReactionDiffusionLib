/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.DPP
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Time shift of the variational solution (1.4)

Calvez–Lam (arXiv:1809.05317v1), proof of Theorem 1 (p. 12): "By Lemma 7, `x ↦ Vⱼ(t₀, x)` is
coercive, and the other conditions in (G) are clearly satisfied. Thus we may re-label the initial
time to be `t₀`."

* `variationalSolution_le_add_integral`: the first half of the dynamic programming principle
  when only the value at the earlier time is known to be finite;
* `variationalSolution_add_eq`: if `V(t₀, ·)` is the real-valued function `g'`, then
  `V(t₀ + s, x)` is the variational solution at `(s, x)` for the shifted function `I(t₀ + ·)` and
  the initial datum `g'`;
* `boundedVariationOn_shift`: `I(t₀ + ·)` has bounded variation on `(0, T − t₀)`.

No assumption on `L`, `I`, `g` is needed for the first two statements.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {L : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {g g' : 𝔼 → ℝ} {s t t₀ T : ℝ} {η : ℝ → 𝔼}

/-- **Dynamic programming, first half**: `V(t, η(t)) ≤ b + ∫ₛᵗ L(I, η, η̇)` for `b = V(s, η(s))`
finite (no finiteness assumption on `V(t, η(t))`). -/
theorem variationalSolution_le_add_integral (hs : 0 ≤ s) (hst : s ≤ t)
    (hη : AbsolutelyContinuousOnInterval η s t)
    (hηint : IntervalIntegrable (fun r ↦ L (I r) (η r) (deriv η r)) volume s t) {b : ℝ}
    (hb : variationalSolution L I g s (η s) = (b : EReal)) :
    variationalSolution L I g t (η t) ≤
      ((b + ∫ r in s..t, L (I r) (η r) (deriv η r) : ℝ) : EReal) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  rw [EReal.coe_lt_coe_iff] at hc1
  have h1 : variationalSolution L I g s (η s) <
      ((c - ∫ r in s..t, L (I r) (η r) (deriv η r) : ℝ) : EReal) := by
    rw [hb, EReal.coe_lt_coe_iff]
    linarith
  simp only [variationalSolution, iInf_lt_iff] at h1
  obtain ⟨γ, hγ, hlt'⟩ := h1
  rw [EReal.coe_lt_coe_iff] at hlt'
  have h2 := variationalSolution_le_glue (L := L) (I := I) (g := g) hs hst hγ.1 hγ.2.2 hη hηint
    hγ.2.1
  refine absurd (lt_of_lt_of_le hc2 h2) (not_lt.mpr ?_)
  rw [EReal.coe_le_coe_iff]
  linarith

/-- **Time shift.** If `V(t₀, ·) = g'` is real-valued, then `V(t₀ + s, ·)` is the variational
solution at time `s` for `I(t₀ + ·)` with initial datum `g'`. -/
theorem variationalSolution_add_eq (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s)
    (h₀ : ∀ y, variationalSolution L I g t₀ y = (g' y : EReal)) (x : 𝔼) :
    variationalSolution L I g (t₀ + s) x =
      variationalSolution L (fun r ↦ I (t₀ + r)) g' s x := by
  refine le_antisymm (le_iInf₂ fun η hη ↦ ?_) (le_iInf₂ fun γ hγ ↦ ?_)
  · -- a curve for the shifted problem, translated to `[t₀, t₀ + s]`
    have hac : AbsolutelyContinuousOnInterval (fun r ↦ η (r - t₀)) t₀ (t₀ + s) := by
      have h := (TauCeti.absolutelyContinuousOnInterval_comp_mul_add_iff η 1 (-t₀) t₀ (t₀ + s)).mpr
        (by simpa using hη.1)
      refine h.congr fun r _ ↦ ?_
      ring_nf
    have hd : ∀ r, deriv (fun r ↦ η (r - t₀)) r = deriv η (r - t₀) := fun r ↦
      deriv_comp_sub_const η t₀ r
    have hint : IntervalIntegrable
        (fun r ↦ L (I r) (η (r - t₀)) (deriv (fun r ↦ η (r - t₀)) r)) volume t₀ (t₀ + s) := by
      have h := hη.2.2.comp_sub_right t₀
      simp only [add_sub_cancel, zero_add] at h
      rw [add_comm s t₀] at h
      simpa only [hd] using h
    have hval : (∫ r in t₀..(t₀ + s), L (I r) (η (r - t₀)) (deriv (fun r ↦ η (r - t₀)) r)) =
        ∫ r in (0 : ℝ)..s, L (I (t₀ + r)) (η r) (deriv η r) := by
      have h := intervalIntegral.integral_comp_sub_right (a := t₀) (b := t₀ + s)
        (fun r ↦ L (I (t₀ + r)) (η r) (deriv η r)) t₀
      simp only [add_sub_cancel, sub_self, add_sub_cancel_left] at h
      simpa only [hd] using h
    have h := variationalSolution_le_add_integral (L := L) (I := I) (g := g) (b := g' (η 0)) ht₀
      (le_add_of_nonneg_right hs) hac hint (by simpa using h₀ (η 0))
    simp only [add_sub_cancel_left, hη.2.1] at h
    refine h.trans_eq ?_
    rw [hval, add_comm]
  · -- a curve on `[0, t₀ + s]`, restricted to `[t₀, t₀ + s]` and translated
    have hle : t₀ ≤ t₀ + s := le_add_of_nonneg_right hs
    have hmem : t₀ ∈ uIcc 0 (t₀ + s) := by
      rw [uIcc_of_le (ht₀.trans hle)]
      exact ⟨ht₀, hle⟩
    have hac : AbsolutelyContinuousOnInterval (fun r ↦ γ (r + t₀)) 0 s := by
      have h := (TauCeti.absolutelyContinuousOnInterval_comp_mul_add_iff γ 1 t₀ 0 s).mpr
        (by simpa [add_comm] using hγ.1.mono (uIcc_subset_uIcc hmem right_mem_uIcc))
      refine h.congr fun r _ ↦ ?_
      ring_nf
    have hd : ∀ r, deriv (fun r ↦ γ (r + t₀)) r = deriv γ (r + t₀) := fun r ↦
      deriv_comp_add_const γ t₀ r
    have hint0 : IntervalIntegrable (fun r ↦ L (I r) (γ r) (deriv γ r)) volume t₀ (t₀ + s) :=
      hγ.2.2.mono_set (uIcc_subset_uIcc hmem right_mem_uIcc)
    have hint : IntervalIntegrable (fun r ↦ L (I (t₀ + r)) (γ (r + t₀))
        (deriv (fun r ↦ γ (r + t₀)) r)) volume 0 s := by
      have h := hint0.comp_add_right t₀
      simp only [sub_self, add_sub_cancel_left] at h
      simpa only [hd, add_comm t₀] using h
    have hval : (∫ r in (0 : ℝ)..s, L (I (t₀ + r)) (γ (r + t₀))
        (deriv (fun r ↦ γ (r + t₀)) r)) = ∫ r in t₀..(t₀ + s), L (I r) (γ r) (deriv γ r) := by
      have h := intervalIntegral.integral_comp_add_right (a := 0) (b := s)
        (fun r ↦ L (I r) (γ r) (deriv γ r)) t₀
      simp only [zero_add] at h
      rw [add_comm s t₀] at h
      simpa only [hd, add_comm t₀] using h
    have h := variationalSolution_le (L := L) (I := fun r ↦ I (t₀ + r)) (g := g') hac
      (by simpa [add_comm] using hγ.2.1) hint
    refine h.trans ?_
    rw [EReal.coe_le_coe_iff, hval, zero_add]
    have h2 := add_le_action_of_eq (L := L) (I := I) (g := g) ht₀ hle hγ.1 hγ.2.2 (h₀ (γ t₀))
    linarith

/-- The shifted function `I(t₀ + ·)` has bounded variation on `(0, T − t₀)`. -/
theorem boundedVariationOn_shift (hI : BoundedVariationOn I (Ioo 0 T)) (ht₀ : 0 ≤ t₀) :
    BoundedVariationOn (fun r ↦ I (t₀ + r)) (Ioo 0 (T - t₀)) := by
  refine ne_top_of_le_ne_top hI (eVariationOn.comp_le_of_monotoneOn I (fun r ↦ t₀ + r)
    (fun a _ b _ hab ↦ by simpa using hab) fun r hr ↦ ?_)
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

end CalvezLam.Internal
