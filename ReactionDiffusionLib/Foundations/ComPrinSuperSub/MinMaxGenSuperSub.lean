/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.GenSuperSubDefs
public import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Lemma 2(b): min of generalized supersolutions, max of generalized subsolutions

`isGenSuper_min` and `isGenSub_max`.
-/

public section

namespace ReactionDiffusionLib.Comparison

open Set

theorem isGenSuper_min {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {v₁ v₂ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (h₁ : IsGenSuper b f v₁ U) (h₂ : IsGenSuper b f v₂ U) :
    IsGenSuper b f (fun p => min (v₁ p) (v₂ p)) U := by
  refine ⟨ContinuousOn.inf h₁.1 h₂.1, fun p hp => ?_⟩
  by_cases h : v₁ p ≤ v₂ p
  · obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h₁.2 p hp
    exact ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, fun q hq => (min_le_left _ _).trans (hle q hq),
      heq.trans (min_eq_left h).symm, hop⟩
  · obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h₂.2 p hp
    exact ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, fun q hq => (min_le_right _ _).trans (hle q hq),
      heq.trans (min_eq_right (le_of_not_ge h)).symm, hop⟩

theorem isGenSub_max {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (h₁ : IsGenSub b f u₁ U) (h₂ : IsGenSub b f u₂ U) :
    IsGenSub b f (fun p => max (u₁ p) (u₂ p)) U := by
  refine ⟨ContinuousOn.sup h₁.1 h₂.1, fun p hp => ?_⟩
  by_cases h : u₂ p ≤ u₁ p
  · obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h₁.2 p hp
    exact ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, fun q hq => (hle q hq).trans (le_max_left _ _),
      heq.trans (max_eq_left h).symm, hop⟩
  · obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h₂.2 p hp
    exact ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, fun q hq => (hle q hq).trans (le_max_right _ _),
      heq.trans (max_eq_right (le_of_not_ge h)).symm, hop⟩

end ReactionDiffusionLib.Comparison

end
