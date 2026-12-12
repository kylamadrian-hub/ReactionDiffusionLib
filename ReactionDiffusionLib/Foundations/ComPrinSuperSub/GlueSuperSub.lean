/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.GenSuperSubDefs
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Lemma 3: gluing two generalized super/subsolutions

`isGenSuper_glueMin`, `isGenSub_glueMax`: two generalized supersolutions (subsolutions) on
open sets `A₁ ∩ D`, `A₂ ∩ D` covering `D`, glued by `min` (`max`) on the overlap, form a
generalized supersolution (subsolution) on `D`, provided the strict edge conditions hold on the
frontiers of `A₁` and `A₂`.
-/

public section

namespace ReactionDiffusionLib.Comparison

open Set Filter Topology

variable {A₁ A₂ : Set (ℝ × ℝ)} {v₁ v₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-! ### Pointwise facts about `glueMin` and `glueMax` -/

lemma glueMin_le_left (hp : p ∈ A₁) : glueMin A₁ A₂ v₁ v₂ p ≤ v₁ p := by
  unfold glueMin
  by_cases h2 : p ∈ A₂
  · rw [ite_eq_left ⟨hp, h2⟩]; exact min_le_left _ _
  · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left hp]

lemma glueMin_le_right (hp : p ∈ A₂) : glueMin A₁ A₂ v₁ v₂ p ≤ v₂ p := by
  unfold glueMin
  by_cases h1 : p ∈ A₁
  · rw [ite_eq_left ⟨h1, hp⟩]; exact min_le_right _ _
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]

lemma glueMin_eq_left (hp : p ∈ A₁) (h : p ∈ A₂ → v₁ p ≤ v₂ p) :
    glueMin A₁ A₂ v₁ v₂ p = v₁ p := by
  unfold glueMin
  by_cases h2 : p ∈ A₂
  · rw [ite_eq_left ⟨hp, h2⟩]; exact min_eq_left (h h2)
  · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left hp]

lemma glueMin_eq_right (hp : p ∈ A₂) (h : p ∈ A₁ → v₂ p ≤ v₁ p) :
    glueMin A₁ A₂ v₁ v₂ p = v₂ p := by
  unfold glueMin
  by_cases h1 : p ∈ A₁
  · rw [ite_eq_left ⟨h1, hp⟩]; exact min_eq_right (h h1)
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]

lemma glueMin_eq_min (hp : p ∈ A₁ ∩ A₂) :
    glueMin A₁ A₂ v₁ v₂ p = min (v₁ p) (v₂ p) := by
  unfold glueMin; rw [ite_eq_left hp]

lemma le_glueMax_left (hp : p ∈ A₁) : v₁ p ≤ glueMax A₁ A₂ v₁ v₂ p := by
  unfold glueMax
  by_cases h2 : p ∈ A₂
  · rw [ite_eq_left ⟨hp, h2⟩]; exact le_max_left _ _
  · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left hp]

lemma le_glueMax_right (hp : p ∈ A₂) : v₂ p ≤ glueMax A₁ A₂ v₁ v₂ p := by
  unfold glueMax
  by_cases h1 : p ∈ A₁
  · rw [ite_eq_left ⟨h1, hp⟩]; exact le_max_right _ _
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]

lemma glueMax_eq_left (hp : p ∈ A₁) (h : p ∈ A₂ → v₂ p ≤ v₁ p) :
    glueMax A₁ A₂ v₁ v₂ p = v₁ p := by
  unfold glueMax
  by_cases h2 : p ∈ A₂
  · rw [ite_eq_left ⟨hp, h2⟩]; exact max_eq_left (h h2)
  · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left hp]

lemma glueMax_eq_right (hp : p ∈ A₂) (h : p ∈ A₁ → v₁ p ≤ v₂ p) :
    glueMax A₁ A₂ v₁ v₂ p = v₂ p := by
  unfold glueMax
  by_cases h1 : p ∈ A₁
  · rw [ite_eq_left ⟨h1, hp⟩]; exact max_eq_right (h h1)
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]

lemma glueMax_eq_max (hp : p ∈ A₁ ∩ A₂) :
    glueMax A₁ A₂ v₁ v₂ p = max (v₁ p) (v₂ p) := by
  unfold glueMax; rw [ite_eq_left hp]

/-! ### The edge condition propagates to a neighbourhood -/

/-- If `p ∈ D \ B` (with `B` open) and the strict inequality `f < g` holds at `p` whenever
`p` is on the frontier of `B`, then near `p`, every point of `B` satisfies `f < g`. -/
lemma eventually_lt_of_edge {B D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hB : IsOpen B) (hD : IsOpen D) (hpD : p ∈ D) (hpB : p ∉ B)
    (hf : p ∈ closure B → ContinuousWithinAt f (closure B ∩ D) p)
    (hg : p ∈ closure B → ContinuousWithinAt g (closure B ∩ D) p)
    (hedge : p ∈ frontier B → f p < g p) :
    ∀ᶠ q in 𝓝 p, q ∈ B → f q < g q := by
  by_cases hcl : p ∈ closure B
  · have hfr : p ∈ frontier B := by rw [hB.frontier_eq]; exact ⟨hcl, hpB⟩
    have h1 : ∀ᶠ q in 𝓝[closure B ∩ D] p, f q < g q :=
      Filter.Tendsto.eventually_lt (hf hcl) (hg hcl) (hedge hfr)
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1, hD.mem_nhds hpD] with q hq hqD hqB
    exact hq ⟨subset_closure hqB, hqD⟩
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with q hq hqB
    exact absurd (subset_closure hqB) hq

/-! ### Lemma 3 -/

theorem isGenSuper_glueMin {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {D A₁ A₂ : Set (ℝ × ℝ)}
    {v₁ v₂ : ℝ × ℝ → ℝ} (hD : IsOpen D) (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    (hcover : D ⊆ A₁ ∪ A₂)
    (h₁ : IsGenSuper b f v₁ (A₁ ∩ D)) (h₂ : IsGenSuper b f v₂ (A₂ ∩ D))
    (hc₁ : ContinuousOn v₁ (closure A₁ ∩ D)) (hc₂ : ContinuousOn v₂ (closure A₂ ∩ D))
    (hedge₁ : ∀ p ∈ frontier A₁ ∩ A₂ ∩ D, v₂ p < v₁ p)
    (hedge₂ : ∀ p ∈ A₁ ∩ frontier A₂ ∩ D, v₁ p < v₂ p) :
    IsGenSuper b f (glueMin A₁ A₂ v₁ v₂) D := by
  have hcont : ∀ p ∈ D, ContinuousAt (glueMin A₁ A₂ v₁ v₂) p := by
    intro p hp
    have c1 : p ∈ A₁ → ContinuousAt v₁ p := fun h =>
      h₁.1.continuousAt ((hA₁.inter hD).mem_nhds ⟨h, hp⟩)
    have c2 : p ∈ A₂ → ContinuousAt v₂ p := fun h =>
      h₂.1.continuousAt ((hA₂.inter hD).mem_nhds ⟨h, hp⟩)
    by_cases h1 : p ∈ A₁ <;> by_cases h2 : p ∈ A₂
    · refine ((c1 h1).inf (c2 h2)).congr ?_
      filter_upwards [(hA₁.inter hA₂).mem_nhds ⟨h1, h2⟩] with q hq
      exact (glueMin_eq_min hq).symm
    · have hev : ∀ᶠ q in 𝓝 p, q ∈ A₂ → v₁ q < v₂ q :=
        eventually_lt_of_edge hA₂ hD hp h2 (fun _ => (c1 h1).continuousWithinAt)
          (fun hcl => hc₂ p ⟨hcl, hp⟩) (fun hfr => hedge₂ p ⟨⟨h1, hfr⟩, hp⟩)
      refine (c1 h1).congr ?_
      filter_upwards [hev, hA₁.mem_nhds h1] with q hq hq1
      exact (glueMin_eq_left hq1 (fun h => (hq h).le)).symm
    · have hev : ∀ᶠ q in 𝓝 p, q ∈ A₁ → v₂ q < v₁ q :=
        eventually_lt_of_edge hA₁ hD hp h1 (fun _ => (c2 h2).continuousWithinAt)
          (fun hcl => hc₁ p ⟨hcl, hp⟩) (fun hfr => hedge₁ p ⟨⟨hfr, h2⟩, hp⟩)
      refine (c2 h2).congr ?_
      filter_upwards [hev, hA₂.mem_nhds h2] with q hq hq2
      exact (glueMin_eq_right hq2 (fun h => (hq h).le)).symm
    · exact absurd (hcover hp) (fun h => h.elim h1 h2)
  refine ⟨fun p hp => (hcont p hp).continuousWithinAt, fun p hp => ?_⟩
  by_cases hcase : p ∈ A₁ ∧ (p ∈ A₂ → v₁ p ≤ v₂ p)
  · obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h₁.2 p ⟨hcase.1, hp⟩
    exact ⟨O, hO, hpO, hOU.trans inter_subset_right, w, wt, wx, wxx, hw,
      fun q hq => (glueMin_le_left (hOU hq).1).trans (hle q hq),
      heq.trans (glueMin_eq_left hcase.1 hcase.2).symm, hop⟩
  · have hp2 : p ∈ A₂ := by
      rcases hcover hp with h1 | h2
      · by_contra h2
        exact hcase ⟨h1, fun h => absurd h h2⟩
      · exact h2
    have hle21 : p ∈ A₁ → v₂ p ≤ v₁ p := fun h1 => by
      by_contra hlt
      exact hcase ⟨h1, fun _ => (not_le.mp hlt).le⟩
    obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h₂.2 p ⟨hp2, hp⟩
    exact ⟨O, hO, hpO, hOU.trans inter_subset_right, w, wt, wx, wxx, hw,
      fun q hq => (glueMin_le_right (hOU hq).1).trans (hle q hq),
      heq.trans (glueMin_eq_right hp2 hle21).symm, hop⟩

theorem isGenSub_glueMax {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {D A₁ A₂ : Set (ℝ × ℝ)}
    {u₁ u₂ : ℝ × ℝ → ℝ} (hD : IsOpen D) (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    (hcover : D ⊆ A₁ ∪ A₂)
    (h₁ : IsGenSub b f u₁ (A₁ ∩ D)) (h₂ : IsGenSub b f u₂ (A₂ ∩ D))
    (hc₁ : ContinuousOn u₁ (closure A₁ ∩ D)) (hc₂ : ContinuousOn u₂ (closure A₂ ∩ D))
    (hedge₁ : ∀ p ∈ frontier A₁ ∩ A₂ ∩ D, u₁ p < u₂ p)
    (hedge₂ : ∀ p ∈ A₁ ∩ frontier A₂ ∩ D, u₂ p < u₁ p) :
    IsGenSub b f (glueMax A₁ A₂ u₁ u₂) D := by
  have hcont : ∀ p ∈ D, ContinuousAt (glueMax A₁ A₂ u₁ u₂) p := by
    intro p hp
    have c1 : p ∈ A₁ → ContinuousAt u₁ p := fun h =>
      h₁.1.continuousAt ((hA₁.inter hD).mem_nhds ⟨h, hp⟩)
    have c2 : p ∈ A₂ → ContinuousAt u₂ p := fun h =>
      h₂.1.continuousAt ((hA₂.inter hD).mem_nhds ⟨h, hp⟩)
    by_cases h1 : p ∈ A₁ <;> by_cases h2 : p ∈ A₂
    · refine ((c1 h1).sup (c2 h2)).congr ?_
      filter_upwards [(hA₁.inter hA₂).mem_nhds ⟨h1, h2⟩] with q hq
      exact (glueMax_eq_max hq).symm
    · have hev : ∀ᶠ q in 𝓝 p, q ∈ A₂ → u₂ q < u₁ q :=
        eventually_lt_of_edge hA₂ hD hp h2 (fun hcl => hc₂ p ⟨hcl, hp⟩)
          (fun _ => (c1 h1).continuousWithinAt) (fun hfr => hedge₂ p ⟨⟨h1, hfr⟩, hp⟩)
      refine (c1 h1).congr ?_
      filter_upwards [hev, hA₁.mem_nhds h1] with q hq hq1
      exact (glueMax_eq_left hq1 (fun h => (hq h).le)).symm
    · have hev : ∀ᶠ q in 𝓝 p, q ∈ A₁ → u₁ q < u₂ q :=
        eventually_lt_of_edge hA₁ hD hp h1 (fun hcl => hc₁ p ⟨hcl, hp⟩)
          (fun _ => (c2 h2).continuousWithinAt) (fun hfr => hedge₁ p ⟨⟨hfr, h2⟩, hp⟩)
      refine (c2 h2).congr ?_
      filter_upwards [hev, hA₂.mem_nhds h2] with q hq hq2
      exact (glueMax_eq_right hq2 (fun h => (hq h).le)).symm
    · exact absurd (hcover hp) (fun h => h.elim h1 h2)
  refine ⟨fun p hp => (hcont p hp).continuousWithinAt, fun p hp => ?_⟩
  by_cases hcase : p ∈ A₁ ∧ (p ∈ A₂ → u₂ p ≤ u₁ p)
  · obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h₁.2 p ⟨hcase.1, hp⟩
    exact ⟨O, hO, hpO, hOU.trans inter_subset_right, w, wt, wx, wxx, hw,
      fun q hq => (hle q hq).trans (le_glueMax_left (hOU hq).1),
      heq.trans (glueMax_eq_left hcase.1 hcase.2).symm, hop⟩
  · have hp2 : p ∈ A₂ := by
      rcases hcover hp with h1 | h2
      · by_contra h2
        exact hcase ⟨h1, fun h => absurd h h2⟩
      · exact h2
    have hle12 : p ∈ A₁ → u₁ p ≤ u₂ p := fun h1 => by
      by_contra hlt
      exact hcase ⟨h1, fun _ => (not_le.mp hlt).le⟩
    obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h₂.2 p ⟨hp2, hp⟩
    exact ⟨O, hO, hpO, hOU.trans inter_subset_right, w, wt, wx, wxx, hw,
      fun q hq => (hle q hq).trans (le_glueMax_right (hOU hq).1),
      heq.trans (glueMax_eq_right hp2 hle12).symm, hop⟩

end ReactionDiffusionLib.Comparison

end
