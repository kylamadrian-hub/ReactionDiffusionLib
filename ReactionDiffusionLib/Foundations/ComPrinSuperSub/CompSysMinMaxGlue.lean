/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.CompSysGenSuperSubDefs
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.GlueSuperSub
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.C21FrechetDiff
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.WeakMaxPrinUnboundedDomain

/-!
# Min, max, gluing and the classical bridge, with diffusion

The diffusion versions of `ReactionDiffusionLib.Foundations.ComPrinSuperSub.MinMaxGenSuperSub`,
`ReactionDiffusionLib.Foundations.ComPrinSuperSub.GlueSuperSub` and
`ReactionDiffusionLib.Foundations.ComPrinSuperSub.C21FrechetDiff`, for the operator
`w_t − a w_xx − b w_x − f(t,x,w)`:

* `isGenSuperD_min`, `isGenSubD_max`: the minimum of two generalized supersolutions (maximum of
  two generalized subsolutions) is one;
* `isGenSuperD_glueMin`, `isGenSubD_glueMax`: Lemma 3 of the note *Comparison principle for
  generalized sub- and supersolutions in general space-time domains* (K.-Y. Lam): pieces on
  two open sets glued by `min` (`max`) where they overlap, under strict edge conditions;
* `isGenSuperPair_of_classical`, `isGenSubPair_of_classical`: classical pairs are generalized.

For a competitive pair the reaction is the frozen one (`frozenV f₁ V`, `frozenU f₂ U`), so these
lemmas apply componentwise: e.g. `Ū = min{Ū₁, Ū₂}` with each `Ūᵢ` a generalized supersolution of
the `u`-equation with the final `V̲` frozen is again one.
-/

public section

namespace ReactionDiffusionLib.Comparison

open Set Filter Topology

theorem isGenSuperD_min {a : ℝ} {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {v₁ v₂ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (h₁ : IsGenSuperD a b f v₁ U) (h₂ : IsGenSuperD a b f v₂ U) :
    IsGenSuperD a b f (fun p => min (v₁ p) (v₂ p)) U := by
  refine ⟨ContinuousOn.inf h₁.1 h₂.1, fun p hp => ?_⟩
  by_cases h : v₁ p ≤ v₂ p
  · obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h₁.2 p hp
    exact ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, fun q hq => (min_le_left _ _).trans (hle q hq),
      heq.trans (min_eq_left h).symm, hop⟩
  · obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h₂.2 p hp
    exact ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, fun q hq => (min_le_right _ _).trans (hle q hq),
      heq.trans (min_eq_right (le_of_not_ge h)).symm, hop⟩

theorem isGenSubD_max {a : ℝ} {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (h₁ : IsGenSubD a b f u₁ U) (h₂ : IsGenSubD a b f u₂ U) :
    IsGenSubD a b f (fun p => max (u₁ p) (u₂ p)) U := by
  refine ⟨ContinuousOn.sup h₁.1 h₂.1, fun p hp => ?_⟩
  by_cases h : u₂ p ≤ u₁ p
  · obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h₁.2 p hp
    exact ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, fun q hq => (hle q hq).trans (le_max_left _ _),
      heq.trans (max_eq_left h).symm, hop⟩
  · obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h₂.2 p hp
    exact ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, fun q hq => (hle q hq).trans (le_max_right _ _),
      heq.trans (max_eq_right (le_of_not_ge h)).symm, hop⟩

theorem isGenSuperD_glueMin {a : ℝ} {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {D A₁ A₂ : Set (ℝ × ℝ)}
    {v₁ v₂ : ℝ × ℝ → ℝ} (hD : IsOpen D) (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    (hcover : D ⊆ A₁ ∪ A₂)
    (h₁ : IsGenSuperD a b f v₁ (A₁ ∩ D)) (h₂ : IsGenSuperD a b f v₂ (A₂ ∩ D))
    (hc₁ : ContinuousOn v₁ (closure A₁ ∩ D)) (hc₂ : ContinuousOn v₂ (closure A₂ ∩ D))
    (hedge₁ : ∀ p ∈ frontier A₁ ∩ A₂ ∩ D, v₂ p < v₁ p)
    (hedge₂ : ∀ p ∈ A₁ ∩ frontier A₂ ∩ D, v₁ p < v₂ p) :
    IsGenSuperD a b f (glueMin A₁ A₂ v₁ v₂) D := by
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

theorem isGenSubD_glueMax {a : ℝ} {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {D A₁ A₂ : Set (ℝ × ℝ)}
    {u₁ u₂ : ℝ × ℝ → ℝ} (hD : IsOpen D) (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    (hcover : D ⊆ A₁ ∪ A₂)
    (h₁ : IsGenSubD a b f u₁ (A₁ ∩ D)) (h₂ : IsGenSubD a b f u₂ (A₂ ∩ D))
    (hc₁ : ContinuousOn u₁ (closure A₁ ∩ D)) (hc₂ : ContinuousOn u₂ (closure A₂ ∩ D))
    (hedge₁ : ∀ p ∈ frontier A₁ ∩ A₂ ∩ D, u₁ p < u₂ p)
    (hedge₂ : ∀ p ∈ A₁ ∩ frontier A₂ ∩ D, u₂ p < u₁ p) :
    IsGenSubD a b f (glueMax A₁ A₂ u₁ u₂) D := by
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

theorem isGenSubD_of_isClassicalSubD {a : ℝ} {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : IsClassicalSubD a b f u U) :
    IsGenSubD a b f u U := by
  obtain ⟨wt, wx, wxx, hc, hop⟩ := hu
  exact ⟨hc.continuousOn hU, fun p hp =>
    ⟨U, hU, hp, subset_rfl, u, wt, wx, wxx, hc, fun _ _ => le_rfl, rfl, hop p hp⟩⟩

theorem isGenSuperD_of_isClassicalSuperD {a : ℝ} {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ}
    {v : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hv : IsClassicalSuperD a b f v U) :
    IsGenSuperD a b f v U := by
  obtain ⟨wt, wx, wxx, hc, hop⟩ := hv
  exact ⟨hc.continuousOn hU, fun p hp =>
    ⟨U, hU, hp, subset_rfl, v, wt, wx, wxx, hc, fun _ _ => le_rfl, rfl, hop p hp⟩⟩

/-- **Bridge** [Lam–Lou, Def. 3.1.1]: a classical super-pair is a generalized super-pair. -/
theorem isGenSuperPair_of_classical {d₁ d₂ : ℝ} {b₁ b₂ : ℝ × ℝ → ℝ}
    {f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ} {U V : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (h : IsClassicalSuperPair d₁ d₂ b₁ b₂ f₁ f₂ U V D) :
    IsGenSuperPair d₁ d₂ b₁ b₂ f₁ f₂ U V D :=
  ⟨isGenSuperD_of_isClassicalSuperD hD h.1, isGenSubD_of_isClassicalSubD hD h.2⟩

/-- **Bridge**: a classical sub-pair is a generalized sub-pair. -/
theorem isGenSubPair_of_classical {d₁ d₂ : ℝ} {b₁ b₂ : ℝ × ℝ → ℝ}
    {f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ} {U V : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (h : IsClassicalSubPair d₁ d₂ b₁ b₂ f₁ f₂ U V D) :
    IsGenSubPair d₁ d₂ b₁ b₂ f₁ f₂ U V D :=
  ⟨isGenSubD_of_isClassicalSubD hD h.1, isGenSuperD_of_isClassicalSuperD hD h.2⟩

/-- Restriction of a generalized supersolution to an open subset. -/
theorem IsGenSuperD.mono {a : ℝ} {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    {U U' : Set (ℝ × ℝ)} (h : IsGenSuperD a b f v U) (hU' : IsOpen U') (hsub : U' ⊆ U) :
    IsGenSuperD a b f v U' := by
  refine ⟨h.1.mono hsub, fun p hp => ?_⟩
  obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h.2 p (hsub hp)
  exact ⟨O ∩ U', hO.inter hU', ⟨hpO, hp⟩, inter_subset_right, w, wt, wx, wxx,
    hw.mono inter_subset_left, fun q hq => hle q hq.1, heq, hop⟩

/-- Restriction of a generalized subsolution to an open subset. -/
theorem IsGenSubD.mono {a : ℝ} {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {U U' : Set (ℝ × ℝ)} (h : IsGenSubD a b f u U) (hU' : IsOpen U') (hsub : U' ⊆ U) :
    IsGenSubD a b f u U' := by
  refine ⟨h.1.mono hsub, fun p hp => ?_⟩
  obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h.2 p (hsub hp)
  exact ⟨O ∩ U', hO.inter hU', ⟨hpO, hp⟩, inter_subset_right, w, wt, wx, wxx,
    hw.mono inter_subset_left, fun q hq => hle q hq.1, heq, hop⟩

end ReactionDiffusionLib.Comparison

end
