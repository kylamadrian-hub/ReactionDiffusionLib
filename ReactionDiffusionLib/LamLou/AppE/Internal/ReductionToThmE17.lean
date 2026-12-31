/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.Internal.RepellingBoundary
import ReactionDiffusionLib.LamLou.Internal.AppC.Eigen

/-!
# Proposition E.1.9 and Corollaries E.1.8, E.1.10 relative to Theorem E.1.7

Conditional versions of Lam–Lou, Proposition E.1.9, Corollary E.1.10 (under condition 1 at both
semi-trivial fixed points) and Corollary E.1.8 (third condition), following the book's proofs:
they take the convergence assertion of Theorem E.1.7 (if `S` has no fixed points in
`I \ {E₀, E₁, E₂}`, then `Sⁿ(x) → E₁` or `Sⁿ(x) → E₂` for every `x ∈ C \ {E₀}`) as an explicit
hypothesis `hE17`.

`cor_E_1_8_third_of_E17` is used in the proof of Corollary E.1.8 (third condition), with its
hypothesis supplied by Theorem E.1.7. The other lemmas here are not used further: Proposition
E.1.9 and Corollary E.1.10 are proved without Theorem E.1.7 by monotone iteration in
`Monotone.lean`, and Step 1 of the book's proof of Proposition E.1.9 (condition 2 implies
condition 1) is in `LinearInvasion.lean`. The fixed point classification
`fixed_mem_orderIntervalK_cases` is in `OmegaLimitInterval.lean`.

## Main results

* `ReactionDiffusionLib.LamLou.AppE.prop_E_1_9_of_E4_of_E17`
* `ReactionDiffusionLib.LamLou.AppE.cor_E_1_10_of_E4_of_E17`
* `ReactionDiffusionLib.LamLou.AppE.cor_E_1_8_third_of_E17`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Theorem E.1.7, Corollary E.1.8, Proposition E.1.9 and Corollary E.1.10.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE

open Set Filter Topology
open scoped Pointwise

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

/-- **Lam–Lou, Proposition E.1.9 under condition 1 ((E.4))**, relative to the convergence
assertion `hE17` of Theorem E.1.7. -/
theorem prop_E_1_9_of_E4_of_E17 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hE17 : (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
        S x = x → x = 0 ∨ x = (xhat₁, 0) ∨ x = (0, xhat₂)) →
      ∀ x ∈ C₁ ×ˢ C₂ \ {0}, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂))) ∨
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂)))
    (hnofix : ∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
      S x = x → x = 0 ∨ x = (xhat₁, 0) ∨ x = (0, xhat₂))
    (hE4 : ∃ δ > 0, ∃ u₁ ∈ C₁ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ C₂,
      ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ ≤ δ → (S (t • u₁, x₂)).1 - t • u₁ ∈ P₁) :
    ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
      Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂))) := by
  intro x hx hx1 hx2
  have hx0 : x ∉ ({0} : Set (X₁ × X₂)) := fun h => hx1 (by rw [mem_singleton_iff.1 h]; rfl)
  exact (hE17 hnofix x ⟨hx, hx0⟩).resolve_right (not_tendsto_E₂_of_E4 hS hE4 x hx hx1 hx2)

/-- **Lam–Lou, Corollary E.1.10 under condition 1 at `E₂` and at `E₁`**, relative to the
convergence assertion `hE17` of Theorem E.1.7. -/
theorem cor_E_1_10_of_E4_of_E17 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hE17 : (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
        S x = x → x = 0 ∨ x = (xhat₁, 0) ∨ x = (0, xhat₂)) →
      ∀ x ∈ C₁ ×ˢ C₂ \ {0}, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂))) ∨
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂)))
    (hE₂ : ∃ δ > 0, ∃ u₁ ∈ C₁ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ C₂,
      ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ ≤ δ → (S (t • u₁, x₂)).1 - t • u₁ ∈ P₁)
    (hE₁ : ∃ δ > 0, ∃ u₂ ∈ C₂ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ ∈ C₁,
      ‖(x₁, (0 : X₂)) - (xhat₁, (0 : X₂))‖ ≤ δ → (S (x₁, t • u₂)).2 - t • u₂ ∈ P₂) :
    ∃ Es ∈ interior (C₁ ×ˢ C₂), S Es = Es := by
  by_contra hpos
  push Not at hpos
  have hnofix : ∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
      S x = x → x = 0 ∨ x = (xhat₁, 0) ∨ x = (0, xhat₂) := by
    intro p hp hfix
    rcases fixed_mem_orderIntervalK_cases hS hp.1 hfix with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd hfix (hpos p h)
  obtain ⟨-, -, u₁, ⟨-, hu₁0⟩, -⟩ := id hE₂
  obtain ⟨-, -, u₂, ⟨-, hu₂0⟩, -⟩ := id hE₁
  have hx1 : xhat₁ ≠ 0 := fun h =>
    AppC.zero_notMem_interior hS.solid_C₁.1 hu₁0 (h ▸ hS.h3_mem₁)
  have hx2 : xhat₂ ≠ 0 := fun h =>
    AppC.zero_notMem_interior hS.solid_C₂.1 hu₂0 (h ▸ hS.h3_mem₂)
  have hxC : (xhat₁, xhat₂) ∈ C₁ ×ˢ C₂ :=
    ⟨interior_subset hS.h3_mem₁, interior_subset hS.h3_mem₂⟩
  have hx0 : (xhat₁, xhat₂) ∉ ({0} : Set (X₁ × X₂)) := fun h =>
    hx1 (congrArg Prod.fst (mem_singleton_iff.1 h))
  rcases hE17 hnofix (xhat₁, xhat₂) ⟨hxC, hx0⟩ with h | h
  · exact not_tendsto_E₁_of_E4 hS hE₁ _ hxC hx1 hx2 h
  · exact not_tendsto_E₂_of_E4 hS hE₂ _ hxC hx1 hx2 h

/-- **Lam–Lou, Corollary E.1.8 under its third condition** (`ω(x) ∩ Int C ≠ ∅` for some
`x ∈ C`), relative to the convergence assertion `hE17` of Theorem E.1.7. -/
theorem cor_E_1_8_third_of_E17 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hE17 : (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
        S x = x → x = 0 ∨ x = (xhat₁, 0) ∨ x = (0, xhat₂)) →
      ∀ x ∈ C₁ ×ˢ C₂ \ {0}, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂))) ∨
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂)))
    {x : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂)
    (hω : (omegaLimit atTop (fun n : ℕ => S^[n]) {x} ∩ interior (C₁ ×ˢ C₂)).Nonempty) :
    ∃ Es ∈ interior (C₁ ×ˢ C₂), S Es = Es := by
  by_contra hpos
  push Not at hpos
  have hnofix : ∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
      S x = x → x = 0 ∨ x = (xhat₁, 0) ∨ x = (0, xhat₂) := by
    intro p hp hfix
    rcases fixed_mem_orderIntervalK_cases hS hp.1 hfix with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd hfix (hpos p h)
  obtain ⟨y, hy, hyint⟩ := hω
  rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hy
  obtain ⟨ψ, hψ, hlim⟩ := hy.tendsto_subseq
  have key : ∃ L, S L = L ∧ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 L) := by
    by_cases hx0 : x = 0
    · refine ⟨0, map_zero_of_isCompetitionSystem hS, ?_⟩
      subst hx0
      simp only [Function.iterate_fixed (map_zero_of_isCompetitionSystem hS)]
      exact tendsto_const_nhds
    · rcases hE17 hnofix x ⟨hx, hx0⟩ with h | h
      · exact ⟨_, hS.h3_fixed₁, h⟩
      · exact ⟨_, hS.h3_fixed₂, h⟩
  obtain ⟨L, hL, hxL⟩ := key
  have hyL : y = L := tendsto_nhds_unique hlim (hxL.comp hψ.tendsto_atTop)
  exact hpos y hyint (by rw [hyL]; exact hL)

end ReactionDiffusionLib.LamLou.AppE

end
