/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Dynamics.OmegaLimit
public import ReactionDiffusionLib.LamLou.AppB.IsSolidCone
public import ReactionDiffusionLib.LamLou.AppB.BonsallConeSpectralRadius
public import ReactionDiffusionLib.LamLou.AppC.IsCompactMapOn
public import ReactionDiffusionLib.LamLou.AppE.IsCompetitionSystem
public import ReactionDiffusionLib.LamLou.AppE.OrderIntervalK
public import ReactionDiffusionLib.LamLou.AppE.CompetitionH5
import ReactionDiffusionLib.LamLou.AppE.ThmE_1_7
import ReactionDiffusionLib.LamLou.AppE.Internal.LemE114
import ReactionDiffusionLib.LamLou.AppE.Internal.ThmE115.SwapH5

/-!
# Provider of Lam–Lou, Theorem E.1.15

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_E_1_15`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_E_1_15` with exactly the type of that statement.

Proof (following the book), in outline: assume `S` has no fixed point in
`I \ {E₀, E₁, E₂}`. By Theorem E.1.7, (E.10) `Sⁿ(x) → E₁` or `E₂` for every
`x = (x₁, x₂) ∈ C` with `x_i ≠ 0`, `i = 1, 2`, and one of `E₁`, `E₂` attracts all positive orbits
in `I`; say `E₁`. Lemma E.1.14 with `E* = E₁` gives `Sⁿ(x) ↛ E₂` [...], so `Sⁿ(x) → E₁` by
(E.10).

* The first assertion and (E.10) are Theorem E.1.7 (`lamlou_thm_E_1_7`); "one of
  `E₁`, `E₂` attracts all positive orbits in `I`" is its `Xor` assertion.
* If `E₁` attracts, Lemma E.1.14 is applied with `E* = E₁` (`AppE.lem_E_1_14`, the internal
  form of `lamlou_lem_E_1_14`, which does not use the isolation hypothesis); its attraction
  hypothesis on `[E₂, E₁]_K` for `x₁ ≠ 0` follows from the alternative of Theorem E.1.7 when
  `x₂ ≠ 0` and from (H3) when `x₂ = 0`.
* The case "`E₂` attracts" is the symmetric one ("for definiteness"); it uses
  `AppE.lem_E_1_14_E₁`, Lemma E.1.14 for the exchanged system.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Theorem E.1.15.
-/

public section

namespace ReactionDiffusionLib.Proof

open Filter Set Topology ContinuousLinearMap ReactionDiffusionLib.LamLou
open scoped Pointwise

/-- `E₁ − E₂ = (x̂₁, −x̂₂) ≫_K 0`. -/
private theorem E₁_sub_E₂_mem_interior
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    (xhat₁, (0 : X₂)) - ((0 : X₁), xhat₂) ∈ interior (P₁ ×ˢ (-P₂)) := by
  rw [interior_prod_eq]
  refine ⟨?_, ?_⟩
  · simpa using interior_mono hS.C₁_subset hS.h3_mem₁
  · simpa using AppE.neg_mem_interior_neg_of_mem (interior_mono hS.C₂_subset hS.h3_mem₂)

/-- **Lam–Lou, Theorem E.1.15** (the statement `LamLou.lamlou_thm_E_1_15`). -/
theorem lamlou_thm_E_1_15
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hH5 : CompetitionH5 P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    (∀ x ∈ C₁ ×ˢ C₂, omegaLimit atTop (fun n : ℕ => S^[n]) {x} ⊆
      orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)) ∧
    ((∃ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
        S x = x ∧ x ≠ 0 ∧ x ≠ (xhat₁, 0) ∧ x ≠ (0, xhat₂)) ∨
      (∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂)))) ∨
      (∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂)))) := by
  obtain ⟨hω, h17⟩ := lamlou_thm_E_1_7 hS
  refine ⟨hω, ?_⟩
  by_cases hfix : ∃ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
      S x = x ∧ x ≠ 0 ∧ x ≠ (xhat₁, 0) ∧ x ≠ (0, xhat₂)
  · exact Or.inl hfix
  right
  have hno : ∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
      S x = x → x = 0 ∨ x = (xhat₁, 0) ∨ x = (0, xhat₂) := by
    intro x hx hSx
    by_contra h
    push Not at h
    exact hfix ⟨x, hx, hSx, h.1, h.2.1, h.2.2⟩
  obtain ⟨hconv, hxor⟩ := h17 hno
  have hC0 : ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x ∈ C₁ ×ˢ C₂ \ {0} := fun x hx hx1 =>
    ⟨hx, fun h => hx1 (by rw [mem_singleton_iff.1 h]; rfl)⟩
  have hE₁C : (xhat₁, (0 : X₂)) ∈ C₁ ×ˢ C₂ :=
    ⟨interior_subset hS.h3_mem₁, AppC.zero_mem hS.solid_C₂.1⟩
  have hE₂C : ((0 : X₁), xhat₂) ∈ C₁ ×ˢ C₂ :=
    ⟨AppC.zero_mem hS.solid_C₁.1, interior_subset hS.h3_mem₂⟩
  rcases hxor with ⟨hA₁, -⟩ | ⟨hA₂, -⟩
  · -- `E₁` attracts the positive orbits in `I`: Lemma E.1.14 with `E* = E₁`
    left
    have hnot := AppE.lem_E_1_14 hS hH5 hE₁C (E₁_sub_E₂_mem_interior hS)
      (fun x hx h₂ h₁ hx1 => by
        by_cases hx2 : x.2 = 0
        · have hx' : x = (x.1, (0 : X₂)) := Prod.ext rfl hx2
          rw [hx']
          exact hS.h3_tendsto₁ x.1 ⟨hx.1, hx1⟩
        · exact hA₁ x ⟨hx, h₂, h₁⟩ hx1 hx2)
    intro x hx hx1 hx2
    exact (hconv x (hC0 x hx hx1)).resolve_right (hnot x hx hx1 hx2)
  · -- `E₂` attracts the positive orbits in `I`: the symmetric case
    right
    have hnot := AppE.lem_E_1_14_E₁ hS hH5 hE₂C (E₁_sub_E₂_mem_interior hS)
      (fun x hx h₁ h₂ hx2 => by
        by_cases hx1 : x.1 = 0
        · have hx' : x = ((0 : X₁), x.2) := Prod.ext hx1 rfl
          rw [hx']
          exact hS.h3_tendsto₂ x.2 ⟨hx.2, hx2⟩
        · exact hA₂ x ⟨hx, h₂, h₁⟩ hx1 hx2)
    intro x hx hx1 hx2
    exact (hconv x (hC0 x hx hx1)).resolve_left (hnot x hx hx1 hx2)

end ReactionDiffusionLib.Proof

end
