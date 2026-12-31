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
import ReactionDiffusionLib.LamLou.AppE.Internal.MonotoneCompression
import ReactionDiffusionLib.LamLou.AppE.Internal.LinearInvasion

/-!
# Provider of Lam–Lou, Theorem E.1.17

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_E_1_17`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_E_1_17` with exactly the type of that statement.

Proof (the book leaves it as Problem E.3.1): the linearised conditions imply (E.4) at `E₂`
and its analogue at `E₁` (`exists_E4_of_linearInvasion_E₂/E₁`); `E_*` and `E^*` are the limits
of the monotone orbits of `(u₁, x̂₂)` and `(x̂₁, u₂)`, every subsequential limit of an orbit
`Sⁿ(x)`, `x_i ≠ 0`, lies in `[E_*, E^*]_K`, and (H4) gives the strict inequalities.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Theorem E.1.17.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou Filter Set Topology ContinuousLinearMap
open scoped Pointwise

/-- Lam–Lou, Theorem E.1.17 (provider). -/
theorem lamlou_thm_E_1_17
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hdiff : (∃ U ∈ 𝓝 (xhat₁, (0 : X₂)), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂)) ∧
      ∃ U ∈ 𝓝 ((0 : X₁), xhat₂), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂))
    (hE₁ : IsCompactOperator
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂) ∧
      (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂) ''
        (C₂ \ {0}) ⊆ interior C₂ ∧
      1 < gelfandRadius
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂))
    (hE₂ : IsCompactOperator
        (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ∧
      (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ''
        (C₁ \ {0}) ⊆ interior C₁ ∧
      1 < gelfandRadius
        (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂))
    :
    ∃ Elo ∈ C₁ ×ˢ C₂, ∃ Ehi ∈ C₁ ×ˢ C₂, S Elo = Elo ∧ S Ehi = Ehi ∧
      Elo - ((0 : X₁), xhat₂) ∈ interior (P₁ ×ˢ (-P₂)) ∧ Ehi - Elo ∈ P₁ ×ˢ (-P₂) ∧
      (xhat₁, (0 : X₂)) - Ehi ∈ interior (P₁ ×ˢ (-P₂)) ∧
      (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), xhat₂) Elo, x.1 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Elo)) ∧
      (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ Ehi (xhat₁, (0 : X₂)), x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Ehi)) ∧
      (∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
        omegaLimit atTop (fun n : ℕ => S^[n]) {x} ⊆ orderIntervalK P₁ P₂ C₁ C₂ Elo Ehi) ∧
      (Elo = Ehi → ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Ehi)) :=
  AppE.thm_E_1_17_of_E4 hS (exists_E4_of_linearInvasion_E₂ hS ⟨hdiff.2, hE₂⟩)
    (exists_E4_of_linearInvasion_E₁ hS ⟨hdiff.1, hE₁⟩)

end ReactionDiffusionLib.Proof

end
