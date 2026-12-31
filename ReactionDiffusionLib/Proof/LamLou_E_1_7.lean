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
import ReactionDiffusionLib.LamLou.AppE.Internal.ThmE17.Dichotomy

/-!
# Provider of Lam–Lou, Theorem E.1.7

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_E_1_7`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_E_1_7` with exactly the type of that statement.

Proof (following the book): the first assertion is
`AppE.omegaLimit_subset_orderIntervalK`; under the additional hypothesis, Lemma D.1.3 applies
with `Θ = {E₀}` (hypothesis (i) is Lemma E.1.4, hypothesis (ii) is Lemma E.1.5), and its
alternatives (b), (c) give alternatives 1, 2 (Step 2); convergence of every orbit in
`C \ {E₀}` is Step 3. See `AppE.ThmE17.thm_E_1_7` and the module docstrings of
`AppE/Internal/ThmE17/Convergence.lean` and `AppE/Internal/ThmE17/Dichotomy.lean`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Theorem E.1.7.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou Filter Set Topology ContinuousLinearMap
open scoped Pointwise

/-- Lam–Lou, Theorem E.1.7 (provider). -/
theorem lamlou_thm_E_1_7
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    (∀ x ∈ C₁ ×ˢ C₂, omegaLimit atTop (fun n : ℕ => S^[n]) {x} ⊆
      orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)) ∧
    ((∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
        S x = x → x = 0 ∨ x = (xhat₁, 0) ∨ x = (0, xhat₂)) →
      (∀ x ∈ C₁ ×ˢ C₂ \ {0}, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂))) ∨
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂))) ∧
      Xor (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
          x.1 ≠ 0 → x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂))))
        (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
          x.1 ≠ 0 → x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂)))) :=
  AppE.ThmE17.thm_E_1_7 hS

end ReactionDiffusionLib.Proof

end
