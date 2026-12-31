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
public import ReactionDiffusionLib.LamLou.AppE.IsCompetitionSystem
public import ReactionDiffusionLib.LamLou.AppE.CompetitionH5
import ReactionDiffusionLib.LamLou.AppE.Internal.LemE114

/-!
# Provider of Lam–Lou, Lemma E.1.14

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_E_1_14`. Exports
`ReactionDiffusionLib.Proof.lamlou_lem_E_1_14` with exactly the type of that statement.

The proof is `ReactionDiffusionLib.LamLou.AppE.lem_E_1_14` (Steps 1–4 of the book's proof;
Step 1 uses PaperLib's Ostrowski theorem
`Dynamics.ostrowski_local_linear_convergence_of_pow_norm_le`). The hypotheses that `E₂` is
isolated, that `E*` is fixed, that `E* ≤_K E₁`, completeness of `X₁`, `X₂`, the compactness of
`DS(E₂)` in (H5), and the part of (H5) at `E₁` are not used by the argument.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Lemma E.1.14.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou Filter Set Topology ContinuousLinearMap
open scoped Pointwise

/-- Lam–Lou, Lemma E.1.14 (provider). -/
theorem lamlou_lem_E_1_14
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hH5 : CompetitionH5 P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (_hiso : ∃ U ∈ 𝓝 ((0 : X₁), xhat₂), ∀ y ∈ U ∩ C₁ ×ˢ C₂, S y = y → y = (0, xhat₂))
    {Es : X₁ × X₂} (hEsC : Es ∈ C₁ ×ˢ C₂) (_hEsfix : S Es = Es)
    (hEs₂ : Es - ((0 : X₁), xhat₂) ∈ interior (P₁ ×ˢ (-P₂)))
    (_hEs₁ : (xhat₁, (0 : X₂)) - Es ∈ P₁ ×ˢ (-P₂))
    (hEsattr : ∀ x ∈ C₁ ×ˢ C₂, x - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂) → Es - x ∈ P₁ ×ˢ (-P₂) →
      x.1 ≠ 0 → Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Es)) :
    ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
      ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂)) :=
  AppE.lem_E_1_14 hS hH5 hEsC hEs₂ hEsattr

end ReactionDiffusionLib.Proof

end
