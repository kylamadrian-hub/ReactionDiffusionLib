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
public import ReactionDiffusionLib.LamLou.AppE.IsLocallyAsymptoticallyStableRelativeTo
import ReactionDiffusionLib.LamLou.AppE.Internal.ThmE116.GlobalAttraction

/-!
# Provider of Lam–Lou, Theorem E.1.16

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_E_1_16`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_E_1_16` with exactly the type of that statement.

Proof (following the book, p. 302): for a positive fixed point `E*`, `E₂ ≪_K E* ≪_K E₁`; a
maximal fixed point `E′` of `[E₂, E*]_K \ {E*}` exists (Lemma D.1.7, `E*` being isolated), and
Lemma D.1.3 on `[E′, E*]_K` with the local asymptotic stability of `E*` gives an increasing
connecting orbit from `E′` to `E*`; then `E′` is not locally asymptotically stable, hence not
positive, so `E′ = E₂`. Comparison with this orbit (and, symmetrically, with an orbit from `E₁`
to `E*`) shows that `E*` attracts `[E₂, E*]_K` and `[E*, E₁]_K` (`AppE.ThmE116.Attraction`).
Lemma E.1.14 then shows that `E₂` and `E₁` are repelling, so an orbit with `x_i ≠ 0` comes
`≫_K`-above `E₂` and `≪_K`-below `E₁`, and comparison gives `Sⁿ(x) → E*`
(`AppE.ThmE116.GlobalAttraction`). Uniqueness: another positive fixed point is attracted to
`E*` and is fixed.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Theorem E.1.16 and its proof.
-/

public section

namespace ReactionDiffusionLib.Proof

open Filter Set Topology ContinuousLinearMap ReactionDiffusionLib.LamLou
open scoped Pointwise

/-- **Lam–Lou, Theorem E.1.16** (provider). -/
theorem lamlou_thm_E_1_16
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hH5 : CompetitionH5 P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hpos : ∃ E ∈ interior (C₁ ×ˢ C₂), S E = E)
    (hlas : ∀ E ∈ interior (C₁ ×ˢ C₂), S E = E →
      IsLocallyAsymptoticallyStableRelativeTo S (C₁ ×ˢ C₂) E) :
    ∃ Es ∈ interior (C₁ ×ˢ C₂), S Es = Es ∧
      (∀ E ∈ interior (C₁ ×ˢ C₂), S E = E → E = Es) ∧
      ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 → Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Es) :=
  AppE.ThmE116.thm_E_1_16 hS hH5 hpos hlas

end ReactionDiffusionLib.Proof

end
