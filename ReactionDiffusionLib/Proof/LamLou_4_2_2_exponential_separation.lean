/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import ReactionDiffusionLib.LamLou.Ch04.IsCoeffX
public import ReactionDiffusionLib.LamLou.Ch04.IsParabolicHolderTwoPlus
public import ReactionDiffusionLib.LamLou.Ch04.IsDivNormalizedFloquetBundle
public import ReactionDiffusionLib.LamLou.Ch04.IsDivAdjointBundle
public import ReactionDiffusionLib.LamLou.Ch04.IsDivClassicalSolutionFrom
import ReactionDiffusionLib.LamLou.Ch04.Thm4_2_2_harnack
import ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep.Main

/-!
# Provider of Lam–Lou, Theorem 4.2.2(3)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_4_2_2_exponential_separation`.
Exports `ReactionDiffusionLib.Proof.lamlou_thm_4_2_2_exponential_separation` with exactly the type
of that statement.

Proof: the two-sided bounds `1/C₁ ≤ φ, ψ ≤ C₁` of Theorem 4.2.2(1)
(`ReactionDiffusionLib.LamLou.lamlou_thm_4_2_2_harnack`), then the shared internal lemma
`Internal.Ch04ExpSep.exp_separation`: comparison `|u| ≤ C₁ M φ` by the relative entropy with a
`C²` convex cut-off (`comparison_init`), and the contraction `|u(·, s)| ≤ K φ(·, s) ⇒
|u(·, s + 3)| ≤ θ K φ(·, s + 3)` (`θ < 1`) from the conservation of `∫_Ω ψ u = 0`, `∫_Ω φψ = 1` and
a Harnack inequality for nonnegative solutions on `Ω × (s, ∞)` with one constant
(`sol_harnack`, from Theorem 1.2.6).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 4.2.2(3), (4.25), p. 82; Section 4.2.
-/

public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_4_2_2_exponential_separation`
(Lam–Lou, Theorem 4.2.2(3)). -/
theorem lamlou_thm_4_2_2_exponential_separation {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {β : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (hβ : 0 < β ∧ β < 1) (hA : IsCoeffX β Ω a b c p0)
    {φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {H : ℝ → ℝ}
    (hφ : IsParabolicHolderTwoPlus β Ω Set.univ φ) (hψ : IsParabolicHolderTwoPlus β Ω Set.univ ψ)
    (hH : (∃ M : ℝ, ∀ t, |H t| ≤ M) ∧ ∃ L : ℝ, ∀ t s, |H t - H s| ≤ L * |t - s| ^ (β / 2))
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) :
    ∃ C2 γ : ℝ, 0 < C2 ∧ 0 < γ ∧ ∀ t₀ t : ℝ, t₀ < t →
      ∀ (u₀ : EuclideanSpace ℝ (Fin N) → ℝ), ContinuousOn u₀ (closure Ω) →
        (∫ x in Ω, ψ (x, t₀) * u₀ x) = 0 →
      ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u →
      ∀ M : ℝ, (∀ y ∈ closure Ω, |u₀ y| ≤ M) →
        ∀ x ∈ closure Ω, |u (x, t)| ≤ C2 * Real.exp (-γ * (t - t₀)) * M :=
  by
  obtain ⟨C1, hC1, hbd⟩ := lamlou_thm_4_2_2_harnack hΩ hβ hA hφ hψ hH h418 h419
  exact Internal.Ch04ExpSep.exp_separation hΩ hβ hA h418 h419 hH.1 hC1 hbd

end ReactionDiffusionLib.Proof

end
