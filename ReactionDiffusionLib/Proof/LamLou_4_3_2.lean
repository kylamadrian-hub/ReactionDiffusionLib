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
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ReactionDiffusionLib.LamLou.Ch04.IsDivClassicalSolutionFrom
import ReactionDiffusionLib.LamLou.Internal.Ch04Convex.Rem432

/-!
# Provider of Lam–Lou, Remark 4.3.2

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_4_3_2`. Exports
`ReactionDiffusionLib.Proof.lamlou_rem_4_3_2` with exactly the type of that statement.

Proof (`Internal.Ch04Convex.rem432`): the `C²` convex approximations
`G_n = M_{h_n}(M_{h_n} G)` (double interval averages, `h_n = 1/(n+1)`, `G_n'' = ` second difference
quotient `≥ 0`), the entropy identity of Lemma 4.3.1 for `G_n` integrated in time, dominated
convergence for the entropies, and Fatou's lemma in `x` and `t` with
`liminf G_n''(s) ≥ (G'_+)'(s)` at every `s` (second difference quotients converge to `(G'_+)'(s)`
where `G'_+` is differentiable; elsewhere the anchor's `G''` is `0`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 4.3.2, p. 86; Lemma 4.3.1, (4.32), p. 86.
-/

public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_rem_4_3_2` (Lam–Lou, Remark 4.3.2). -/
theorem lamlou_rem_4_3_2 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (_hβ : 0 < β ∧ β < 1) (hA : IsCoeffX β Ω a b c p0)
    {φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {H : ℝ → ℝ}
    (_hφ : IsParabolicHolderTwoPlus β Ω Set.univ φ)
    (_hψ : IsParabolicHolderTwoPlus β Ω Set.univ ψ)
    (_hH : (∃ M : ℝ, ∀ t, |H t| ≤ M) ∧ ∃ L : ℝ, ∀ t s, |H t - H s| ≤ L * |t - s| ^ (β / 2))
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    {G : ℝ → ℝ} (hGconv : ConvexOn ℝ Set.univ G) {t₀ : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u)
    (_hupos : ∀ X ∈ Ω ×ˢ Set.Ioi t₀, 0 < u X) :
    ∀ t₁ t₂ : ℝ, t₀ < t₁ → t₁ ≤ t₂ →
      (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s))) t₂ -
          (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s))) t₁ ≤
        -∫ t in t₁..t₂, ∫ x in Ω, ψ (x, t) * φ (x, t) * deriv (fun s => derivWithin G (Set.Ioi s) s)
          (u (x, t) / φ (x, t)) *
        ∑ i, ∑ j, a (x, t) i j *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1) :=
  Internal.Ch04Convex.rem432 hΩ hA h418 h419 hGconv hu

end ReactionDiffusionLib.Proof

end
