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
public import ReactionDiffusionLib.LamLou.Ch04.IsDivClassicalSolutionFrom
import ReactionDiffusionLib.Proof.LamLou_4_3_1

/-!
# The generalized relative entropy identity (Lam–Lou, Lemma 4.3.1)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma
4.3.1 (p. 85). In the book: for every convex `C²` function `G : ℝ → ℝ` and every positive
solution `u(x, t) = u(x, t; u_0)` of (4.23), (4.32)
`d/dt ∫_Ω ψ φ G(u/φ) dx = −∫_Ω ψ φ G''(u/φ) a^{ij} ∂_{x_i}(u/φ) ∂_{x_j}(u/φ) dx` holds for
`t > t_0`; in particular `∫_Ω ψ(x, t) φ(x, t) G(u(x, t)/φ(x, t)) dx` is nonincreasing in time.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_4_3_1`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma
  4.3.1, (4.32), p. 85.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory TauCeti.PDE

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma 4.3.1** (p. 85). In the book: for every convex `C²` function
`G : ℝ → ℝ` and every positive solution `u(x, t) = u(x, t; u_0)` of (4.23), (4.32) holds for
`t > t_0`; in particular `∫_Ω ψ φ G(u/φ) dx` is nonincreasing in time.

Encoding (for every triple `(φ, ψ, H)` of Theorem 4.2.2).
* `G` convex on `ℝ` and of class `C²`; `G''` is `deriv (deriv G)`.
* `u`: a classical solution of (4.23) on `(t_0, ∞)` (`IsDivClassicalSolutionFrom`, any initial
  value `u_0`), positive in `Ω × (t_0, ∞)`.
* (4.32): `HasDerivAt` of `t ↦ ∫_Ω ψ φ G(u/φ) dx` at every `t > t_0`, with the printed value;
  `∂_{x_i}(u/φ)` is the partial derivative of the time slice (`φ > 0` on `Ω̄ × ℝ`).
* "nonincreasing in time": antitone on `(t_0, ∞)`. -/
theorem lamlou_lem_4_3_1 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (hβ : 0 < β ∧ β < 1) (hA : IsCoeffX β Ω a b c p0)
    {φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {H : ℝ → ℝ}
    (hφ : IsParabolicHolderTwoPlus β Ω Set.univ φ) (hψ : IsParabolicHolderTwoPlus β Ω Set.univ ψ)
    (hH : (∃ M : ℝ, ∀ t, |H t| ≤ M) ∧ ∃ L : ℝ, ∀ t s, |H t - H s| ≤ L * |t - s| ^ (β / 2))
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) (hGconv : ConvexOn ℝ Set.univ G) {t₀ : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u)
    (hupos : ∀ X ∈ Ω ×ˢ Set.Ioi t₀, 0 < u X) :
    (∀ t, t₀ < t → HasDerivAt (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s)))
      (-∫ x in Ω, ψ (x, t) * φ (x, t) * deriv (deriv G) (u (x, t) / φ (x, t)) *
        ∑ i, ∑ j, a (x, t) i j *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1)) t) ∧
    AntitoneOn (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s))) (Set.Ioi t₀) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_4_3_1
      hΩ hβ hA hφ hψ hH h418 h419 hG hGconv hu hupos
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
