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
import ReactionDiffusionLib.Proof.LamLou_4_3_2

/-!
# The relative entropy inequality for convex `G` (Lam–Lou, Remark 4.3.2)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark
4.3.2 (p. 86). In the book: for a general convex `G : ℝ → ℝ`, `G'` is nondecreasing and `G''`
exists a.e., and (4.32) then holds with `≤` in place of `=` (the book refers to Problem 4.4.4).

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_4_3_2`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark
  4.3.2, p. 86; Lemma 4.3.1, p. 85; Problem 4.4.4, p. 91.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory TauCeti.PDE

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 4.3.2** (p. 86). For convex `G`, (4.32) holds with `≤`.

Encoding (for every triple `(φ, ψ, H)` of Theorem 4.2.2, `u` as in `lamlou_lem_4_3_1`).
* `G` convex on `ℝ` (hence continuous), no differentiability; `G''` is the derivative of the
  right derivative `G'_+(s) = derivWithin G (Ioi s) s`, which is monotone on `ℝ`, hence
  differentiable a.e.: this is the book's a.e. `G''` (the junk value `0` on the null set where it
  does not exist only weakens the right-hand side).
* "`d/dt ∫ ≤ −∫ …`" in integrated form (for non-`C¹` `G` the time derivative need not exist): for
  `t_0 < t_1 ≤ t_2`, `I(t_2) − I(t_1) ≤ −∫_{t_1}^{t_2} ∫_Ω ψ φ G''(u/φ) a^{ij} ∂_i(u/φ) ∂_j(u/φ)
  dx dt`, where `I(t) = ∫_Ω ψ φ G(u/φ) dx`. -/
theorem lamlou_rem_4_3_2 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (hβ : 0 < β ∧ β < 1) (hA : IsCoeffX β Ω a b c p0)
    {φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {H : ℝ → ℝ}
    (hφ : IsParabolicHolderTwoPlus β Ω Set.univ φ) (hψ : IsParabolicHolderTwoPlus β Ω Set.univ ψ)
    (hH : (∃ M : ℝ, ∀ t, |H t| ≤ M) ∧ ∃ L : ℝ, ∀ t s, |H t - H s| ≤ L * |t - s| ^ (β / 2))
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    {G : ℝ → ℝ} (hGconv : ConvexOn ℝ Set.univ G) {t₀ : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u)
    (hupos : ∀ X ∈ Ω ×ˢ Set.Ioi t₀, 0 < u X) :
    ∀ t₁ t₂ : ℝ, t₀ < t₁ → t₁ ≤ t₂ →
      (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s))) t₂ -
          (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s))) t₁ ≤
        -∫ t in t₁..t₂, ∫ x in Ω, ψ (x, t) * φ (x, t) * deriv (fun s => derivWithin G (Set.Ioi s) s)
          (u (x, t) / φ (x, t)) *
        ∑ i, ∑ j, a (x, t) i j *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_4_3_2 hΩ hβ hA hφ hψ hH h418 h419 hGconv hu hupos
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
