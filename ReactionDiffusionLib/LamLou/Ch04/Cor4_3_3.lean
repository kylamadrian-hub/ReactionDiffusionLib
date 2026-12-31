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
import ReactionDiffusionLib.Proof.LamLou_4_3_3

/-!
# Exponential separation via the relative entropy (Lam–Lou, Corollary 4.3.3)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Corollary 4.3.3
(p. 86). In the book: there are constants `C_2, γ > 0` such that
`‖u(·, t; u_0)‖_{C(Ω̄)} ≤ C_2 e^{−γ(t − t_0)} ‖u_0‖_{C(Ω̄)}` for every `t > t_0` and every
`u_0 ∈ X²(t_0) ∩ C(Ω̄)`.
(The same assertion as Theorem 4.2.2(3), proved again from Lemma 4.3.1.)

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_cor_4_3_3`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Corollary
  4.3.3, pp. 86–87; Theorem 4.2.2(3), p. 82.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory TauCeti.PDE

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Corollary 4.3.3** (p. 86). In the book: there are constants `C_2, γ > 0` such that
`‖u(·, t; u_0)‖_{C(Ω̄)} ≤ C_2 e^{−γ(t − t_0)} ‖u_0‖_{C(Ω̄)}` for every `t > t_0` and every
`u_0 ∈ X²(t_0) ∩ C(Ω̄)`.

Same statement as `lamlou_thm_4_2_2_exponential_separation` (the book proves it a second time).
Encoding (for every triple `(φ, ψ, H)` of Theorem 4.2.2).
* `u_0 ∈ X²(t_0) ∩ C(Ω̄)`: `u_0` continuous on `Ω̄` with `∫_Ω ψ(x, t_0) u_0 dx = 0`;
  `u(·, ·; u_0)`: any classical solution of (4.23) with initial value `u_0`
  (`IsDivClassicalSolutionFrom`).
* `‖w‖_{C(Ω̄)} = sup_{Ω̄} |w|`, without `sSup`: for every bound `M` of `|u_0|` on `Ω̄`,
  `|u(x, t)| ≤ C_2 e^{−γ(t − t_0)} M` for all `x ∈ Ω̄`.
* `C_2, γ` do not depend on `t_0, t, u_0`. -/
theorem lamlou_cor_4_3_3 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : ℝ}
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_cor_4_3_3 hΩ hβ hA hφ hψ hH h418 h419
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
