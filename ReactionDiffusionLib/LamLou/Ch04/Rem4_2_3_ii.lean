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
import ReactionDiffusionLib.Proof.LamLou_4_2_3_ii

/-!
# Exponential decay on `X_2`, time-independent case (Lam–Lou, Remark 4.2.3, second part)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark
4.2.3 (p. 85). In the book: in particular, some constants `C_2, γ > 0` give, for every `t > 0`
and every `u_0 ∈ X² ∩ C(Ω̄)`, the bound
`‖u(·, t)‖_{C(Ω̄)} ≤ C_2 e^{−(λ_1+γ)t} ‖u_0‖_{C(Ω̄)}` (`t ≥ 0`) for the solution
`u(·, t) = e^{−(L−c)t} u_0`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_4_2_3_ii`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark
  4.2.3, pp. 84–85.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory TauCeti.PDE

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 4.2.3**, second part (p. 85). Exponential decay of `e^{−(L−c)t}` on
`X² ∩ C(Ω̄)` at the rate `λ_1 + γ`, for time-independent coefficients.

Encoding (for every triple `(φ, ψ, H)` of Theorem 4.2.2, time-independent coefficients as in
`lamlou_rem_4_2_3_i`).
* `λ_1 = H(0)` and `X² = {v_0 : ∫_Ω ψ(x, 0) v_0 dx = 0}` (by `lamlou_rem_4_2_3_i`, `H ≡ λ_1` and
  `ψ(·, 0) = ψ_1`).
* `u(·, t) = e^{−(L−c)t} u_0`: any classical solution of `u_t + L u = c u`, `B u = 0` on
  `(0, ∞)` with initial value `u_0` (`IsDivClassicalSolutionFrom` with `H = 0`, `t_0 = 0`).
* The bound for `t > 0` (at `t = 0` our solutions are only constrained through the initial trace);
  sup norms through bounds `M`, as in `lamlou_thm_4_2_2_exponential_separation`. -/
theorem lamlou_rem_4_2_3_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (hβ : 0 < β ∧ β < 1) (hA : IsCoeffX β Ω a b c p0)
    (hat : ∀ x ∈ closure Ω, ∀ t : ℝ, a (x, t) = a (x, 0) ∧ b (x, t) = b (x, 0) ∧
      c (x, t) = c (x, 0)) (hp0t : ∀ x ∈ frontier Ω, ∀ t : ℝ, p0 (x, t) = p0 (x, 0))
    {φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {H : ℝ → ℝ}
    (hφ : IsParabolicHolderTwoPlus β Ω Set.univ φ) (hψ : IsParabolicHolderTwoPlus β Ω Set.univ ψ)
    (hH : (∃ M : ℝ, ∀ t, |H t| ≤ M) ∧ ∃ L : ℝ, ∀ t s, |H t - H s| ≤ L * |t - s| ^ (β / 2))
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) :
    ∃ C2 γ : ℝ, 0 < C2 ∧ 0 < γ ∧
      ∀ (u₀ : EuclideanSpace ℝ (Fin N) → ℝ), ContinuousOn u₀ (closure Ω) →
        (∫ x in Ω, ψ (x, 0) * u₀ x) = 0 →
      ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        IsDivClassicalSolutionFrom Ω a b c p0 (fun _ => 0) 0 u₀ u →
      ∀ M : ℝ, (∀ y ∈ closure Ω, |u₀ y| ≤ M) →
        ∀ t : ℝ, 0 < t → ∀ x ∈ closure Ω, |u (x, t)| ≤ C2 * Real.exp (-(H 0 + γ) * t) * M :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_4_2_3_ii hΩ hβ hA hat hp0t hφ hψ hH h418 h419
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
