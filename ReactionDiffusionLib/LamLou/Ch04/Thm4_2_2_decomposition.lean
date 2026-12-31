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
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import ReactionDiffusionLib.LamLou.Ch04.IsDivClassicalSolutionFrom
import ReactionDiffusionLib.Proof.LamLou_4_2_2_decomposition

/-!
# The decomposition `L²(Ω) = X¹(t) ⊕ X²(t)` (Lam–Lou, Theorem 4.2.2(2))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
4.2.2, assertion 2 (Decomposition) (p. 82). In the book: for `t ∈ ℝ` let (4.22)
`X¹(t) := span{φ(·, t)}` and `X²(t) := {v_0 ∈ L²(Ω) : ∫_Ω ψ(x, t) v_0(x) dx = 0}`. Both families
are forward-invariant: for `i ∈ {1, 2}`, `u_0 ∈ X^i(t_0) ⟹ u(·, t; u_0) ∈ X^i(t)` for all
`t ∈ [t_0, ∞)`, where `u = u(x, t; u_0)` is the classical solution of (4.23) with
`u(·, t_0) = u_0`. Moreover `X¹(t)` and `X²(t)` are complementary subspaces of `L²(Ω)`: (4.24)
`L²(Ω) = X¹(t) ⊕ X²(t)` for each `t ∈ ℝ`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_4_2_2_decomposition`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  4.2.2(2), (4.22)–(4.24), p. 82.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory TauCeti.PDE

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 4.2.2, assertion 2** (p. 82), forward invariance of `X¹(t)`, `X²(t)` and
`L²(Ω) = X¹(t) ⊕ X²(t)`.

Encoding (for every triple `(φ, ψ, H)` of Theorem 4.2.2).
* Forward invariance: for every classical solution `u` of (4.23) on `(t_0, ∞)` with initial value
  `u_0` in `L²(Ω)` (`IsDivClassicalSolutionFrom`):
  `X¹`: if `u_0 = k φ(·, t_0)` a.e. in `Ω`, then for each `t > t_0`, `u(·, t) = k' φ(·, t)` in `Ω`
  for some `k'`; `X²`: if `u_0 ∈ L²(Ω)` and `∫_Ω ψ(x, t_0) u_0 dx = 0`, then
  `∫_Ω ψ(x, t) u(x, t) dx = 0` for each `t > t_0` (`t = t_0` is the hypothesis).
* `L²(Ω) = X¹(t) ⊕ X²(t)`: every `f ∈ L²(Ω)` has exactly one `k ∈ ℝ` with
  `f − k φ(·, t) ∈ X²(t)` (equivalent to `X¹(t) + X²(t) = L²(Ω)` and `X¹(t) ∩ X²(t) = 0`, since
  `X¹(t)` is spanned by `φ(·, t) ≠ 0`). -/
theorem lamlou_thm_4_2_2_decomposition {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (hβ : 0 < β ∧ β < 1) (hA : IsCoeffX β Ω a b c p0)
    {φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {H : ℝ → ℝ}
    (hφ : IsParabolicHolderTwoPlus β Ω Set.univ φ) (hψ : IsParabolicHolderTwoPlus β Ω Set.univ ψ)
    (hH : (∃ M : ℝ, ∀ t, |H t| ≤ M) ∧ ∃ L : ℝ, ∀ t s, |H t - H s| ≤ L * |t - s| ^ (β / 2))
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) :
    (∀ (t₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u →
      ((∃ k : ℝ, ∀ᵐ x ∂(volume.restrict Ω), u₀ x = k * φ (x, t₀)) →
        ∀ t, t₀ < t → ∃ k : ℝ, ∀ x ∈ Ω, u (x, t) = k * φ (x, t)) ∧
      (MemLp u₀ 2 (volume.restrict Ω) → (∫ x in Ω, ψ (x, t₀) * u₀ x) = 0 →
        ∀ t, t₀ < t → (∫ x in Ω, ψ (x, t) * u (x, t)) = 0)) ∧
    ∀ (t : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ), MemLp f 2 (volume.restrict Ω) →
      ∃! k : ℝ, (∫ x in Ω, ψ (x, t) * (f x - k * φ (x, t))) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_4_2_2_decomposition hΩ hβ hA hφ hψ hH h418 h419
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
