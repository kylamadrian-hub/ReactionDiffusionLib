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
import ReactionDiffusionLib.Proof.LamLou_4_2_3_i

/-!
# Time-independent coefficients (Lam–Lou, Remark 4.2.3, first part)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark
4.2.3 (p. 84): when the coefficients of `L`, `B` and `c` do not depend on `t`, neither do `X_1`
and `X_2`; explicitly, the book gives `X_1 = span{φ_1}`,
`X_2 = {v_0 ∈ L²(Ω) : ∫_Ω φ_1 v_0 dx = 0}` and `H(t) = e^{−λ_1 t}`, where `λ_1`, `φ_1` are the
principal eigenvalue and positive eigenfunction of `L φ_1 = c(x) φ_1 + λ_1 φ_1` in `Ω`,
`B φ_1 = 0` on `∂Ω`, and `ψ_1` is the principal eigenfunction of the adjoint problem
`L* ψ_1 = c(x) ψ_1 + λ_1 ψ_1` in `Ω`, `B* ψ_1 = 0` on `∂Ω`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_4_2_3_i`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark
  4.2.3, pp. 84–85.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory TauCeti.PDE

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 4.2.3**, first part (p. 84). Time-independent coefficients: `X_1`, `X_2`
and `H` are independent of `t`.

Encoding (for every triple `(φ, ψ, H)` of Theorem 4.2.2).
* "independent of `t`": `a, b, c` on `Ω̄ × ℝ` and `p^0` on `∂Ω × ℝ` equal their values at `t = 0`.
* Conclusion: `H ≡ λ_1` for a constant `λ_1` (the book prints `H(t) = e^{−λ_1 t}`), and
  `φ(·, t) = φ(·, 0)`, `ψ(·, t) = ψ(·, 0)` on `Ω̄` for all `t`. Then by (4.18)–(4.19),
  `φ_1 := φ(·, 0) > 0` solves `L φ_1 = c φ_1 + λ_1 φ_1`, `B φ_1 = 0` and `ψ_1 := ψ(·, 0) > 0`
  solves the adjoint problem, so `λ_1` is the principal eigenvalue (the one with a positive
  eigenfunction), `X_1(t) = span{φ_1}` and `X_2(t) = {v_0 : ∫_Ω ψ_1 v_0 dx = 0}` for every `t`
  (the book prints `φ_1` in `X_2`; by (4.22) it is `ψ_1`). -/
theorem lamlou_rem_4_2_3_i {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : ℝ}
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
    ∃ lam1 : ℝ, (∀ t : ℝ, H t = lam1) ∧ (∀ x ∈ closure Ω, ∀ t : ℝ, φ (x, t) = φ (x, 0)) ∧
      ∀ x ∈ closure Ω, ∀ t : ℝ, ψ (x, t) = ψ (x, 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_4_2_3_i hΩ hβ hA hat hp0t hφ hψ hH h418 h419
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
