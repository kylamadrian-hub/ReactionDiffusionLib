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
import ReactionDiffusionLib.Proof.LamLou_4_2_2_harnack

/-!
# Harnack bounds for the Floquet bundle (Lam–Lou, Theorem 4.2.2(1))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
4.2.2, assertion 1 (p. 81), the Harnack principle. In the book: for some `C_1 > 1` independent
of `t`, (4.21) `1/C_1 ≤ φ(x, t) ≤ C_1` and `1/C_1 ≤ ψ(x, t) ≤ C_1` hold in `Ω × ℝ`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_4_2_2_harnack`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  4.2.2(1), (4.21), p. 81.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory TauCeti.PDE

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 4.2.2, assertion 1** (p. 81), the Harnack principle. In the book: for some
`C_1 > 1` independent of `t`, `1/C_1 ≤ φ(x, t) ≤ C_1` and `1/C_1 ≤ ψ(x, t) ≤ C_1` hold in
`Ω × ℝ`.

Encoding: for every triple `(φ, ψ, H)` of the class of Theorem 4.2.2 satisfying (4.18)–(4.19)
(by Theorem 4.2.2 there is exactly one). -/
theorem lamlou_thm_4_2_2_harnack {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (hβ : 0 < β ∧ β < 1) (hA : IsCoeffX β Ω a b c p0)
    {φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {H : ℝ → ℝ}
    (hφ : IsParabolicHolderTwoPlus β Ω Set.univ φ) (hψ : IsParabolicHolderTwoPlus β Ω Set.univ ψ)
    (hH : (∃ M : ℝ, ∀ t, |H t| ≤ M) ∧ ∃ L : ℝ, ∀ t s, |H t - H s| ≤ L * |t - s| ^ (β / 2))
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) :
    ∃ C1 : ℝ, 1 < C1 ∧ ∀ X ∈ Ω ×ˢ (Set.univ : Set ℝ),
      (1 / C1 ≤ φ X ∧ φ X ≤ C1) ∧ (1 / C1 ≤ ψ X ∧ ψ X ≤ C1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_4_2_2_harnack hΩ hβ hA hφ hψ hH h418 h419
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
