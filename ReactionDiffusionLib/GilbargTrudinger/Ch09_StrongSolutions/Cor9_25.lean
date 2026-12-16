/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
import ReactionDiffusionLib.Proof.Cor9_25

/-!
# Gilbarg–Trudinger Corollary 9.25: the Harnack inequality

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., §9.8,
Corollary 9.25, p. 250, under the standing setting (9.47) (`Condition947`). `Lu` is `strongOp`
evaluated with the weak derivatives of `u ∈ W^{2,n}(Ω)` (`HasW2pWeakDerivs`).

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_25`: the estimate (9.63).
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open MeasureTheory Metric

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Gilbarg–Trudinger Corollary 9.25** (p. 250). "Let `u ∈ W^{2,n}(Ω)` satisfy `Lu = 0`,
`u ≥ 0` in `Ω`. Then for any ball `B_{2R}(y) ⊂ Ω`, we have
(9.63) `sup_{B_R(y)} u ≤ C inf_{B_R(y)} u`,
where `C = C(n, γ, νR²)`."

Encoding.
* `C` is chosen after `n`, `γ`, `K` and before all data; it serves every datum with `νR² ≤ K`
  (equivalent to a function of `(n, γ, νR²)`, as for Theorem 9.20).
* `Lu = 0` and `u ≥ 0` almost everywhere in `Ω`.
* `sup` and `inf` are the essential supremum and infimum over `B_R(y)`: (9.63) is stated as
  `u(x) ≤ C u(x')` for almost every `x'` and then almost every `x` in `B_R(y)`, which is
  equivalent. For the continuous representative of `u` (Corollary 7.11, p. 220) these are the
  pointwise supremum and infimum over the open ball.

Recorded deviations: `n ≥ 1` (GT: `n ≥ 2`, p. 9); `Ω` is an open set, not necessarily connected
(GT's domain is connected, p. 9); `aⁱʲ = aʲⁱ` and measurability of the coefficients are not
assumed. -/
theorem gt_cor_9_25 {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x = 0) →
        (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u x) →
        ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K →
        ∀ᵐ x' ∂(volume.restrict (ball y R)), ∀ᵐ x ∂(volume.restrict (ball y R)),
          u x ≤ C * u x' :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.gt_cor_9_25 hn γ K
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.GilbargTrudinger

end
-- FROZEN_ANCHOR_SUFFIX_END
