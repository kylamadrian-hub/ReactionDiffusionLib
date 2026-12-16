/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
import ReactionDiffusionLib.Proof.Eq9_51

/-!
# Gilbarg–Trudinger (9.51): a mean value inequality for nonnegative subsolutions

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., §9.7,
p. 246, the unnumbered claim (9.51) after Corollary 9.21, under the standing setting (9.47)
(`Condition947`).

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_eq_9_51`: (9.51).
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open MeasureTheory Metric

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Gilbarg–Trudinger (9.51)** (p. 246). "Note that when we take `p = 1` in (9.48), we obtain
an extension of the mean value inequality for non-negative subharmonic functions, namely,
(9.51) `u(y) ≤ (C/Rⁿ) ∫_{B_R(y)} u` provided `Lu, u ≥ 0` in `B_R(y)` and `C = C(n, γ, νR²)`."

Encoding.
* `C` is chosen after `n`, `γ`, `K` and before all data; it serves every datum with
  `νR² ≤ K`.
* The function class is that of Theorem 9.20 on the ball itself: `u ∈ W^{2,n}(B_R(y))` and the
  setting (9.47) in `B_R(y)` (weaker than `u ∈ W^{2,n}(Ω)`, (9.47) in `Ω`, `B_R(y) ⊂ Ω`).
* `u(y)` is the value of the continuous representative (GT p. 220: by Corollary 7.11,
  `W^{2,n}_loc(Ω)` functions "are at least continuous in `Ω`"): `u` is continuous on `B_R(y)`.
* `Lu ≥ 0` and `u ≥ 0` almost everywhere in `B_R(y)` (for continuous `u` the second is
  equivalent to `u ≥ 0` everywhere in `B_R(y)`).
* `∫_{B_R(y)} u` is a Bochner integral; `u ∈ Lⁿ(B_R(y)) ⊆ L¹(B_R(y))`, so it is the true integral.
* `R > 0` (a ball has positive radius).

Recorded deviations: `n ≥ 1` (GT: `n ≥ 2`, p. 9); `aⁱʲ = aʲⁱ` and measurability of the
coefficients are not assumed. -/
theorem gt_eq_9_51 {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        0 < R → Condition947 (ball y R) a b c lam γ ν →
        HasW2pWeakDerivs (ball y R) n u Du D2u → ContinuousOn u (ball y R) →
        (∀ᵐ x ∂(volume.restrict (ball y R)), 0 ≤ strongOp a b c u Du D2u x) →
        (∀ᵐ x ∂(volume.restrict (ball y R)), 0 ≤ u x) →
        ν * R ^ 2 ≤ K →
        u y ≤ C / R ^ n * ∫ x in ball y R, u x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.gt_eq_9_51 hn γ K
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.GilbargTrudinger

end
-- FROZEN_ANCHOR_SUFFIX_END
