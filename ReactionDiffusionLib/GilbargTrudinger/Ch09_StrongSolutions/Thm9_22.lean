/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import ReactionDiffusionLib.Proof.Thm9_22

/-!
# Gilbarg–Trudinger Theorem 9.22: the weak Harnack inequality

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., §9.8,
Theorem 9.22, p. 246, under the standing setting (9.47) (`Condition947`). `Lu` is `strongOp`
evaluated with the weak derivatives of `u ∈ W^{2,n}(Ω)` (`HasW2pWeakDerivs`).

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_22`: the estimate (9.52).
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open MeasureTheory Metric
open scoped ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Gilbarg–Trudinger Theorem 9.22** (p. 246). "Let `u ∈ W^{2,n}(Ω)` satisfy `Lu ≤ f` in `Ω`,
where `f ∈ Lⁿ(Ω)`, and suppose that `u` is non-negative in a ball `B = B_{2R}(y) ⊂ Ω`. Then
(9.52) `((1/|B_R|) ∫_{B_R} u^p)^{1/p} ≤ C(inf_{B_R} u + (R/λ)‖f‖_{Lⁿ(B)})`
where `p` and `C` are positive constants depending only on `n`, `γ` and `νR²`."

Encoding.
* `p` and `C` are chosen after `n`, `γ`, `K` and before all data; they serve every datum with
  `νR² ≤ K`. (Since `ν` is only an upper bound in (9.47), this is equivalent to `p`, `C` being
  functions of `(n, γ, νR²)`.)
* `u ∈ W^{2,n}(Ω)` with weak derivatives `Du`, `D2u`; `Lu ≤ f` almost everywhere in `Ω`;
  `u ≥ 0` almost everywhere in `B` (p. 150, p. 219: pointwise relations involving weak
  derivatives hold almost everywhere).
* `inf_{B_R} u` is the essential infimum: the bound is claimed with `u(x')` in place of the
  infimum for almost every `x' ∈ B_R(y)`, which is equivalent. For the continuous representative
  of `u` (Corollary 7.11, p. 220) this is the pointwise infimum over the open ball.
* Both sides are read in `[0, ∞]`: `u^p` as `ENNReal.ofReal (u z) ^ p` (`u ≥ 0` a.e. on `B`), and
  `‖f‖_{Lⁿ(B)}` as `eLpNorm f n`; no integrability of `u^p` on `B_R` is presumed.
* `λ` in (9.52) is the strict-ellipticity constant `lam` of `Condition947`.

Recorded deviations: `n ≥ 1` (GT: `n ≥ 2`, p. 9); `Ω` is an open set, not necessarily connected
(GT's domain is connected, p. 9); `aⁱʲ = aʲⁱ` and measurability of the coefficients are not
assumed. -/
theorem gt_thm_9_22 {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x ≤ f x) →
        MemLp f n (volume.restrict Ω) →
        ball y (2 * R) ⊆ Ω → (∀ᵐ x ∂(volume.restrict (ball y (2 * R))), 0 ≤ u x) →
        ν * R ^ 2 ≤ K →
        ∀ᵐ x' ∂(volume.restrict (ball y R)),
          ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal (u z) ^ p) ^ p⁻¹ ≤
            ENNReal.ofReal C *
              (ENNReal.ofReal (u x') +
                ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.gt_thm_9_22 hn γ K
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.GilbargTrudinger

end
-- FROZEN_ANCHOR_SUFFIX_END
