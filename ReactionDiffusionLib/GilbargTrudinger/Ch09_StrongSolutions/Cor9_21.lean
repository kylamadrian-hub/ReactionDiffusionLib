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
import ReactionDiffusionLib.Proof.Cor9_21

/-!
# Gilbarg–Trudinger Corollary 9.21: the local maximum principle for supersolutions and solutions

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., §9.7,
Corollary 9.21, p. 246, under the standing setting (9.47) (`Condition947`). `Lu` is `strongOp`
evaluated with the weak derivatives of `u ∈ W^{2,n}(Ω)` (`HasW2pWeakDerivs`).

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_21`: the estimate (9.50), its `−u` form for
  `Lu ≤ f` and its `|u|` form for `Lu = f`.
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open MeasureTheory Metric
open scoped ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Gilbarg–Trudinger Corollary 9.21** (p. 246). "Let `u ∈ W^{2,n}(Ω)` and suppose `Lu ≤ f`,
(`= f`), where `f ∈ Lⁿ(Ω)`. Then, for any ball `B = B_{2R}(y) ⊂ Ω` and `p > 0`, we have
(9.50) `sup_{B_R(y)} −u, (|u|) ≤ C{((1/|B|) ∫_B (u⁻)^p, (|u|^p))^{1/p} + (R/λ)‖f‖_{Lⁿ(B)}}`
where `C = C(n, γ, νR², p)`."

The printed statement carries two readings, `Lu ≤ f` with `sup −u` and `(u⁻)^p`, and (in
parentheses) `Lu = f` with `sup |u|` and `|u|^p`; they are the two conjuncts, with one constant.

Encoding (as in `gt_thm_9_20`).
* `C` is chosen after `n`, `γ`, `K`, `p` and before all data; it serves every datum with
  `νR² ≤ K`.
* The suprema are essential suprema over `B_R(y)` (bound for almost every `x`); both sides are
  read in `[0, ∞]`.
* `(u⁻)^p`: GT writes `u⁻ = min{u, 0}` (p. 152), so `(u⁻)^p` is read as `|u⁻|^p = ((−u)⁺)^p`,
  i.e. `ENNReal.ofReal (-u z) ^ p` (the reading given by "replacement of `u` with `−u`", p. 245).
* `λ` is the strict-ellipticity constant `lam` of `Condition947`.

Recorded deviations: `n ≥ 1` (GT: `n ≥ 2`, p. 9); `Ω` is an open set, not necessarily connected
(GT's domain is connected, p. 9); `aⁱʲ = aʲⁱ` and measurability of the coefficients are not
assumed. -/
theorem gt_cor_9_21 {n : ℕ} (hn : 0 < n) (γ K p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x ≤ f x) →
        MemLp f n (volume.restrict Ω) →
        ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K →
        ∀ᵐ x ∂(volume.restrict (ball y R)),
          ENNReal.ofReal (-u x) ≤ ENNReal.ofReal C *
            (((volume (ball y (2 * R)))⁻¹ *
                ∫⁻ z in ball y (2 * R), ENNReal.ofReal (-u z) ^ p) ^ p⁻¹ +
              ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R))))) ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x = f x) →
        MemLp f n (volume.restrict Ω) →
        ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K →
        ∀ᵐ x ∂(volume.restrict (ball y R)),
          ENNReal.ofReal |u x| ≤ ENNReal.ofReal C *
            (((volume (ball y (2 * R)))⁻¹ *
                ∫⁻ z in ball y (2 * R), ENNReal.ofReal |u z| ^ p) ^ p⁻¹ +
              ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.gt_cor_9_21 hn γ K p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.GilbargTrudinger

end
-- FROZEN_ANCHOR_SUFFIX_END
