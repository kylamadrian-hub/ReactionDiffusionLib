/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import ReactionDiffusionLib.Proof.Lemma9_23

/-!
# Gilbarg–Trudinger Lemma 9.23: a measure theoretic lemma on cubes

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., §9.8,
Lemma 9.23, p. 248.

Cubes (p. 247–248): "For any point `y ∈ ℝⁿ` and `R > 0` we shall denote by `K_R(y)` the open
cube, parallel to the coordinate axes, with center `y` and side length `2R`." Here
`K_R(y) = {x | ∀ i, |xᵢ − yᵢ| < R}`, written out in each statement.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_lemma_9_23`: (9.57)–(9.58) imply (9.59).
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open MeasureTheory

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Gilbarg–Trudinger Lemma 9.23** (p. 248). "Let `K₀` be a cube in `ℝⁿ`, `w ∈ L¹(K₀)`; and, for
`k ∈ ℝ`, set `Γ_k = {x ∈ K₀ | w(x) ≤ k}`. Suppose there exist positive constants `δ < 1` and `C`
such that (9.57) `sup_{K₀ ∩ K_{3r}(z)} (w − k) ≤ C`, whenever `k` and `K = K_r(z) ⊂ K₀` satisfy
(9.58) `|Γ_k ∩ K| ≥ δ|K|`. Then it follows that, for all `k`,
(9.59) `sup_{K₀} (w − k) ≤ C(1 + log(|Γ_k|/|K₀|)/log δ)`."

Encoding.
* `K₀ = K_{r₀}(z₀)` with `r₀ > 0` (an open cube; a closed cube differs by a null set, which
  changes neither the hypotheses nor the conclusion). The cubes `K_r(z)` of (9.58) have `r > 0`
  (p. 247: `K_R(y)` is defined for `R > 0`).
* `w ∈ L¹(K₀)`: `IntegrableOn w K₀`. The suprema of the `L¹` function `w − k` are essential
  suprema: the bounds are claimed for almost every point.
* `|·|` is Lebesgue measure; `|Γ_k|/|K₀|` is the quotient of the real measures (`|K₀| ∈ (0, ∞)`).
* The conclusion is stated for every `k` with `|Γ_k| > 0`. When `|Γ_k| = 0` the printed
  right-hand side is `+∞` (`log 0 = −∞`, `log δ < 0`) and (9.59) is empty; in Lean
  `Real.log 0 = 0`, so this case is excluded rather than given the value `C`.

Recorded deviations: no restriction on `n` (GT: `n ≥ 2`, p. 9). -/
theorem gt_lemma_9_23 {n : ℕ} {z₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IntegrableOn w {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀})
    {δ C : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C)
    (h957 : ∀ (k : ℝ) (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < r} ⊆
          {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀} →
        ENNReal.ofReal δ * volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < r} ≤
            volume ({x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k} ∩
              {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < r}) →
          ∀ᵐ x ∂(volume.restrict
              ({x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀} ∩
                {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < 3 * r})),
            w x - k ≤ C)
    (k : ℝ)
    (hk : 0 < volume {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k}) :
    ∀ᵐ x ∂(volume.restrict {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀}),
      w x - k ≤ C * (1 +
        Real.log
            ((volume {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k}).toReal /
              (volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀}).toReal) /
          Real.log δ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.gt_lemma_9_23 hr₀ hw hδ hδ1 hC h957 k hk
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.GilbargTrudinger

end
-- FROZEN_ANCHOR_SUFFIX_END
