/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.SatisfiesHInfty
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.CNlp
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.LlwSpeeds
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.LlwTildeSpeeds
public import Mathlib.Order.Filter.AtTopBot.Basic
import ReactionDiffusionLib.Proof.LiuLiuLam_I_Thm1_3

/-!
# Theorem 1.3: three fronts for `dr > 1`

Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts I: a
geometric optics approach* (arXiv:1908.05025v2), Theorem 1.3, pp. 3–4: "Assume `dr > 1`. Let
`(u, v)` be any solution of (1) such that the initial data satisfies (H_∞). Then there exist
`c₁, c₂, c₃ ∈ ℝ` such that (a) `c₃ ≤ −2√(dr(1 − b)) < 0 < 2√(1 − a) ≤ c₂ ≤ 2 < c₁`; (b) For each
small `η > 0`, the following spreading results hold:
`lim_{t→∞} sup_{x>(c₁+η)t} (|u(t,x)| + |v(t,x)|) = 0`,
`lim_{t→∞} sup_{(c₂+η)t<x<(c₁−η)t} (|u(t,x)| + |v(t,x) − 1|) = 0`,
`lim_{t→∞} sup_{(c₃+η)t<x<(c₂−η)t} (|u(t,x) − k₁| + |v(t,x) − k₂|) = 0`,
`lim_{t→∞} sup_{x<(c₃−η)t} (|u(t,x) − 1| + |v(t,x)|) = 0`.
Precisely, the spreading speeds `c₁, c₂, c₃` can be determined as follows:
`c₁ = 2√(dr)`, `c₂ = max{c_LLW, c_nlp}`, `c₃ = −c̃_LLW`, where `c_LLW` (resp. `c̃_LLW`) is the
spreading speed of `(k₁, k₂)` into `(0, 1)` (resp. `(k₁, k₂)` into `(1, 0)`) as given in Theorem 1.1
(resp. Remark 1.2)." System (1), p. 1, with `d, r > 0` and "Throughout this paper we assume
`0 < a < 1` and `0 < b < 1`"; `(k₁, k₂) = ((1 − a)/(1 − ab), (1 − b)/(1 − ab))`.

## Main statements

* `LiuLiuLam.I.thm1_3`
-/

public section

namespace LiuLiuLam.I

open Filter ReactionDiffusionLib.Competition

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Liu–Liu–Lam I, Theorem 1.3** (pp. 3–4). "Any solution of (1)": a bounded classical solution
(`IsLVClassicalSolution`). The speeds are given by their printed values, `c₁ = 2√(dr)`; `c_LLW` and
`c̃_LLW` are not introduced as numbers: with `W = llwSpeeds d r a b`, `W̃ = llwTildeSpeeds d r a b`
(speeds of nonnegative waves), `c_LLW = inf W`, `c̃_LLW = inf W̃`, `c₂ = max{inf W, c_nlp}`,
`c₃ = −inf W̃`, and
* `c₃ ∈ ℝ` is `W̃ ≠ ∅` (some nonnegative wave `(k₁, k₂) → (1, 0)` exists); `c₃ ≤ −2√(dr(1 − b))` is
  `∀ c' ∈ W̃, 2√(dr(1 − b)) ≤ c'`; `2√(1 − a) ≤ c₂` is the disjunction
  `2√(1 − a) ≤ c_nlp ∨ ∀ c' ∈ W, 2√(1 − a) ≤ c'`; `c₂ ≤ 2` is
  `c_nlp ≤ 2 ∧ ∀ c > 2, ∃ c' ∈ W, c' < c` (so `W ≠ ∅`);
* `c₀ > c₂` is `c_nlp < c₀ ∧ ∃ c' ∈ W, c' < c₀`; `c₊ < c₂` is
  `c₊ < c_nlp ∨ ∃ c₁ > c₊, ∀ c' ∈ W, c₁ ≤ c'`; `c₋ > c₃` is `∃ c₁ > −c₋, ∀ c' ∈ W̃, c₁ ≤ c'`;
  `c₋ < c₃` is `∃ c' ∈ W̃, c' < −c₋` (exact for infima, attained or not). The limits at `(cᵢ ± η)t`
  are stated for every admissible `c₀, c₋, c₊` and every `ε > 0` on the `c₁` side (equivalent to
  "each small `η > 0`"); `lim sup … = 0` of a nonnegative quantity is written
  `∀ η > 0, eventually … ≤ η`. -/
theorem thm1_3 {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hdr : 1 < d * r) (hH : SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ((llwTildeSpeeds d r a b).Nonempty ∧
      (∀ c' ∈ llwTildeSpeeds d r a b, 2 * Real.sqrt (d * r * (1 - b)) ≤ c') ∧
      -(2 * Real.sqrt (d * r * (1 - b))) < 0 ∧ 0 < 2 * Real.sqrt (1 - a) ∧
      (2 * Real.sqrt (1 - a) ≤ cNlp d r a ∨
        ∀ c' ∈ llwSpeeds d r a b, 2 * Real.sqrt (1 - a) ≤ c') ∧
      (cNlp d r a ≤ 2 ∧ ∀ c > (2 : ℝ), ∃ c' ∈ llwSpeeds d r a b, c' < c) ∧
      2 < 2 * Real.sqrt (d * r)) ∧
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (2 * Real.sqrt (d * r) + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ c₀ : ℝ, cNlp d r a < c₀ → (∃ c' ∈ llwSpeeds d r a b, c' < c₀) →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
        x < (2 * Real.sqrt (d * r) - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
    (∀ cm cp : ℝ, (∃ c₁ > -cm, ∀ c' ∈ llwTildeSpeeds d r a b, c₁ ≤ c') →
      (cp < cNlp d r a ∨ ∃ c₁ > cp, ∀ c' ∈ llwSpeeds d r a b, c₁ ≤ c') →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x → x < cp * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, (∃ c' ∈ llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.LiuLiuLam.I.thm1_3
      hd hr ha₀ ha₁ hb₀ hb₁ hdr hH hsol
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LiuLiuLam.I

end
-- FROZEN_ANCHOR_SUFFIX_END
