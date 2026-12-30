/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.SatisfiesHInfty
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.LlwTildeSpeeds
public import Mathlib.Order.Filter.AtTopBot.Basic
import ReactionDiffusionLib.Proof.LiuLiuLam_I_Thm1_4

/-!
# Theorem 1.4: two fronts for `dr = 1`

Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts I: a
geometric optics approach* (arXiv:1908.05025v2), Theorem 1.4, p. 5: "Assume `dr = 1`. Let `(u, v)`
be the solution of (1) such that the initial data satisfies (H_∞). Then for each small `η > 0`,
`lim_{t→∞} sup_{x>(2+η)t} (|u(t,x)| + |v(t,x)|) = 0`,
`lim_{t→∞} sup_{(−c̃_LLW+η)t<x<(2−η)t} (|u(t,x) − k₁| + |v(t,x) − k₂|) = 0`,
`lim_{t→∞} sup_{x<(−c̃_LLW−η)t} (|u(t,x) − 1| + |v(t,x)|) = 0`, where `c̃_LLW` defines the spreading
speed of `(k₁, k₂)` into `(1, 0)` for the system (1) with `dr = 1` as given in Remark 1.2."

## Main statements

* `LiuLiuLam.I.thm1_4`
-/

public section

namespace LiuLiuLam.I

open Filter ReactionDiffusionLib.Competition

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Liu–Liu–Lam I, Theorem 1.4** (p. 5). "The solution of (1)": a bounded classical solution.
`c̃_LLW = inf W̃`, `W̃ = llwTildeSpeeds d r a b` (speeds of nonnegative waves `(k₁, k₂) → (1, 0)`),
is not introduced as a number: `c₋ > −c̃_LLW` is `∃ c₁ > −c₋, ∀ c' ∈ W̃, c₁ ≤ c'` and `c₋ < −c̃_LLW`
is `∃ c' ∈ W̃, c' < −c₋`. Limits for every admissible `c₋` and every `ε > 0` on the side of `2`. -/
theorem thm1_4 {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hdr : d * r = 1) (hH : SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (2 + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ cm : ℝ, (∃ c₁ > -cm, ∀ c' ∈ llwTildeSpeeds d r a b, c₁ ≤ c') →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x → x < (2 - ε) * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, (∃ c' ∈ llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.LiuLiuLam.I.thm1_4
      hd hr ha₀ ha₁ hb₀ hb₁ hdr hH hsol
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LiuLiuLam.I

end
-- FROZEN_ANCHOR_SUFFIX_END
