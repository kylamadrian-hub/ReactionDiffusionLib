/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.LlwSpeeds
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.LlwTildeSpeeds
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.SatisfiesHLambda
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma1
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma2
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma3
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.CHatNlp
public import Mathlib.Order.Filter.AtTopBot.Basic
import ReactionDiffusionLib.Proof.LiuLiuLam_II_Thm1_3

/-!
# Theorem 1.3: three fronts for exponentially decaying data, `σ₁ > σ₂`

Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts II:
exponentially decaying initial data* (arXiv:1908.05026v3), Theorem 1.3, p. 6: "Assume `σ₁ > σ₂`.
Let `(u, v)` be the solution of (1.1) such that the initial data satisfies (H_λ). Then there exist
`c₁, c₂, c₃ ∈ ℝ` such that `c₃ < 0 < c₂ < c₁`, and for each small `η > 0`, the following spreading
results hold: `lim_{t→∞} sup_{x>(c₁+η)t} (|u(t,x)| + |v(t,x)|) = 0`,
`lim_{t→∞} sup_{(c₂+η)t<x<(c₁−η)t} (|u(t,x)| + |v(t,x) − 1|) = 0`,
`lim_{t→∞} sup_{(c₃+η)t<x<(c₂−η)t} (|u(t,x) − k₁| + |v(t,x) − k₂|) = 0`,
`lim_{t→∞} sup_{x<(c₃−η)t} (|u(t,x) − 1| + |v(t,x)|) = 0`. (1.4)
Precisely, the spreading speeds `c₃ < 0 < c₂ < c₁` can be determined as follows: `c₁ = σ₁`,
`c₂ = max{c_LLW, ĉ_nlp}`, `c₃ = −max{c̃_LLW, σ₃}`, (1.5) where `c_LLW` (resp. `c̃_LLW`) is given in
Theorem 1.1 (resp. Remark 1.2)". System (1.1), p. 1, "with `a, b ∈ (0,1)`", `d, r > 0`;
`(k₁, k₂) = ((1 − a)/(1 − ab), (1 − b)/(1 − ab))`.

## Main statements

* `LiuLiuLam.II.thm1_3`
-/

public section

namespace LiuLiuLam.II

open Filter ReactionDiffusionLib.Competition LiuLiuLam.I

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Liu–Liu–Lam II, Theorem 1.3** (p. 6). "The solution of (1.1)": a bounded classical solution.
`(H_λ)` with rates `lu, lvp, lvm`; `σ₁ = sigma1 d r lvp`, `σ₂ = sigma2 lu`, `σ₃ = sigma3 d r b lvm`,
`ĉ_nlp = cHatNlp a σ₁ lu`. `c_LLW = inf W`, `c̃_LLW = inf W̃` (`W = llwSpeeds d r a b`,
`W̃ = llwTildeSpeeds d r a b`: speeds of nonnegative waves; p. 3 of the paper identifies the
spreading speeds of Theorem 1.1/Remark 1.2 with these minimal wave speeds) are not introduced as
numbers:
* `c₃ ∈ ℝ`: `W̃ ≠ ∅` (some nonnegative wave `(k₁, k₂) → (1, 0)` exists); `c₃ < 0`:
  `0 < σ₃ ∨ ∃ c₁ > 0, ∀ c' ∈ W̃, c₁ ≤ c'`; `0 < c₂`: `0 < ĉ_nlp ∨ ∃ c₁ > 0, ∀ c' ∈ W, c₁ ≤ c'`;
  `c₂ < c₁`: `ĉ_nlp < σ₁ ∧ ∃ c' ∈ W, c' < σ₁`;
* `c₀ > c₂`: `ĉ_nlp < c₀ ∧ ∃ c' ∈ W, c' < c₀`; `c₊ < c₂`:
  `c₊ < ĉ_nlp ∨ ∃ c₁ > c₊, ∀ c' ∈ W, c₁ ≤ c'`; `c₋ > c₃`:
  `−c₋ < σ₃ ∨ ∃ c₁ > −c₋, ∀ c' ∈ W̃, c₁ ≤ c'`; `c₋ < c₃`: `σ₃ < −c₋ ∧ ∃ c' ∈ W̃, c' < −c₋`. Under
  `σ₁ > σ₂ ≥ 2` the closed forms in `ĉ_nlp` have nonzero denominators (`σ₁/2 > 1 > √a`, and
  `λ̃_nlp > 0` because `λ_u(σ₁ − λ_u) > 1 > a` when `σ₁ ≥ 2λ_u`). Limits for every admissible
  `c₀, c₋, c₊` and every `ε > 0` on the `c₁` side (equivalent to "each small `η > 0`"). -/
theorem thm1_3 {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hσ : sigma2 lu < sigma1 d r lvp) (hH : SatisfiesHLambda lu lvp lvm u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ((llwTildeSpeeds d r a b).Nonempty ∧
      (0 < sigma3 d r b lvm ∨ ∃ c₁ > (0 : ℝ), ∀ c' ∈ llwTildeSpeeds d r a b, c₁ ≤ c') ∧
      (0 < cHatNlp a (sigma1 d r lvp) lu ∨ ∃ c₁ > (0 : ℝ), ∀ c' ∈ llwSpeeds d r a b, c₁ ≤ c') ∧
      (cHatNlp a (sigma1 d r lvp) lu < sigma1 d r lvp ∧
        ∃ c' ∈ llwSpeeds d r a b, c' < sigma1 d r lvp)) ∧
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (sigma1 d r lvp + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ c₀ : ℝ, cHatNlp a (sigma1 d r lvp) lu < c₀ → (∃ c' ∈ llwSpeeds d r a b, c' < c₀) →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
        x < (sigma1 d r lvp - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
    (∀ cm cp : ℝ,
      (-cm < sigma3 d r b lvm ∨ ∃ c₁ > -cm, ∀ c' ∈ llwTildeSpeeds d r a b, c₁ ≤ c') →
      (cp < cHatNlp a (sigma1 d r lvp) lu ∨ ∃ c₁ > cp, ∀ c' ∈ llwSpeeds d r a b, c₁ ≤ c') →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x → x < cp * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, sigma3 d r b lvm < -cm → (∃ c' ∈ llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.LiuLiuLam.II.thm1_3
      hd hr ha₀ ha₁ hb₀ hb₁ hσ hH hsol
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LiuLiuLam.II

end
-- FROZEN_ANCHOR_SUFFIX_END
