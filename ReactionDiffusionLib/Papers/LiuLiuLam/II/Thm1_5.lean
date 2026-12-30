/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.LlwTildeSpeeds
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.SatisfiesHLambda
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma1
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma2
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma3
public import Mathlib.Order.Filter.AtTopBot.Basic
import ReactionDiffusionLib.Proof.LiuLiuLam_II_Thm1_5

/-!
# Theorem 1.5: the Tang–Fife invasion mode, `σ₁ = σ₂`

Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts II:
exponentially decaying initial data* (arXiv:1908.05026v3), Theorem 1.5, p. 7: "Assume `σ₁ = σ₂`.
Let `(u, v)` be the solution of (1.1) such that the initial data satisfies (H_λ). Then for each
small `η > 0`, it holds that `lim_{t→∞} sup_{x>(σ₁+η)t} (|u(t,x)| + |v(t,x)|) = 0`,
`lim_{t→∞} sup_{(c₃+η)t<x<(σ₁−η)t} (|u(t,x) − k₁| + |v(t,x) − k₂|) = 0`,
`lim_{t→∞} sup_{x<(c₃−η)t} (|u(t,x) − 1| + |v(t,x)|) = 0`, where `c₃ = −max{c̃_LLW, σ₃}` and that
`c̃_LLW` is given in Remark 1.2."

## Main statements

* `LiuLiuLam.II.thm1_5`
-/

public section

namespace LiuLiuLam.II

open Filter ReactionDiffusionLib.Competition LiuLiuLam.I

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Liu–Liu–Lam II, Theorem 1.5** (p. 7). Conventions as in `LiuLiuLam.II.thm1_3`:
`c̃_LLW = inf W̃`, `W̃ = llwTildeSpeeds d r a b`; `c₋ > c₃ = −max{c̃_LLW, σ₃}` is
`−c₋ < σ₃ ∨ ∃ c₁ > −c₋, ∀ c' ∈ W̃, c₁ ≤ c'`, and `c₋ < c₃` is `σ₃ < −c₋ ∧ ∃ c' ∈ W̃, c' < −c₋`. -/
theorem thm1_5 {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hσ : sigma1 d r lvp = sigma2 lu) (hH : SatisfiesHLambda lu lvp lvm u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (sigma1 d r lvp + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ cm : ℝ,
      (-cm < sigma3 d r b lvm ∨ ∃ c₁ > -cm, ∀ c' ∈ llwTildeSpeeds d r a b, c₁ ≤ c') →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x →
        x < (sigma1 d r lvp - ε) * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, sigma3 d r b lvm < -cm → (∃ c' ∈ llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.LiuLiuLam.II.thm1_5
      hd hr ha₀ ha₁ hb₀ hb₁ hσ hH hsol
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LiuLiuLam.II

end
-- FROZEN_ANCHOR_SUFFIX_END
