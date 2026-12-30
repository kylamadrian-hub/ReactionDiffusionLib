/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVWaveConnecting

/-!
# Speeds of nonnegative traveling waves from `(k₁, k₂)` to `(1, 0)` (the set behind `c̃_LLW`)

Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts I: a
geometric optics approach* (arXiv:1908.05025v2), Remark 1.2, p. 2: "If the initial data
`(u, v)(0, x)` is a compact perturbation of `(1, 0)`, then there exists
`c̃_LLW ∈ [2√(dr(1 − b)), 2√(dr)]` such that the species `v` spreads at speed `c̃_LLW`." Liu–Liu–Lam
II (arXiv:1908.05026v3), p. 3, identifies `c̃_LLW` with the minimum speed of traveling waves
connecting `(k₁, k₂)` and `(1, 0)` (Li–Weinberger–Lewis 2005, Liang–Zhao 2007). The waves are those
of system (1) in the frame `x − ct`, `(k₁, k₂)` at `−∞`, `(1, 0)` at `+∞` (`v` invades to the right;
by `x ↦ −x` the same speeds describe the leftward invasion of Theorem 1.3, `c₃ = −c̃_LLW`).

## Main definitions

* `LiuLiuLam.I.llwTildeSpeeds`
-/

@[expose] public section

namespace LiuLiuLam.I

open ReactionDiffusionLib.Competition

/-- **Speeds of nonnegative waves `(k₁, k₂) → (1, 0)`** of `∂ₜu − ∂ₓₓu = u(1 − u − av)`,
`∂ₜv − d∂ₓₓv = rv(1 − bu − v)`, `k₁ = (1 − a)/(1 − ab)`, `k₂ = (1 − b)/(1 − ab)`. For
`0 < a, b < 1`, `c̃_LLW` is the infimum of this set. -/
def llwTildeSpeeds (d r a b : ℝ) : Set ℝ :=
  {c | ∃ U V : ℝ → ℝ,
    IsLVWaveConnecting 1 d 1 r 1 1 a b c ((1 - a) / (1 - a * b), (1 - b) / (1 - a * b)) (1, 0)
      U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ}

end LiuLiuLam.I

end
