/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave

/-!
# Speeds of nonnegative traveling waves from `(k₁, k₂)` to `(0, 1)` (the set behind `c_LLW`)

Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts I: a
geometric optics approach* (arXiv:1908.05025v2), Theorem 1.1 (Lewis et al.), p. 2: `c_LLW` is the
spreading speed of `(k₁, k₂)` into `(0, 1)`; Liu–Liu–Lam II (arXiv:1908.05026v3), p. 3: "It is shown
in [Li–Weinberger–Lewis 2005, Liang–Zhao 2007] that the spreading speed `c_LLW` (resp. `c̃_LLW`) is
identical to the minimum wave speed of traveling wave solution connecting the pair of equilibria
`(k₁, k₂)` and `(0, 1)` (resp. `(1, 0)`)." With `0 < b < 1`, `IsLVTravelingWave d r a b` connects
`(u⋆, v⋆) = (k₁, k₂)` to `(0, 1)`. The statements never use `c_LLW = inf` of this set as a number
(statements use only membership in this set).

## Main definitions

* `LiuLiuLam.I.llwSpeeds`
-/

@[expose] public section

namespace LiuLiuLam.I

open ReactionDiffusionLib

/-- **Speeds of nonnegative waves `(k₁, k₂) → (0, 1)`**: the `c` for which
`IsLVTravelingWave d r a b c U V` holds for some `U, V ≥ 0`. For `0 < a, b < 1`, `c_LLW` is the
infimum of this set. -/
def llwSpeeds (d r a b : ℝ) : Set ℝ :=
  {c | ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ}

end LiuLiuLam.I

end
