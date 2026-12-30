/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.ENNReal.Basic

/-!
# The rate `ζ₁`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem C, (1.18), p. 7: "`ζ₁ = c₁/(2d₃) − √(r₃a₃₁/d₃)` for
`λ ≥ c₁/(2d₃)`, `ζ₁ = c₁/(2d₃) − √((c₁ − 2d₃λ)² + 4d₃r₃a₃₁)/(2d₃)` for `λ < c₁/(2d₃)`."

## Main definitions

* `LiuLiuLam.III.zeta1`
-/

@[expose] public section

namespace LiuLiuLam.III

open scoped ENNReal

/-- **`ζ₁`** ((1.18), p. 7) for `λ = lam ∈ (0,∞]`. -/
noncomputable def zeta1 (d₃ r₃ a₃₁ c₁ : ℝ) (lam : ℝ≥0∞) : ℝ :=
  if ENNReal.ofReal (c₁ / (2 * d₃)) ≤ lam then c₁ / (2 * d₃) - Real.sqrt (r₃ * a₃₁ / d₃)
  else c₁ / (2 * d₃) -
    Real.sqrt ((c₁ - 2 * d₃ * lam.toReal) ^ 2 + 4 * d₃ * r₃ * a₃₁) / (2 * d₃)

end LiuLiuLam.III

end
