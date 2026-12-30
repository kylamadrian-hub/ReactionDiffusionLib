/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.ENNReal.Basic

/-!
# The speed `σ₃(λ)`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), (1.7), p. 4: "`σ₃(λ) := d₃λ + r₃/λ` if `0 < λ < √(r₃/d₃)`,
`σ₃(λ) := 2√(d₃r₃)` if `λ ≥ √(r₃/d₃)`" (for `λ ∈ (0,∞]`; `σ₃(∞) = 2√(d₃r₃)`).

## Main definitions

* `LiuLiuLam.III.sigma3`
-/

@[expose] public section

namespace LiuLiuLam.III

open scoped ENNReal

/-- **`σ₃(λ)`** ((1.7), p. 4) for `λ = lam ∈ (0,∞]`: `d₃λ + r₃/λ` if `λ < √(r₃/d₃)`, else
`2√(d₃r₃)`. -/
noncomputable def sigma3 (d₃ r₃ : ℝ) (lam : ℝ≥0∞) : ℝ :=
  if lam < ENNReal.ofReal (Real.sqrt (r₃ / d₃)) then d₃ * lam.toReal + r₃ / lam.toReal
  else 2 * Real.sqrt (d₃ * r₃)

end LiuLiuLam.III

end
