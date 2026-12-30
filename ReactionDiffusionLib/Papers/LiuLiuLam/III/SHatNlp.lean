/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The nonlocally pulled speed `ŝ_nlp(c₁)`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), (1.6), p. 3: "`ŝ_nlp(c₁) := c₁/2 − √a₂₁ + (1 − a₂₁)/(c₁/2 − √a₂₁)`
if `c₁ ≤ 2(√a₂₁ + √(1 − a₂₁))`, `2√(1 − a₂₁)` otherwise."

## Main definitions

* `LiuLiuLam.III.sHatNlp`
-/

@[expose] public section

namespace LiuLiuLam.III

/-- **`ŝ_nlp(c₁)`** ((1.6), p. 3). Used for `c₁ = 2√(d₁r₁) > 2 > 2√a₂₁` (nonzero denominator). -/
noncomputable def sHatNlp (a₂₁ c₁ : ℝ) : ℝ :=
  if c₁ ≤ 2 * (Real.sqrt a₂₁ + Real.sqrt (1 - a₂₁)) then
    c₁ / 2 - Real.sqrt a₂₁ + (1 - a₂₁) / (c₁ / 2 - Real.sqrt a₂₁)
  else 2 * Real.sqrt (1 - a₂₁)

end LiuLiuLam.III

end
