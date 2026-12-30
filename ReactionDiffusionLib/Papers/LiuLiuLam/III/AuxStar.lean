/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.Order.Real

/-!
# The state `(u*, v*)` of the auxiliary system (1.11)

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Definition 1.8, p. 5: "`(u*, v*)` is the unique stable constant
equilibrium such that `v* > 0`" of (1.11): `∂ₜu − ∂ₓₓu = u(1 − a₂₁ − u − a₂₃v)`,
`∂ₜv − d₃∂ₓₓv = r₃v(1 − a₃₂u − v)`. Under (1.2) (`a₂₁ < 1`, `a₃₂ < 1`): if `a₂₃ ≥ 1 − a₂₁`, it is
`(0, 1)`; if `a₂₃ < 1 − a₂₁`, it is the coexistence state
`((1 − a₂₁ − a₂₃)/(1 − a₂₃a₃₂), (1 − a₃₂(1 − a₂₁))/(1 − a₂₃a₃₂))` (the two formulas agree at
`a₂₃ = 1 − a₂₁`).

## Main definitions

* `LiuLiuLam.III.auxStar`
-/

@[expose] public section

namespace LiuLiuLam.III

/-- **`(u*, v*)`** (Definition 1.8, p. 5): `(0, 1)` if `1 − a₂₁ ≤ a₂₃`, otherwise
`((1 − a₂₁ − a₂₃)/(1 − a₂₃a₃₂), (1 − a₃₂(1 − a₂₁))/(1 − a₂₃a₃₂))`. -/
noncomputable def auxStar (a₂₁ a₂₃ a₃₂ : ℝ) : ℝ × ℝ :=
  if 1 - a₂₁ ≤ a₂₃ then (0, 1)
  else ((1 - a₂₁ - a₂₃) / (1 - a₂₃ * a₃₂), (1 - a₃₂ * (1 - a₂₁)) / (1 - a₂₃ * a₃₂))

end LiuLiuLam.III

end
