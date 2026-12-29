/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Second component of the state invaded by Lotka–Volterra traveling waves

For the competition system `u_t = u_xx + u(1 − u − av)`, `v_t = dv_xx + rv(1 − v − bu)`, the state
`(u⋆, v⋆)` invaded by the traveling wave is `(1, 0)` if `b ≥ 1` and the coexistence state
`((1 − a)/(1 − ab), (1 − b)/(1 − ab))` if `b < 1`. Same definition as in the module
`ReactionDiffusionLib.LVTravelingWaves.LVWaveEntireDefs` of the public library.

## Main definitions

* `ReactionDiffusionLib.lvVStar`
-/

@[expose] public section

namespace ReactionDiffusionLib

/-- Second component of the state `(u⋆, v⋆)`: `0` if `b ≥ 1`, `(1 − b)/(1 − ab)` if `b < 1`. -/
noncomputable def lvVStar (a b : ℝ) : ℝ := if 1 ≤ b then 0 else (1 - b) / (1 - a * b)

end ReactionDiffusionLib

end
