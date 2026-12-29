/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import ReactionDiffusionLib.LVTravelingWaves.LvUStar
public import ReactionDiffusionLib.LVTravelingWaves.LvVStar

/-!
# Traveling waves of the Lotka–Volterra competition system

The two-species Lotka–Volterra competition system `u_t = u_xx + u(1 − u − av)`,
`v_t = dv_xx + rv(1 − v − bu)` with `d, r > 0`. A traveling wave of speed `c` is a pair of
profiles `(U, V)` with `(u, v)(t, x) = (U, V)(x − ct)`. Same definition as in the module
`ReactionDiffusionLib.LVTravelingWaves.LVWaveEntireDefs` of the public library.

## Main definitions

* `ReactionDiffusionLib.IsLVTravelingWave`
-/

@[expose] public section

namespace ReactionDiffusionLib

open Filter Topology

/-- A `C²` travelling wave of speed `c` of the Lotka–Volterra competition system:
`U'' + cU' + U(1 − U − aV) = 0`, `dV'' + cV' + rV(1 − V − bU) = 0`, connecting
`(u⋆, v⋆)` at `−∞` to `(0, 1)` at `+∞`. -/
def IsLVTravelingWave (d r a b c : ℝ) (U V : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
    (∀ ξ, deriv (deriv U) ξ + c * deriv U ξ + U ξ * (1 - U ξ - a * V ξ) = 0) ∧
    (∀ ξ, d * deriv (deriv V) ξ + c * deriv V ξ + r * V ξ * (1 - V ξ - b * U ξ) = 0) ∧
    Tendsto U atBot (𝓝 (lvUStar a b)) ∧ Tendsto V atBot (𝓝 (lvVStar a b)) ∧
    Tendsto U atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 1)

end ReactionDiffusionLib

end
