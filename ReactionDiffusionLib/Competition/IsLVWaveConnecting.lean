/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Real

/-!
# Traveling waves of a two-species Lotka–Volterra system with general coefficients and end states

Profiles `(U, V)(x − ct)` of `∂ₜu − d₁∂ₓₓu = r₁u(κ₁ − u − a₁v)`, `∂ₜv − d₂∂ₓₓv = r₂v(κ₂ − a₂u − v)`:
`d₁U'' + cU' + r₁U(κ₁ − U − a₁V) = 0`, `d₂V'' + cV' + r₂V(κ₂ − a₂U − V) = 0`,
`(U, V)(−∞) = E⁻`, `(U, V)(+∞) = E⁺`.

Used for (i) Q. Liu, S. Liu, K.-Y. Lam, arXiv:1908.05025v2 (Remark 1.2, p. 2) and arXiv:1908.05026v3
(Remark 1.2, p. 2, and p. 3: "`c̃_LLW` is identical to the minimum wave speed of traveling wave
solution connecting the pair of equilibria `(k₁, k₂)` and `(1, 0)`"): `d₁ = 1`, `d₂ = d`, `r₁ = 1`,
`r₂ = r`, `κ₁ = κ₂ = 1`, `a₁ = a`, `a₂ = b`, `E⁻ = (k₁, k₂)`, `E⁺ = (1, 0)`; (ii) Q. Liu, S. Liu,
K.-Y. Lam, arXiv:1910.04217v2, Definition 1.8, p. 5, system (1.11):
"`∂ₜu − ∂ₓₓu = u(1 − a₂₁ − u − a₂₃v)`, `∂ₜv − d₃∂ₓₓv = r₃v(1 − a₃₂u − v)`", `E⁺ = (1 − a₂₁, 0)`,
`E⁻ = (u*, v*)`. The existing `IsLVTravelingWave` (end states `(u⋆, v⋆)` and `(0, 1)`, normalised
coefficients) covers neither.

## Main definitions

* `ReactionDiffusionLib.Competition.IsLVWaveConnecting`
-/

@[expose] public section

namespace ReactionDiffusionLib.Competition

open Filter Topology

/-- **Traveling wave of speed `c` from `E⁻` to `E⁺`** of the two-species Lotka–Volterra system with
diffusion rates `d₁, d₂`, growth rates `r₁, r₂`, carrying capacities `κ₁, κ₂` and competition
coefficients `a₁, a₂`: `U, V ∈ C²`, `d₁U'' + cU' + r₁U(κ₁ − U − a₁V) = 0`,
`d₂V'' + cV' + r₂V(κ₂ − a₂U − V) = 0`, `(U, V)(−∞) = E⁻`, `(U, V)(+∞) = E⁺`. No sign condition. -/
def IsLVWaveConnecting (d₁ d₂ r₁ r₂ κ₁ κ₂ a₁ a₂ c : ℝ) (Eminus Eplus : ℝ × ℝ)
    (U V : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
    (∀ ξ, d₁ * deriv (deriv U) ξ + c * deriv U ξ + r₁ * U ξ * (κ₁ - U ξ - a₁ * V ξ) = 0) ∧
    (∀ ξ, d₂ * deriv (deriv V) ξ + c * deriv V ξ + r₂ * V ξ * (κ₂ - a₂ * U ξ - V ξ) = 0) ∧
    Tendsto U atBot (𝓝 Eminus.1) ∧ Tendsto V atBot (𝓝 Eminus.2) ∧
    Tendsto U atTop (𝓝 Eplus.1) ∧ Tendsto V atTop (𝓝 Eplus.2)

end ReactionDiffusionLib.Competition

end
