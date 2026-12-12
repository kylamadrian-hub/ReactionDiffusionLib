/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib

/-!
# Forced profiles and forced waves of speed `2`

For an environment `g : ℝ → ℝ` (nondecreasing, `g(−∞) = 1 − a`, `g(+∞) = 1`, `0 < a < 1`:
`IsEnvironment a g`), a *forced profile* of speed `2` is a positive bounded solution `U` of
`U'' + 2U' + U(g − U) = 0` on `ℝ` with `U(−∞) = 1 − a` (`IsForcedProfile`), and a *forced wave* is a
forced profile with `U(+∞) = 0` (`IsForcedWave`). These describe travelling waves
`u(t, x) = U(x − 2t)` of `u_t = u_xx + u(g(x − 2t) − u)` in the frame moving with the environment
(H. Berestycki, J. Fang, *Forced waves of the Fisher–KPP equation in a shifting environment*, J.
Differential Equations, 2018).

The equation is stated in integral form for `U'`, so that it makes sense for every
nondecreasing (hence locally bounded and measurable) `g`.
-/

public section

namespace ReactionDiffusionLib.ForcedWave

open Set Filter Topology MeasureTheory Asymptotics

/-- **The environment.** `g` is nondecreasing, `g(−∞) = 1 − a` and `g(+∞) = 1` for some
`a ∈ (0,1)`.

Measurability and boundedness of `g` follow from monotonicity and the two limits. -/
structure IsEnvironment (a : ℝ) (g : ℝ → ℝ) : Prop where
  /-- `0 < a`. -/
  pos : 0 < a
  /-- `a < 1`. -/
  lt_one : a < 1
  /-- `g` is nondecreasing. -/
  mono : Monotone g
  /-- `g(−∞) = 1 − a`. -/
  tendsto_atBot : Tendsto g atBot (𝓝 (1 - a))
  /-- `g(+∞) = 1`. -/
  tendsto_atTop : Tendsto g atTop (𝓝 1)

/-- **Forced-wave profile of speed `2`**: a positive, bounded solution `U` of
`U'' + 2U' + U(g − U) = 0` in `ℝ` with `U(−∞) = 1 − a`; no condition at `+∞` (the maximal
profile tends to `1` there, all the others tend to `0`).

`U ∈ W^{2,∞}_loc`: `U'` is the classical derivative of `U` everywhere, `U'` is continuous, and
the ODE holds in integral form, `U'(y₂) − U'(y₁) = ∫_{y₁}^{y₂} (−2U' − U(g − U))`. Continuity of
`U'` (and monotonicity of `g`, under `IsEnvironment`) makes the integrand locally bounded and
measurable, so the integral is genuine. -/
structure IsForcedProfile (a : ℝ) (g U U' : ℝ → ℝ) : Prop where
  /-- `U'` is the derivative of `U`. -/
  hasDerivAt : ∀ y, HasDerivAt U (U' y) y
  /-- `U'` is continuous. -/
  continuous_deriv : Continuous U'
  /-- `U'' = −2U' − U(g − U)`, in integral form. -/
  deriv_eq_integral : ∀ y₁ y₂,
    U' y₂ - U' y₁ = ∫ y in y₁..y₂, (-(2 * U' y) - U y * (g y - U y))
  /-- `U > 0`. -/
  pos : ∀ y, 0 < U y
  /-- `U` is bounded (above; below by `0`). -/
  bddAbove : ∃ C : ℝ, ∀ y, U y ≤ C
  /-- `U(−∞) = 1 − a`. -/
  tendsto_atBot : Tendsto U atBot (𝓝 (1 - a))

/-- **Forced wave** of speed `2`: a positive, bounded solution `U` of
`U'' + 2U' + U(g − U) = 0` in `ℝ` with `U(−∞) = 1 − a` and `U(+∞) = 0`, that is, a forced-wave
profile (`IsForcedProfile`) that tends to `0` at `+∞`. -/
structure IsForcedWave (a : ℝ) (g U U' : ℝ → ℝ) : Prop where
  /-- `U` is a positive bounded solution with `U(−∞) = 1 − a`. -/
  profile : IsForcedProfile a g U U'
  /-- `U(+∞) = 0`. -/
  tendsto_atTop : Tendsto U atTop (𝓝 0)

end ReactionDiffusionLib.ForcedWave
