/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import ReactionDiffusionLib.Foundations.SharedDefs.IsClassicalC12

/-!
# Travelling waves and entire solutions of the Lotka–Volterra competition system

The two-species Lotka–Volterra competition system in a frame moving with speed `c`,

    u_t = u_yy + c u_y + u (1 − u − a v),
    v_t = d v_yy + c v_y + r v (1 − v − b u),

with `d, r > 0`, and its constant states.

* `lvUStar a b`, `lvVStar a b`: the state `(u⋆, v⋆)` invaded by the travelling wave, namely
  `(1, 0)` if `b ≥ 1` and the coexistence state `((1 − a)/(1 − ab), (1 − b)/(1 − ab))` if
  `b < 1`.
* `IsLVTravelingWave d r a b c U V`: `(U, V)` is a `C²` travelling wave of speed `c`, i.e. a
  solution of `U'' + cU' + U(1 − U − aV) = 0`, `dV'' + cV' + rV(1 − V − bU) = 0` on `ℝ` with
  `(U, V) → (u⋆, v⋆)` at `−∞` and `(U, V) → (0, 1)` at `+∞`.
* `IsLVEntire d r a b c u v`: `(u, v)` is a classical (`C^{1,2}`) solution of the system above
  on the whole space-time `ℝ²`.
-/

@[expose] public section

namespace ReactionDiffusionLib

open Set Filter Topology MeasureTheory

/-- First component of the state `(u⋆, v⋆)`: `1` if `b ≥ 1`, `(1 − a)/(1 − ab)` if `b < 1`. -/
noncomputable def lvUStar (a b : ℝ) : ℝ := if 1 ≤ b then 1 else (1 - a) / (1 - a * b)

/-- Second component of the state `(u⋆, v⋆)`: `0` if `b ≥ 1`, `(1 − b)/(1 − ab)` if `b < 1`. -/
noncomputable def lvVStar (a b : ℝ) : ℝ := if 1 ≤ b then 0 else (1 - b) / (1 - a * b)

/-- A `C²` travelling wave of speed `c` of the Lotka–Volterra competition system:
`U'' + cU' + U(1 − U − aV) = 0`, `dV'' + cV' + rV(1 − V − bU) = 0`, connecting
`(u⋆, v⋆)` at `−∞` to `(0, 1)` at `+∞`. -/
def IsLVTravelingWave (d r a b c : ℝ) (U V : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
    (∀ ξ, deriv (deriv U) ξ + c * deriv U ξ + U ξ * (1 - U ξ - a * V ξ) = 0) ∧
    (∀ ξ, d * deriv (deriv V) ξ + c * deriv V ξ + r * V ξ * (1 - V ξ - b * U ξ) = 0) ∧
    Tendsto U atBot (𝓝 (lvUStar a b)) ∧ Tendsto V atBot (𝓝 (lvVStar a b)) ∧
    Tendsto U atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 1)

/-- An entire classical solution of the Lotka–Volterra competition system in the moving frame:
`u_t = u_yy + cu_y + u(1 − u − av)`, `v_t = dv_yy + cv_y + rv(1 − v − bu)` on `ℝ²`. -/
def IsLVEntire (d r a b c : ℝ) (u v : ℝ × ℝ → ℝ) : Prop :=
  IsClassicalC12 u ∧ IsClassicalC12 v ∧
    (∀ t y, deriv (fun s => u (s, y)) t =
      deriv (deriv (fun z => u (t, z))) y + c * deriv (fun z => u (t, z)) y +
        u (t, y) * (1 - u (t, y) - a * v (t, y))) ∧
    ∀ t y, deriv (fun s => v (s, y)) t =
      d * deriv (deriv (fun z => v (t, z))) y + c * deriv (fun z => v (t, z)) y +
        r * v (t, y) * (1 - v (t, y) - b * u (t, y))

end ReactionDiffusionLib

end
