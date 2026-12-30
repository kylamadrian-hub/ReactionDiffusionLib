/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import ReactionDiffusionLib.Foundations.SharedDefs.IsClassicalC12

/-!
# Entire solutions of the Lotka–Volterra competition system

The two-species Lotka–Volterra competition system in a frame moving with speed `c`,

    u_t = u_yy + c u_y + u (1 − u − a v),
    v_t = d v_yy + c v_y + r v (1 − v − b u),

on the whole space-time `ℝ²`. The module `ReactionDiffusionLib.LVTravelingWaves.LVWaveEntireDefs`
imports and re-exports this definition.

## Main definitions

* `ReactionDiffusionLib.IsLVEntire`
-/

@[expose] public section

namespace ReactionDiffusionLib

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
