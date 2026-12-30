/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.SharedDefs.HeatKernel

/-!
# Mild solutions of the Lotka–Volterra competition–diffusion system on `ℝ`

`IsLVMild d r a b u₀ v₀ u v`: `u`, `v` are measurable, nonnegative and bounded for `t > 0`, and
satisfy the Duhamel formulas of `u_t − u_xx = u(1 − u − av)`, `v_t − d v_xx = rv(1 − bu − v)` with
data `(u₀, v₀)` (the kernel of `∂_t − d∂_xx` at time `t` is `G_{dt}`). The data are only assumed
measurable and bounded where this class is used; no continuity at `t = 0` is built in.
-/

@[expose] public section

namespace ReactionDiffusionLib.Competition.Internal

open Set Filter Topology MeasureTheory

/-- Mild (Duhamel) solution of the competition–diffusion system `u_t − u_xx = u(1 − u − av)`,
`v_t − d v_xx = rv(1 − bu − v)` with data `(u₀, v₀)`: measurable, nonnegative and bounded for
`t > 0`, with the two Duhamel formulas. -/
def IsLVMild (d r a b : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ × ℝ → ℝ) : Prop :=
  Measurable u ∧ Measurable v ∧ (∀ t x, 0 < t → 0 ≤ u (t, x) ∧ 0 ≤ v (t, x)) ∧
    (∃ M : ℝ, ∀ t x, 0 < t → u (t, x) ≤ M ∧ v (t, x) ≤ M) ∧
    (∀ t x, 0 < t →
      u (t, x) = (∫ z, heatKernel t (x - z) * u₀ z) +
        ∫ τ in (0 : ℝ)..t, ∫ z, heatKernel (t - τ) (x - z) *
          (u (τ, z) * (1 - u (τ, z) - a * v (τ, z)))) ∧
    ∀ t x, 0 < t →
      v (t, x) = (∫ z, heatKernel (d * t) (x - z) * v₀ z) +
        ∫ τ in (0 : ℝ)..t, ∫ z, heatKernel (d * (t - τ)) (x - z) *
          (r * v (τ, z) * (1 - b * u (τ, z) - v (τ, z)))

end ReactionDiffusionLib.Competition.Internal

end
