/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.SharedDefs.HeatKernel
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Mild solutions of the `n`-species Lotka–Volterra competition–diffusion system on `ℝ`

`IsLVnMild d r A u₀ u`: every component `u i` is measurable, nonnegative and bounded for `t > 0`,
and satisfies the Duhamel formula of `∂ₜuᵢ − dᵢ∂ₓₓuᵢ = rᵢuᵢ(1 − Σⱼ Aᵢⱼuⱼ)` with data `u₀ i` (the
kernel of `∂ₜ − dᵢ∂ₓₓ` at time `t` is `G_{dᵢt}`). The data are only assumed measurable and bounded
where this class is used; no continuity at `t = 0` is built in.
-/

@[expose] public section

namespace ReactionDiffusionLib.Competition.Internal.N

open Set Filter Topology MeasureTheory

/-- Mild (Duhamel) solution of the `n`-species competition–diffusion system
`∂ₜuᵢ − dᵢ∂ₓₓuᵢ = rᵢuᵢ(1 − Σⱼ Aᵢⱼuⱼ)` with data `u₀`: every component is measurable, nonnegative
and bounded for `t > 0`, and satisfies its Duhamel formula. -/
def IsLVnMild {n : ℕ} (d r : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (u₀ : Fin n → ℝ → ℝ)
    (u : Fin n → ℝ × ℝ → ℝ) : Prop :=
  ∀ i : Fin n, Measurable (u i) ∧ (∀ t x, 0 < t → 0 ≤ u i (t, x)) ∧
    (∃ M : ℝ, ∀ t x, 0 < t → u i (t, x) ≤ M) ∧
    ∀ t x, 0 < t →
      u i (t, x) = (∫ z, heatKernel (d i * t) (x - z) * u₀ i z) +
        ∫ τ in (0 : ℝ)..t, ∫ z, heatKernel (d i * (t - τ)) (x - z) *
          (r i * u i (τ, z) * (1 - ∑ j, A i j * u j (τ, z)))

end ReactionDiffusionLib.Competition.Internal.N

end
