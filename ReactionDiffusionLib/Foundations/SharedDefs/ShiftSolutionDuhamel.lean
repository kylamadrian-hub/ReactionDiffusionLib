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
public import ReactionDiffusionLib.Foundations.SharedDefs.HeatKernel

/-!
# Solutions of the KPP equation in a shifting environment

The shift `s(t) = 𝔰t − η ln(1 + t)` and the class `IsShiftSolution g s n₀ n` of solutions of

    n_t − n_xx = n (g(x − s(t)) − n),   n(0, ·) = n₀,

on `(0, ∞) × ℝ`: measurable, nonnegative, bounded for `t > 0`, and given by the Duhamel formula
`n(t) = G_t ∗ n₀ + ∫₀ᵗ G_{t−τ} ∗ [n(τ)(g(· − s(τ)) − n(τ))] dτ` for every `t > 0`.
-/

@[expose] public section

namespace ReactionDiffusionLib

open Set Filter Topology MeasureTheory

/-- The shift `s(t) = 𝔰t − η ln(1 + t)`. -/
noncomputable def shiftS (𝔰 η t : ℝ) : ℝ := 𝔰 * t - η * Real.log (1 + t)

/-- Solution of `n_t − n_xx = n(g(x − s(t)) − n)`, `n(0, ·) = n₀`, in the Duhamel sense:
measurable, nonnegative, bounded for `t > 0`, and
`n(t) = G_t ∗ n₀ + ∫₀ᵗ G_{t−τ} ∗ [n(τ)(g(· − s(τ)) − n(τ))] dτ` for every `t > 0`. -/
def IsShiftSolution (g s n₀ : ℝ → ℝ) (n : ℝ × ℝ → ℝ) : Prop :=
  Measurable n ∧ (∀ t x, 0 < t → 0 ≤ n (t, x)) ∧
    (∃ M : ℝ, ∀ t x, 0 < t → n (t, x) ≤ M) ∧
    ∀ t x, 0 < t →
      n (t, x) = (∫ z, heatKernel t (x - z) * n₀ z) +
        ∫ τ in (0 : ℝ)..t, ∫ z, heatKernel (t - τ) (x - z) * (n (τ, z) * (g (z - s τ) - n (τ, z)))

end ReactionDiffusionLib

end
