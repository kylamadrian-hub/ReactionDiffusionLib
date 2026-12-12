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

/-!
# The heat kernel

The fundamental solution `G(t, x) = (4πt)^{−1/2} e^{−x²/(4t)}` of `∂_t − ∂_xx` on the line.
The formula is used for `t > 0`; for `t ≤ 0` the value is a junk value of the
real-number conventions (`Real.sqrt` of a nonpositive number is `0`, so `G(t, x) = 0`).
-/

@[expose] public section

namespace ReactionDiffusionLib

open Set Filter Topology MeasureTheory

/-- The heat kernel `G_t(x) = (4πt)^{−1/2} e^{−x²/(4t)}` of `∂_t − ∂_xx` (used for `t > 0`). -/
noncomputable def heatKernel (t x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)

end ReactionDiffusionLib

end
