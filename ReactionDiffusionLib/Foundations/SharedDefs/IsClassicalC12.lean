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
# Classical `C^{1,2}` functions on `ℝ²`

`IsClassicalC12 w`: the function `w(t, y)` on `ℝ × ℝ` is continuous, has partial derivatives
`w_t`, `w_y`, `w_yy` at every point, and these are continuous on `ℝ²`. This is the regularity
class of classical solutions of second-order parabolic equations in one space dimension.
-/

@[expose] public section

namespace ReactionDiffusionLib

open Set Filter Topology MeasureTheory

/-- Classical regularity on `ℝ²`: `w`, `w_t`, `w_y`, `w_yy` exist and are continuous. -/
def IsClassicalC12 (w : ℝ × ℝ → ℝ) : Prop :=
  Continuous w ∧ (∀ t y, DifferentiableAt ℝ (fun s => w (s, y)) t) ∧
    (∀ t y, DifferentiableAt ℝ (fun z => w (t, z)) y) ∧
    (∀ t y, DifferentiableAt ℝ (deriv (fun z => w (t, z))) y) ∧
    Continuous (fun p : ℝ × ℝ => deriv (fun s => w (s, p.2)) p.1) ∧
    Continuous (fun p : ℝ × ℝ => deriv (fun z => w (p.1, z)) p.2) ∧
    Continuous (fun p : ℝ × ℝ => deriv (deriv (fun z => w (p.1, z))) p.2)

end ReactionDiffusionLib

end
