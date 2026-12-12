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
# KPP travelling waves and the speed `c_λ`

* `cLam a λ = λ + (1 − a)/λ`: the speed of the exponential solution `e^{−λ(x − c_λ t)}` of the
  linearised equation `ψ_t − ψ_xx = (1 − a)ψ`.
* `IsKPPTravelingWave ν c Φ`: `Φ` is a classical (`C²`) travelling wave of speed `c` of the KPP
  equation `u_t = u_xx + u(ν − u)`, that is, `cΦ' + Φ'' + Φ(ν − Φ) = 0` on `ℝ`, with
  `Φ(−∞) = ν` and `Φ(+∞) = 0`. No sign or monotonicity is assumed.
-/

@[expose] public section

namespace ReactionDiffusionLib

open Set Filter Topology MeasureTheory

/-- The speed `c_λ = λ + (1 − a)/λ` of the exponential solution `e^{−λ(x − c_λ t)}` of
`ψ_t − ψ_xx = (1 − a)ψ`. -/
noncomputable def cLam (a lam : ℝ) : ℝ := lam + (1 - a) / lam

/-- A classical travelling wave of speed `c` of the KPP equation `u_t = u_xx + u(ν − u)`:
`Φ ∈ C²`, `cΦ' + Φ'' + Φ(ν − Φ) = 0` on `ℝ`, `Φ(−∞) = ν`, `Φ(+∞) = 0`. -/
def IsKPPTravelingWave (ν c : ℝ) (Φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 Φ ∧ (∀ ξ, c * deriv Φ ξ + deriv (deriv Φ) ξ + Φ ξ * (ν - Φ ξ) = 0) ∧
    Tendsto Φ atBot (𝓝 ν) ∧ Tendsto Φ atTop (𝓝 0)

end ReactionDiffusionLib

end
