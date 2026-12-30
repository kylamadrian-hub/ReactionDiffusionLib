/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The variational solution `V(t, x)`

Calvez–Lam (arXiv:1809.05317v1), (1.4) (pp. 3–4): "For a given function `I(t)`, we define the
variational solution `V(t, x)` of (1.1) as follows:
`V(t, x) = inf_{γ ∈ AC(0,t), γ(t) = x} {∫₀ᵗ L(I(s), γ(s), γ̇(s)) ds + g(γ(0))}`, for
`(t, x) ∈ (0, T) × ℝᵈ`."
`AC(0, t)` is the space of absolutely continuous functions on `(0, t)`.

Encoding:
* `γ ∈ AC(0, t)`: `γ : ℝ → ℝᵈ` absolutely continuous on `[0, t]`
  (`AbsolutelyContinuousOnInterval γ 0 t`). An absolutely continuous function on `(0, t)` extends
  uniquely to an absolutely continuous function on `[0, t]`; the values `γ(0)`, `γ(t)` in (1.4)
  are those of the extension. `γ̇ = deriv γ` (defined a.e. on `(0, t)`);
* the infimum is taken in `EReal` (`+∞` for an empty family, no junk value), over the curves
  whose action integrand is integrable on `[0, t]`. Under (L3) and for bounded `I` the integrand
  is bounded below, so a curve with non-integrable integrand has action `+∞` in the paper's
  convention and does not affect the infimum.

## Main definitions

* `CalvezLam.variationalSolution`

## References

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1, 2018.
-/

@[expose] public section

namespace CalvezLam

open MeasureTheory

/-- The variational solution of Calvez–Lam (1.4): `V(t, x)` is the infimum, over absolutely
continuous `γ` on `[0, t]` with `γ(t) = x` (and integrable action integrand), of
`∫₀ᵗ L(I(s), γ(s), γ̇(s)) ds + g(γ(0))`, as an extended real. -/
noncomputable def variationalSolution {d : ℕ}
    (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (I : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  ⨅ (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (_ : AbsolutelyContinuousOnInterval γ 0 t ∧ γ t = x ∧
      IntervalIntegrable (fun s => L (I s) (γ s) (deriv γ s)) volume 0 t),
    (((∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + g (γ 0) : ℝ) : EReal)

end CalvezLam
