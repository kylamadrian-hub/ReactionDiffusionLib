/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The strong solution class `W^{2,1}_{p,loc}` on quadrants

`quadrant t₀ = (t₀, ∞) × (0, ∞)` and `HasW21pDerivs v vt vy vyy t₀`: `v` is continuous on the
closed quadrant, has the classical space derivative `vy`, is the time integral of `vt` and `vy`
is the space integral of `vyy`, with `vt`, `vyy ∈ L^p(K)` for every compact `K` in the quadrant
and every `p < ∞`.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set MeasureTheory

/-- The open quadrant `(t₀, ∞) × (0, ∞)` in the variables `(t, y)`. -/
@[expose] def quadrant (t₀ : ℝ) : Set (ℝ × ℝ) := Ioi t₀ ×ˢ Ioi 0

/-- **`W^{2,1}_{p,loc}` on the quadrant, for every `p < ∞`.**
Solutions of the Cauchy problem with a merely measurable environment `g` lie in
`W^{2,1}_{p,loc}` for every `p < ∞`; it is not assumed that they lie in `W^{2,1}_{∞,loc}`: `v_t`
and `v_yy` need not be locally bounded separately; only the combination given by the equation
is (see `IsW21pSuper`, `IsCauchySol`).

`HasW21pDerivs v vt vy vyy t₀` is `HasAEDerivs` with its last field (`vt`, `vyy`
bounded on compact sets) replaced by `vt, vyy ∈ L^p(K)` for every `p < ∞`:
* `v` is continuous on the closed quadrant `[t₀, ∞) × [0, ∞)`;
* for each `t`, `vy(t, ·)` is the classical derivative of `v(t, ·)` on `(0, ∞)`;
* for each `y`, `v(·, y)` is the integral of `vt(·, y)` (so it is absolutely continuous);
* for each `t`, `vy(t, ·)` is the integral of `vyy(t, ·)`;
* `vt`, `vyy` are a.e.-measurable on the quadrant and lie in `L^p(K)` for every compact subset
  `K` of the quadrant and every `p < ∞`.

Every function with `HasAEDerivs` has this property. -/
structure HasW21pDerivs (v vt vy vyy : ℝ × ℝ → ℝ) (t₀ : ℝ) : Prop where
  /-- `v` is continuous on `[t₀, ∞) × [0, ∞)`. -/
  continuousOn : ContinuousOn v (Ici t₀ ×ˢ Ici 0)
  /-- `∂_y v = vy` on the quadrant. -/
  hasDerivAt_y : ∀ t y, t₀ < t → 0 < y → HasDerivAt (fun z => v (t, z)) (vy (t, y)) y
  /-- `vt(·, y)` is integrable between any two times `> t₀`. -/
  intervalIntegrable_t : ∀ y t₁ t₂, 0 < y → t₀ < t₁ → t₀ < t₂ →
    IntervalIntegrable (fun s => vt (s, y)) volume t₁ t₂
  /-- `v(t₂, y) − v(t₁, y) = ∫_{t₁}^{t₂} vt(s, y) ds`. -/
  eq_integral_t : ∀ y t₁ t₂, 0 < y → t₀ < t₁ → t₀ < t₂ →
    v (t₂, y) - v (t₁, y) = ∫ s in t₁..t₂, vt (s, y)
  /-- `vyy(t, ·)` is integrable between any two points `> 0`. -/
  intervalIntegrable_yy : ∀ t y₁ y₂, t₀ < t → 0 < y₁ → 0 < y₂ →
    IntervalIntegrable (fun z => vyy (t, z)) volume y₁ y₂
  /-- `vy(t, y₂) − vy(t, y₁) = ∫_{y₁}^{y₂} vyy(t, z) dz`. -/
  eq_integral_yy : ∀ t y₁ y₂, t₀ < t → 0 < y₁ → 0 < y₂ →
    vy (t, y₂) - vy (t, y₁) = ∫ z in y₁..y₂, vyy (t, z)
  /-- `vt` is a.e.-measurable on the quadrant. -/
  aemeasurable_t : AEMeasurable vt (volume.restrict (quadrant t₀))
  /-- `vyy` is a.e.-measurable on the quadrant. -/
  aemeasurable_yy : AEMeasurable vyy (volume.restrict (quadrant t₀))
  /-- `vt`, `vyy ∈ L^p(K)` for every compact `K` in the quadrant and every `p < ∞`. -/
  memLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ quadrant t₀ → ∀ p : ENNReal, p ≠ ⊤ →
    MemLp vt p (volume.restrict K) ∧ MemLp vyy p (volume.restrict K)


end ReactionDiffusionLib.Cauchy
