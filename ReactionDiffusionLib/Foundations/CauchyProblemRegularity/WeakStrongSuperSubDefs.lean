/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.StrongSolutionDefs
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.GenSuperSubDefs

/-!
# Weak (`W^{2,1}_{∞,loc}`) and strong (`W^{2,1}_{p,loc}`) sub- and supersolutions

For `v_t = v_yy + b v_y + f(v)` on a quadrant `t > t₀`, `y > 0`:

* `HasAEDerivs`: weak derivatives `v_t`, `v_y`, `v_yy` with `v_t`, `v_yy` locally bounded
  (`W^{2,1}_{∞,loc}`);
* `IsAESuper`, `IsAESub`: weak super- and subsolutions (the differential inequality a.e.);
* `IsW21pSuper`: strong supersolutions in `W^{2,1}_{p,loc}`, with `v_t − v_yy − b v_y` locally
  bounded.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set MeasureTheory

/-- **Weak derivatives on the quadrant.** Barriers built from coefficients that are only
measurable (for instance `m'' = (1 − g) m` with `g` measurable) have second derivatives only
almost everywhere, so they are not `C^{2,1}`; sub- and supersolution inequalities are then
considered in the weak sense.

`HasAEDerivs v vt vy vyy t₀` says that `v` lies in `W^{2,1}_{∞,loc}` of the quadrant, with
`v_t = vt`, `v_y = vy`, `v_yy = vyy`:
* `v` is continuous on the closed quadrant `[t₀, ∞) × [0, ∞)`;
* for each `t`, `vy(t, ·)` is the classical derivative of `v(t, ·)` on `(0, ∞)`;
* for each `y`, `v(·, y)` is the integral of `vt(·, y)` (so it is absolutely continuous);
* for each `t`, `vy(t, ·)` is the integral of `vyy(t, ·)`;
* `vt`, `vyy` are a.e.-measurable on the quadrant and bounded on its compact subsets.

The integrability conditions rule out the junk value `0` of a non-integrable integral. -/
structure HasAEDerivs (v vt vy vyy : ℝ × ℝ → ℝ) (t₀ : ℝ) : Prop where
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
  /-- `vt` and `vyy` are bounded on compact subsets of the quadrant. -/
  bddOnCompact : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ quadrant t₀ →
    ∃ M : ℝ, ∀ q ∈ K, |vt q| ≤ M ∧ |vyy q| ≤ M

/-- **Weak supersolution** on the quadrant of `v_t = v_yy + b v_y + f(v)`: `v` has weak
derivatives as in `HasAEDerivs`, and `v_t − v_yy − b v_y − f(v) ≥ 0` almost everywhere on the
quadrant.

For example, the equation `v_t = v_yy + (2 − ḣ) v_y + g v − v²` in a frame moving with
`2t − h(t)` has `b(t, y) = 2 − ḣ(t)` and `f((t, y), v) = g(y) v − v²`. -/
@[expose] def IsAESuper (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (v : ℝ × ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∃ vt vy vyy : ℝ × ℝ → ℝ, HasAEDerivs v vt vy vyy t₀ ∧
    ∀ᵐ q ∂(volume.restrict (quadrant t₀)), 0 ≤ vt q - vyy q - b q * vy q - f q (v q)

/-- **Weak subsolution**, as `IsAESuper` with the inequality reversed:
`v_t − v_yy − b v_y − f(v) ≤ 0` almost everywhere on the quadrant. -/
@[expose] def IsAESub (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (v : ℝ × ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∃ vt vy vyy : ℝ × ℝ → ℝ, HasAEDerivs v vt vy vyy t₀ ∧
    ∀ᵐ q ∂(volume.restrict (quadrant t₀)), vt q - vyy q - b q * vy q - f q (v q) ≤ 0

/-- **Strong supersolution in `W^{2,1}_{p,loc}`** of `v_t = v_yy + b v_y + f(v)` on the quadrant
`t > t₀`, `y > 0`: `v ∈ W^{2,1}_{p,loc}` for every `p < ∞` (`HasW21pDerivs`), the combination
`v_t − v_yy − b v_y` is bounded on compact subsets of the quadrant (although `v_t` and `v_yy`
separately need not be), and `v_t − v_yy − b v_y − f(v) ≥ 0` almost everywhere on the
quadrant. This is the class of `IsAESuper` with `W^{2,1}_{∞,loc}` weakened to
`W^{2,1}_{p,loc}`. -/
@[expose] def IsW21pSuper (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (v : ℝ × ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∃ vt vy vyy : ℝ × ℝ → ℝ, HasW21pDerivs v vt vy vyy t₀ ∧
    (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ quadrant t₀ →
      ∃ M : ℝ, ∀ᵐ q ∂(volume.restrict K), |vt q - vyy q - b q * vy q| ≤ M) ∧
    ∀ᵐ q ∂(volume.restrict (quadrant t₀)), 0 ≤ vt q - vyy q - b q * vy q - f q (v q)

end ReactionDiffusionLib.Cauchy
