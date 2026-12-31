/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Order.Filter.Basic
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch04.IsC21UpToBoundary
public import ReactionDiffusionLib.LamLou.Ch04.DivParabolicOp

/-!
# Classical solutions of (4.23) (Lam–Lou, §4.2)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
4.2.2(2) (p. 82) refers to `u = u(x, t; u_0)`, the classical solution of (4.23),
`u_t + L_t u = c u + H(t) u` in `Ω × [t_0, ∞)`, `B_t u = 0` on `∂Ω × [t_0, ∞)`, with initial
value `u(·, t_0) = u_0`. Here `u_0 ∈ X^i(t_0) ⊆ L²(Ω)` (assertion 2) or
`u_0 ∈ X²(t_0) ∩ C(Ω̄)` (assertion 3).

## Main definitions

* `ReactionDiffusionLib.LamLou.IsDivClassicalSolutionFrom`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (4.23),
  p. 82; Lemma 4.3.1, p. 85.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE

/-- **Lam–Lou, (4.23) (p. 82).** `u` is a classical solution of `u_t + L_t u = c u + H(t) u` in
`Ω × (t_0, ∞)`, `B_t u = 0` on `∂Ω × (t_0, ∞)` (divergence-form `L` of (4.15), conormal `B` of
(4.16)) with initial value `u_0`.

Encoding.
* `u ∈ C^{2,1}(Ω̄ × (t_0, ∞))` (`IsC21UpToBoundary Ω (Ioi t₀) u`);
* the equation at every point of `Ω × (t_0, ∞)` (`divParabolicOp`);
* `B u = n_i (a^{ij} ∂_{x_j} u − b^i u) + p^0 u = 0` on `∂Ω × (t_0, ∞)`;
* the initial value is taken in `L²(Ω)`: `‖u(·, t) − u_0‖_{L²(Ω)} → 0` as `t ↓ t_0`
  (`eLpNorm`, valued in `[0, ∞]`, no junk value). For `u_0 ∈ C(Ω̄)` and `u` continuous on
  `Ω̄ × [t_0, ∞)` with `u(·, t_0) = u_0` this holds.
The equation and the boundary condition are not required at `t = t_0` (for `u_0 ∈ L²(Ω)` they
cannot be). -/
def IsDivClassicalSolutionFrom {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (H : ℝ → ℝ) (t₀ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  IsC21UpToBoundary Ω (Set.Ioi t₀) u ∧
    (∀ X ∈ Ω ×ˢ Set.Ioi t₀, divParabolicOp a b u X = c X * u X + H X.2 * u X) ∧
    (∃ Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
      ContinuousOn Du (closure Ω ×ˢ Set.Ioi t₀) ∧
      (∀ X ∈ Ω ×ˢ Set.Ioi t₀, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) ∧
      ∀ X ∈ frontier Ω ×ˢ Set.Ioi t₀,
        ∑ i, (-inwardUnitNormal Ω X.1) i *
            (∑ j, a X i j * Du X (EuclideanSpace.single j 1) - b X i * u X) +
          p0 X * u X = 0) ∧
    Tendsto (fun t => eLpNorm (fun x => u (x, t) - u₀ x) 2 (volume.restrict Ω))
      (𝓝[>] t₀) (𝓝 0)

end ReactionDiffusionLib.LamLou

end
