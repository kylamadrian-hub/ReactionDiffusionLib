/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Viscosity.IsTimeMeasurableHJSubsolution
public import ReactionDiffusionLib.Viscosity.IsTimeMeasurableHJSupersolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Solution pairs `(u, I)` of the constrained problem (1.1)

Calvez–Lam (arXiv:1809.05317v1), (1.1) (p. 1):
"`∂ₜu(t, x) + H(I(t), x, dₓu(t, x)) = 0`, `t ∈ (0, T)`, `x ∈ ℝᵈ`; `min_{x∈ℝᵈ} u(t, x) = 0`,
`t ∈ (0, T)`; `u(0, x) = g(x)`, `x ∈ ℝᵈ`", Theorem 9 (p. 13): "let `(u, I)` be the unique
solution pair `(u, I)` to (1.1)", and Corollaries 3–4 (pp. 5–6): "unique, in the class of locally
Lipschitz viscosity solutions `u`, and BV functions `I`".

Encoding: `u` locally Lipschitz on `[0, T) × ℝᵈ`, viscosity subsolution and supersolution
(`ReactionDiffusionLib.Viscosity.IsTimeMeasurableHJSubsolution`: Lions–Perthame (9);
`…Supersolution`: Definition 13; both localised in time) of `∂ₜu + H(I(t), x, dₓu) = 0` on
`(0, T)`, `u(0, ·) = g`, `min_x u(t, x) = 0` (attained) for `t ∈ (0, T)`, and `I` of bounded
variation on `(0, T)`.

## Main definitions

* `CalvezLam.IsSolutionPair`

## References

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1, 2018.
-/

@[expose] public section

namespace CalvezLam

open ReactionDiffusionLib.Viscosity

/-- `(u, I)` is a solution pair of the constrained problem (1.1) of Calvez–Lam on `[0, T)`: `u` is
a locally Lipschitz viscosity solution of `∂ₜu + H(I(t), x, dₓu) = 0` with `u(0, ·) = g` and
`min_x u(t, x) = 0` for `t ∈ (0, T)`, and `I` has bounded variation on `(0, T)`. -/
def IsSolutionPair {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (I : ℝ → ℝ) : Prop :=
  LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ) (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u z.1 z.2) ∧
    IsTimeMeasurableHJSubsolution (fun t x p => H (I t) x p) T u ∧
    IsTimeMeasurableHJSupersolution (fun t x p => H (I t) x p) T u ∧
    (∀ x, u 0 x = g x) ∧
    (∀ t ∈ Set.Ioo 0 T, (∀ x, 0 ≤ u t x) ∧ ∃ x, u t x = 0) ∧
    BoundedVariationOn I (Set.Ioo 0 T)

end CalvezLam
