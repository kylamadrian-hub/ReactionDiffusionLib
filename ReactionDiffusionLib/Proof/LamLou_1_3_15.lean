/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.Monotone

/-!
# Provider of Lam–Lou, Proposition 1.3.15 (smoothness and monotonicity of `μ_1` in `d`)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_prop_1_3_15`.
Exports `ReactionDiffusionLib.Proof.lamlou_prop_1_3_15` with exactly the type of that statement.

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, p. 20,
Proposition 1.3.15: the principal eigenvalue `μ_1 = μ_1(d)` of (1.37) is a smooth,
nondecreasing function of the diffusion rate `d > 0`, and `∂μ_1/∂d > 0` for `d > 0` if
moreover `c` is nonconstant or `p^0 ≢ 0`. Proof:
`ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.lamlou_prop_1_3_15_internal`.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (1.37) and
  Proposition 1.3.15, pp. 20–22.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou TauCeti.PDE
open scoped NNReal ContDiff

/-- **Lam–Lou, Proposition 1.3.15** (p. 20): `μ_1(d)` is `C^∞` and nondecreasing on `(0, ∞)`,
and `∂μ_1/∂d > 0` if `c` is nonconstant or `p^0 ≢ 0`. -/
theorem lamlou_prop_1_3_15 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) (_hα1 : α < 1)
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (hp0_nonneg : ∀ x ∈ closure Ω, 0 ≤ p0 x)
    (hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p0 x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p0) Ω)
    {μ1 : ℝ → ℝ}
    (hμ1 : ∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (μ1 d)) :
    ContDiffOn ℝ ∞ μ1 (Set.Ioi 0) ∧ MonotoneOn μ1 (Set.Ioi 0) ∧
      ((∃ x ∈ Ω, ∃ y ∈ Ω, c x ≠ c y) ∨ (∃ x ∈ frontier Ω, p0 x ≠ 0) →
        ∀ d : ℝ, 0 < d → 0 < deriv μ1 d) :=
  Internal.DiffusionDependence.lamlou_prop_1_3_15_internal hΩ hα hc hp0_nonneg hp0 hμ1

end ReactionDiffusionLib.Proof

end
