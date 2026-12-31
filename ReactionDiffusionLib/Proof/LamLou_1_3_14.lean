/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Comparison.Monotone

/-!
# Provider of Lam–Lou, Lemma 1.3.14 (monotonicity of the principal eigenvalue in `c`)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_1_3_14`. Exports
`ReactionDiffusionLib.Proof.lamlou_lem_1_3_14` with exactly the type of that statement.

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, p. 20,
Lemma 1.3.14: if `μ_1(c)` and `μ_1(c')` are the principal eigenvalues of (1.37) with
coefficient `c` and with `c` replaced by `c'`, and `c ≤ c'` in `Ω`, then
`μ_1(c) ≥ μ_1(c')`. Proof ("This follows from Lemma 1.3.12"):
`ReactionDiffusionLib.LamLou.Internal.Comparison.lem_1_3_14_main`.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (1.37) and
  Lemma 1.3.14, p. 20.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou TauCeti.PDE
open scoped NNReal

/-- **Lam–Lou, Lemma 1.3.14** (p. 20): `c ≤ c'` in `Ω` implies `μ_1(c) ≥ μ_1(c')`. -/
theorem lamlou_lem_1_3_14 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (_hα : 0 < α) (_hα1 : α < 1) {d : ℝ}
    (hd : 0 < d) {c c' p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (_hc' : ∃ K : ℝ≥0, HolderOnWith K α c' Ω) (hp0_nonneg : ∀ x ∈ closure Ω, 0 ≤ p0 x)
    (_hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p0 x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p0) Ω)
    {μ μ' : ℝ}
    (hμ : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun x => -inwardUnitNormal Ω x) p0 μ)
    (hμ' : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c'
      (fun x => -inwardUnitNormal Ω x) p0 μ')
    (hcc' : ∀ x ∈ Ω, c x ≤ c' x) :
    μ' ≤ μ :=
  Internal.Comparison.lem_1_3_14_main hΩ hd hc hp0_nonneg hμ hμ' hcc'

end ReactionDiffusionLib.Proof

end
