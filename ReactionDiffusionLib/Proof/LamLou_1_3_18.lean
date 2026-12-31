/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Decay

/-!
# Provider of Lam–Lou, Remark 1.3.18

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_1_3_18`. Exports
`ReactionDiffusionLib.Proof.lamlou_rem_1_3_18` with exactly the type of that statement.

Proof: `{x ∈ Ω̄ : c(x) ≤ sup_Ω c − δ}` is a compact subset of
`Ω_0 = {x ∈ Ω̄ : c(x) < sup_Ω c}`, on which `φ_1 → 0` locally uniformly (Proposition 1.3.17);
locally uniform convergence on a compact set is uniform
(`LamLou.Internal.SmallDiffusion.lamlou_rem_1_3_18_internal`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Proposition 1.3.17 and Remark 1.3.18, pp. 24–25.
-/

public section

namespace ReactionDiffusionLib.Proof

open Filter TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Topology

/-- **Lam–Lou, Remark 1.3.18** (provider): for every `δ > 0`, the normalized principal
eigenfunction tends to `0` uniformly on `{x ∈ Ω̄ : c(x) ≤ sup_Ω c − δ}` as `d → 0+`. -/
theorem lamlou_rem_1_3_18 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) (_hα1 : α < 1)
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω))
    (hp0_nonneg : ∀ x ∈ closure Ω, 0 ≤ p0 x)
    (_hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p0 x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p0) Ω)
    {μ1 : ℝ → ℝ} {φ1 : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hμ1 : ∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (μ1 d))
    (hφ1 : ∀ d : ℝ, 0 < d → IsObliqueStrongSolution Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (φ1 d) (fun x => μ1 d * φ1 d x))
    (hφ1_pos : ∀ d : ℝ, 0 < d → ∀ x ∈ Ω, 0 < φ1 d x)
    (hφ1_sup : ∀ d : ℝ, 0 < d → sSup (φ1 d '' Ω) = 1) :
    ∀ δ : ℝ, 0 < δ → TendstoUniformlyOn φ1 (fun _ => 0) (𝓝[>] 0)
      {x | x ∈ closure Ω ∧ c x ≤ sSup (c '' Ω) - δ} :=
  Internal.SmallDiffusion.lamlou_rem_1_3_18_internal hΩ hα hc hp0_nonneg hμ1 hφ1 hφ1_pos
    hφ1_sup

end ReactionDiffusionLib.Proof

end
