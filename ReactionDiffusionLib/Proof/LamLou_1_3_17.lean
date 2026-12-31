/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Decay

/-!
# Provider of Lam–Lou, Proposition 1.3.17

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_prop_1_3_17`. Exports
`ReactionDiffusionLib.Proof.lamlou_prop_1_3_17` with exactly the type of that statement.

Proof: by (1.43) (Proposition 1.3.16), `c + μ_1 ≤ −δ < 0` near a point `x_0` of
`Ω_0 = {x ∈ Ω̄ : c(x) < sup_Ω c}` for small `d`. There `φ_1 ≤ 1` is compared with the barrier
`e^{k(|x − x_c|² − ρ²)}`, `d(4k²ρ² + 2kN) ≤ δ`: by the weak maximum principle on a ball when
`x_0 ∈ Ω`, and, when `x_0 ∈ ∂Ω`, by a touching argument on `Ω̄ ∩ B_ρ(x_c)` (strong maximum
principle and Hopf lemma) with the centre `x_c = x_0 + ε ν(x_0)` chosen so that
`n · ∇(barrier) ≥ 0` on `∂Ω ∩ B_ρ(x_c)` (the book's test function `|x − x_0 + ε n_0|²`, p. 25).
The book's WKB argument is replaced by these barrier comparisons
(`LamLou.Internal.SmallDiffusion.lamlou_prop_1_3_17_internal`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Proposition 1.3.17, pp. 24–25.
-/

public section

namespace ReactionDiffusionLib.Proof

open Filter TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Topology

/-- **Lam–Lou, Proposition 1.3.17** (provider): the normalized principal eigenfunction of (1.37)
tends to `0` locally uniformly in `Ω_0 = {x ∈ Ω̄ : c(x) < sup_Ω c}` as `d → 0`. -/
theorem lamlou_prop_1_3_17 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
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
    TendstoLocallyUniformlyOn φ1 (fun _ => 0) (𝓝[>] 0)
      {x | x ∈ closure Ω ∧ c x < sSup (c '' Ω)} :=
  Internal.SmallDiffusion.lamlou_prop_1_3_17_internal hΩ hα hc hp0_nonneg hμ1 hφ1 hφ1_pos
    hφ1_sup

end ReactionDiffusionLib.Proof

end
