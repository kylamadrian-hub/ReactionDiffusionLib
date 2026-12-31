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
import ReactionDiffusionLib.Proof.LamLou_1_3_17

/-!
# Concentration of the principal eigenfunction as `d → 0` (Lam–Lou, Proposition 1.3.17)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Proposition
1.3.17 (p. 24). In the book: let `μ_1` be the principal eigenvalue of (1.37) with `p^0 ≥ 0`, and
`φ_1` a positive eigenfunction for `μ_1` normalized by `sup_Ω φ_1 = 1`. Then `φ_1 → 0` locally
uniformly in `Ω_0 = {x ∈ Ω̄ : c(x) < sup_Ω c}` as `d → 0`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_prop_1_3_17`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (1.37), p. 20;
  Proposition 1.3.17, pp. 24–25.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter TauCeti.PDE
open scoped NNReal Topology

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Proposition 1.3.17** (p. 24). In the book: let `μ_1` be the principal eigenvalue of
(1.37) with `p^0 ≥ 0`, and `φ_1` a positive eigenfunction for `μ_1` normalized by
`sup_Ω φ_1 = 1`. Then `φ_1 → 0` locally uniformly in `Ω_0 = {x ∈ Ω̄ : c(x) < sup_Ω c}` as
`d → 0`.

Encoding.
* (1.37) as in `lamlou_lem_1_3_14`, except that `c ∈ C^α(Ω̄)` is encoded as `α`-Hölder on `Ω̄`
  (`Ω_0` uses the values of `c` on `∂Ω`).
* For each `d > 0`: `μ_1(d)` is the principal eigenvalue of (1.37) (`IsObliquePrincipalEigenvalue`)
  and `φ_1(d)` is an eigenfunction for it (a strong solution of (1.37) with `μ = μ_1(d)`), positive
  in `Ω`, with `sup_Ω φ_1(d) = 1` (`sSup (φ_1 d '' Ω) = 1`; the junk value of `sSup` is `0`, so this
  hypothesis forces a genuine supremum).
* `Ω_0 = {x ∈ Ω̄ : c(x) < sSup (c '' Ω)}`; "locally uniformly in `Ω_0`" is
  `TendstoLocallyUniformlyOn` on `Ω_0` (neighbourhoods relative to `Ω_0`); `d → 0` is `𝓝[>] 0`. -/
theorem lamlou_prop_1_3_17 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω))
    (hp0_nonneg : ∀ x ∈ closure Ω, 0 ≤ p0 x)
    (hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_prop_1_3_17
      hΩ hα hα1 hc hp0_nonneg hp0 hμ1 hφ1 hφ1_pos hφ1_sup
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
