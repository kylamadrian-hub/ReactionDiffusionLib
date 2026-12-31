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
import ReactionDiffusionLib.Proof.LamLou_1_3_18

/-!
# The principal eigenfunction concentrates where `c` is maximal (Lam–Lou, Remark 1.3.18)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 1.3.18
(p. 24), after Proposition 1.3.17: the principal eigenfunction `φ_1`, normalized by
`sup_Ω φ_1 = 1`, "concentrates on the set where `c` attains its global maximum value". The proof
of Proposition 1.3.17 ends (p. 25) with the bound
`sup_{x ∈ Ω : c(x) < sup_Ω c − δ} φ_1 ≤ e^{−η/ε}` for all `0 < ε ≪ 1`, and concludes, `δ` being
arbitrary, that `φ_1 → 0` in `C_loc({x ∈ Ω̄ : c(x) < max_{Ω̄} c})`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_1_3_18`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Proposition
  1.3.17 and Remark 1.3.18, pp. 24–25.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter TauCeti.PDE
open scoped NNReal Topology

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 1.3.18** (p. 24). In the book: the principal eigenfunction `φ_1`,
normalized by `sup_Ω φ_1 = 1`, "concentrates on the set where `c` attains its global maximum
value".

Encoding.
* Hypotheses as in `lamlou_prop_1_3_17` ((1.37) with `c ∈ C^α(Ω̄)` encoded as `α`-Hölder on `Ω̄`;
  `μ_1(d)` principal, `φ_1(d) > 0` in `Ω` an eigenfunction with `sup_Ω φ_1(d) = 1`, for `d > 0`).
* "Concentrates on the set where `c` attains its global maximum value": for every `δ > 0`,
  `φ_1(d) → 0` uniformly on `{x ∈ Ω̄ : c(x) ≤ sup_Ω c − δ}` as `d → 0+` (the sets that stay a
  positive distance, in the values of `c`, from the maximum; the form of the last display of the
  proof of Proposition 1.3.17). -/
theorem lamlou_rem_1_3_18 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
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
    ∀ δ : ℝ, 0 < δ → TendstoUniformlyOn φ1 (fun _ => 0) (𝓝[>] 0)
      {x | x ∈ closure Ω ∧ c x ≤ sSup (c '' Ω) - δ} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_1_3_18
      hΩ hα hα1 hc hp0_nonneg hp0 hμ1 hφ1 hφ1_pos hφ1_sup
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
