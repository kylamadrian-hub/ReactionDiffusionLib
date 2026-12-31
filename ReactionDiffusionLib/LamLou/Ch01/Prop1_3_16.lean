/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_1_3_16

/-!
# Lower bound and small-diffusion limit of `μ_1` (Lam–Lou, Proposition 1.3.16)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Proposition
1.3.16 (p. 23): if `μ_1` is the principal eigenvalue of (1.37) with `p^0 ≥ 0`, then (1.42)
`μ_1 ≥ − max_{Ω̄} c`, and moreover (1.43) `lim_{d→0+} μ_1 = − max_{Ω̄} c`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_prop_1_3_16`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (1.37), p. 20;
  Proposition 1.3.16, p. 23.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter TauCeti.PDE
open scoped NNReal Topology

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Proposition 1.3.16** (p. 23). In the book: if `μ_1` is the principal eigenvalue
of (1.37) with `p^0 ≥ 0`, then (1.42) `μ_1 ≥ − max_{Ω̄} c`, and moreover (1.43)
`lim_{d→0+} μ_1 = − max_{Ω̄} c`.

Encoding.
* (1.37) as in Lemma 1.3.14: `Ω` a bounded domain with smooth boundary; `a = d I`, `b = 0`,
  `p = n = −inwardUnitNormal Ω`; `c ∈ C^α(Ω̄)` (`α`-Hölder on `Ω`); `0 ≤ p^0` on `Ω̄`,
  `p^0 ∈ C^{1+α}(Ω̄)`; `0 < α < 1`.
* `max_{Ω̄} c` (of the continuous extension of `c` to `Ω̄`) is `sSup (c '' Ω)`; no junk value:
  `Ω ≠ ∅` and `c` is bounded on the bounded set `Ω` (Hölder).
* (1.42) for every `d > 0` and every principal eigenvalue `μ` of (1.37) at this `d`.
* (1.43) for every function `μ_1 : ℝ → ℝ` with `μ_1(d)` the principal eigenvalue of (1.37) for
  every `d > 0`; `d → 0+` is the filter `𝓝[>] 0`. -/
theorem lamlou_prop_1_3_16 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (hp0_nonneg : ∀ x ∈ closure Ω, 0 ≤ p0 x)
    (hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p0 x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p0) Ω) :
    (∀ d : ℝ, 0 < d → ∀ μ : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0 μ →
        -sSup (c '' Ω) ≤ μ) ∧
    ∀ μ1 : ℝ → ℝ, (∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (μ1 d)) →
        Tendsto μ1 (𝓝[>] 0) (𝓝 (-sSup (c '' Ω))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_prop_1_3_16 hΩ hα hα1 hc hp0_nonneg hp0
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
