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
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Limit

/-!
# Provider of Lam–Lou, Proposition 1.3.16

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_prop_1_3_16`.
Exports `ReactionDiffusionLib.Proof.lamlou_prop_1_3_16` with exactly the type of that statement.

Proof (Lam–Lou, p. 23): (1.42) from the touching lemma (Lemma 1.3.5) applied to `max φ_1 − φ_1`
with the zeroth-order coefficient `c + μ_1`; (1.46) from the touching lemma applied to
`t φ_1 − W`, with a `C²` bump `W` supported in `B̄_r(x_0)` and `t = max W/φ_1`, which gives
`μ_1 ≤ d (N + 4)² / r² − inf_{B_r(x_0)} c`; then `d → 0` and `r → 0` at a point where `c` is
nearly maximal (`LamLou.Internal.SmallDiffusion.lamlou_prop_1_3_16_internal`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Proposition 1.3.16, p. 23.
-/

public section

namespace ReactionDiffusionLib.Proof

open Filter TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Topology

/-- **Lam–Lou, Proposition 1.3.16** (provider): `μ_1 ≥ −max_{Ω̄} c` and
`lim_{d→0+} μ_1 = −max_{Ω̄} c` for the principal eigenvalue of (1.37) with `p^0 ≥ 0`. -/
theorem lamlou_prop_1_3_16 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) (_hα1 : α < 1)
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (hp0_nonneg : ∀ x ∈ closure Ω, 0 ≤ p0 x)
    (_hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p0 x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p0) Ω) :
    (∀ d : ℝ, 0 < d → ∀ μ : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0 μ →
        -sSup (c '' Ω) ≤ μ) ∧
    ∀ μ1 : ℝ → ℝ, (∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (μ1 d)) →
        Tendsto μ1 (𝓝[>] 0) (𝓝 (-sSup (c '' Ω))) :=
  Internal.SmallDiffusion.lamlou_prop_1_3_16_internal hΩ hα hc hp0_nonneg

end ReactionDiffusionLib.Proof

end
