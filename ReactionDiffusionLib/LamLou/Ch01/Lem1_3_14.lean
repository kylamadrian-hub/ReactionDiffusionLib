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
import ReactionDiffusionLib.Proof.LamLou_1_3_14

/-!
# Monotonicity of the principal eigenvalue in the growth rate (Lam–Lou, Lemma 1.3.14, p. 20)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, p. 20:
the elliptic eigenvalue problem (1.37) `−dΔφ − cφ = μφ` in `Ω`, `n · ∇φ + p^0 φ = 0` on `∂Ω`,
with `d > 0`, `c ∈ C^α(Ω̄)` and `0 ≤ p^0 ∈ C^{1+α}(Ω̄)` for some `α ∈ (0, 1)`. Lemma 1.3.14:
writing `μ_1(c)` for the principal eigenvalue of (1.37) and `μ_1(c')` for that of (1.37) with
`c'` in place of `c`, `c ≤ c'` in `Ω` implies `μ_1(c) ≥ μ_1(c')`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_1_3_14`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (1.37) and
  Lemma 1.3.14, p. 20.
-/

public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma 1.3.14** (p. 20). For (1.37) `−dΔφ − cφ = μφ` in `Ω`,
`n · ∇φ + p^0 φ = 0` on `∂Ω`, with `d > 0`, `c ∈ C^α(Ω̄)` and `0 ≤ p^0 ∈ C^{1+α}(Ω̄)` for some
`α ∈ (0, 1)`: if `c ≤ c'` in `Ω`, the principal eigenvalues satisfy `μ_1(c) ≥ μ_1(c')`, where
`μ_1(c')` is the principal eigenvalue of (1.37) with `c'` in place of `c`.

Encoding.
* `Ω` is a bounded domain with smooth boundary (§1.1); (1.37) is (1.23) with `a = d I`, `b = 0`,
  `p = n = −inwardUnitNormal Ω`.
* `c, c' ∈ C^α(Ω̄)`: `α`-Hölder on `Ω` (`Ω` is bounded); `0 ≤ p^0` on `Ω̄` and
  `p^0 ∈ C^{1+α}(Ω̄)` (continuous on `Ω̄`, `C¹` in `Ω`, `Dp^0` bounded and `α`-Hölder in `Ω`).
* `μ_1(c) = μ`, `μ_1(c') = μ'`, each given by `IsObliquePrincipalEigenvalue`. -/
theorem lamlou_lem_1_3_14 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {d : ℝ} (hd : 0 < d)
    {c c' p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (hc' : ∃ K : ℝ≥0, HolderOnWith K α c' Ω) (hp0_nonneg : ∀ x ∈ closure Ω, 0 ≤ p0 x)
    (hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p0 x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p0) Ω)
    {μ μ' : ℝ}
    (hμ : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun x => -inwardUnitNormal Ω x) p0 μ)
    (hμ' : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c'
      (fun x => -inwardUnitNormal Ω x) p0 μ')
    (hcc' : ∀ x ∈ Ω, c x ≤ c' x) :
    μ' ≤ μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_1_3_14
      hΩ hα hα1 hd hc hc' hp0_nonneg hp0 hμ hμ' hcc'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
