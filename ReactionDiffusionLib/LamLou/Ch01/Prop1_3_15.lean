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
import ReactionDiffusionLib.Proof.LamLou_1_3_15

/-!
# Smoothness and monotonicity of `μ_1` in the diffusion rate (Lam–Lou, Proposition 1.3.15)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, p. 20:
(1.37) `−dΔφ − cφ = μφ` in `Ω`, `n · ∇φ + p^0 φ = 0` on `∂Ω`, with `d > 0`, `c ∈ C^α(Ω̄)` and
`0 ≤ p^0 ∈ C^{1+α}(Ω̄)` for some `α ∈ (0, 1)`. Proposition 1.3.15, in the book: the principal
eigenvalue `μ_1 = μ_1(d)` of (1.37) is smooth and nondecreasing in the diffusion rate `d > 0`;
if moreover `c` is nonconstant or `p^0 ≢ 0`, then `∂μ_1/∂d > 0` for `d > 0`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_prop_1_3_15`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (1.37) and
  Proposition 1.3.15, pp. 20–22.
-/

public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE
open scoped NNReal ContDiff

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Proposition 1.3.15** (p. 20). In the book: the principal eigenvalue
`μ_1 = μ_1(d)` of (1.37) is smooth and nondecreasing in the diffusion rate `d > 0`; if moreover
`c` is nonconstant or `p^0 ≢ 0`, then `∂μ_1/∂d > 0` for `d > 0`.

Encoding.
* (1.37) as in Lemma 1.3.14: `Ω` a bounded domain with smooth boundary; (1.37) is (1.23)
  with `a = d I`, `b = 0`, `p = n = −inwardUnitNormal Ω`; `c ∈ C^α(Ω̄)` (`α`-Hölder on `Ω`);
  `0 ≤ p^0` on `Ω̄`, `p^0 ∈ C^{1+α}(Ω̄)`; `0 < α < 1`.
* `μ_1 = μ_1(d)`: any function `μ_1 : ℝ → ℝ` with `μ_1(d)` the principal eigenvalue of (1.37)
  for every `d > 0` (`IsObliquePrincipalEigenvalue`; it is unique by item 4).
* "Smooth": `C^∞` on `(0, ∞)`; "nondecreasing": `MonotoneOn` on `(0, ∞)`.
* "`c` is nonconstant": `c x ≠ c y` for some `x, y ∈ Ω`. "`p^0 ≢ 0`": `p^0 x ≠ 0` for some
  `x ∈ ∂Ω` (`p^0` enters (1.37) only on `∂Ω`).
* `∂μ_1/∂d = deriv μ_1 d` (a genuine derivative: `μ_1` is `C^∞` on the open set `(0, ∞)`). -/
theorem lamlou_prop_1_3_15 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_prop_1_3_15 hΩ hα hα1 hc hp0_nonneg hp0 hμ1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
