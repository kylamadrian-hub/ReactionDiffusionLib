/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_2_2_15

/-!
# Remark 2.2.15 (Lam–Lou, p. 50)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 2.2.15
(p. 50): the limits of `λ(τ)` as `τ → 0` and `τ → ∞` are referred to [24]; as an application of
Theorem 2.2.13 in the case of zero Neumann boundary conditions, `lim_{τ→∞} λ(τ) = μ_1`, with
`μ_1` the smallest eigenvalue of (2.11), so that Theorem 2.2.13 yields `λ(τ) ≤ μ_1` for every
`τ > 0`, a second proof of Lemma 2.2.5.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_15`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 2.2.15,
  p. 50.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 2.2.15** (p. 50). In the book: the limits of `λ(τ)` as `τ → 0` and
`τ → ∞` are referred to [24]; as an application of Theorem 2.2.13 in the case of zero Neumann
boundary conditions, `lim_{τ→∞} λ(τ) = μ_1`, with `μ_1` the smallest eigenvalue of (2.11), so
that Theorem 2.2.13 yields `λ(τ) ≤ μ_1` for every `τ > 0`, a second proof of Lemma 2.2.5.

Encoding.
* Problem (2.4) (p. 36): `Ω` a bounded domain with smooth boundary (`IsSmoothConnectedDomain`, the
  standing assumption of Chapter 1); `c` Hölder continuous on `Ω̄ × ℝ` with some exponent `α ∈ (0,
  1)` (product metric; equivalent to parabolic Hölder continuity for a bounded periodic function),
  `1`-periodic in `t`.
* "`λ(τ)` the principal eigenvalue" of (2.24): `lam τ` is the principal eigenvalue
  (`IsPeriodicParabolicPrincipalEigenvalue`) of the problem printed before (2.24), `∂_t u − Δu −
  c(x, τt) u = λ(τ) u` in `Ω × [0, 1/τ]`, `∇u · n = 0`, `u(x, 0) = u(x, 1/τ)` (`T = 1/τ`, `a = I`,
  `b = 0`, coefficient `c(x, τ t)`, Neumann), which the book states is equivalent to (2.24) by the
  change of variable `t ↦ τ t`; for every `τ > 0`.
* `μ_1`: the principal eigenvalue of (2.11) with `d = 1` (the diffusion rate of (2.24)), as in
  `lamlou_lem_2_2_5`.
* The limit `lim_{τ→∞} λ(τ) = μ_1` is quoted by the book from [24] (not proved in the book; proved
  here). The extension to Dirichlet and Robin conditions ("can also be extended", no
  statement) is not formalized. -/
theorem lamlou_rem_2_2_15 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    {lam : ℝ → ℝ}
    (hlam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam τ)) {mu1 : ℝ}
    (hmu1 : IsObliquePrincipalEigenvalue Ω (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (fun x => -inwardUnitNormal Ω x) 0 mu1) :
    Tendsto lam atTop (𝓝 mu1) ∧ ∀ τ : ℝ, 0 < τ → lam τ ≤ mu1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_2_2_15 hΩ hα hα1 hc hcper hlam hmu1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
