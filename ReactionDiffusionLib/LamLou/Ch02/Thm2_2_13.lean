/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_2_2_13

/-!
# Theorem 2.2.13 (Lam–Lou, p. 45)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 2.2.13
(p. 45). In the book: `λ(τ)` is non-decreasing in `τ > 0`; moreover: (i) if `c = ĉ(x) + g(t)` for
some 1-periodic function `g(t)`, then `λ(τ)` is constant for `τ > 0`; (ii) otherwise, `λ'(τ) > 0`
for every `τ > 0`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_2_2_13`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 2.2.13,
  p. 45.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 2.2.13** (p. 45). In the book: `λ(τ)` is non-decreasing in `τ > 0`; moreover:
(i) if `c = ĉ(x) + g(t)` for some 1-periodic function `g(t)`, then `λ(τ)` is constant for `τ > 0`;
(ii) otherwise, `λ'(τ) > 0` for every `τ > 0`.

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
* (i) "`c = ĉ(x) + g(t)`": some `g` with `g(t + 1) = g(t)` and `c(x, t) = ĉ(x) + g(t)` for `x ∈ Ω`,
  `t ∈ ℝ`; (ii) "otherwise" is the negation of this; "`λ'(τ) > 0`" is `HasDerivAt` with a positive
  derivative. -/
theorem lamlou_thm_2_2_13 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    {lam : ℝ → ℝ}
    (hlam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam τ)) :
    MonotoneOn lam (Set.Ioi 0) ∧
      ((∃ g : ℝ → ℝ, (∀ t : ℝ, g (t + 1) = g t) ∧
          ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) = (∫ s in (0 : ℝ)..1, c (x, s)) + g t) →
        ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → 0 < τ₂ → lam τ₁ = lam τ₂) ∧
      ((¬ ∃ g : ℝ → ℝ, (∀ t : ℝ, g (t + 1) = g t) ∧
          ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) = (∫ s in (0 : ℝ)..1, c (x, s)) + g t) →
        ∀ τ : ℝ, 0 < τ → ∃ D : ℝ, 0 < D ∧ HasDerivAt lam D τ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_2_2_13 hΩ hα hα1 hc hcper hlam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
