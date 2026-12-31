/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_2_2_11

/-!
# Corollary 2.2.11 (Lam–Lou, p. 44)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Corollary
2.2.11 (p. 44). In the book: if `c(x, t)` is nonconstant in `x` while `ĉ(x)` is constant in
`x`, then (i) `∂_d λ(d_1, c) < 0` for some `d_1 > 0`, and (ii) `λ(d_1, c) = λ(d_2, c)` for some
`0 < d_1 < d_2`. Here (p. 44), for `d > 0` and `c ∈ C(Ω̄ × ℝ)`, `λ(d, c)` denotes the principal
eigenvalue of (2.4).

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_cor_2_2_11`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Corollary
  2.2.11, p. 44.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Corollary 2.2.11** (p. 44). In the book: if `c(x, t)` is nonconstant in `x` while
`ĉ(x)` is constant in `x`, then (i) `∂_d λ(d_1, c) < 0` for some `d_1 > 0`, and (ii)
`λ(d_1, c) = λ(d_2, c)` for some `0 < d_1 < d_2`. Here (p. 44), for `d > 0` and
`c ∈ C(Ω̄ × ℝ)`, `λ(d, c)` denotes the principal eigenvalue of (2.4).

Encoding.
* `Ω` a bounded domain with smooth boundary; `c ∈ C(Ω̄ × ℝ)`, `1`-periodic in `t` (as printed before
  the corollary: continuity only, not the Hölder continuity of (2.4)).
* `λ(·, c)`: any `lam : ℝ → ℝ` with `lam d` the principal eigenvalue of (2.4)
  (`IsPeriodicParabolicPrincipalEigenvalue`, `T = 1`, `a = d I`, `b = 0`, Neumann) for every `d >
  0`.
* "`c` nonconstant in `x`": `c(x, t) ≠ c(y, t)` for some `t` and `x, y ∈ Ω`; "`ĉ` constant in `x`":
  `ĉ(x) = ĉ(y)` for `x, y ∈ Ω`.
* (i) "`∂_d λ(d_1, c) < 0`": `lam` has a derivative `D < 0` at `d_1` (`HasDerivAt`, which includes
  differentiability at `d_1`). -/
theorem lamlou_cor_2_2_11 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    (hx : ∃ t : ℝ, ∃ x ∈ Ω, ∃ y ∈ Ω, c (x, t) ≠ c (y, t))
    (hhat : ∀ x ∈ Ω, ∀ y ∈ Ω, (∫ t in (0 : ℝ)..1, c (x, t)) = ∫ t in (0 : ℝ)..1, c (y, t))
    {lam : ℝ → ℝ}
    (hlam : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam d)) :
    (∃ d₁ : ℝ, 0 < d₁ ∧ ∃ D : ℝ, D < 0 ∧ HasDerivAt lam D d₁) ∧
      ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ d₁ < d₂ ∧ lam d₁ = lam d₂ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_cor_2_2_11 hΩ hc hcper hx hhat hlam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
