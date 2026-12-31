/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_2_2_2

/-!
# Remark 2.2.2 (Lam–Lou, p. 38)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 2.2.2
(p. 38). In the book: the remark observes that the estimates
(2.8) `−∫_0^1 max_{x∈Ω̄} c(x, t) dt ≤ λ_1 ≤ −∫_0^1 min_{x∈Ω̄} c(x, t) dt` `∀ d > 0`
could hold for more general operators `ℒ` and oblique derivative boundary operators
`ℬ = p^i D_i` (i.e. with `p^0 ≡ 0`).

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_2`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 2.2.2, p.
  38.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 2.2.2** (p. 38). In the book: the remark observes that the estimates
(2.8) `−∫_0^1 max_{x∈Ω̄} c(x, t) dt ≤ λ_1 ≤ −∫_0^1 min_{x∈Ω̄} c(x, t) dt` `∀ d > 0`
could hold for more general operators `ℒ` and oblique derivative boundary operators
`ℬ = p^i D_i` (i.e. with `p^0 ≡ 0`).

Encoding.
* Read as: (2.8) holds for every operator `ℒ = ∂_t − a^{ij} D_{ij} − b^i D_i − c` with continuous
  `1`-periodic coefficients (the standing setting `IsParabolicObliqueSetting` with `T = 1`, as in
  Theorem 2.1.1) and every oblique `ℬ = p^i D_i` (`p · n > 0`, `p^0 = 0`), for every principal
  eigenvalue `λ_1` of (2.1) with `T = 1`; the case `a = d I`, `b = 0` gives "`∀ d > 0`". No
  regularity of `p` is needed, since `λ_1` is given.
* `max`, `min` over `Ω̄` as `sSup`, `sInf` over `Ω` (`c(·, t)` continuous on `Ω̄`, `Ω ≠ ∅` bounded:
  no junk value). -/
theorem lamlou_rem_2_2_2 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicObliqueSetting Ω 1 a b c p 0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + 1) = a (x, t) ∧ b (x, t + 1) = b (x, t) ∧ c (x, t + 1) = c (x, t))
    (hpper : ∀ x ∈ frontier Ω, ∀ t : ℝ, p (x, t + 1) = p (x, t)) {lam1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1 a b c p 0 lam1) :
    -(∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) ≤ lam1 ∧
      lam1 ≤ -(∫ t in (0 : ℝ)..1, sInf ((fun x => c (x, t)) '' Ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_2_2_2 hset hper hpper hlam1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
