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
import ReactionDiffusionLib.Proof.LamLou_2_2_4

/-!
# Remark 2.2.4 (Lam–Lou, p. 38)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 2.2.4
(p. 38). In the book: a further important quantity is
`max_{x∈Ω̄} ĉ(x) = max_{x∈Ω̄} ∫_0^1 c(x, t) dt`, and one has (2.10)
`∫_0^1 max_{x∈Ω̄} c(x, t) dt ≥ max_{x∈Ω̄} ∫_0^1 c(x, t) dt ≥ (1/|Ω|) ∫_Ω ∫_0^1 c(x, t) dx dt`.
Equality in the first inequality holds if and only if some `x_0` satisfies
`c(x_0, t) = max_{x∈Ω̄} c(x, t)` for all `t ∈ [0, 1]`; equality in the second holds if and only if
`ĉ(x) = ∫_0^1 c(x, t) dt` is independent of `x`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_4`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 2.2.4, p.
  38.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 2.2.4** (p. 38). In the book: a further important quantity is
`max_{x∈Ω̄} ĉ(x) = max_{x∈Ω̄} ∫_0^1 c(x, t) dt`, and one has (2.10)
`∫_0^1 max_{x∈Ω̄} c(x, t) dt ≥ max_{x∈Ω̄} ∫_0^1 c(x, t) dt ≥ (1/|Ω|) ∫_Ω ∫_0^1 c(x, t) dx dt`.
Equality in the first inequality holds if and only if some `x_0` satisfies
`c(x_0, t) = max_{x∈Ω̄} c(x, t)` for all `t ∈ [0, 1]`; equality in the second holds if and only if
`ĉ(x) = ∫_0^1 c(x, t) dt` is independent of `x`.

Encoding.
* Problem (2.4) (p. 36): `Ω` a bounded domain with smooth boundary (`IsSmoothConnectedDomain`, the
  standing assumption of Chapter 1); `c` Hölder continuous on `Ω̄ × ℝ` with some exponent `α ∈ (0,
  1)` (product metric; equivalent to parabolic Hölder continuity for a bounded periodic function),
  `1`-periodic in `t`.
* `max_{x∈Ω̄} c(x, t)` is `sSup ((fun x => c (x, t)) '' Ω)` (as in `lamlou_prop_1_3_16`: `Ω ≠ ∅`,
  `c(·, t)` bounded and continuous on `Ω̄`, so no junk value); `max_{x∈Ω̄} ĉ(x)` likewise `sSup (ĉ
  '' Ω)`; `(1/|Ω|) ∫_Ω ∫_0^1 c` is `⨍ x in Ω, ∫ t in 0..1, c (x, t)` (`0 < |Ω| < ∞`).
* `x_0 ∈ Ω̄` (the maximum is over `Ω̄`); "`ĉ` independent of `x`": `ĉ(x) = ĉ(y)` for `x, y ∈ Ω`. -/
theorem lamlou_rem_2_2_4 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) :
    (sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω) ≤
        ∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) ∧
      ((⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) ≤
        sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω)) ∧
      ((∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) =
          sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω) ↔
        ∃ x₀ ∈ closure Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1, c (x₀, t) = sSup ((fun x => c (x, t)) '' Ω)) ∧
      (sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω) =
          (⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) ↔
        ∀ x ∈ Ω, ∀ y ∈ Ω, (∫ t in (0 : ℝ)..1, c (x, t)) = ∫ t in (0 : ℝ)..1, c (y, t)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_2_2_4 hΩ hα hα1 hc hcper
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
