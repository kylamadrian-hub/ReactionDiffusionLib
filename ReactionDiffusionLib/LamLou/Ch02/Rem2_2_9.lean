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
import ReactionDiffusionLib.Proof.LamLou_2_2_9

/-!
# Remark 2.2.9 (Lam–Lou, p. 42)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 2.2.9
(p. 42). In the book: the authors conjecture that `λ_1` is monotone non-decreasing in `d`
whenever (2.19) `∫_0^1 max_{x∈Ω̄} c(x, t) dt = max_{x∈Ω̄} ∫_0^1 c(x, t) dt` holds, and note that
the conjecture is true when `c` does not depend on `t`, in which case (2.19) holds
automatically.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_9`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 2.2.9, p.
  42.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 2.2.9** (p. 42). In the book: the authors conjecture that `λ_1` is monotone
non-decreasing in `d` whenever (2.19) `∫_0^1 max_{x∈Ω̄} c(x, t) dt = max_{x∈Ω̄} ∫_0^1 c(x, t) dt`
holds, and note that the conjecture is true when `c` does not depend on `t`, in which case
(2.19) holds automatically.

Encoding.
* Problem (2.4) (p. 36): `Ω` a bounded domain with smooth boundary (`IsSmoothConnectedDomain`, the
  standing assumption of Chapter 1); `c` Hölder continuous on `Ω̄ × ℝ` with some exponent `α ∈ (0,
  1)` (product metric; equivalent to parabolic Hölder continuity for a bounded periodic function),
  `1`-periodic in `t`.
* "The principal eigenvalue `λ_1` of (2.4)" is `IsPeriodicParabolicPrincipalEigenvalue` (Theorem
  2.1.1) with `T = 1`, `L = −d Δ − c` (`a = d I`, `b = 0`) and the Neumann operator `n · ∇` (`p = n
  = −inwardUnitNormal Ω`, `p^0 = 0`, as in `lamlou_prop_1_3_19`).
* "`λ_1`" as a function of `d`: any `lam1 : ℝ → ℝ` such that `lam1 d` is the principal eigenvalue of
  (2.4) for every `d > 0` (values at `d ≤ 0` irrelevant).
* Only the two assertions about `c` independent of `t` are formalized ((2.19) holds, and `λ_1` is
  nondecreasing on `d ∈ (0, ∞)`); the conjecture itself is an open problem and is not stated.
* "`c` independent of `t`": `c(x, t) = c(x, s)` for `x ∈ Ω`, `t, s ∈ ℝ`; `max_{x∈Ω̄} c(x, t)` is
  `sSup ((fun x => c (x, t)) '' Ω)` (as in `lamlou_prop_1_3_16`: `Ω ≠ ∅`, `c(·, t)` bounded and
  continuous on `Ω̄`, so no junk value). -/
theorem lamlou_rem_2_2_9 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    (hct : ∀ x ∈ Ω, ∀ t s : ℝ, c (x, t) = c (x, s))
    {lam1 : ℝ → ℝ}
    (hlam1 : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam1 d)) :
    (∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) =
        sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω) ∧
      MonotoneOn lam1 (Set.Ioi 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_2_2_9 hΩ hα hα1 hc hcper hct hlam1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
