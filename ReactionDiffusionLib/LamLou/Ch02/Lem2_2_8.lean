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
import ReactionDiffusionLib.Proof.LamLou_2_2_8

/-!
# Lemma 2.2.8 (Lam–Lou, p. 40)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 2.2.8 (p.
40). In the book: (2.14) `lim_{d→0} λ_1 = −max_{x∈Ω̄} ∫_0^1 c(x, t) dt`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_2_2_8`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 2.2.8, p.
  40.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma 2.2.8** (p. 40). In the book: (2.14)
`lim_{d→0} λ_1 = −max_{x∈Ω̄} ∫_0^1 c(x, t) dt`.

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
* `d → 0` is `d → 0+` (`𝓝[>] 0`; the proof: "`d → 0+`"); `max_{x∈Ω̄} ĉ(x)` is `sSup (ĉ '' Ω)` (`ĉ`
  continuous on `Ω̄`, no junk value). -/
theorem lamlou_lem_2_2_8 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    {lam1 : ℝ → ℝ}
    (hlam1 : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam1 d)) :
    Tendsto lam1 (𝓝[>] 0) (𝓝 (-sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_2_2_8 hΩ hα hα1 hc hcper hlam1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
