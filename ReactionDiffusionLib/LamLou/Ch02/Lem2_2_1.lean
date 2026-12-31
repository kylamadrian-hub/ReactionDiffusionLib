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
import ReactionDiffusionLib.Proof.LamLou_2_2_1

/-!
# Lemma 2.2.1 (Lam–Lou, p. 37)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 2.2.1 (p.
37). In the book: for every `d > 0`,
(2.7) `−∫_0^1 max_{x∈Ω̄} c(x, t) dt ≤ λ_1 ≤ −(1/|Ω|) ∫_Ω ∫_0^1 c(x, t) dt dx`, and "equalities
hold if and only if `c` is independent of `x`".

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_2_2_1`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 2.2.1, p.
  37.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma 2.2.1** (p. 37). In the book: for every `d > 0`,
(2.7) `−∫_0^1 max_{x∈Ω̄} c(x, t) dt ≤ λ_1 ≤ −(1/|Ω|) ∫_Ω ∫_0^1 c(x, t) dt dx`, and "equalities
hold if and only if `c` is independent of `x`".

Encoding.
* Problem (2.4) (p. 36): `Ω` a bounded domain with smooth boundary (`IsSmoothConnectedDomain`, the
  standing assumption of Chapter 1); `c` Hölder continuous on `Ω̄ × ℝ` with some exponent `α ∈ (0,
  1)` (product metric; equivalent to parabolic Hölder continuity for a bounded periodic function),
  `1`-periodic in `t`.
* "The principal eigenvalue `λ_1` of (2.4)" is `IsPeriodicParabolicPrincipalEigenvalue` (Theorem
  2.1.1) with `T = 1`, `L = −d Δ − c` (`a = d I`, `b = 0`) and the Neumann operator `n · ∇` (`p = n
  = −inwardUnitNormal Ω`, `p^0 = 0`, as in `lamlou_prop_1_3_19`).
* `max_{x∈Ω̄} c(x, t)` is `sSup ((fun x => c (x, t)) '' Ω)` (as in `lamlou_prop_1_3_16`: `Ω ≠ ∅`,
  `c(·, t)` bounded and continuous on `Ω̄`, so no junk value); `(1/|Ω|) ∫_Ω ∫_0^1 c` is `⨍ x in Ω, ∫
  t in 0..1, c (x, t)` (`0 < |Ω| < ∞`).
* "Equalities hold if and only if `c` is independent of `x`": each of the two equalities holds if
  and only if `c(x, t) = c(y, t)` for all `x, y ∈ Ω`, `t ∈ ℝ` (the proof treats them separately). -/
theorem lamlou_lem_2_2_1 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d) {lam1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam1) :
    (-(∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) ≤ lam1 ∧
      lam1 ≤ -(⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t))) ∧
    (lam1 = -(∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) ↔
      ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ, c (x, t) = c (y, t)) ∧
    (lam1 = -(⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) ↔
      ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ, c (x, t) = c (y, t)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_2_2_1 hΩ hα hα1 hc hcper hd hlam1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
