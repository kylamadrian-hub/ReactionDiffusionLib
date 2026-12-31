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
import ReactionDiffusionLib.Proof.LamLou_2_2_5

/-!
# Lemma 2.2.5 (Lam–Lou, p. 39)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 2.2.5
(p. 39). In the book: for the principal eigenvalue `λ_1` of (2.4), `λ_1 ≤ μ_1` for every
`d > 0`, with equality exactly when `c(x, t) − ĉ(x)` does not depend on `x`. Here "`μ_1`
denote[s] the smallest eigenvalue of (2.11)" `−d Δψ − (∫_0^1 c(x, t) dt) ψ = μ ψ`, `x ∈ Ω`,
`n · ∇ψ = 0`, `x ∈ ∂Ω`, and `ĉ(x) = ∫_0^1 c(x, s) ds` (p. 36).

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_2_2_5`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 2.2.5, p.
  39.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma 2.2.5** (p. 39). In the book: for the principal eigenvalue `λ_1` of (2.4),
`λ_1 ≤ μ_1` for every `d > 0`, with equality exactly when `c(x, t) − ĉ(x)` does not depend on
`x`. Here "`μ_1` denote[s] the smallest eigenvalue of (2.11)" `−d Δψ − (∫_0^1
c(x, t) dt) ψ = μ ψ`, `x ∈ Ω`, `n · ∇ψ = 0`, `x ∈ ∂Ω`, and `ĉ(x) = ∫_0^1 c(x, s) ds` (p. 36).

Encoding.
* Problem (2.4) (p. 36): `Ω` a bounded domain with smooth boundary (`IsSmoothConnectedDomain`,
  the standing assumption of Chapter 1); `c` Hölder continuous on `Ω̄ × ℝ` with some exponent `α
  ∈ (0, 1)` (product metric; equivalent to parabolic Hölder continuity for a bounded periodic
  function), `1`-periodic in `t`.
* "The principal eigenvalue `λ_1` of (2.4)" is `IsPeriodicParabolicPrincipalEigenvalue` (Theorem
  2.1.1) with `T = 1`, `L = −d Δ − c` (`a = d I`, `b = 0`) and the Neumann operator `n · ∇` (`p =
  n = −inwardUnitNormal Ω`, `p^0 = 0`, as in `lamlou_prop_1_3_19`).
* "`μ_1` the smallest eigenvalue of (2.11)" (`−d Δψ − (∫_0^1 c(x, t) dt) ψ = μ ψ` in `Ω`, `n · ∇ψ
  = 0` on `∂Ω`) is the principal eigenvalue `IsObliquePrincipalEigenvalue` of Chapter 1 (`a = d
  I`, `b = 0`, `c = ĉ`, `p = n`, `p^0 = 0`, as in `lamlou_prop_1_3_19`); for this self-adjoint
  problem the principal eigenvalue is the smallest eigenvalue.
* "`c(x, t) − ĉ(x)` independent of `x`": `c(x, t) − ĉ(x) = c(y, t) − ĉ(y)` for `x, y ∈ Ω`, `t ∈
  ℝ`. -/
theorem lamlou_lem_2_2_5 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d) {lam1 mu1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam1)
    (hmu1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (fun x => -inwardUnitNormal Ω x) 0 mu1) :
    lam1 ≤ mu1 ∧
      (lam1 = mu1 ↔ ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ,
        c (x, t) - (∫ s in (0 : ℝ)..1, c (x, s)) = c (y, t) - ∫ s in (0 : ℝ)..1, c (y, s)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_2_2_5 hΩ hα hα1 hc hcper hd hlam1 hmu1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
