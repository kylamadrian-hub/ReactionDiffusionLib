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
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_2_2_6

/-!
# Remark 2.2.6 (Lam–Lou, p. 40)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 2.2.6
(p. 40): Lemma 2.2.5 improves the upper bound in (2.7); a more general result of Hutson et al.
is cited ([19]).

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_6`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 2.2.6, p.
  40.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 2.2.6** (p. 40). In the book: Lemma 2.2.5 improves the upper bound in
(2.7); a more general result of Hutson et al. is cited ([19]).

Encoding.
* Problem (2.4) (p. 36): `Ω` a bounded domain with smooth boundary (`IsSmoothConnectedDomain`, the
  standing assumption of Chapter 1); `c` Hölder continuous on `Ω̄ × ℝ` with some exponent `α ∈ (0,
  1)` (product metric; equivalent to parabolic Hölder continuity for a bounded periodic function),
  `1`-periodic in `t`.
* "`μ_1` the smallest eigenvalue of (2.11)" (`−d Δψ − (∫_0^1 c(x, t) dt) ψ = μ ψ` in `Ω`, `n · ∇ψ =
  0` on `∂Ω`) is the principal eigenvalue `IsObliquePrincipalEigenvalue` of Chapter 1 (`a = d I`, `b
  = 0`, `c = ĉ`, `p = n`, `p^0 = 0`, as in `lamlou_prop_1_3_19`); for this self-adjoint problem the
  principal eigenvalue is the smallest eigenvalue.
* "A better upper bound than (2.7)": `μ_1 ≤ −(1/|Ω|) ∫_Ω ∫_0^1 c`, the upper bound of (2.7) (with
  `λ_1 ≤ μ_1` of Lemma 2.2.5 this places `μ_1` between `λ_1` and that bound); `(1/|Ω|) ∫_Ω ∫_0^1 c`
  is `⨍ x in Ω, ∫ t in 0..1, c (x, t)` (`0 < |Ω| < ∞`). The reference to [19] has no statement and
  is not formalized. -/
theorem lamlou_rem_2_2_6 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d) {mu1 : ℝ}
    (hmu1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (fun x => -inwardUnitNormal Ω x) 0 mu1) :
    mu1 ≤ -(⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_2_2_6 hΩ hα hα1 hc hcper hd hmu1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
