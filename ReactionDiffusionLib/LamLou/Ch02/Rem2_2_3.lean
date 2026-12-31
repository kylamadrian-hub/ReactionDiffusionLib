/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.Proof.LamLou_2_2_3

/-!
# Remark 2.2.3 (Lam–Lou, p. 38)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 2.2.3
(p. 38). The book cites [5] for the characterization
(2.9) `∫_0^1 max_{x∈Ω̄} c(x, t) dt = sup_{x(t)∈𝒮} ∫_0^1 c(x(t), t) dt`, with
`𝒮 = {x(t) ∈ C[0, ∞) : x(t) = x(t + 1)}`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_3`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 2.2.3, p.
  38.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 2.2.3** (p. 38). The book cites [5] for the characterization
(2.9) `∫_0^1 max_{x∈Ω̄} c(x, t) dt = sup_{x(t)∈𝒮} ∫_0^1 c(x(t), t) dt`, with
`𝒮 = {x(t) ∈ C[0, ∞) : x(t) = x(t + 1)}`.

Encoding.
* Problem (2.4) (p. 36): `Ω` a bounded domain with smooth boundary (`IsSmoothConnectedDomain`, the
  standing assumption of Chapter 1); `c` Hölder continuous on `Ω̄ × ℝ` with some exponent `α ∈ (0,
  1)` (product metric; equivalent to parabolic Hölder continuity for a bounded periodic function),
  `1`-periodic in `t`.
* `max_{x∈Ω̄} c(x, t)` is `sSup ((fun x => c (x, t)) '' Ω)` (as in `lamlou_prop_1_3_16`: `Ω ≠ ∅`,
  `c(·, t)` bounded and continuous on `Ω̄`, so no junk value).
* `𝒮`: paths `x : [0, ∞) → Ω̄` (values in `Ω̄`, where `c` is defined), continuous on `[0, ∞)`, with
  `x(t) = x(t + 1)` for `t ≥ 0`; `sup` as `IsLUB` (no `sSup`).
* Source of the characterization: [5] of the Ch. 2 reference list (not used: the identity is
  proved here). The identity is true for path-connected `Ω̄`. -/
theorem lamlou_rem_2_2_3 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) :
    IsLUB {r : ℝ | ∃ x : ℝ → EuclideanSpace ℝ (Fin N), ContinuousOn x (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → x (t + 1) = x t) ∧ (∀ t : ℝ, 0 ≤ t → x t ∈ closure Ω) ∧
        r = ∫ t in (0 : ℝ)..1, c (x t, t)}
      (∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_2_2_3 hΩ hα hα1 hc hcper
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
