/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_2_2_12

/-!
# Remark 2.2.12 (Lam–Lou, p. 45)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 2.2.12
(p. 45). In the book: Bai et al. [2] give the high-order expansion of `λ_1` for a sufficiently large
diffusion rate `d`, and show in particular that "`λ_1` is monotone non-decreasing for a sufficiently
large diffusion rate `d`"; [21] is cited for related results on the principal Floquet bundle and on
the evolution of dispersal in environments that vary in space and time.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_12`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 2.2.12,
  p. 45.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 2.2.12** (p. 45). In the book: Bai et al. [2] give the high-order expansion of
`λ_1` for a sufficiently large diffusion rate `d`, and show in particular that "`λ_1` is monotone
non-decreasing for a sufficiently large diffusion rate `d`"; [21] is cited for related results on
the principal Floquet bundle and on the evolution of dispersal in environments that vary in space
and time.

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
* Formalized: the second sentence, "`λ_1` is monotone non-decreasing for a sufficiently large
  diffusion rate `d`": some `d_0 > 0` with `λ_1` nondecreasing on `(d_0, ∞)`. Not formalized: the
  first sentence
  (the expansion of [2, Lemma 3.3] is not stated in the book) and the pointer to [21].
* Added hypothesis (the literal hypothesis of [2]), from the source
  [2] (X. Bai, X. He, W.-M. Ni, J. Eur. Math. Soc. 25 (2023) 4583–4637, Proposition 3.2): "for
  any `d > d_K` and `h ∈ C_T^{α,α/2}(Ω̄ × ℝ)` with `h_t ∈ L^2((0, T), L^2(Ω))` satisfying (3.5)
  `‖h‖_{L^∞(Ω×(0,T))} + ‖h_t‖_{L^2((0,T),L^2(Ω))} ≤ K`", here with `h = c`, `T = 1`. Encoded as:
  some `c_t ∈ L^2(Ω × (0, 1))` with `c(x, t) = c(x, 0) + ∫_0^t c_t(x, s) ds` for `t ∈ [0, 1]` and
  almost every `x ∈ Ω`. For continuous `c` this is equivalent to the weak time derivative of `c`
  being in `L^2(Ω × (0, 1)) ≅ L^2((0, 1); L^2(Ω))` (Fubini and absolute continuity on lines; for
  almost every `x`, `c_t(x, ·)` is in `L^1(0, 1)`, so the interval integral is genuine); one period
  suffices by periodicity. Proof route: [2, (3.9)] gives `∂_d λ_1 > 0` for large `d` if `c` is
  spatially heterogeneous; if `c` is independent of `x`, `λ_1 = −∫_0^1 c` for every `d` (Lemma
  2.2.1). The book states the claim for every Hölder `c` of (2.4); [2] proves it under this
  time-regularity hypothesis. -/
theorem lamlou_rem_2_2_12 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    (hct : ∃ ct : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      MemLp ct 2 (volume.restrict (Ω ×ˢ Set.Ioo 0 1)) ∧
      ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        c (x, t) = c (x, 0) + ∫ s in (0 : ℝ)..t, ct (x, s))
    {lam1 : ℝ → ℝ}
    (hlam1 : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam1 d)) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ MonotoneOn lam1 (Set.Ioi d₀) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_2_2_12 hΩ hα hα1 hc hcper hct hlam1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
