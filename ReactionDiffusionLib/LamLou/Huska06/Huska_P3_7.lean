/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
import ReactionDiffusionLib.Proof.LamLou_Huska_P3_7

/-!
# Uniform interior Harnack inequality with a lag (modelled on Húska 2006, Proposition 3.7)

Our own statement modelled on J. Húska, *Harnack inequality and exponential separation for
oblique derivative problems on Lipschitz domains*, J. Differential Equations 226 (2006) 541–557,
Proposition 3.7 (p. 553; "the usual interior Harnack inequality (see, e.g., [2, Theorem 2.2])",
[2] = E. Fabes, M. Safonov, Y. Yuan, Trans. AMS 351 (1999)). In the paper: for a nonnegative
solution `v` of (1.1) on `Ω × (0, T)`, `δ ∈ (0, T]` with `δ ≤ r_0 / 2`, and points
`X = (x, t)`, `Y = (y, s)` with `x, y ∈ Ω^δ`, `s ≥ δ²` and `t − s ≥ δ²`, one has (3.12)
`v(Y) ≤ C_4 v(X)` with a positive constant `C_4` depending only on `δ, T, N, α_0, d_0, R_0`.
Here `Ω^r = {x ∈ Ω : dist(x, ∂Ω) > r}` (p. 553).

## Main statements

* `ReactionDiffusionLib.LamLou.huska_prop_3_7`

## References

* J. Húska, J. Differential Equations 226 (2006), Proposition 3.7, p. 553.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Metric MeasureTheory TauCeti.PDE

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Interior Harnack inequality on `Ω^δ` with lag `δ²`** (our statement modelled on Húska 2006,
Proposition 3.7, p. 553). Conventions of Lam–Lou: `u_t + L u = u_t −
a^{ij} D_{ij} u − b^i D_i u − c u = 0` (`IsParabolicStrongSolution`, `f = 0`) is Húska's
`−u_t + L u = 0`.

Order of constants: `C_4` is chosen after `Ω` (fixed), `δ`, `T`, an ellipticity constant `λ_0`
and a bound `Λ` of the coefficients, uniformly in the coefficients and in `v`. As in the source,
`C_4` depends on `T` (the consumer, the proof of Lam–Lou Theorem 1.2.6, applies it on time
windows of bounded length after a time translation).

Differences from the printed statement:
1. `Ω` is a smooth bounded connected domain (`IsSmoothConnectedDomain`, as in §1.1), fixed before
   `C_4` (Húska: `C_4` depends on `Ω` only through `R_0 = diam Ω`).
2. The restrictions `δ ≤ T` and `δ ≤ r_0 / 2` are dropped: every `δ > 0` is admitted (for
   `δ² > T / 2` the statement is vacuous; for fixed `Ω`, `Ω^δ` lies in a compact subset of the
   connected open set `Ω`, so a Harnack chain of bounded length exists).
3. Only the interior part of "solution of (1.1)" is assumed: the boundary condition `M v = 0` and
   the obliqueness hypotheses on `M` are not (the constant of the source does not depend on the
   boundary data `r_0, ω_0, μ_0, ε_0, μ_1`). `v ∈ C(Ω̄ × [0, T])` is kept (as in the source), so
   that the pointwise values of `v` are those of the continuous representative.
4. Coefficients: bounded (by `Λ`) and a.e. strongly measurable on `Ω × (0, T)` (Húska: `L^∞`),
   uniformly elliptic there; no continuity.
5. `Ω^δ` is `{x ∈ Ω : δ < infDist x ∂Ω}`; the time `t` of `X` is in `(0, T]` (`t ≤ T`, as
   `X ∈ Ω × (0, T]` in the source). -/
theorem huska_prop_3_7 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) (δ : ℝ) (hδ : 0 < δ) (T : ℝ) (lam0 Λ : ℝ)
    (hlam0 : 0 < lam0) :
    ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      (∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) →
      (∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      (∀ i j, AEStronglyMeasurable (fun X => a X i j) (volume.restrict (Ω ×ˢ Ioo 0 T))) →
      (∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (Ω ×ˢ Ioo 0 T))) →
      AEStronglyMeasurable c (volume.restrict (Ω ×ˢ Ioo 0 T)) →
      ∀ v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, ContinuousOn v (closure Ω ×ˢ Icc 0 T) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ Ω ×ˢ Ioo 0 T →
        IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) v) →
      (∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ v X) →
      ∀ s t : ℝ, δ ^ 2 ≤ s → δ ^ 2 ≤ t - s → t ≤ T →
      ∀ x ∈ Ω, δ < infDist x (frontier Ω) → ∀ y ∈ Ω, δ < infDist y (frontier Ω) →
        v (y, s) ≤ C₄ * v (x, t) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.huska_prop_3_7 hΩ δ hδ T lam0 Λ hlam0
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
