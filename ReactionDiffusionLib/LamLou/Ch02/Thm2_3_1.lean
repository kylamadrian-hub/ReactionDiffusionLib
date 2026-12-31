/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import ReactionDiffusionLib.LamLou.Ch02.IsCompetitionGloballyAsymptoticallyStable
public import Mathlib.Topology.MetricSpace.Holder
import ReactionDiffusionLib.Proof.LamLou_2_3_1

/-!
# Theorem 2.3.1 (Lam–Lou, p. 51)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 2.3.1
(p. 51): for `τ = 1` there are a 1-periodic function `m(x, t)` and diffusion rates
`0 < d_1 < d_2` for which the semi-trivial periodic solution `E_2 = (0, ṽ)` exists and is
globally asymptotically stable among all solutions `(u, v)` of (2.35) with `u_0 ≥, ≢ 0` and
`v_0 ≥, ≢ 0`. In (2.35) (p. 51) the intrinsic growth rate `m(x, t)` is positive, continuous in
`Ω̄ × ℝ`, and `1`-periodic in `t`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_2_3_1`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 2.3.1,
  p. 51.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 2.3.1** (p. 51). In the book: for `τ = 1` there are a 1-periodic function
`m(x, t)` and diffusion rates `0 < d_1 < d_2` for which the semi-trivial periodic solution
`E_2 = (0, ṽ)` exists and is globally asymptotically stable among all solutions `(u, v)` of
(2.35) with `u_0 ≥, ≢ 0` and `v_0 ≥, ≢ 0`. In (2.35) (p. 51) the intrinsic growth rate
`m(x, t)` is positive, continuous in `Ω̄ × ℝ`, and `1`-periodic in `t`.

Encoding.
* `Ω` a bounded domain with smooth boundary in `ℝ^N`, `N ≥ 1` (for `N = 0` the domain is a point,
  `d_1, d_2` play no role, `u/v` is constant along solutions, and the statement is false).
* The function `m` produced is positive and continuous on `Ω̄ × ℝ` and `1`-periodic in `t` (the
  standing assumptions on `m` in (2.35)), and in addition Hölder continuous on `Ω̄ × ℝ` (a
  strengthening of the conclusion, so that (2.35) has classical solutions for all continuous data;
  the book's proof builds `m = c + λ(d_1, c) + η φ_1` with `c` free, which gives it).
* Solutions: classical, with initial data `u_0 = u(·, 0)`, `v_0 = v(·, 0)` in `C(Ω̄)`.
* "The semi-trivial periodic solution `E_2 = (0, ṽ)` exists": some `ṽ > 0` on `Ω̄ × [0, ∞)`,
  `1`-periodic in `t ≥ 0`, with `(0, ṽ)` a solution of (2.35) (with `τ = 1`).
* (2.35) and its solutions: `IsCompetitionNeumannSolution` (classical solutions for `t ≥ 0`, Neumann
  conditions); "globally asymptotically stable among all solutions with `u_0 ≥, ≢ 0`, `v_0 ≥, ≢ 0`":
  `IsCompetitionGloballyAsymptoticallyStable` (Lyapunov stable and globally attractive in the sup
  norm on `Ω̄`). -/
theorem lamlou_thm_2_3_1 {N : ℕ} (hN : 1 ≤ N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ (m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (d₁ d₂ : ℝ), 0 < d₁ ∧ d₁ < d₂ ∧
      ContinuousOn m (closure Ω ×ˢ Set.univ) ∧
      (∃ α K : ℝ≥0, 0 < α ∧ α < 1 ∧ HolderOnWith K α m (closure Ω ×ˢ Set.univ)) ∧
      (∀ X ∈ closure Ω ×ˢ Set.univ, 0 < m X) ∧
      (∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t)) ∧
      ∃ V : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < V X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) ∧
        IsCompetitionNeumannSolution Ω 1 d₁ d₂ m 0 V ∧
        IsCompetitionGloballyAsymptoticallyStable Ω 1 d₁ d₂ m 0 V :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_2_3_1 hN hΩ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
