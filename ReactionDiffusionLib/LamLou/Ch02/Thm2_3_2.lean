/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import ReactionDiffusionLib.LamLou.Ch02.IsCompetitionGloballyAsymptoticallyStable
import ReactionDiffusionLib.Proof.LamLou_2_3_2

/-!
# Theorem 2.3.2 (Lam–Lou, p. 53)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 2.3.2
(p. 53). In the book: assume `d_1 = d_2`, `m ∈ C^2`, `∫_Ω ∫_0^1 m(x, t) dx dt > 0`, and
`∂_{xt} m(x, t) ≢ φ(x) g(t)` for every `φ ∈ C(ℝ; ℝ)` and every 1-periodic `g ∈ C([0, 1]; ℝ)`.
Then, among all solutions `(u, v)` of (2.35) with `u_0 ≥, ≢ 0` and `v_0 ≥, ≢ 0`, (i) for
`τ > 1` the semi-trivial periodic solution `E_2 = (0, ṽ)` is globally asymptotically stable, and
(ii) for `τ < 1` the semi-trivial periodic solution `E_1 = (ũ, 0)` is globally asymptotically
stable.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_2_3_2`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 2.3.2,
  p. 53.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 2.3.2** (p. 53). In the book: assume `d_1 = d_2`, `m ∈ C^2`,
`∫_Ω ∫_0^1 m(x, t) dx dt > 0`, and `∂_{xt} m(x, t) ≢ φ(x) g(t)` for every `φ ∈ C(ℝ; ℝ)` and
every 1-periodic `g ∈ C([0, 1]; ℝ)`. Then, among all solutions `(u, v)` of (2.35) with
`u_0 ≥, ≢ 0` and `v_0 ≥, ≢ 0`, (i) for `τ > 1` the semi-trivial periodic solution
`E_2 = (0, ṽ)` is globally asymptotically stable, and (ii) for `τ < 1` the semi-trivial
periodic solution `E_1 = (ũ, 0)` is globally asymptotically stable.

Encoding.
* `Ω` a bounded domain with smooth boundary; `τ > 0`; `d_1 = d_2 = d > 0`; `m ∈ C^2(Ω̄ × ℝ)`
  (`ContDiffOn ℝ 2` on `Ω̄ × ℝ`), `1`-periodic in `t`. Positivity of `m` (standing in (2.35)) is not
  assumed: the hypothesis `∫∫ m > 0` is what makes `E_1`, `E_2` exist (Lemma 2.2.1).
* "`∂_{xt} m ≢ φ(x) g(t)`": there are no `φ : Ω̄ → ℝ^N` continuous and `g` continuous and
  `1`-periodic with `∇_x ∂_t m(x, t) = g(t) φ(x)` for all `x ∈ Ω`, `t ∈ ℝ` (`φ` read as `ℝ^N`-valued
  on `Ω̄`; printed `φ ∈ C(ℝ; ℝ)`).
* Solutions: classical, with initial data `u_0 = u(·, 0)`, `v_0 = v(·, 0)` in `C(Ω̄)`.
* The conclusions include the existence of `E_2 = (0, ṽ)` (resp. `E_1 = (ũ, 0)`): a solution of
  (2.35) whose nonzero component is positive on `Ω̄ × [0, ∞)` and `1`-periodic in `t ≥ 0`.
* (2.35) and its solutions: `IsCompetitionNeumannSolution` (classical solutions for `t ≥ 0`, Neumann
  conditions); "globally asymptotically stable among all solutions with `u_0 ≥, ≢ 0`, `v_0 ≥, ≢ 0`":
  `IsCompetitionGloballyAsymptoticallyStable` (Lyapunov stable and globally attractive in the sup
  norm on `Ω̄`). -/
theorem lamlou_thm_2_3_2 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {τ d : ℝ} (hτ : 0 < τ) (hd : 0 < d)
    {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 m (closure Ω ×ˢ Set.univ))
    (hmper : ∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t))
    (hmint : 0 < ∫ x in Ω, ∫ t in (0 : ℝ)..1, m (x, t))
    (hsep : ¬ ∃ (φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (g : ℝ → ℝ),
      ContinuousOn φ (closure Ω) ∧ Continuous g ∧ (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, gradient (fun y => deriv (fun s => m (y, s)) t) x = g t • φ x) :
    (1 < τ → ∃ V : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < V X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) ∧
        IsCompetitionNeumannSolution Ω τ d d m 0 V ∧
        IsCompetitionGloballyAsymptoticallyStable Ω τ d d m 0 V) ∧
      (τ < 1 → ∃ U : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < U X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → U (x, t + 1) = U (x, t)) ∧
        IsCompetitionNeumannSolution Ω τ d d m U 0 ∧
        IsCompetitionGloballyAsymptoticallyStable Ω τ d d m U 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_2_3_2 hΩ hτ hd hm hmper hmint hsep
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
