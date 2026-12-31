/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch02.IsCompetitionNeumannSolution

/-!
# Global asymptotic stability for (2.35) (Lam–Lou, §2.3)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 2.3.1
(p. 51) asserts that the semi-trivial periodic solution `E_2 = (0, ṽ)` exists and is "globally
asymptotically stable among all solutions" `(u, v)` of (2.35) with `u_0 ≥, ≢ 0` and
`v_0 ≥, ≢ 0`; Theorem 2.3.2 (p. 53) uses the same phrase. Not defined in the book.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsCompetitionGloballyAsymptoticallyStable`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §2.3, Theorems
  2.3.1–2.3.2, pp. 51–53; Appendix E.1 ("locally asymptotically stable" = stable and locally
  attractive).
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, §2.3 (pp. 51–53).** The solution `(U, V)` of (2.35) is globally asymptotically
stable among all solutions `(u, v)` of (2.35) (`IsCompetitionNeumannSolution`) with
`u_0 ≥, ≢ 0` and `v_0 ≥, ≢ 0` on `Ω̄` (`u_0 = u(·, 0)`, `v_0 = v(·, 0)`):
* (Lyapunov stable) for every `ε > 0` there is `δ > 0` such that every such solution with
  `|u − U| + |v − V| < δ` on `Ω̄ × {0}` has `|u − U| + |v − V| < ε` on `Ω̄ × [0, ∞)`;
* (globally attractive) every such solution has `|u − U| + |v − V| → 0` uniformly on `Ω̄` as
  `t → ∞`.
Distances are pointwise sums, equivalent to `‖u(t) − U(t)‖_∞ + ‖v(t) − V(t)‖_∞` (no `sSup`).
"Asymptotically stable" = stable and attractive, as for "locally asymptotically
stable" in Appendix E.1. -/
def IsCompetitionGloballyAsymptoticallyStable {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (τ d₁ d₂ : ℝ) (m U V : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      IsCompetitionNeumannSolution Ω τ d₁ d₂ m u v →
      (∀ x ∈ closure Ω, 0 ≤ u (x, 0) ∧ 0 ≤ v (x, 0)) → (∃ x ∈ closure Ω, u (x, 0) ≠ 0) →
      (∃ x ∈ closure Ω, v (x, 0) ≠ 0) →
      (∀ x ∈ closure Ω, |u (x, 0) - U (x, 0)| + |v (x, 0) - V (x, 0)| < δ) →
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ closure Ω, |u (x, t) - U (x, t)| + |v (x, t) - V (x, t)| < ε) ∧
    ∀ u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, IsCompetitionNeumannSolution Ω τ d₁ d₂ m u v →
      (∀ x ∈ closure Ω, 0 ≤ u (x, 0) ∧ 0 ≤ v (x, 0)) → (∃ x ∈ closure Ω, u (x, 0) ≠ 0) →
      (∃ x ∈ closure Ω, v (x, 0) ≠ 0) →
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ x ∈ closure Ω,
        |u (x, t) - U (x, t)| + |v (x, t) - V (x, t)| < ε

end ReactionDiffusionLib.LamLou

end
