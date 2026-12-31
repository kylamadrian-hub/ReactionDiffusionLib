/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
import ReactionDiffusionLib.Proof.LamLou_1_1_7

/-!
# Boundary point lemma (Lam–Lou, Theorem 1.1.7)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 1.1.7
(Boundary Point Lemma) (p. 7). In the book: given `R > 0` and `Y = (y, s) ∈ ℝ^{N+1}`, let
`P_R = P_R(Y) = {X = (x, t) : |x − y|² + (s − t) < R², and t < s}` (the lower paraboloid).
Let `u ∈ C(P̄_R)` satisfy `u_t + L u ≤ 0` in `P_R` in the generalized sense, and let
`X_1 = (x_1, s)` with `|x_1 − y| = R` satisfy (1.11): `u(X_1) > u(X)` and `c(X) u(X_1) ≤ 0` for
all `X ∈ P_R`. Then `β · ∇_x u(X_1) > 0` for every vector `β` with `β · (x_1 − y) > 0`, meaning
`liminf_{h→0+} (u(x_1, s) − u(x_1 − βh, s))/h > 0`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_1_1_7`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.1.7, pp. 7–8.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Filter Topology

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 1.1.7** (p. 7). Coefficients: the standing assumptions of §1.1 read on `P_R`
(continuous on `P̄_R`, uniformly elliptic in `P_R`). Conclusion `liminf_{h→0+}
(u(x_1, s) − u(x_1 − hβ, s))/h > 0`, encoded without `liminf` junk: some `δ > 0`
bounds the difference quotient from below for all small `h > 0`. -/
theorem lamlou_thm_1_1_7 {N : ℕ} {R : ℝ} (hR : 0 < R) (y : EuclideanSpace ℝ (Fin N)) (s : ℝ)
    {P : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hP : P = {X | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s})
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (ha : ContinuousOn a (closure P))
    (hb : ContinuousOn b (closure P))
    (hc : ContinuousOn c (closure P))
    (hell : ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ X ∈ P,
      ∀ ξ : EuclideanSpace ℝ (Fin N), lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu_cont : ContinuousOn u (closure P))
    (hu : IsParabolicGenSubsolution P a b c (fun _ _ _ => 0) u)
    (x₁ : EuclideanSpace ℝ (Fin N)) (hx₁ : ‖x₁ - y‖ = R)
    (hmax : ∀ X ∈ P, u X < u (x₁, s))
    (hcu : ∀ X ∈ P, c X * u (x₁, s) ≤ 0)
    (β : EuclideanSpace ℝ (Fin N)) (hβ : 0 < inner ℝ β (x₁ - y)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), δ ≤ (u (x₁, s) - u (x₁ - h • β, s)) / h :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_1_1_7
      hR y s hP ha hb hc hell hu_cont hu x₁ hx₁ hmax hcu β hβ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
