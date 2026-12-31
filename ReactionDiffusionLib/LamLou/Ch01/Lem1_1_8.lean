/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
import ReactionDiffusionLib.Proof.LamLou_1_1_8

/-!
# Growth lemma (Lam–Lou, Lemma 1.1.8)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 1.1.8
(Growth Lemma due to Krylov–Safonov) (p. 8). In the book: for constants `R > 0`, `α > 0` and
`Q = {(x, t) : |x| < R, −αR² < t < 0}`, there is a uniform constant `κ > 0` with the following
property. If `u ∈ C(Q̄)`, `u ≥ 0` in `Q`, `u_t + L u ≤ 0` in `Q` in the generalized sense, and
`u ≥ h` on `{|x| < εR, t = −αR²}` for some `h > 0` and `0 < ε < 1`, then `u ≥ ε^κ h / 2` on
`{|x| < R/2, t = 0}`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_1_1_8`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Lemma 1.1.8, p. 8.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma 1.1.8** (p. 8). Coefficients: standing assumptions read on `Q`;
`κ` is chosen after `R`, `α` and the operator and is uniform in `u`, `h`, `ε`. Stated with
`ũ_t + L ũ ≥ 0` (generalized supersolutions) in place of the printed `≤ 0`, and with
`0 < ε ≤ 1/2` in place of `0 < ε < 1`. The printed sign is that of the source (G. M. Lieberman,
*Second Order Parabolic Differential Equations*, 1996, Lemma 2.6), whose operator is
`a^{ij} D_{ij} u + b^i D_i u + c u − u_t`; in the book's convention `u_t + L u` the matching
class is that of supersolutions (with `≤ 0`, `u = h e^{−M(t + αR²)}`, `L = −Δ`, `M` large, does
not satisfy the conclusion). `κ` cannot be uniform for `ε` close to `1`
(heat equation with initial data equal to `h` on `|x| < ε`: `u(0, 0) ≤ 0.108 h` for every `ε < 1`);
the source's proof gives `κ` blowing up as `ε → 1`, and its application (Step 4 of the proof of
Theorem 1.1.9, for `−u`, a nonnegative supersolution) uses one fixed `ε`. -/
theorem lamlou_lem_1_1_8 {N : ℕ} {R α : ℝ} (hR : 0 < R) (hα : 0 < α)
    {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hQ : Q = {X | ‖X.1‖ < R ∧ -α * R ^ 2 < X.2 ∧ X.2 < 0})
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (ha : ContinuousOn a (closure Q))
    (hb : ContinuousOn b (closure Q))
    (hc : ContinuousOn c (closure Q))
    (hell : ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ X ∈ Q,
      ∀ ξ : EuclideanSpace ℝ (Fin N), lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContinuousOn u (closure Q) →
      (∀ X ∈ Q, 0 ≤ u X) →
      IsParabolicGenSupersolution Q a b c (fun _ _ _ => 0) u →
      ∀ h ε : ℝ, 0 < h → 0 < ε → ε ≤ 1 / 2 →
        (∀ x : EuclideanSpace ℝ (Fin N), ‖x‖ < ε * R → h ≤ u (x, -α * R ^ 2)) →
        ∀ x : EuclideanSpace ℝ (Fin N), ‖x‖ < R / 2 → ε ^ κ * h / 2 ≤ u (x, 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_1_1_8 hR hα hQ ha hb hc hell
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
