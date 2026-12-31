/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import ReactionDiffusionLib.Proof.LamLou_1_2_7

/-!
# Local maximum principle (Lam–Lou, Theorem 1.2.7)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, before
Theorem 1.2.7 (p. 13): for `X_0 = (x_0, t_0)`,
`Q(X_0, R) = {(x, t) : |x − x_0| < R, t_0 − R² < t < t_0}`. Theorem 1.2.7 (Local maximum
principle), in the book: if `u ∈ W^{2,1}_{N+1}(Q(X_0, R))` satisfies `u_t + L u ≤ f` in
`Q(X_0, R)` in the strong sense, then for every `p > 0` and `r ∈ (0, 1)` some constant `C`,
"determined only by `p`, `r` and bounds of the coefficients", gives
`sup_{Q(X_0, rR)} u ≤ C [(R^{−N−2} ∫_{Q(X_0,R)} (u⁺)^p dX)^{1/p} +
R^{N/(N+1)} ‖f‖_{L^{N+1}(Q(X_0,R))}]`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_1_2_7`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.2.7, p. 13.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set MeasureTheory

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 1.2.7** (p. 13). "Determined only by `p`, `r` and bounds of the
coefficients": `C` is chosen after `p`, `r`, an ellipticity constant `λ_0`, a bound `Λ` of the
coefficients and an upper bound `R_0` of the radius, and is uniform in `R ∈ (0, R_0]`, `X_0`, the
coefficients, `f` and `u`. `C` depends on `R_0` (with lower-order terms no constant independent
of the radius exists: take `c ≡ Λ > 0`, `u = e^{Λ(t − t_0)}`, `R → ∞`); by parabolic scaling
one constant serves all `R ≤ R_0`, as in Lieberman's form (constants depending on `ΛR`, `ΛR²`).
Coefficients continuous on `Q̄(X_0, R)` (standing assumption). `sup` is the essential supremum
(`u` is a Sobolev function), the right side is in `[0, ∞]`, and
`(R^{−N−2} ∫ (u⁺)^p)^{1/p} = R^{−(N+2)/p} ‖u⁺‖_{L^p}`. The content is the case of a finite
right side; if `f` has no a.e.-measurable representative, then
`eLpNorm f = ∞` and the inequality is trivially true for that `f`. No measurability hypothesis is
added: the measurable function `f' = u_t − a^{ij} D_{ij} u − b^i D_i u − c u` (in `L^{N+1}`) also
satisfies `u_t + L u ≤ f'`, and the statement applied to `f'` gives a finite bound for every
admissible `u`. -/
theorem lamlou_thm_1_2_7 {N : ℕ} (p : ℝ) (hp : 0 < p) (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1)
    (R₀ : ℝ) (hR₀ : 0 < R₀) (lam0 Λ : ℝ) (hlam0 : 0 < lam0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → R ≤ R₀ → ∀ (X₀ : EuclideanSpace ℝ (Fin N) × ℝ)
      (Q Qr : Set (EuclideanSpace ℝ (Fin N) × ℝ)),
      Q = {X | ‖X.1 - X₀.1‖ < R ∧ X₀.2 - R ^ 2 < X.2 ∧ X.2 < X₀.2} →
      Qr = {X | ‖X.1 - X₀.1‖ < r * R ∧ X₀.2 - (r * R) ^ 2 < X.2 ∧ X.2 < X₀.2} →
      ∀ (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      ContinuousOn a (closure Q) →
      ContinuousOn b (closure Q) →
      ContinuousOn c (closure Q) →
      (∀ X ∈ Q, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) →
      (∀ X ∈ Q, (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      IsParabolicStrongSubsolution ((N : ℝ) + 1) Q a b c f u →
      ∀ᵐ X ∂(volume.restrict Qr),
        ENNReal.ofReal (u X) ≤ ENNReal.ofReal C *
          (ENNReal.ofReal (R ^ (-((N : ℝ) + 2) / p)) *
              eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p)
                (volume.restrict Q) +
            ENNReal.ofReal (R ^ ((N : ℝ) / ((N : ℝ) + 1))) *
              eLpNorm f (ENNReal.ofReal ((N : ℝ) + 1))
                (volume.restrict Q)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_1_2_7 p hp r hr₀ hr₁ R₀ hR₀ lam0 Λ hlam0
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
