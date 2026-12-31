/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.Proof.LamLou_Huska_L3_5

/-!
# Boundary local maximum principle for the oblique problem (modelled on Húska 2006, Lemma 3.5)

Our own statement modelled on J. Húska, *Harnack inequality and exponential separation for
oblique derivative problems on Lipschitz domains*, J. Differential Equations 226 (2006) 541–557,
Lemma 3.5 (p. 550). In the paper: let `X_0 = (x_0, t_0)` with `x_0 ∈ ∂Ω`, `t_0 ∈ (0, T]`, and
`r < r_1 = (1/4) min{r_0, √t_0}`, and let `v ∈ W^{2,1}_{N+1,loc}(Q_r(X_0)) ∩ C(Q̄_r(X_0))` be
nonnegative with `−v_t + L v ≥ 0` a.e. in `Q_r(X_0)` and `M v ≥ 0` everywhere on
`S ∩ C̄_r(X_0)`. Then there is a constant `α_2(ε_0, ω_0) ∈ (0, 1)` such that for every `p > 0`
some positive constant `C_2`, depending only on `p, N, r_0, ω_0, μ_0, ε_0, r, α_0, d_0`, gives
(3.6) `sup_{Q_{α_2 r}(X_0)} v ≤ C_2 (r^{−N−2} ∫_{Q_r(X_0)} v^p dX)^{1/p}`.
Here `C_r(X) = B(x, r) × (t − r², t)`, `Q_r(X) = (Ω × ℝ) ∩ C_r(X)`, `S = ∂Ω × ℝ` (p. 549).

## Main statements

* `ReactionDiffusionLib.LamLou.huska_lem_3_5`

## References

* J. Húska, J. Differential Equations 226 (2006), Lemma 3.5, p. 550; standing hypotheses
  (1.4)–(1.11), pp. 542–543.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Filter Topology Metric MeasureTheory TauCeti.PDE

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Boundary local maximum principle** (our statement modelled on Húska 2006, Lemma 3.5,
p. 550). Conventions of Lam–Lou: `u_t + L u = u_t − a^{ij} D_{ij} u − b^i D_i u
− c u`, `B u = p · D u + p^0 u`, so Húska's `−v_t + L v ≥ 0` is `v_t + L v ≤ 0`
(`IsParabolicStrongSubsolution` with `f = 0`) and `M v ≥ 0` (`M = −B`) is `B v ≤ 0`.
`Q = Q_r(X_0) = (Ω ∩ B(x_0, r)) × (t_0 − r², t_0)`.

Order of constants: `r_1` and `α_2` are chosen after `Ω`, the obliqueness constant `κ` and the
modulus `ω` (Húska: `r_0`, `α_2(ε_0, ω_0)`, domain and obliqueness data only); then for an
ellipticity constant `λ_0`, a bound `Λ` and every exponent `q > 0` (Húska's `p`), `C_2` is chosen,
uniformly in `r ∈ (0, r_1]`, `X_0`, the coefficients and `v`.

Differences from the printed statement:
1. `Ω` is a smooth bounded connected domain (`IsSmoothConnectedDomain`, as in §1.1) instead of
   Lipschitz; `Ω` is fixed before every constant (Húska: constants depend on `r_0, ω_0, …`).
2. Obliqueness in the form of Lam–Lou Theorem 1.2.6 (`κ |p| ≤ p · n`, `κ ≤ |p|`,
   `0 ≤ p^0 ≤ Λ p · n`, modulus `ω` of `p`, `p^0`), assumed only on the local boundary piece
   `(∂Ω ∩ B̄(x_0, r)) × (t_0 − r², t_0)`.
3. Boundary inequality in the classical sense of Lam–Lou Definition 1.1.1(2) (spatial gradient
   continuous up to the boundary) instead of Húska's one-sided difference quotient. It is imposed
   on `∂(Ω ∩ B(x_0, r)) × (t_0 − r², t_0)` with `p`, `p^0` replaced by their indicators on
   `∂Ω × ℝ`: at boundary points of `Ω ∩ B(x_0, r)` not on `∂Ω` the condition reads `0 ≤ 0`, so
   only `B v ≤ 0` on `∂Ω ∩ closure(Ω ∩ B(x_0, r))` is assumed. Húska assumes it on the closed
   cylinder `S ∩ C̄_r(X_0)`; we only on the open time interval (weaker).
   The definition also requires the spatial gradient of `v` to extend continuously to all of
   `closure (Ω ∩ B(x_0, r)) × (t_0 − r², t_0)`, including the artificial part
   `closure Ω ∩ ∂B(x_0, r)`. This holds for restrictions of functions in `C^{1,0}(Ω̄_T)`, the
   intended use; for a merely local `v`, apply the lemma on a slightly smaller ball.
4. `C_2` does not depend on `r` (scale-uniform for `r ≤ r_1`; Húska: `C_2` depends on `r`).
   The condition `r < √t_0 / 4` is dropped: all hypotheses are local to `Q_r(X_0)`.
5. Coefficients: bounded (by `Λ`) and a.e. strongly measurable on `Q` (Húska: `L^∞`), uniformly
   elliptic on `Q`; no continuity.
6. `sup` and the integral: `v` is continuous on `Q̄`, so the supremum is taken pointwise and the
   right side `r^{−(N+2)/q} ‖v‖_{L^q(Q)}` equals `(r^{−N−2} ∫_Q v^q)^{1/q}` (`v ≥ 0`); it is
   finite, as `v` is bounded on the compact set `Q̄`. -/
theorem huska_lem_3_5 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) (κ : ℝ) (hκ : 0 < κ) (ω : ℝ → ℝ)
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ α₂ : ℝ, 0 < α₂ ∧ α₂ < 1 ∧
      ∀ lam0 Λ : ℝ, 0 < lam0 → ∀ q : ℝ, 0 < q → ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ X₀ : EuclideanSpace ℝ (Fin N) × ℝ, X₀.1 ∈ frontier Ω →
      ∀ (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      (∀ X ∈ (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) →
      (∀ X ∈ (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2,
        (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      (∀ i j, AEStronglyMeasurable (fun X => a X i j)
        (volume.restrict ((Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2))) →
      (∀ i, AEStronglyMeasurable (fun X => b X i)
        (volume.restrict ((Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2))) →
      AEStronglyMeasurable c
        (volume.restrict ((Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2)) →
      (∀ X ∈ (frontier Ω ∩ closedBall X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2,
        κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
          0 ≤ p0 X ∧ p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1)) →
      (∀ X ∈ (frontier Ω ∩ closedBall X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2,
        ∀ Y ∈ (frontier Ω ∩ closedBall X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2,
        ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y)) →
      ∀ v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContinuousOn v (closure ((Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2)) →
      (∀ X ∈ (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2, 0 ≤ v X) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2 →
        IsParabolicStrongSubsolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) v) →
      IsParabolicClassicalBoundarySubsolution (Ω ∩ ball X₀.1 r) (Ioo (X₀.2 - r ^ 2) X₀.2)
        (Ioo (X₀.2 - r ^ 2) X₀.2) ((frontier Ω ×ˢ univ).indicator p)
        ((frontier Ω ×ˢ univ).indicator p0) (fun _ => 0) v →
      ∀ X ∈ (Ω ∩ ball X₀.1 (α₂ * r)) ×ˢ Ioo (X₀.2 - (α₂ * r) ^ 2) X₀.2,
        ENNReal.ofReal (v X) ≤ ENNReal.ofReal C₂ * ENNReal.ofReal (r ^ (-((N : ℝ) + 2) / q)) *
          eLpNorm v (ENNReal.ofReal q)
            (volume.restrict ((Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.huska_lem_3_5 hΩ κ hκ ω hω
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
