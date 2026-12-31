/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.Proof.LamLou_Huska_P3_6

/-!
# Boundary weak Harnack inequality for the oblique problem (modelled on Húska 2006, Prop. 3.6)

Our own statement modelled on J. Húska, *Harnack inequality and exponential separation for
oblique derivative problems on Lipschitz domains*, J. Differential Equations 226 (2006) 541–557,
Proposition 3.6 (p. 552; "a simplified version of a more general result [7, Theorem 7.10]",
[7] = G. M. Lieberman, J. Differential Equations 173 (2001)). In the paper: let
`X_0 = (x_0, t_0)` with `x_0 ∈ ∂Ω`, `t_0 ∈ (0, T]`, let
`r < r_1 = (1/4) min{r_0 / (1 + 2Aω_0), √t_0}`, and let a nonnegative
`v ∈ W^{2,1}_{N+1,loc}(Q_{4r}(X_0)) ∩ C(Q̄_{4r}(X_0))` satisfy `−v_t + L v ≤ 0` a.e. in
`Q_{4r}(X_0)` and `M v ≤ 0` everywhere on `S ∩ C̄_{4r}(X_0)`. Then (3.11)
`(r^{−N−2} ∫_{Q_r(X_1)} v^p dX)^{1/p} ≤ C_3 inf_{Q_r(X_0)} v`, `X_1 = (x_0, t_0 − 2r²)`, holds
with positive constants `C_3`, `p` depending only on `N, r_0, ω_0, μ_0, ε_0, μ_1 r, α_0, d_0`.
Here `C_r(X) = B(x, r) × (t − r², t)`, `Q_r(X) = (Ω × ℝ) ∩ C_r(X)`, `S = ∂Ω × ℝ` (p. 549).

## Main statements

* `ReactionDiffusionLib.LamLou.huska_prop_3_6`

## References

* J. Húska, J. Differential Equations 226 (2006), Proposition 3.6, p. 552; standing hypotheses
  (1.4)–(1.11), pp. 542–543.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Filter Topology Metric MeasureTheory TauCeti.PDE

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Boundary weak Harnack inequality** (our statement modelled on Húska 2006, Proposition 3.6,
p. 552). Conventions of Lam–Lou: `u_t + L u = u_t − a^{ij} D_{ij} u − b^i D_i u
− c u`, `B u = p · D u + p^0 u`. Húska's `−v_t + L v ≤ 0` is `v_t + L v ≥ 0`, stated as
`(−v)_t + L(−v) ≤ 0` (`IsParabolicStrongSubsolution` applied to `−v`, `f = 0`; there is no
separate strong-supersolution definition); `M v ≤ 0` (`M = −B`) is `B v ≥ 0`.
`Q_{4r}(X_0) = (Ω ∩ B(x_0, 4r)) × (t_0 − 16 r², t_0)`, `Q_r(X_1) = (Ω ∩ B(x_0, r)) ×
(t_0 − 3r², t_0 − 2r²)`.

Order of constants: `r_1` is chosen after `Ω`, `κ`, `ω` (Húska: `r_0 / (1 + 2Aω_0)`, domain and
obliqueness data only); then, for an ellipticity constant `λ_0` and a bound `Λ` (which also
bounds `p^0 / (p · n)`, Húska's `μ_1`), the exponent `q` (Húska's `p`) and `C_3` are chosen,
uniformly in `r ∈ (0, r_1]`, `X_0`, the coefficients and `v`.

Deviations from the printed statement:
1. `Ω` is a smooth bounded connected domain (`IsSmoothConnectedDomain`, as in §1.1) instead of
   Lipschitz; `Ω` is fixed before every constant.
2. Obliqueness in the form of Lam–Lou Theorem 1.2.6 (`κ |p| ≤ p · n`, `κ ≤ |p|`,
   `0 ≤ p^0 ≤ Λ p · n`, modulus `ω` of `p`, `p^0`), assumed only on the local boundary piece
   `(∂Ω ∩ B̄(x_0, 4r)) × (t_0 − 16 r², t_0)`.
3. Boundary inequality in the classical sense of Lam–Lou Definition 1.1.1(2) instead of Húska's
   one-sided difference quotient, imposed on `∂(Ω ∩ B(x_0, 4r)) × (t_0 − 16 r², t_0)` with `p`,
   `p^0` replaced by their indicators on `∂Ω × ℝ` (at points not on `∂Ω` it reads `0 ≤ 0`).
   Húska assumes it on the closed cylinder; we only on the open time interval (weaker).
   The definition also requires the spatial gradient of `v` to extend continuously to all of
   `closure (Ω ∩ B(x_0, 4r)) × (t_0 − 16 r², t_0)`, including the artificial part
   `closure Ω ∩ ∂B(x_0, 4r)`. This holds for restrictions of functions in `C^{1,0}(Ω̄_T)`, the
   intended use; for a merely local `v`, apply the lemma on a slightly smaller ball.
4. `q` and `C_3` do not depend on `r` (scale-uniform for `r ≤ r_1`; Húska: dependence on
   `μ_1 r`, harmless for `r ≤ r_1`). The condition `r < √t_0 / 4` is dropped: all hypotheses are
   local to `Q_{4r}(X_0)`.
5. Coefficients: bounded and a.e. strongly measurable on `Q_{4r}(X_0)` (Húska: `L^∞`), uniformly
   elliptic there; no continuity.
6. `inf` is replaced by "for every `Y ∈ Q_r(X_0)`" (multiplicative form, no `sInf`). The left side
   `r^{−(N+2)/q} ‖v‖_{L^q(Q_r(X_1))} = (r^{−N−2} ∫ v^q)^{1/q}` is finite (`v` is continuous on the
   compact set `Q̄_{4r}(X_0)`). -/
theorem huska_prop_3_6 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) (κ : ℝ) (hκ : 0 < κ) (ω : ℝ → ℝ)
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ lam0 Λ : ℝ, 0 < lam0 → ∃ q : ℝ, 0 < q ∧ ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ X₀ : EuclideanSpace ℝ (Fin N) × ℝ, X₀.1 ∈ frontier Ω →
      ∀ (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      (∀ X ∈ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
        ∀ ξ : EuclideanSpace ℝ (Fin N), lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) →
      (∀ X ∈ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
        (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      (∀ i j, AEStronglyMeasurable (fun X => a X i j)
        (volume.restrict ((Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2))) →
      (∀ i, AEStronglyMeasurable (fun X => b X i)
        (volume.restrict ((Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2))) →
      AEStronglyMeasurable c
        (volume.restrict ((Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2)) →
      (∀ X ∈ (frontier Ω ∩ closedBall X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
        κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
          0 ≤ p0 X ∧ p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1)) →
      (∀ X ∈ (frontier Ω ∩ closedBall X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
        ∀ Y ∈ (frontier Ω ∩ closedBall X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
        ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y)) →
      ∀ v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContinuousOn v (closure ((Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2)) →
      (∀ X ∈ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2, 0 ≤ v X) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 →
        IsParabolicStrongSubsolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) (fun X => -v X)) →
      IsParabolicClassicalBoundarySupersolution (Ω ∩ ball X₀.1 (4 * r))
        (Ioo (X₀.2 - (4 * r) ^ 2) X₀.2) (Ioo (X₀.2 - (4 * r) ^ 2) X₀.2)
        ((frontier Ω ×ˢ univ).indicator p) ((frontier Ω ×ˢ univ).indicator p0)
        (fun _ => 0) v →
      ∀ Y ∈ (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2,
        ENNReal.ofReal (r ^ (-((N : ℝ) + 2) / q)) *
            eLpNorm v (ENNReal.ofReal q)
              (volume.restrict ((Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - 3 * r ^ 2) (X₀.2 - 2 * r ^ 2))) ≤
          ENNReal.ofReal (C₃ * v Y) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.huska_prop_3_6 hΩ κ hκ ω hω
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
