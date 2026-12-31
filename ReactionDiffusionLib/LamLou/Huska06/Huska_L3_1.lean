/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.Proof.LamLou_Huska_L3_1

/-!
# Exponential sup bound for the oblique problem (modelled on Húska 2006, Lemma 3.1)

Our own statement modelled on J. Húska, *Harnack inequality and exponential separation for
oblique derivative problems on Lipschitz domains*, J. Differential Equations 226 (2006) 541–557,
Lemma 3.1 (p. 548; "an immediate consequence of the strong maximum principle [7, Corollary
7.3]", [7] = G. M. Lieberman, J. Differential Equations 173 (2001)). In the paper: every
solution `u` of (1.1) on `Ω × (0, T)` with `c_0(x, t) ≤ k` on `Ω × (0, T)` satisfies
(3.1) `‖u(t)‖_{L^∞(Ω)} ≤ e^{kt} ‖u(0)‖_{L^∞(Ω)}`, `t ∈ [0, T]`.
A solution of (1.1) on `Ω × (0, T)` (p. 543): `u ∈ W^{2,1}_{N+1,loc}(Ω × (0, T)) ∩ C(Ω̄ × [0, T])`,
`−u_t + L u = 0` a.e. in `Ω × (0, T)` and `M u = 0` everywhere on `∂Ω × (0, T]`.

## Main statements

* `ReactionDiffusionLib.LamLou.huska_lem_3_1`

## References

* J. Húska, J. Differential Equations 226 (2006), Lemma 3.1, p. 548; standing hypotheses
  (1.4)–(1.11), pp. 542–543.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Filter Topology MeasureTheory TauCeti.PDE

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Exponential sup bound** (our statement modelled on Húska 2006, Lemma 3.1, p. 548, first
part). Conventions of Lam–Lou: `u_t + L u = u_t − a^{ij} D_{ij} u − b^i D_i u − c u
= 0` is Húska's `−u_t + L u = 0` with the same `c` (`= c_0`); `B u = p · D u + p^0 u = 0` is
`M u = 0` (`M = −B`). No constant is produced, so all data are hypotheses.

Differences from the printed statement:
1. `Ω` is a smooth bounded connected domain (`IsSmoothConnectedDomain`, as in §1.1) instead of
   Lipschitz.
2. Obliqueness on `∂Ω × (0, T]` in the form of Lam–Lou Theorem 1.2.6
   (`κ |p| ≤ p · n`, `κ ≤ |p|`, `0 ≤ p^0 ≤ Λ p · n`, modulus `ω` of `p`, `p^0`).
3. `B u = 0` in the classical sense of Lam–Lou Definition 1.1.1(2) on `∂Ω × (0, T]` with
   `u ∈ C^{1,0}(Ω̄ × (0, T])` (the set of Lam–Lou Corollary 1.2.4), instead of Húska's one-sided
   difference quotient.
4. Coefficients: bounded (by `Λ`) and a.e. strongly measurable on `Ω × (0, T)` (Húska: `L^∞`),
   uniformly elliptic there; no continuity. `c ≤ k` on `Ω × (0, T)` as printed.
5. `‖u(0)‖_{L^∞(Ω)}` is replaced by an arbitrary bound `M` of `|u(·, 0)|` on `Ω`, and the
   conclusion is pointwise (`u` is continuous on `Ω̄ × [0, T]`, so `L^∞(Ω)` norms are suprema
   over `Ω`); this avoids `sSup` and `eLpNorm` junk values and is equivalent to (3.1). -/
theorem huska_lem_3_1 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) (T lam0 Λ κ k : ℝ) (hlam0 : 0 < lam0) (hκ : 0 < κ)
    (ω : ℝ → ℝ) (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (hell : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (hbd : ∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ)
    (ham : ∀ i j, AEStronglyMeasurable (fun X => a X i j) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hbm : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hcm : AEStronglyMeasurable c (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hobl : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
      κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
        0 ≤ p0 X ∧ p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1))
    (hmod : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, ∀ Y ∈ frontier Ω ×ˢ Ioc 0 T,
      ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y))
    (hck : ∀ X ∈ Ω ×ˢ Ioo 0 T, c X ≤ k)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (hu : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsol : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 T →
      IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u)
    (hBsub : IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u)
    (hBsup : IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u)
    (M : ℝ) (hM : ∀ x ∈ Ω, |u (x, 0)| ≤ M) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, |u (x, t)| ≤ Real.exp (k * t) * M :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.huska_lem_3_1
      hΩ T lam0 Λ κ k hlam0 hκ ω hω a b p c p0 hell hbd ham hbm hcm hobl hmod hck u hu hsol hBsub
      hBsup M hM
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
