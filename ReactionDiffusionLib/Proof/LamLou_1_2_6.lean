/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.Main126

/-!
# Provider of the Harnack principle with a constant independent of `T` (Lam–Lou, Thm 1.2.6)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_1_2_6`.
Exports `ReactionDiffusionLib.Proof.lamlou_thm_1_2_6` with exactly the type of that statement.

Proof: `Internal.Ch01Harnack.lamlou_126`, the chain of J. Húska, J. Differential Equations 226
(2006), (3.13)–(3.26), at one scale `r` fixed by `Ω, κ, ω, δ₀`: near the boundary, the boundary
local maximum principle (Húska's Lemma 3.5) and the boundary weak Harnack inequality
(Proposition 3.6) with the same exponent; in the interior, the Harnack inequality with lag on a
window of fixed length (Proposition 3.7, translated in time); then the forward bound of Lemma 3.1
over the lag turns `sup u(·, t − ℓ) ≤ C inf u(·, t)` into the same-time inequality. The case
`t = T` follows by continuity, `N = 0` is trivial.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.2.6, p. 12.
* J. Húska, *Harnack inequality and exponential separation for oblique derivative problems on
  Lipschitz domains*, J. Differential Equations 226 (2006), Theorem 2.5.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Filter Topology TauCeti.PDE

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_1_2_6`. -/
theorem lamlou_thm_1_2_6 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (lam0 Λ κ : ℝ) (hlam0 : 0 < lam0) (hκ : 0 < κ) (ω : ℝ → ℝ)
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, δ₀ ≤ T →
      ∀ (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      LamLou.IsParabolicObliqueSetting Ω T a b c p p0 →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      (∀ X ∈ frontier Ω ×ˢ Icc 0 T,
        κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
          p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1)) →
      (∀ X ∈ frontier Ω ×ˢ Icc 0 T, ∀ Y ∈ frontier Ω ×ˢ Icc 0 T,
        ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y)) →
      ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, ContinuousOn u (closure Ω ×ˢ Icc 0 T) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ Ω ×ˢ Ioo 0 T →
        LamLou.IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), 0 ≤ u X) →
      LamLou.IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T) p p0
        (fun _ => 0) u →
      LamLou.IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T) p p0
        (fun _ => 0) u →
      ∀ t ∈ Icc δ₀ T, ∀ x ∈ Ω, ∀ y ∈ Ω, u (x, t) ≤ C * u (y, t) :=
  LamLou.Internal.Ch01Harnack.lamlou_126 δ₀ hδ₀ lam0 Λ κ hlam0 hκ ω hω

end ReactionDiffusionLib.Proof

end
