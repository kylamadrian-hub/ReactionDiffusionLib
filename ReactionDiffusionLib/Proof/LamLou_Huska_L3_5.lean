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
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.L35Main

/-!
# Provider of the boundary local maximum principle (modelled on Húska 2006, Lemma 3.5)

Provider of the theorem `ReactionDiffusionLib.LamLou.huska_lem_3_5`.
Exports `ReactionDiffusionLib.Proof.huska_lem_3_5` with exactly the type of that statement.

Proof: `Internal.Ch01Huska.huska_l35`. At each point of `Q_{α₂ r}(X₀)` the local maximum
principle on a cylinder `F × [t₁, t₁ + ρ²]` with `F` a ball near `x₀` cut at a small distance
from `∂Ω` (`bdry_strong_lmp`, via a domain version of the parabolic ABP estimate), where the
lateral contact points are excluded by the oblique boundary condition (`bdry_excl`); then
Hölder's inequality on `Q_r(X₀)`. For `N = 0` the boundary is empty.

## References

* J. Húska, *Harnack inequality and exponential separation for oblique derivative problems on
  Lipschitz domains*, J. Differential Equations 226 (2006), Lemma 3.5, p. 550.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Filter Topology Metric MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou

/-- **Boundary local maximum principle** (modelled on Húska 2006, Lemma 3.5). -/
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
  Internal.Ch01Huska.huska_l35 hΩ κ hκ ω hω

end ReactionDiffusionLib.Proof

end
