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
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.P36Main

/-!
# Provider of the boundary weak Harnack inequality (modelled on Húska 2006, Proposition 3.6)

Provider of the theorem `ReactionDiffusionLib.LamLou.huska_prop_3_6`. Exports
`ReactionDiffusionLib.Proof.huska_prop_3_6` with exactly the type of that statement.

Proof: `Internal.Ch01Huska.huska_p36`. A Whitney decomposition of `Q_r(X₁)` into the layers
`{r/2^{k+1} < dist(x, Ωᶜ) ≤ r/2^k}` and lattice cells of size `ρ_k ≈ r/2^k`; on each cell the
interior weak Harnack bound (`Ch01KS.ks_weak`); from the top of each cell to every point of
`Q_r(X₀)` a chain of expansion-of-positivity steps (a barrier comparison with the local weak
maximum principle for the oblique problem: interior steps along the normal line of the nearest
boundary point and along segments of a slab, waiting at a hub, and a final boundary step whose
weighted barrier satisfies the oblique boundary inequality); the layer estimate
`|{dist(x, Ωᶜ) ≤ δ} ∩ B(x₀, 2r)| ≤ C (δ/r) r^N` makes the sum over the layers converge for small
`q`. For `N = 0` the boundary is empty.

## References

* J. Húska, *Harnack inequality and exponential separation for oblique derivative problems on
  Lipschitz domains*, J. Differential Equations 226 (2006), Proposition 3.6, p. 552.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Filter Topology Metric MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou

/-- **Boundary weak Harnack inequality** (modelled on Húska 2006, Proposition 3.6). -/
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
  Internal.Ch01Huska.huska_p36 hΩ κ hκ ω hω

end ReactionDiffusionLib.Proof

end
