/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.Cor128Pos
import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.Cor128Zero

/-!
# Provider of Lam–Lou, Corollary 1.2.8

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_cor_1_2_8`. Exports
`ReactionDiffusionLib.Proof.lamlou_cor_1_2_8` with exactly the type of that statement.

Proof: for `N = 0`, `Internal.Ch01Refl.lamlou_cor_1_2_8_zero` (the space is a point and the
statement is the one-dimensional estimate of Theorem 1.2.7). For `N ≥ 1`,
`Internal.Ch01Refl.lamlou_cor_1_2_8_pos`: a finite covering of `Ω̄`; near interior points the local
maximum principle with measurable coefficients (`lmp_meas`); near boundary points a `C²` chart in
which the inward normal is the first coordinate direction, the even reflection across the
flattened boundary (the Neumann condition makes the reflected normal derivative continuous, so the
reflection is a strong subsolution with bounded measurable coefficients), and the same local
maximum principle.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Corollary 1.2.8, p. 13.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Refl

/-- **Lam–Lou, Corollary 1.2.8** (p. 13), the local maximum principle up to a Neumann
boundary. -/
theorem lamlou_cor_1_2_8 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {T : ℝ} (hT : 0 < T) (p : ℝ) (hp : 0 < p) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Ioo 0 T) (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      ContinuousOn b (closure Ω ×ˢ Icc 0 T) → ContinuousOn c (closure Ω ×ˢ Icc 0 T) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      IsParabolicStrongSubsolution ((N : ℝ) + 1) (Ω ×ˢ Ioc 0 T) (fun _ => 1) (fun X => -b X)
        (fun X => -c X) f u →
      IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T)
        (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u →
      IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T)
        (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u →
      ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc t₀ T)),
        ENNReal.ofReal (u X) ≤ ENNReal.ofReal C *
          (eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p)
              (volume.restrict (Ω ×ˢ Ioc 0 T)) +
            eLpNorm f (ENNReal.ofReal ((N : ℝ) + 1)) (volume.restrict (Ω ×ˢ Ioc 0 T))) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exact lamlou_cor_1_2_8_zero hN hΩ hT p hp t₀ ht₀ Λ
  · exact lamlou_cor_1_2_8_pos hN hΩ hT p hp t₀ ht₀ Λ

end ReactionDiffusionLib.Proof

end
