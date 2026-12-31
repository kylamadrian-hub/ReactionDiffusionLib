/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.Thm127Pos
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.Thm127Zero

/-!
# Provider of Lam–Lou, Theorem 1.2.7

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_1_2_7`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_1_2_7` with exactly the type of that statement.

Proof: for `N = 0`, `Internal.Ch01KS.lamlou_thm_1_2_7_zero` (a one-dimensional estimate for
`W^{1,1}` subsolutions of `φ' − c φ ≤ f`). For `N ≥ 1`, `Internal.Ch01KS.lamlou_thm_1_2_7_pos`:
the parabolic Aleksandrov–Bakelman–Pucci–Krylov–Tso estimate (vendored from PaperLib) applied to
a cut-off of the mollified subsolution, as in the proof of Gilbarg–Trudinger, Theorem 9.20, and a
passage to the limit.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.2.7, p. 13.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set MeasureTheory ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01KS

/-- **Lam–Lou, Theorem 1.2.7** (p. 13), the local maximum principle. -/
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
                (volume.restrict Q)) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exact lamlou_thm_1_2_7_zero hN p hp r hr₀ hr₁ R₀ hR₀ lam0 Λ hlam0
  · exact lamlou_thm_1_2_7_pos hN p hp r hr₀ hr₁ R₀ hR₀ lam0 Λ hlam0

end ReactionDiffusionLib.Proof

end
