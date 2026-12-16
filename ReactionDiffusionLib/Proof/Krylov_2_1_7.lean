/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ReactionDiffusionLib.Krylov.Internal.Ch02.BridgeLemma2_1_7

/-!
# Provider of Krylov, Lemma 2.1.7 (p. 50)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_lemma_2_1_7`;
it exports `ReactionDiffusionLib.Proof.krylov_lemma_2_1_7` with exactly the
type of that statement.

Proved in `ReactionDiffusionLib.Krylov.Internal.Ch02.BridgeLemma2_1_7` from the internal maximum
principle: continuity of `u` from its continuous partial derivatives, the coordinate lines as
lines `s ↦ z + s e`, and the a.e. inequality at every point by continuity.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.Krylov
open MeasureTheory

/-- Krylov, Lemma 2.1.7 (p. 50) (provider). -/
theorem krylov_lemma_2_1_7 (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (∀ (u ut : ℝ × (Fin d → ℝ) → ℝ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℝ)
        (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ),
        BddAbove (Set.range u) →
        (∀ z : ℝ × (Fin d → ℝ), HasDerivAt (fun s : ℝ => u (s, z.2)) (ut z) z.1) →
        (∀ i (z : ℝ × (Fin d → ℝ)),
          HasDerivAt (fun s : ℝ => u (z.1, Function.update z.2 i s)) (ux i z) (z.2 i)) →
        (∀ i j (z : ℝ × (Fin d → ℝ)),
          HasDerivAt (fun s : ℝ => ux i (z.1, Function.update z.2 j s)) (uxx i j z)
            (z.2 j)) →
        Continuous ut → (∀ i, Continuous (ux i)) → (∀ i j, Continuous (uxx i j)) →
        (∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
          0 ≤ ut z + ∑ i, uxx i i z - lam * u z) →
        ∀ z, u z ≤ 0) ∧
    ∀ (u ut : ℝ × (Fin d → ℝ) → ℝ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℝ)
      (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ),
      (∃ C : ℝ, ∀ z, |u z| ≤ C) →
      (∀ z : ℝ × (Fin d → ℝ), HasDerivAt (fun s : ℝ => u (s, z.2)) (ut z) z.1) →
      (∀ i (z : ℝ × (Fin d → ℝ)),
        HasDerivAt (fun s : ℝ => u (z.1, Function.update z.2 i s)) (ux i z) (z.2 i)) →
      (∀ i j (z : ℝ × (Fin d → ℝ)),
        HasDerivAt (fun s : ℝ => ux i (z.1, Function.update z.2 j s)) (uxx i j z) (z.2 j)) →
      Continuous ut → (∀ i, Continuous (ux i)) → (∀ i j, Continuous (uxx i j)) →
      (∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
        ut z + ∑ i, uxx i i z - lam * u z = 0) →
      ∀ z, u z = 0 :=
  krylov_lemma_2_1_7_coord d hlam

end ReactionDiffusionLib.Proof

end
