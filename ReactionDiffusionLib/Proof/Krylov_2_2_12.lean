/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW1k2pSobolev
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.MemW0kp
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.W0kNorm
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
import ReactionDiffusionLib.Krylov.Internal.Ch02.HigherKThm2212Solv

/-!
# Provider of Krylov, Theorem 2.2.12 (p. 56)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_thm_2_2_12`;
it exports `ReactionDiffusionLib.Proof.krylov_thm_2_2_12` with exactly the
type of that statement.

The internal `HigherK.krylov_thm_2_2_12_all_k` has exactly this statement.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.Krylov
open MeasureTheory
open scoped NNReal ENNReal

/-- Krylov, Theorem 2.2.12 (p. 56) (provider). -/
theorem krylov_thm_2_2_12 (d : ℕ) {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    (∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 < lam →
      ∀ (T : WithBot ℝ) (f : ℝ × (Fin d → ℝ) → ℂ), MemW0kp 2 k (halfSpace d T) f →
      (∃ D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ,
          IsW1k2pSobolev 2 k (halfSpace d T) D Dt ∧
          ∀ᵐ z ∂(volume.restrict (halfSpace d T)),
            Dt 0 z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (Pi.single i 1 + Pi.single j 1) z -
              (lam : ℂ) * D 0 z = f z) ∧
      ∀ D Dt D' Dt' : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ,
        IsW1k2pSobolev 2 k (halfSpace d T) D Dt →
        IsW1k2pSobolev 2 k (halfSpace d T) D' Dt' →
        (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
          Dt 0 z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (Pi.single i 1 + Pi.single j 1) z -
            (lam : ℂ) * D 0 z = f z) →
        (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
          Dt' 0 z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D' (Pi.single i 1 + Pi.single j 1) z -
            (lam : ℂ) * D' 0 z = f z) →
        D' 0 =ᵐ[volume.restrict (halfSpace d T)] D 0) ∧
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 ≤ lam →
      ∀ (T : WithBot ℝ) (D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ),
        IsW1k2pSobolev 2 k (halfSpace d T) D Dt →
        w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (_ : Unit) => Dt α) +
            w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (c : Fin d × Fin d) =>
              D (α + Pi.single c.1 1 + Pi.single c.2 1)) +
            ENNReal.ofReal lam *
              w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (_ : Unit) => D α) ≤
          (N : ℝ≥0∞) * w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (_ : Unit) z =>
            Dt α z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (α + Pi.single i 1 + Pi.single j 1) z -
              (lam : ℂ) * D α z) :=
  HigherK.krylov_thm_2_2_12_all_k d hκ k

end ReactionDiffusionLib.Proof

end
