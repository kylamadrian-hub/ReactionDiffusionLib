/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderNormOnePlus
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.W21Norm
public import Mathlib.Analysis.CStarAlgebra.Classes
import ReactionDiffusionLib.ParabolicEmbedding.Internal.WholeSpace

/-!
# Provider of the parabolic Sobolev embedding on the whole space

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_wholeSpace`; it exports
`ReactionDiffusionLib.Proof.parabolic_sobolev_embedding_wholeSpace` with exactly the type of
that statement.

The proof (`ReactionDiffusionLib.ParabolicEmbedding.exists_holderNormOnePlus_le_w21Norm`)
transfers the box estimates of the Hölder representative of `u ∈ W^{1,2}_p(ℝ^{d+1})`
(`IsW12pSobolev.exists_holder_representative`, `IsW12pSobolev.exists_continuous_holder`) to the
norm `|·|_{1+α}` in Chen's layout `(x, t)`, and bounds each `L_p` norm by `‖u‖_{W^{2,1}_p}`.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.ParabolicEmbedding MeasureTheory Set TauCeti
open scoped ENNReal NNReal

/-- The parabolic Sobolev embedding on the whole space (provider). -/
theorem parabolic_sobolev_embedding_wholeSpace {d : ℕ} {p : ℝ} (hp : (d : ℝ) + 2 < p) :
    ∃ C : ℝ≥0, ∀ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      Krylov.IsW12pSobolev (ENNReal.ofReal p) univ u ut ux uxx →
      ∃ (U : (Fin d → ℝ) × ℝ → ℂ) (G : Fin d → (Fin d → ℝ) × ℝ → ℂ),
        Continuous U ∧ (∀ᵐ z ∂volume, U (z.2, z.1) = u z) ∧
        (∀ j (X : (Fin d → ℝ) × ℝ),
          HasDerivAt (fun s : ℝ => U (X.1 + s • Pi.single j 1, X.2)) (G j X) 0) ∧
        holderNormOnePlus (1 - (d + 2 : ℝ) / p) univ univ univ U G ≤
          C * w21Norm volume p u ut ux uxx :=
  exists_holderNormOnePlus_le_w21Norm hp

end ReactionDiffusionLib.Proof

end
