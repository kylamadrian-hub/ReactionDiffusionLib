/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The parabolic cylinder `(T, ∞) × Ω`

The cylinder `(T, ∞) × Ω` over a spatial set `Ω ⊆ EuclideanSpace ℝ (Fin d)`, for
`T ∈ [−∞, ∞)`, as a subset of Krylov's carrier `ℝ^{d+1} = ℝ × (Fin d → ℝ)` (GSM 96, p. 45),
built from Krylov's half-space `ℝ^{d+1}_T` (`halfSpace d T`, p. 46). Used in the statement of
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique

open ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- The parabolic cylinder `(T, ∞) × Ω ⊆ ℝ^{d+1}_T` over a spatial set
`Ω ⊆ EuclideanSpace ℝ (Fin d)`, in Krylov's carrier `ℝ × (Fin d → ℝ)`. For `T = ⊥ = −∞` it is
`ℝ × Ω`. -/
def parabolicCyl (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : WithBot ℝ) :
    Set (ℝ × (Fin d → ℝ)) :=
  halfSpace d T ∩ {z | WithLp.toLp 2 z.2 ∈ Ω}

end ReactionDiffusionLib.ParabolicOblique

end
