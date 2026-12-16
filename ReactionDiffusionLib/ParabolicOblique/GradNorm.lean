/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# The pointwise gradient norm `|Du|`

The Euclidean norm `(Σ_i |D_i u|²)^{1/2}` of the gradient, the companion of Krylov's
`hessNorm` (`|u_xx|`); it enters the norms `‖Du‖_{L_p}` and `‖Dg‖_{L_p}` in
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique

variable {d : ℕ}

/-- The pointwise gradient norm `|Du| = (Σ_i |D_i u|²)^{1/2}`. -/
noncomputable def gradNorm {X : Type*} (ux : Fin d → X → ℂ) (z : X) : ℝ :=
  Real.sqrt (∑ i, ‖ux i z‖ ^ 2)

end ReactionDiffusionLib.ParabolicOblique

end
