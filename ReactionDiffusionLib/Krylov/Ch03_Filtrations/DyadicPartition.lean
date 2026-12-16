/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicCube

/-!
# The dyadic partitions `ℂ_n` of `ℝ^d` (Krylov, Example 3.1.2, p. 74)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Example 3.1.2 (p. 74): "`ℂ_n = {C_n(i_1, ..., i_d) : i_1, ..., i_d ∈ ℤ}`".
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

/-- **Krylov, Example 3.1.2 (p. 74).** `ℂ_n = {C_n(i_1, ..., i_d) : i_1, ..., i_d ∈ ℤ}`. -/
noncomputable def dyadicPartition (d : ℕ) (n : ℤ) : Set (Set (Fin d → ℝ)) :=
  Set.range (dyadicCube d n)

end ReactionDiffusionLib.Krylov

end
