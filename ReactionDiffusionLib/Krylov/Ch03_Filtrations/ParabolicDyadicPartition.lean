/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.ParabolicDyadicCube

/-!
# The parabolic dyadic partitions `ℂ_n` of `ℝ^{d+1}` (Krylov, Example 3.1.3, p. 74)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Example 3.1.3 (p. 74): "`ℂ_n = {[i_0 4^{−n}, (i_0 + 1)4^{−n}) × C_n(i_1, ..., i_d) :
i_0, i_1, ..., i_d ∈ ℤ}`".
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

/-- **Krylov, Example 3.1.3 (p. 74).** `ℂ_n`: the parabolic dyadic cubes of level `n`. -/
noncomputable def parabolicDyadicPartition (d : ℕ) (n : ℤ) : Set (Set (ℝ × (Fin d → ℝ))) :=
  Set.range (parabolicDyadicCube d n)

end ReactionDiffusionLib.Krylov

end
