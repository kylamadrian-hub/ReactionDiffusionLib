/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dyadic cubes in `ℝ^d` (Krylov, Example 3.1.2, p. 74)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Example 3.1.2 (p. 74): "`C_n(i_1, ..., i_d) = [i_1 2^{−n}, (i_1 + 1)2^{−n}) × ... ×
[i_d 2^{−n}, (i_d + 1)2^{−n})`."
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

/-- **Krylov, Example 3.1.2 (p. 74).** The dyadic cube
`C_n(i_1, ..., i_d) = Π_k [i_k 2^{−n}, (i_k + 1)2^{−n})`. -/
noncomputable def dyadicCube (d : ℕ) (n : ℤ) (i : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun k => Set.Ico ((i k : ℝ) * (2 : ℝ) ^ (-n)) (((i k : ℝ) + 1) * (2 : ℝ) ^ (-n))

end ReactionDiffusionLib.Krylov

end
