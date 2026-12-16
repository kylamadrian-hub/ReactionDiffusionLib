/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Parabolic dyadic cubes in `ℝ^{d+1}` (Krylov, Example 3.1.3, p. 74)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Example 3.1.3 (p. 74): "Another example [...] is given by parabolic dyadic cubes in
`Ω = ℝ^{d+1} = {(t,x) : t ∈ ℝ, x ∈ ℝ^d}`, namely,
`ℂ_n = {[i_0 4^{−n}, (i_0 + 1)4^{−n}) × C_n(i_1, ..., i_d) : i_0, i_1, ..., i_d ∈ ℤ}`."
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

/-- **Krylov, Example 3.1.3 (p. 74).** The parabolic dyadic cube
`[i_0 4^{−n}, (i_0 + 1)4^{−n}) × Π_k [i_k 2^{−n}, (i_k + 1)2^{−n})`. -/
noncomputable def parabolicDyadicCube (d : ℕ) (n : ℤ) (i : ℤ × (Fin d → ℤ)) :
    Set (ℝ × (Fin d → ℝ)) :=
  Set.Ico ((i.1 : ℝ) * (4 : ℝ) ^ (-n)) (((i.1 : ℝ) + 1) * (4 : ℝ) ^ (-n)) ×ˢ
    Set.pi Set.univ fun k =>
      Set.Ico ((i.2 k : ℝ) * (2 : ℝ) ^ (-n)) (((i.2 k : ℝ) + 1) * (2 : ℝ) ^ (-n))

end ReactionDiffusionLib.Krylov

end
