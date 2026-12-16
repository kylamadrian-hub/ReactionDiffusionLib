/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsFiltrationOfPartitions
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.ParabolicDyadicPartition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ReactionDiffusionLib.Proof.Krylov_3_1_3

/-!
# Krylov, Example 3.1.3 (p. 74)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 74: "**3. Example.** Another example, frequently used in the theory of parabolic equations,
is given by parabolic dyadic cubes in `Ω = ℝ^{d+1} = {(t,x) : t ∈ ℝ, x ∈ ℝ^d}`, namely,
`ℂ_n = {[i_0 4^{−n}, (i_0 + 1)4^{−n}) × C_n(i_1, ..., i_d) : i_0, i_1, ..., i_d ∈ ℤ}`.
Here again `μ` is Lebesgue measure but in `ℝ^{d+1}`."

Encoding. Example 3.1.3 does not name the set `𝕃` of Definition 3.1.1 (the sentence "Here
again" refers to `μ`). The statement takes `𝕃 = C_c(ℝ^{d+1})` (complex-valued), as in
Example 3.1.2: it asserts that `(ℂ_n)` is a filtration of partitions (for some `N₀`) with this
particular `𝕃`, which is stronger than the existence of some `𝕃` for which it is one.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Example 3.1.3 (p. 74).** The parabolic dyadic cubes form a filtration of
partitions of `ℝ^{d+1}` with Lebesgue measure and `𝕃 = C_c(ℝ^{d+1})`. -/
theorem krylov_example_3_1_3 (d : ℕ) :
    ∃ N₀ : ℝ≥0, IsFiltrationOfPartitions volume
      {f : ℝ × (Fin d → ℝ) → ℂ | Continuous f ∧ HasCompactSupport f}
      (parabolicDyadicPartition d) N₀ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_example_3_1_3 d
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
