/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsFiltrationOfPartitions
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicPartition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ReactionDiffusionLib.Proof.Krylov_3_1_2

/-!
# Krylov, Example 3.1.2 (p. 74)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 74: "**2. Example.** The simplest example of a filtration of partitions in the case
`Ω = ℝ^d` with Lebesgue measure `μ` is given by dyadic cubes, that is, by
`ℂ_n = {C_n(i_1, ..., i_d), i_1, ..., i_d ∈ ℤ}`, where
`C_n(i_1, ..., i_d) = [i_1 2^{−n}, (i_1 + 1)2^{−n}) × ... × [i_d 2^{−n}, (i_d + 1)2^{−n})`.
In this case, to satisfy requirement (i) in Definition 1, one can take `𝕃` as the set of
continuous functions with compact support."

Encoding. The assertion is that `(ℂ_n)` is a filtration of partitions (for some constant
`N₀` in (iii)) with `𝕃 = C_c(ℝ^d)` (complex-valued). `d ≥ 1`: the chapter's standing
assumption `μ(Ω) = ∞` (p. 73) holds for `Ω = ℝ^d` only if `d ≥ 1` (`ℝ^0` is a point).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Example 3.1.2 (p. 74).** For `d ≥ 1` the dyadic cubes form a filtration of
partitions of `ℝ^d` with Lebesgue measure and `𝕃 = C_c(ℝ^d)`. -/
theorem krylov_example_3_1_2 (d : ℕ) (hd : 0 < d) :
    ∃ N₀ : ℝ≥0, IsFiltrationOfPartitions volume
      {f : (Fin d → ℝ) → ℂ | Continuous f ∧ HasCompactSupport f} (dyadicPartition d) N₀ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_example_3_1_2 d hd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
