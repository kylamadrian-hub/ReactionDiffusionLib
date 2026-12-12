/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.ShiftSolutionMildClass
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.MovingFrameTimeLip

/-!
# The mild class `IsMildSolBounded … 1` is the structure `IsMildSolution`

* `isMildSolution_of_isMildSolBounded_one`: a function in `IsMildSolBounded g s n₀ n 1` (continuous
  on `t > 0`, `0 ≤ n ≤ 1`, Duhamel formula) is an `IsMildSolution`, so the time-Lipschitz and
  regularity results stated for `IsMildSolution` apply to it.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set

/-- `IsMildSolBounded … 1` gives the structure `IsMildSolution`. -/
theorem isMildSolution_of_isMildSolBounded_one {g s n₀ : ℝ → ℝ} {n : ℝ × ℝ → ℝ}
    (h : IsMildSolBounded g s n₀ n 1) :
    IsMildSolution g s n₀ n where
  continuousOn := h.1
  nonneg t x ht := (h.2.1 t x ht).1
  le_one t x ht := (h.2.1 t x ht).2
  duhamel := h.2.2

end ReactionDiffusionLib.Cauchy
