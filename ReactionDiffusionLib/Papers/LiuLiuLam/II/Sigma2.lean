/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The speed `σ₂`

Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts II:
exponentially decaying initial data* (arXiv:1908.05026v3), (1.3), p. 5:
"`σ₁ = d(λ_v⁺ ∧ √(r/d)) + r/(λ_v⁺ ∧ √(r/d))`, `σ₂ = (λ_u ∧ 1) + 1/(λ_u ∧ 1)`,
`σ₃ = d(λ_v⁻ ∧ √(r(1−b)/d)) + r(1−b)/(λ_v⁻ ∧ √(r(1−b)/d))`, where `a ∧ b = min{a, b}`."

## Main definitions

* `LiuLiuLam.II.sigma2`
-/

@[expose] public section

namespace LiuLiuLam.II

/-- **`σ₂ = (λ_u ∧ 1) + 1/(λ_u ∧ 1)`** ((1.3), p. 5; `lu = λ_u > 0`). -/
noncomputable def sigma2 (lu : ℝ) : ℝ :=
  min lu 1 + 1 / min lu 1

end LiuLiuLam.II

end
