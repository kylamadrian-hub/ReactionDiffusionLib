/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The speed `σ₁`

Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts II:
exponentially decaying initial data* (arXiv:1908.05026v3), (1.3), p. 5:
"`σ₁ = d(λ_v⁺ ∧ √(r/d)) + r/(λ_v⁺ ∧ √(r/d))`, `σ₂ = (λ_u ∧ 1) + 1/(λ_u ∧ 1)`,
`σ₃ = d(λ_v⁻ ∧ √(r(1−b)/d)) + r(1−b)/(λ_v⁻ ∧ √(r(1−b)/d))`, where `a ∧ b = min{a, b}`."

## Main definitions

* `LiuLiuLam.II.sigma1`
-/

@[expose] public section

namespace LiuLiuLam.II

/-- **`σ₁ = d(λ_v⁺ ∧ √(r/d)) + r/(λ_v⁺ ∧ √(r/d))`** ((1.3), p. 5; `lvp = λ_v⁺ > 0`, `d, r > 0`). -/
noncomputable def sigma1 (d r lvp : ℝ) : ℝ :=
  d * min lvp (Real.sqrt (r / d)) + r / min lvp (Real.sqrt (r / d))

end LiuLiuLam.II

end
