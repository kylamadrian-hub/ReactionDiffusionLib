/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.II.LambdaTildeNlp

/-!
# The speed `ĉ_nlp`

Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts II:
exponentially decaying initial data* (arXiv:1908.05026v3), (1.6), p. 6:
"`ĉ_nlp = σ₁/2 − √a + (1 − a)/(σ₁/2 − √a)` if `σ₁ < 2λ_u` and `σ₁ ≤ 2(√a + √(1 − a))`;
`ĉ_nlp = λ̃_nlp + (1 − a)/λ̃_nlp` if `σ₁ ≥ 2λ_u` and `λ̃_nlp ≤ √(1 − a)`; `ĉ_nlp = 2√(1 − a)`
otherwise."

## Main definitions

* `LiuLiuLam.II.cHatNlp`
-/

@[expose] public section

namespace LiuLiuLam.II

/-- **`ĉ_nlp`** ((1.6), p. 6), as a function of `a`, `σ₁` and `λ_u = lu`. Used for `σ₁ > σ₂`, where
`σ₁/2 − √a > 0` and `λ̃_nlp > 0` (no division by zero; see the theorem docstring). -/
noncomputable def cHatNlp (a σ₁ lu : ℝ) : ℝ :=
  if σ₁ < 2 * lu ∧ σ₁ ≤ 2 * (Real.sqrt a + Real.sqrt (1 - a)) then
    σ₁ / 2 - Real.sqrt a + (1 - a) / (σ₁ / 2 - Real.sqrt a)
  else if 2 * lu ≤ σ₁ ∧ lambdaTildeNlp a σ₁ lu ≤ Real.sqrt (1 - a) then
    lambdaTildeNlp a σ₁ lu + (1 - a) / lambdaTildeNlp a σ₁ lu
  else 2 * Real.sqrt (1 - a)

end LiuLiuLam.II

end
