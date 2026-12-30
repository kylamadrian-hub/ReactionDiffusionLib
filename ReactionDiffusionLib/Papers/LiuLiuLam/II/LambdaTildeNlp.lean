/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The rate `λ̃_nlp`

Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts II:
exponentially decaying initial data* (arXiv:1908.05026v3), (1.7), p. 6:
"`λ̃_nlp = (1/2)[σ₁ − √((σ₁ − 2λ_u)² + 4a)]`."

## Main definitions

* `LiuLiuLam.II.lambdaTildeNlp`
-/

@[expose] public section

namespace LiuLiuLam.II

/-- **`λ̃_nlp = (σ₁ − √((σ₁ − 2λ_u)² + 4a))/2`** ((1.7), p. 6). -/
noncomputable def lambdaTildeNlp (a σ₁ lu : ℝ) : ℝ :=
  (σ₁ - Real.sqrt ((σ₁ - 2 * lu) ^ 2 + 4 * a)) / 2

end LiuLiuLam.II

end
