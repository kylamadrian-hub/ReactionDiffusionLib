/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The rate `λ_nlp1`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem C, (1.18), p. 7: "`λ_nlp1 = c₂/(2d₃) − √(r₃(a₃₂ − a₃₁)/d₃)`"
(used only when `a₃₁ < a₃₂`).

## Main definitions

* `LiuLiuLam.III.lambdaNlp1`
-/

@[expose] public section

namespace LiuLiuLam.III

/-- **`λ_nlp1 = c₂/(2d₃) − √(r₃(a₃₂ − a₃₁)/d₃)`** ((1.18), p. 7); used only for `a₃₁ < a₃₂`. -/
noncomputable def lambdaNlp1 (d₃ r₃ a₃₁ a₃₂ c₂ : ℝ) : ℝ :=
  c₂ / (2 * d₃) - Real.sqrt (r₃ * (a₃₂ - a₃₁) / d₃)

end LiuLiuLam.III

end
