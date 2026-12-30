/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The rate `λ_nlp2`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem C, (1.18), p. 7:
"`λ_nlp2 = (c₂ − √((c₂ − 2d₃ζ₁)² + 4d₃r₃(a₃₂ − a₃₁)))/(2d₃)`".

## Main definitions

* `LiuLiuLam.III.lambdaNlp2`
-/

@[expose] public section

namespace LiuLiuLam.III

/-- **`λ_nlp2 = (c₂ − √((c₂ − 2d₃ζ₁)² + 4d₃r₃(a₃₂ − a₃₁)))/(2d₃)`** ((1.18), p. 7), with `ζ₁` as an
argument. Where Theorem C uses it the radicand is positive (for `a₃₁ ≥ a₃₂` because
`ζ₁ + ζ₂ < c₂/d₃`). -/
noncomputable def lambdaNlp2 (d₃ r₃ a₃₁ a₃₂ c₂ ζ₁ : ℝ) : ℝ :=
  (c₂ - Real.sqrt ((c₂ - 2 * d₃ * ζ₁) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁))) / (2 * d₃)

end LiuLiuLam.III

end
