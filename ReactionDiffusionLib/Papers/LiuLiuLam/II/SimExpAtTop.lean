/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Exponential behaviour `g(x) ∼ e^{−λx}` at `+∞`

Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts II:
exponentially decaying initial data* (arXiv:1908.05026v3), p. 5: "For a function `g : ℝ → ℝ` and
`λ ∈ ℝ`, we say that `g(x) ∼ e^{−λx}` at `∞` if
`0 < liminf_{x→∞} e^{λx}g(x) ≤ limsup_{x→∞} e^{λx}g(x) < ∞`."

## Main definitions

* `LiuLiuLam.II.simExpAtTop`
-/

@[expose] public section

namespace LiuLiuLam.II

open Filter

/-- **`g(x) ∼ e^{−ℓx}` at `+∞`** (p. 5): `0 < liminf_{x→∞} e^{ℓx}g(x)` and
`limsup_{x→∞} e^{ℓx}g(x) < ∞`, written (equivalently) as: there are `0 < m ≤ M` with
`m ≤ e^{ℓx}g(x) ≤ M` for all large `x`. -/
def simExpAtTop (g : ℝ → ℝ) (ℓ : ℝ) : Prop :=
  ∃ m M : ℝ, 0 < m ∧ ∀ᶠ x in atTop, m ≤ Real.exp (ℓ * x) * g x ∧ Real.exp (ℓ * x) * g x ≤ M

end LiuLiuLam.II

end
