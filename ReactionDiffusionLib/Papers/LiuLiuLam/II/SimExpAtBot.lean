/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Exponential behaviour `g(x) ∼ e^{λx}` at `−∞`

Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts II:
exponentially decaying initial data* (arXiv:1908.05026v3), p. 5: "Definition for `g(x) ∼ e^{λx}` at
`−∞` is similar." Read as `0 < liminf_{x→−∞} e^{−λx}g(x) ≤ limsup_{x→−∞} e^{−λx}g(x) < ∞`.

## Main definitions

* `LiuLiuLam.II.simExpAtBot`
-/

@[expose] public section

namespace LiuLiuLam.II

open Filter

/-- **`g(x) ∼ e^{ℓx}` at `−∞`** (p. 5): `0 < liminf_{x→−∞} e^{−ℓx}g(x)` and
`limsup_{x→−∞} e^{−ℓx}g(x) < ∞`, i.e. there are `0 < m ≤ M` with `m ≤ e^{−ℓx}g(x) ≤ M` for all
sufficiently negative `x`. -/
def simExpAtBot (g : ℝ → ℝ) (ℓ : ℝ) : Prop :=
  ∃ m M : ℝ, 0 < m ∧
    ∀ᶠ x in atBot, m ≤ Real.exp (-(ℓ * x)) * g x ∧ Real.exp (-(ℓ * x)) * g x ≤ M

end LiuLiuLam.II

end
