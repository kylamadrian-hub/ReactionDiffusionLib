/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Basic.Real.Basic

/-!
# The coefficient `𝓡(s)` of (1.9)

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Definition 1.5, p. 4: "`𝓡(s) = r₃(1 − a₃₁χ_{c₂≤s≤c₁} − a₃₂χ_{s≤c₂})`
and `χ_S` is the indicator function of the set `S`."

## Main definitions

* `LiuLiuLam.III.calR`
-/

@[expose] public section

namespace LiuLiuLam.III

/-- **`𝓡(s) = r₃(1 − a₃₁χ_{[c₂,c₁]}(s) − a₃₂χ_{(−∞,c₂]}(s))`** (Definition 1.5, p. 4). -/
noncomputable def calR (r₃ a₃₁ a₃₂ c₁ c₂ : ℝ) (s : ℝ) : ℝ :=
  r₃ * (1 - a₃₁ * (Set.Icc c₂ c₁).indicator (fun _ => (1 : ℝ)) s -
    a₃₂ * (Set.Iic c₂).indicator (fun _ => (1 : ℝ)) s)

end LiuLiuLam.III

end
