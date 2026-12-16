/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Bounded continuous functions in `Ω` (Krylov, p. 46)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

p. 46: "we denote by `C^{r,k+2r}(Ω)` the set of bounded continuous functions `u(t,x)`,
`(t,x) ∈ Ω`, such that their derivatives `D^α ∂_t^ρ u` are bounded and continuous in `Ω` [...]".

This file records the condition imposed on each of `u` and its derivatives in `C^{r,k+2r}(Ω)`
(no condition at the boundary; compare `IsBddContExtendsToClosure` for `C^{r,k+2r}(Ω̄)`).
Here `Ω ⊆ ℝ^{d+1} = ℝ × ℝ^d` and functions are complex-valued (Preface, p. xv).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `g` is bounded and continuous in `Ω` (Krylov, p. 46). -/
def IsBddContOn (Ω : Set (ℝ × (Fin d → ℝ))) (g : ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  (∃ C : ℝ, ∀ z ∈ Ω, ‖g z‖ ≤ C) ∧ ContinuousOn g Ω

end ReactionDiffusionLib.Krylov

end
