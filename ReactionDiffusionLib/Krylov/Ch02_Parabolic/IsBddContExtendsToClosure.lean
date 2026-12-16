/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Bounded continuous functions extending continuously to `Ω̄` (Krylov, p. 46)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

p. 46: "we denote by `C^{r,k+2r}(Ω)` the set of bounded continuous functions `u(t,x)`,
`(t,x) ∈ Ω`, such that their derivatives `D^α ∂_t^ρ u` are bounded and continuous in `Ω` [...]
As before `C^{r,k+2r}(Ω̄)` is the subset of `C^{r,k+2r}(Ω)` consisting of functions `u` such
that `u` and, generally, `D^α ∂_t^ρ u` extend to functions continuous in `Ω̄` [...]".

This file records the condition imposed on each of `u` and its derivatives: bounded and
continuous in `Ω`, with an extension continuous in `Ω̄`. Here `Ω ⊆ ℝ^{d+1} = ℝ × ℝ^d` and
functions are complex-valued (Preface, p. xv).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `g` is bounded and continuous in `Ω` and extends to a function continuous in `Ω̄`
(Krylov, p. 46). -/
def IsBddContExtendsToClosure (Ω : Set (ℝ × (Fin d → ℝ))) (g : ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  (∃ C : ℝ, ∀ z ∈ Ω, ‖g z‖ ≤ C) ∧ ContinuousOn g Ω ∧
    ∃ G : ℝ × (Fin d → ℝ) → ℂ, ContinuousOn G (closure Ω) ∧ Set.EqOn G g Ω

end ReactionDiffusionLib.Krylov

end
