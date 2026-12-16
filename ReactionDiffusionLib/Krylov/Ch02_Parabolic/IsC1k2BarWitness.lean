/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsC0kBarWitness

/-!
# The class `C^{1,k+2}(Ω̄)` (Krylov, p. 46)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

p. 46: "If `r = 1`, then the definition requires `D^α u ∀|α| ≤ k + 2, ∂_t D^β u ∀|β| ≤ k` to be
bounded and continuous. [...] As before `C^{r,k+2r}(Ω̄)` is the subset of `C^{r,k+2r}(Ω)`
consisting of functions `u` such that `u` and, generally, `D^α ∂_t^ρ u` extend to functions
continuous in `Ω̄` whenever (3) is satisfied."

Here `r = 1`: the `x`-derivatives up to order `k + 2` form a `C^{0,k+2}(Ω̄)` family
(`IsC0kBarWitness`), and `Dt α = ∂_t D^α u` (`|α| ≤ k`) exist in `Ω`, are bounded and continuous
there and extend continuously to `Ω̄`. Encoding as in `IsC0kBarWitness`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- **Krylov, p. 46: the class `C^{1,k+2}(Ω̄)`**, with the classical derivatives as witnesses:
`D` is a `C^{0,k+2}(Ω̄)` family of `x`-derivatives (`D α = D^α u`, `u = D 0`), at every point of
`Ω` the derivative of `D α` along the `t`-line is `Dt α` for `|α| ≤ k`, and each `Dt α`
(`|α| ≤ k`) is bounded and continuous in `Ω` and extends to a function continuous in `Ω̄`. -/
def IsC1k2BarWitness (k : ℕ) (Ω : Set (ℝ × (Fin d → ℝ)))
    (D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  IsC0kBarWitness (k + 2) Ω D ∧
  (∀ α : Fin d → ℕ, ∑ i, α i ≤ k → ∀ z ∈ Ω,
    HasDerivAt (fun s : ℝ => D α (s, z.2)) (Dt α z) z.1) ∧
  ∀ α : Fin d → ℕ, ∑ i, α i ≤ k → IsBddContExtendsToClosure Ω (Dt α)

end ReactionDiffusionLib.Krylov

end
