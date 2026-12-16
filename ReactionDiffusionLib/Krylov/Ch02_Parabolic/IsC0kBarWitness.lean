/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsBddContExtendsToClosure
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The class `C^{0,k}(Ω̄)` (Krylov, p. 46)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

p. 46: "we denote by `C^{r,k+2r}(Ω)` the set of bounded continuous functions `u(t,x)`,
`(t,x) ∈ Ω`, such that their derivatives `D^α ∂_t^ρ u` are bounded and continuous in `Ω` for
`|α| + 2ρ ≤ k + 2r, ρ ≤ r` (3). In other words, if `r = 0`, then we (only) require `D^α u` to be
bounded and continuous for `|α| ≤ k`. [...] As before `C^{r,k+2r}(Ω̄)` is the subset of
`C^{r,k+2r}(Ω)` consisting of functions `u` such that `u` and, generally, `D^α ∂_t^ρ u` extend
to functions continuous in `Ω̄` whenever (3) is satisfied."

Here `r = 0`. `Ω ⊆ ℝ^{d+1} = ℝ × ℝ^d` is open (Preface, p. xiv); functions are complex-valued
(Preface, p. xv).

Encoding. Multi-indices are `α : Fin d → ℕ`, `|α| = ∑ i, α i` (Preface, p. xiv). The classical
`x`-derivatives are explicit witnesses: `D α` is `D^α u` (`u = D 0`); the partial derivative
of `D α` along the coordinate line of `x^j` is `D (α + e_j)` at every point of `Ω` with
`|α| < k`. (Indexing by multi-indices uses that the order of the `x`-derivatives does not
matter, which holds since `u(t, ·)` has continuous partial derivatives of order `≤ k`.)
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- **Krylov, p. 46: the class `C^{0,k}(Ω̄)`**, with the classical `x`-derivatives as witnesses:
at every point of `Ω`, `D (α + e_j) = D_j D α` for `|α| < k`; and every `D α` with `|α| ≤ k` is
bounded and continuous in `Ω` and extends to a function continuous in `Ω̄`. The function itself
is `D 0`. -/
def IsC0kBarWitness (k : ℕ) (Ω : Set (ℝ × (Fin d → ℝ)))
    (D : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  (∀ (α : Fin d → ℕ) (j : Fin d), ∑ i, α i < k → ∀ z ∈ Ω,
    HasDerivAt (fun s : ℝ => D α (z.1, Function.update z.2 j s)) (D (α + Pi.single j 1) z)
      (z.2 j)) ∧
  ∀ α : Fin d → ℕ, ∑ i, α i ≤ k → IsBddContExtendsToClosure Ω (D α)

end ReactionDiffusionLib.Krylov

end
