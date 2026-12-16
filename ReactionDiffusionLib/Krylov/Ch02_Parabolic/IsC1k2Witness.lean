/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsBddContOn
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The class `C^{1,k+2}(Ω)` (Krylov, p. 46)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

p. 46: "If `Ω` is a domain in `ℝ^{d+1}` and `r = 0, 1`, `k ∈ {0,1,2,...}`, we denote by
`C^{r,k+2r}(Ω)` the set of bounded continuous functions `u(t,x)`, `(t,x) ∈ Ω`, such that their
derivatives `D^α ∂_t^ρ u` are bounded and continuous in `Ω` for `|α| + 2ρ ≤ k + 2r, ρ ≤ r` (3).
[...] If `r = 1`, then the definition requires `D^α u ∀|α| ≤ k + 2, ∂_t D^β u ∀|β| ≤ k` to be
bounded and continuous."

Here `r = 1`. `Ω ⊆ ℝ^{d+1} = ℝ × ℝ^d` is open (Preface, p. xiv: "By domains we mean general
open sets"); functions are complex-valued (Preface, p. xv).

Encoding. Multi-indices are `α : Fin d → ℕ`, `|α| = ∑ i, α i`, and `D^α = D_1^{α_1} ⋯ D_d^{α_d}`
(Preface, p. xiv). The classical derivatives are explicit witnesses: `D α` is `D^α u`
(`u = D 0`) and `Dt α` is `∂_t D^α u`. The partial derivative of `D α` along the coordinate
line of `x^j` is `D (α + e_j)` at every point of `Ω` with `|α| < k + 2`, and the derivative of
`D α` along the `t`-line is `Dt α` for `|α| ≤ k`. (Indexing by multi-indices uses that the
order of the `x`-derivatives does not matter, which holds for `C^{1,k+2}(Ω)` functions:
for each `t`, `u(t, ·)` has continuous partial derivatives of order `≤ k + 2`.) Values of
`D α`, `Dt α` outside the stated ranges are not constrained.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- **Krylov, p. 46: the class `C^{1,k+2}(Ω)`**, with the classical derivatives as witnesses:
at every point of `Ω`, `D (α + e_j) = D_j D α` for `|α| < k + 2` and `Dt α = ∂_t D α` for
`|α| ≤ k`; `D α` (`|α| ≤ k + 2`) and `Dt α` (`|α| ≤ k`) are bounded and continuous in `Ω`.
The function itself is `D 0`. -/
def IsC1k2Witness (k : ℕ) (Ω : Set (ℝ × (Fin d → ℝ)))
    (D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  (∀ (α : Fin d → ℕ) (j : Fin d), ∑ i, α i < k + 2 → ∀ z ∈ Ω,
    HasDerivAt (fun s : ℝ => D α (z.1, Function.update z.2 j s)) (D (α + Pi.single j 1) z)
      (z.2 j)) ∧
  (∀ α : Fin d → ℕ, ∑ i, α i ≤ k → ∀ z ∈ Ω,
    HasDerivAt (fun s : ℝ => D α (s, z.2)) (Dt α z) z.1) ∧
  (∀ α : Fin d → ℕ, ∑ i, α i ≤ k + 2 → IsBddContOn Ω (D α)) ∧
  ∀ α : Fin d → ℕ, ∑ i, α i ≤ k → IsBddContOn Ω (Dt α)

end ReactionDiffusionLib.Krylov

end
