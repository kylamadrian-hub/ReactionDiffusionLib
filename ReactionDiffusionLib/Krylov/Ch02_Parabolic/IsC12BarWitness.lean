/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsBddContExtendsToClosure
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The class `C^{1,2}(Ω̄)` (Krylov, p. 46)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

p. 46: "we denote by `C^{r,k+2r}(Ω)` the set of bounded continuous functions `u(t,x)`,
`(t,x) ∈ Ω`, such that their derivatives `D^α ∂_t^ρ u` are bounded and continuous in `Ω` for
`|α| + 2ρ ≤ k + 2r, ρ ≤ r` (3). [...] As before `C^{r,k+2r}(Ω̄)` is the subset of
`C^{r,k+2r}(Ω)` consisting of functions `u` such that `u` and, generally, `D^α ∂_t^ρ u` extend
to functions continuous in `Ω̄` whenever (3) is satisfied."

Only `r = 1`, `k = 0` is recorded: the derivatives are `u`, `D_i u`, `D_i D_j u` and `∂_t u`.
`Ω ⊆ ℝ^{d+1} = ℝ × ℝ^d` is a domain (open set; Preface, p. xiv: "By domains we mean general
open sets"). Classical derivatives are explicit witnesses (`HasDerivAt` along the coordinate
lines at points of `Ω`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- **Krylov, p. 46: the class `C^{1,2}(Ω̄)`** (`r = 1`, `k = 0`), with the classical
derivatives as witnesses: at every point of `Ω`, `vt = ∂_t v`, `vx i = D_i v`,
`vxx i j = D_j D_i v = v_{x^i x^j}`; and `v`, `vt`, `vx i`, `vxx i j` are bounded and
continuous in `Ω` and extend to functions continuous in `Ω̄`. -/
def IsC12BarWitness (Ω : Set (ℝ × (Fin d → ℝ))) (v vt : ℝ × (Fin d → ℝ) → ℂ)
    (vx : Fin d → ℝ × (Fin d → ℝ) → ℂ) (vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  (∀ z ∈ Ω, HasDerivAt (fun s : ℝ => v (s, z.2)) (vt z) z.1) ∧
  (∀ i, ∀ z ∈ Ω,
    HasDerivAt (fun s : ℝ => v (z.1, Function.update z.2 i s)) (vx i z) (z.2 i)) ∧
  (∀ i j, ∀ z ∈ Ω,
    HasDerivAt (fun s : ℝ => vx i (z.1, Function.update z.2 j s)) (vxx i j z) (z.2 j)) ∧
  IsBddContExtendsToClosure Ω v ∧ IsBddContExtendsToClosure Ω vt ∧
  (∀ i, IsBddContExtendsToClosure Ω (vx i)) ∧ ∀ i j, IsBddContExtendsToClosure Ω (vxx i j)

end ReactionDiffusionLib.Krylov

end
