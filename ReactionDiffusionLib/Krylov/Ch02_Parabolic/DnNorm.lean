/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-!
# The pointwise norm `|D^n v|` (Krylov, Preface, p. xiv)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Preface, p. xiv: "If `n ∈ {0,1,2,...}` by `D^n u` we mean the collection of all derivatives of
`u` of order `n` [...]. By `|D^n u(x)|` we mean any fixed norm of `D^n u(x)`" (for parabolic
functions `D` refers to `x`-derivatives only, p. xv).

The Euclidean norm over the multi-indices `α` of order `n` (`|α| = ∑ i, α i = n`) is fixed here.
It is applied to vector-valued `v` (components indexed by a finite type `ι`, e.g. `u_x`, `u_xx`)
with the family `V α c = D^α v^c`:
`|D^n v|(z) = (Σ_{|α| = n} Σ_c |D^α v^c(z)|²)^{1/2}`. For `n = 0` and `v = u_xx` this is the
definition `hessNorm`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `|D^n v|(z) = (Σ_{|α| = n} Σ_c |V α c z|²)^{1/2}` for the family `V α c = D^α v^c` of
`x`-derivatives of a (vector-valued) `v` (Krylov, Preface, p. xiv: "any fixed norm"). -/
noncomputable def dnNorm {X ι : Type*} [Fintype ι] (n : ℕ) (V : (Fin d → ℕ) → ι → X → ℂ)
    (z : X) : ℝ :=
  Real.sqrt (∑ α ∈ Finset.Nat.antidiagonalTuple d n, ∑ c, ‖V α c z‖ ^ 2)

end ReactionDiffusionLib.Krylov

end
