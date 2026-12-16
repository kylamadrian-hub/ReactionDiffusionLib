/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# The class `C^2(ℝ^d)` (Krylov, Preface p. xvi and §1.3, p. 8)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

Preface, p. xvi: "For `k ∈ {0,1,2,...}`, by `C^k(Ω)` we denote the set of all `k` times
continuously differentiable functions on `Ω` with finite norm
`‖u‖_{C^k(Ω)} = Σ_{|α|≤k} ‖D^α u‖_{C(Ω)}`, where `‖u‖_{C(Ω)} = sup_{x∈Ω} |u(x)|`. As usual,
[...] we drop `Ω` in `C^k(Ω)` and `L_p(Ω)` if `Ω = ℝ^d`."
p. 8: "we denote by `C^k(Ω̄)` the subset of `C^k(Ω)` consisting of functions `u` such that `u`
and `D^α u` extend to functions continuous in `Ω̄` [...] whenever `|α| ≤ k`."

For `Ω = ℝ^d` (so `Ω̄ = Ω`) and `k = 2`: `v` is twice continuously differentiable and `v`,
`D_i v`, `D_j D_i v` are bounded. Functions are complex-valued (Preface, p. xv).

Encoding. The classical partial derivatives are explicit witnesses (`HasDerivAt` along the
coordinate lines): `vx i = D_i v`, `vxx i j = D_j D_i v = v_{x^i x^j}` (Preface, p. xiv), for
all ordered pairs `(i, j)`. Twice continuous differentiability is encoded by the existence and
continuity of these partial derivatives (equivalent on `ℝ^d`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- **Krylov, Preface p. xvi and p. 8: the class `C^2(ℝ^d)`**, with the classical partial
derivatives as witnesses: `vx i` is `D_i v` and `vxx i j` is `D_j D_i v = v_{x^i x^j}`; `v`,
`vx i`, `vxx i j` are continuous and bounded on `ℝ^d` (finite `C^2` norm). -/
def IsC2Witness (v : (Fin d → ℝ) → ℂ) (vx : Fin d → (Fin d → ℝ) → ℂ)
    (vxx : Fin d → Fin d → (Fin d → ℝ) → ℂ) : Prop :=
  (∀ i x, HasDerivAt (fun s : ℝ => v (Function.update x i s)) (vx i x) (x i)) ∧
  (∀ i j x, HasDerivAt (fun s : ℝ => vx i (Function.update x j s)) (vxx i j x) (x j)) ∧
  Continuous v ∧ (∀ i, Continuous (vx i)) ∧ (∀ i j, Continuous (vxx i j)) ∧
  (∃ C : ℝ, ∀ x, ‖v x‖ ≤ C) ∧ (∀ i, ∃ C : ℝ, ∀ x, ‖vx i x‖ ≤ C) ∧
  ∀ i j, ∃ C : ℝ, ∀ x, ‖vxx i j x‖ ≤ C

end ReactionDiffusionLib.Krylov

end
