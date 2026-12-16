/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Iterated space derivatives `D^β u` (Krylov, Preface, p. xiv)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Preface, p. xiv: "`D_i u = ∂u/∂x^i`, [...] `D^n u` the collection of all derivatives of `u` of
order `n`"; for functions of `(t, x)`, `D` acts in `x` only (p. xv).

Encoding. For an ordered tuple `β = (β_0, ..., β_{n−1})` of indices,
`dxsC β u = D_{β_0} D_{β_1} ⋯ D_{β_{n−1}} u`, each `D_i` being the partial derivative along the
coordinate line in the direction `(0, e_i)` of `ℝ^{d+1} = ℝ × ℝ^d` (`lineDeriv`). These are the
classical iterated partial derivatives wherever they exist.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `dxsC β u = D_{β_0} D_{β_1} ⋯ D_{β_{n−1}} u` for `β : Fin n → Fin d` (Krylov, p. xiv). -/
noncomputable def dxsC : {n : ℕ} → (Fin n → Fin d) → (ℝ × (Fin d → ℝ) → ℂ) →
    ℝ × (Fin d → ℝ) → ℂ
  | 0, _, u => u
  | _ + 1, β, u => fun z =>
      lineDeriv ℝ (dxsC (Fin.tail β) u) z ((0 : ℝ), Pi.single (β 0) 1)

end ReactionDiffusionLib.Krylov

end
