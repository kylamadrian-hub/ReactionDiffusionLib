/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The kernel `p(t, s, x)` of Remark 2.1.3 (Krylov, p. 48)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, Remark 2.1.3, p. 48: "For `s > t` define
`A_{ts} = ∫_t^s a(r) dr`, `B_{ts} = A_{ts}^{-1}`, `σ_{ts} = A_{ts}^{1/2}`.
Observe that the matrices `A_{ts}` are nondegenerate so that `B_{ts}` is well defined [...].
Introduce `p(t, s, x) = I_{s>t} (4π)^{−d/2} (det B_{ts})^{1/2} exp(−(B_{ts}x, x)/4)`."

Here `a = (a^{ij}(t))` are the coefficients of `L = a^{ij}(t) D_{ij}` (p. 45; Definition 1.4.1
with constant `κ`), `A_{ts}` is the entrywise integral, and `(B x, x) = Σ_{i,j} B^{ij} x^i x^j`.

Junk values. For `s ≤ t` the value is `0` (the indicator `I_{s>t}`), and the matrices are not
used. For `s > t` and coefficients as on p. 45 (measurable, `κ|ξ|² ≤ a^{ij}ξ^iξ^j ≤ κ^{-1}|ξ|²`)
the entries of `a` are bounded and measurable, so the integrals are the printed ones, and
`κ(s − t)|ξ|² ≤ A^{ij}_{ts}ξ^iξ^j` (p. 48), so `A_{ts}` is invertible and `det B_{ts} > 0`: the
junk values of `Matrix.inv` (singular matrix) and of `Real.sqrt` (negative argument) do not
occur.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open Matrix

variable {d : ℕ}

/-- **Krylov, Remark 2.1.3 (p. 48).**
`p(t, s, x) = I_{s>t} (4π)^{−d/2} (det B_{ts})^{1/2} exp(−(B_{ts}x, x)/4)` with
`B_{ts} = A_{ts}^{-1}`, `A_{ts} = ∫_t^s a(r) dr`. -/
noncomputable def heatKernelP (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (t s : ℝ) (x : Fin d → ℝ) :
    ℝ :=
  if t < s then
    (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.sqrt ((Matrix.of fun i j => ∫ r in t..s, a r i j)⁻¹).det *
      Real.exp (-(x ⬝ᵥ ((Matrix.of fun i j => ∫ r in t..s, a r i j)⁻¹ *ᵥ x)) / 4)
  else 0

end ReactionDiffusionLib.Krylov

end
