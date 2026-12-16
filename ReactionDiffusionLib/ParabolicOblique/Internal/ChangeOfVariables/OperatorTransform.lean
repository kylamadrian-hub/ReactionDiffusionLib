/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# The transformed operator under `Ψ(t, x) = (t, Φ(x))`

Let `w = u ∘ Ψ` with the chain-rule derivatives of `ChainRule` (`chainDX`, `chainDXX`). For
coefficients `a^{ij}`, `b^i` (evaluated at the same point `z`),

`a^{ij} D_{ij}w + b^i D_i w = [ã^{kl} D_{kl}u + b̃^k D_k u] ∘ Ψ`

with `ã^{kl} = Σ_{ij} a^{ij} D_iΦ^k D_jΦ^l` (i.e. `ã = DΦ a DΦᵀ` in the convention
`(DΦ)_{ki} = D_iΦ^k`, `transA`) and `b̃^k = Σ_i b^i D_iΦ^k + Σ_{ij} a^{ij} D_jD_iΦ^k`
(`transB`) (`chain_operator_eq`). Together with `∂_t w = (∂_t u) ∘ Ψ` this gives the
transformed equation at every point `z`: `w_t + a^{ij}D_{ij}w + b^iD_iw + cw = [u_t +
ã^{kl}D_{kl}u + b̃^kD_ku + cu](Ψ z)`, the coefficients `ã, b̃` being taken at `z`
(`chain_equation_eq`). This is a pointwise algebraic identity.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2 (transformation of the operator under a change of the independent variables).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open Finset

variable {d : ℕ}

/-- `ã^{kl} = Σ_{ij} a^{ij} D_iΦ^k D_jΦ^l`, `P i k = D_iΦ^k`. -/
def transA (a : Fin d → Fin d → ℂ) (P : Fin d → Fin d → ℝ) (k l : Fin d) : ℂ :=
  ∑ i, ∑ j, a i j * (P i k * P j l : ℝ)

/-- `b̃^k = Σ_i b^i D_iΦ^k + Σ_{ij} a^{ij} D_jD_iΦ^k`, `Q i j k = D_jD_iΦ^k`. -/
def transB (a : Fin d → Fin d → ℂ) (b : Fin d → ℂ) (P : Fin d → Fin d → ℝ)
    (Q : Fin d → Fin d → Fin d → ℝ) (k : Fin d) : ℂ :=
  ∑ i, b i * P i k + ∑ i, ∑ j, a i j * Q i j k

theorem sum_comm3 {M : Type*} [AddCommMonoid M] (F : Fin d → Fin d → Fin d → M) :
    ∑ i, ∑ j, ∑ k, F i j k = ∑ k, ∑ i, ∑ j, F i j k := by
  calc ∑ i, ∑ j, ∑ k, F i j k = ∑ i, ∑ k, ∑ j, F i j k := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k, ∑ i, ∑ j, F i j k := sum_comm

theorem sum_comm4 {M : Type*} [AddCommMonoid M] (F : Fin d → Fin d → Fin d → Fin d → M) :
    ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
  calc ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ k, ∑ i, ∑ j, ∑ l, F i j k l := sum_comm3 _
    _ = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := sum_congr rfl fun k _ =>
      sum_comm3 (fun i j l => F i j k l)

/-- **The transformed operator** (pointwise algebra): with `W1 i = Σ_k U1 k D_iΦ^k`,
`W2 i j = Σ_{k,l} U2 k l D_iΦ^k D_jΦ^l + Σ_k U1 k D_jD_iΦ^k`:
`Σ a^{ij} W2 i j + Σ b^i W1 i = Σ ã^{kl} U2 k l + Σ b̃^k U1 k`. -/
theorem trans_operator_eq (a : Fin d → Fin d → ℂ) (b : Fin d → ℂ) (P : Fin d → Fin d → ℝ)
    (Q : Fin d → Fin d → Fin d → ℝ) (U1 : Fin d → ℂ) (U2 : Fin d → Fin d → ℂ) :
    (∑ i, ∑ j, a i j * ((∑ k, ∑ l, U2 k l * (P i k * P j l : ℝ)) + ∑ k, U1 k * Q i j k)) +
      ∑ i, b i * ∑ k, U1 k * P i k =
    (∑ k, ∑ l, transA a P k l * U2 k l) + ∑ k, transB a b P Q k * U1 k := by
  have e1 : (∑ i, ∑ j, a i j * ((∑ k, ∑ l, U2 k l * (P i k * P j l : ℝ)) +
      ∑ k, U1 k * Q i j k)) = (∑ i, ∑ j, ∑ k, ∑ l, a i j * (U2 k l * (P i k * P j l : ℝ))) +
        ∑ i, ∑ j, ∑ k, a i j * (U1 k * Q i j k) := by
    simp only [mul_add, mul_sum, sum_add_distrib]
  have e2 : ∑ i, b i * ∑ k, U1 k * P i k = ∑ i, ∑ k, b i * (U1 k * P i k) := by
    simp only [mul_sum]
  have e3 : ∑ k, ∑ l, transA a P k l * U2 k l =
      ∑ k, ∑ l, ∑ i, ∑ j, a i j * (P i k * P j l : ℝ) * U2 k l := by
    simp only [transA, sum_mul]
  have e4 : ∑ k, transB a b P Q k * U1 k =
      (∑ k, ∑ i, b i * P i k * U1 k) + ∑ k, ∑ i, ∑ j, a i j * Q i j k * U1 k := by
    simp only [transB, add_mul, sum_mul, sum_add_distrib]
  have hX : ∑ i, ∑ j, ∑ k, ∑ l, a i j * (U2 k l * (P i k * P j l : ℝ)) =
      ∑ k, ∑ l, ∑ i, ∑ j, a i j * (P i k * P j l : ℝ) * U2 k l := by
    refine (sum_comm4 _).trans (sum_congr rfl fun k _ => sum_congr rfl fun l _ =>
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    ring
  have hY : ∑ i, ∑ j, ∑ k, a i j * (U1 k * Q i j k) =
      ∑ k, ∑ i, ∑ j, a i j * Q i j k * U1 k := by
    refine (sum_comm3 _).trans (sum_congr rfl fun k _ => sum_congr rfl fun i _ =>
      sum_congr rfl fun j _ => ?_)
    ring
  have hZ : ∑ i, ∑ k, b i * (U1 k * P i k) = ∑ k, ∑ i, b i * P i k * U1 k := by
    refine sum_comm.trans (sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_)
    ring
  rw [e1, e2, e3, e4, hX, hY, hZ]
  ring

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
