/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The operator in flattened coordinates (pointwise algebra)

Flattening layer of the bounded-domain assembly. Let `w = u ∘ Ψ`. At
a point, with `P i k = D_iΨ^k` and `Q i j k = D_jD_iΨ^k`, the chain rule reads
`D_i w = Σ_k P i k (D_k u)` and `D_jD_i w = Σ_{k,l} P i k P j l (D_lD_k u) + Σ_k Q i j k (D_k u)`.
If `R` is a left inverse of `P` (`R P = I`; in the application `R(y) = DΨ(y)⁻¹`), the
second-order operator of `u` is a second-order operator of `w`
(`inv_operator_eq`):
`Σ a^{kl} D_lD_k u + Σ b^k D_k u = Σ ã^{ij} D_jD_i w + Σ b̃^i D_i w`, with
`ã^{ij} = Σ_{m,n} a^{mn} R m i R n j` (`invA`) and
`b̃^i = Σ_k (b^k − Σ_{p,q} ã^{pq} Q p q k) R k i` (`invB`).

## References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 (the transformed operator under a change of variables).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open Finset

variable {d : ℕ}

/-- `ã^{ij} = Σ_{m,n} a^{mn} R m i R n j`. -/
def invA (a : Fin d → Fin d → ℂ) (R : Fin d → Fin d → ℝ) (i j : Fin d) : ℂ :=
  ∑ m, ∑ n, a m n * (R m i * R n j : ℝ)

/-- `b̃^i = Σ_k (b^k − Σ_{p,q} ã^{pq} Q p q k) R k i`. -/
def invB (a : Fin d → Fin d → ℂ) (b : Fin d → ℂ) (R : Fin d → Fin d → ℝ)
    (Q : Fin d → Fin d → Fin d → ℝ) (i : Fin d) : ℂ :=
  ∑ k, (b k - ∑ p, ∑ q, invA a R p q * (Q p q k : ℂ)) * (R k i : ℂ)

theorem sum3_comm {M : Type*} [AddCommMonoid M] (f : Fin d → Fin d → Fin d → M) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
  calc ∑ i, ∑ j, ∑ k, f i j k = ∑ i, ∑ k, ∑ j, f i j k := sum_congr rfl fun i _ => sum_comm
    _ = ∑ k, ∑ i, ∑ j, f i j k := sum_comm

theorem sum4_comm {M : Type*} [AddCommMonoid M] (f : Fin d → Fin d → Fin d → Fin d → M) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l :=
        sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := sum_congr rfl fun k _ => sum_comm

/-- `Σ_{i,j} ã^{ij} P i k P j l = a^{kl}` when `R P = I`. -/
theorem sum_invA_mul (a : Fin d → Fin d → ℂ) (P R : Fin d → Fin d → ℝ)
    (hRP : ∀ m k, ∑ i, (R m i : ℂ) * (P i k : ℂ) = if m = k then 1 else 0) (k l : Fin d) :
    ∑ i, ∑ j, invA a R i j * ((P i k : ℂ) * (P j l : ℂ)) = a k l := by
  have e : ∀ i j, invA a R i j * ((P i k : ℂ) * (P j l : ℂ)) =
      ∑ m, ∑ n, a m n * (((R m i : ℂ) * P i k) * ((R n j : ℂ) * P j l)) := fun i j => by
    simp only [invA, sum_mul]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    push_cast; ring
  simp only [e]
  rw [sum4_comm]
  have e2 : ∀ m n, ∑ i, ∑ j, a m n * (((R m i : ℂ) * P i k) * ((R n j : ℂ) * P j l)) =
      a m n * ((∑ i, (R m i : ℂ) * P i k) * (∑ j, (R n j : ℂ) * P j l)) := fun m n => by
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
  simp only [e2, hRP]
  simp

/-- `Σ_i b̃^i P i k = b^k − Σ_{p,q} ã^{pq} Q p q k` when `R P = I`. -/
theorem sum_invB_mul (a : Fin d → Fin d → ℂ) (b : Fin d → ℂ) (P R : Fin d → Fin d → ℝ)
    (Q : Fin d → Fin d → Fin d → ℝ)
    (hRP : ∀ m k, ∑ i, (R m i : ℂ) * (P i k : ℂ) = if m = k then 1 else 0) (k : Fin d) :
    ∑ i, invB a b R Q i * (P i k : ℂ) = b k - ∑ p, ∑ q, invA a R p q * (Q p q k : ℂ) := by
  simp only [invB, sum_mul]
  rw [sum_comm]
  have e : ∀ m, ∑ i, (b m - ∑ p, ∑ q, invA a R p q * (Q p q m : ℂ)) * (R m i : ℂ) *
      (P i k : ℂ) = (b m - ∑ p, ∑ q, invA a R p q * (Q p q m : ℂ)) *
        ∑ i, (R m i : ℂ) * (P i k : ℂ) := fun m => by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  simp only [e, hRP]
  simp

/-- **The operator in flattened coordinates.** If `R P = I`, then for the chain-rule
derivatives `W1 i = Σ_k U1 k P i k`, `W2 i j = Σ_{k,l} U2 k l P i k P j l + Σ_k U1 k Q i j k`:
`Σ a^{kl} U2 k l + Σ b^k U1 k = Σ ã^{ij} W2 i j + Σ b̃^i W1 i`. -/
theorem inv_operator_eq (a : Fin d → Fin d → ℂ) (b : Fin d → ℂ) (P R : Fin d → Fin d → ℝ)
    (Q : Fin d → Fin d → Fin d → ℝ)
    (hRP : ∀ m k, ∑ i, R m i * P i k = if m = k then 1 else 0)
    (U1 : Fin d → ℂ) (U2 : Fin d → Fin d → ℂ) :
    ∑ k, ∑ l, a k l * U2 k l + ∑ k, b k * U1 k =
      ∑ i, ∑ j, invA a R i j *
          ((∑ k, ∑ l, U2 k l * (P i k * P j l : ℝ)) + ∑ k, U1 k * (Q i j k : ℂ)) +
        ∑ i, invB a b R Q i * ∑ k, U1 k * (P i k : ℂ) := by
  have hRPc : ∀ m k, ∑ i, (R m i : ℂ) * (P i k : ℂ) = if m = k then 1 else 0 := fun m k => by
    have := congrArg (fun x : ℝ => (x : ℂ)) (hRP m k)
    push_cast at this
    rw [this]; split_ifs <;> simp
  -- the second-order part
  have T1 : ∑ i, ∑ j, invA a R i j * ∑ k, ∑ l, U2 k l * (P i k * P j l : ℝ) =
      ∑ k, ∑ l, a k l * U2 k l := by
    have e : ∀ i j, invA a R i j * ∑ k, ∑ l, U2 k l * (P i k * P j l : ℝ) =
        ∑ k, ∑ l, U2 k l * (invA a R i j * ((P i k : ℂ) * (P j l : ℂ))) := fun i j => by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      push_cast; ring
    simp only [e]
    rw [sum4_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [← sum_invA_mul a P R hRPc k l, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    ring
  -- the first-order parts
  set S : Fin d → ℂ := fun k => ∑ p, ∑ q, invA a R p q * (Q p q k : ℂ) with hS
  have T2 : ∑ i, ∑ j, invA a R i j * ∑ k, U1 k * (Q i j k : ℂ) = ∑ k, U1 k * S k := by
    have e : ∀ i j, invA a R i j * ∑ k, U1 k * (Q i j k : ℂ) =
        ∑ k, U1 k * (invA a R i j * (Q i j k : ℂ)) := fun i j => by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring
    simp only [e]
    rw [sum3_comm]
    refine sum_congr rfl fun k _ => ?_
    simp only [hS, mul_sum]
  have T3 : ∑ i, invB a b R Q i * ∑ k, U1 k * (P i k : ℂ) = ∑ k, U1 k * (b k - S k) := by
    have e : ∀ i, invB a b R Q i * ∑ k, U1 k * (P i k : ℂ) =
        ∑ k, U1 k * (invB a b R Q i * (P i k : ℂ)) := fun i => by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, sum_invB_mul a b P R Q hRPc k]
  have hsplit : (∑ i, ∑ j, invA a R i j *
      ((∑ k, ∑ l, U2 k l * (P i k * P j l : ℝ)) + ∑ k, U1 k * (Q i j k : ℂ))) =
      (∑ i, ∑ j, invA a R i j * ∑ k, ∑ l, U2 k l * (P i k * P j l : ℝ)) +
        ∑ i, ∑ j, invA a R i j * ∑ k, U1 k * (Q i j k : ℂ) := by
    simp only [mul_add, sum_add_distrib]
  rw [hsplit, T1, T2, T3, add_assoc]
  congr 1
  rw [← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
