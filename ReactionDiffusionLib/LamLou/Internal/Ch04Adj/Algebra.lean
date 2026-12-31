/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.Algebra
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pointwise entropy identity for two adjoint solutions (algebra)

For the forward solution `φ` of (4.18) (flux `P_i = a^{ij}∂_jφ − b^iφ`) and two solutions `ψ`, `v`
of the adjoint equation (4.19) (fluxes `S_j = a^{ij}∂_iψ`, `V_j = a^{ij}∂_iv`), `w = v/ψ` and the
flux `F_j = φG(w)S_j + φG'(w)(V_j − wS_j) − ψG(w)P_j`:
`div F = −(∂_tφ ψG(w) + φ∂_tψ G(w) + φG'(w)(∂_tv − w∂_tψ)) + φψG''(w) a^{ij}∂_iw∂_jw`.
This is the identity of `Ch04Entropy.entropy_algebra` with the roles of the forward and the
adjoint equations exchanged (time reversal); the drift terms cancel, and the symmetry of `a` is not
used.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch04Adj.adj_entropy_algebra`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Adj

open Finset ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

variable {N : ℕ}

/-- **Pointwise entropy identity for two adjoint solutions (algebra).** -/
theorem adj_entropy_algebra (a : Fin N → Fin N → ℝ)
    (b ψv φv vv wv P V S dP dV dS dF : Fin N → ℝ)
    (ψ φ v w G0 G1 G2 ψt φt vt k : ℝ)
    (hw : w * ψ = v) (hwv : ∀ i, wv i * ψ = vv i - w * ψv i)
    (hP : ∀ i, P i = ∑ j, a i j * φv j - b i * φ)
    (hV : ∀ j, V j = ∑ i, a i j * vv i)
    (hS : ∀ j, S j = ∑ i, a i j * ψv i)
    (heqφ : φt - ∑ i, dP i = k * φ)
    (heqv : -vt - ∑ j, dV j - ∑ i, b i * vv i = k * v)
    (heqψ : -ψt - ∑ j, dS j - ∑ i, b i * ψv i = k * ψ)
    (hdF : ∀ j, dF j = G0 * (φv j * S j) + φ * G1 * (wv j * S j) + φ * G0 * dS j +
      G1 * (φv j * (V j - w * S j)) + φ * G2 * (wv j * (V j - w * S j)) +
      φ * G1 * dV j - φ * G1 * (wv j * S j) - φ * G1 * w * dS j -
      G0 * (ψv j * P j) - ψ * G1 * (wv j * P j) - ψ * G0 * dP j) :
    ∑ j, dF j = -(φt * ψ * G0 + φ * ψt * G0 + φ * G1 * (vt - w * ψt)) +
      φ * ψ * G2 * bil a wv wv := by
  have hsplit : ∑ j, dF j = G0 * ∑ j, φv j * S j + φ * G1 * ∑ j, wv j * S j +
      φ * G0 * ∑ j, dS j + G1 * ∑ j, φv j * (V j - w * S j) +
      φ * G2 * ∑ j, wv j * (V j - w * S j) + φ * G1 * ∑ j, dV j -
      φ * G1 * ∑ j, wv j * S j - φ * G1 * w * ∑ j, dS j - G0 * ∑ j, ψv j * P j -
      ψ * G1 * ∑ j, wv j * P j - ψ * G0 * ∑ j, dP j := by
    simp only [hdF, sum_add_distrib, sum_sub_distrib, mul_sum]
  have hVw : ∀ j, V j - w * S j = ψ * ∑ i, a i j * wv i := fun j => by
    rw [hV, hS, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by linear_combination (-a i j) * hwv i
  have h1 : ∑ j, φv j * S j = bil a ψv φv := by
    simp only [hS, bil, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 : ∑ j, wv j * S j = bil a ψv wv := by
    simp only [hS, bil, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h3 : ∑ j, φv j * (V j - w * S j) = ψ * bil a wv φv := by
    simp only [hVw, bil, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h4 : ∑ j, wv j * (V j - w * S j) = ψ * bil a wv wv := by
    simp only [hVw, bil, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h5 : ∑ j, ψv j * P j = bil a ψv φv - φ * ∑ i, b i * ψv i := by
    simp only [hP, bil, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    · exact sum_congr rfl fun i _ => by ring
  have h6 : ∑ j, wv j * P j = bil a wv φv - φ * ∑ i, b i * wv i := by
    simp only [hP, bil, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    · exact sum_congr rfl fun i _ => by ring
  have hb : ∑ i, b i * vv i = w * ∑ i, b i * ψv i + ψ * ∑ i, b i * wv i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by linear_combination (-b i) * hwv i
  rw [hsplit, h1, h2, h3, h4, h5, h6]
  linear_combination (φ * G1 * w - φ * G0) * heqψ - φ * G1 * heqv + ψ * G0 * heqφ -
    (φ * G1) * hb + (φ * G1 * k) * hw

end ReactionDiffusionLib.LamLou.Internal.Ch04Adj

end
