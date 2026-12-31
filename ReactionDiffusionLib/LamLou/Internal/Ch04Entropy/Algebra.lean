/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The algebra of the generalized relative entropy identity

Pointwise identity behind Lam–Lou, Lemma 4.3.1 (4.32). At a point `x`, with `w = u/φ`,
`k = c + H`, fluxes `P_i = a^{ij}∂_jφ − b^iφ`, `U_i = a^{ij}∂_ju − b^iu`, `S_j = a^{ij}∂_iψ`, and
`F_i = ψG(w)P_i + ψG'(w)(U_i − wP_i) − φG(w)S_i`, the product rule gives `∂_iF_i`; summing and
using the three equations
`φ_t − Σ∂_iP_i = kφ`, `u_t − Σ∂_iU_i = ku`, `−ψ_t − Σ∂_jS_j − b^i∂_iψ = kψ`,
one gets `div F = ∂_t(ψφG(w)) + ψφG''(w) a^{ij}∂_iw∂_jw`. Symmetry of `a` is not used (the
adjoint flux `S_j` carries the transpose). All derivatives are abstract real numbers here.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.entropy_algebra`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

open Finset

variable {N : ℕ}

/-- The quadratic/bilinear form `Σ_i Σ_j a_{ij} x_i y_j`. -/
@[expose] noncomputable def bil (a : Fin N → Fin N → ℝ) (x y : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, a i j * x i * y j

/-- **Pointwise entropy identity (algebra).** -/
theorem entropy_algebra (a : Fin N → Fin N → ℝ)
    (b ψv φv uv wv P U S dP dU dS dF : Fin N → ℝ)
    (ψ φ u w G0 G1 G2 ψt φt ut k : ℝ)
    (hw : w * φ = u) (hwv : ∀ i, wv i * φ = uv i - w * φv i)
    (hP : ∀ i, P i = ∑ j, a i j * φv j - b i * φ)
    (hU : ∀ i, U i = ∑ j, a i j * uv j - b i * u)
    (hS : ∀ j, S j = ∑ i, a i j * ψv i)
    (heqφ : φt - ∑ i, dP i = k * φ) (hequ : ut - ∑ i, dU i = k * u)
    (heqψ : -ψt - ∑ j, dS j - ∑ i, b i * ψv i = k * ψ)
    (hdF : ∀ i, dF i = G0 * (ψv i * P i) + ψ * G1 * (wv i * P i) + ψ * G0 * dP i +
      G1 * (ψv i * (U i - w * P i)) + ψ * G2 * (wv i * (U i - w * P i)) +
      ψ * G1 * dU i - ψ * G1 * (wv i * P i) - ψ * G1 * w * dP i -
      G0 * (φv i * S i) - φ * G1 * (wv i * S i) - φ * G0 * dS i) :
    ∑ i, dF i = ψt * φ * G0 + ψ * φt * G0 + ψ * G1 * (ut - w * φt) +
      ψ * φ * G2 * bil a wv wv := by
  -- split the sum of `dF` into atomic sums
  have hsplit : ∑ i, dF i = G0 * ∑ i, ψv i * P i + ψ * G1 * ∑ i, wv i * P i +
      ψ * G0 * ∑ i, dP i + G1 * ∑ i, ψv i * (U i - w * P i) +
      ψ * G2 * ∑ i, wv i * (U i - w * P i) + ψ * G1 * ∑ i, dU i -
      ψ * G1 * ∑ i, wv i * P i - ψ * G1 * w * ∑ i, dP i - G0 * ∑ i, φv i * S i -
      φ * G1 * ∑ i, wv i * S i - φ * G0 * ∑ i, dS i := by
    simp only [hdF, sum_add_distrib, sum_sub_distrib, mul_sum]
  -- the flux identities
  have hUw : ∀ i, U i - w * P i = φ * ∑ j, a i j * wv j := fun i => by
    rw [hU, hP, mul_sum, mul_sub, mul_sum]
    have : ∀ j, a i j * uv j = w * (a i j * φv j) + φ * (a i j * wv j) := fun j => by
      linear_combination (-a i j) * hwv j
    rw [sum_congr rfl fun j _ => this j, sum_add_distrib]
    linear_combination (b i) * hw
  have h1 : ∑ i, ψv i * P i = bil a ψv φv - φ * ∑ i, b i * ψv i := by
    simp only [hP, bil, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    · exact sum_congr rfl fun i _ => by ring
  have h4 : ∑ i, ψv i * (U i - w * P i) = φ * bil a ψv wv := by
    simp only [hUw, bil, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h5 : ∑ i, wv i * (U i - w * P i) = φ * bil a wv wv := by
    simp only [hUw, bil, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h7 : ∑ j, φv j * S j = bil a ψv φv := by
    simp only [hS, bil, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h8 : ∑ j, wv j * S j = bil a ψv wv := by
    simp only [hS, bil, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hsplit, h1, h4, h5, h7, h8]
  linear_combination (-ψ * G0 + ψ * G1 * w) * heqφ - ψ * G1 * hequ + φ * G0 * heqψ +
    (ψ * G1 * k) * hw

end ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

end
