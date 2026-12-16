/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# The algebraic step of the oblique half-space estimate

Krylov (GSM 96, proof of Lemma 9.3.4) recovers all second derivatives of `u` from the
tangential ones and the first derivatives of `v = D_ℓ u`. With `ℓ = e_k + m`, `m^k = 0`, and a
symmetric matrix `X = (u_{ij})`, put `V_i = ∑_j ℓ^j X_{ji} = X_{ki} + ∑_j m^j X_{ji}` (that is,
`V_i = D_i v`). Then for every matrix `a` (`oblique_step3_identity`):
`∑ a^{ij} X_{ij} = ∑ T^{ij} X_{ij} + a^{kk} (V_k − ∑_j m^j V_j)`, with
`T^{ij} = a^{ij} − [i = j = k] a^{kk} + a^{kk} m^i m^j` (`obliqueTanCoeff`).
If `a^{kj} = 0` for `j ≠ k`, then `T^{kj} = T^{jk} = 0` for all `j`
(`obliqueTanCoeff_row`, `obliqueTanCoeff_col`), so `∑ T^{ij} X_{ij}` involves only tangential
second derivatives: the equation on each slice `{x^k = s}` becomes a parabolic equation in the
`d − 1` tangential variables, with right-hand side `f − a^{kk}(V_k − ∑ m^j V_j)`. Conversely
(`oblique_X_row`, `oblique_X_kk`): `X_{kj} = V_j − ∑_i m^i X_{ij}` and
`X_{kk} = V_k − ∑_j m^j V_j + ∑_{i,j} m^i m^j X_{ij}`, where the last sum is tangential.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

variable {d : ℕ}

/-- `V_i = X_{ki} + ∑_j m^j X_{ji}` (`= D_i D_ℓ u` for `ℓ = e_k + m`). -/
def obliqueV (k : Fin d) (m : Fin d → ℂ) (X : Fin d → Fin d → ℂ) (i : Fin d) : ℂ :=
  X k i + ∑ j, m j * X j i

/-- The tangential coefficients `T^{ij} = a^{ij} − [i = j = k] a^{kk} + a^{kk} m^i m^j`. -/
def obliqueTanCoeff (k : Fin d) (a : Fin d → Fin d → ℂ) (m : Fin d → ℂ) (i j : Fin d) : ℂ :=
  (a i j - if i = k ∧ j = k then a k k else 0) + a k k * m i * m j

theorem obliqueTanCoeff_row {k : Fin d} {a : Fin d → Fin d → ℂ} {m : Fin d → ℂ}
    (hm : m k = 0) (ha : ∀ j, j ≠ k → a k j = 0) (j : Fin d) : obliqueTanCoeff k a m k j = 0 := by
  unfold obliqueTanCoeff
  by_cases hj : j = k
  · subst hj; simp [hm]
  · simp [hj, ha j hj, hm]

theorem obliqueTanCoeff_col {k : Fin d} {a : Fin d → Fin d → ℂ} {m : Fin d → ℂ}
    (hm : m k = 0) (ha : ∀ j, j ≠ k → a j k = 0) (j : Fin d) : obliqueTanCoeff k a m j k = 0 := by
  unfold obliqueTanCoeff
  by_cases hj : j = k
  · subst hj; simp [hm]
  · simp [hj, ha j hj, hm]

theorem sum_sum_ite_and (k : Fin d) (c : ℂ) (X : Fin d → Fin d → ℂ) :
    ∑ i, ∑ j, (if i = k ∧ j = k then c else 0) * X i j = c * X k k := by
  simp only [ite_and, ite_mul, zero_mul]
  simp

/-- **The algebraic identity of the oblique estimate** (`X` symmetric, `a` arbitrary). -/
theorem oblique_step3_identity (k : Fin d) (a : Fin d → Fin d → ℂ) (m : Fin d → ℂ)
    (X : Fin d → Fin d → ℂ) (hX : ∀ i j, X i j = X j i) :
    ∑ i, ∑ j, a i j * X i j =
      ∑ i, ∑ j, obliqueTanCoeff k a m i j * X i j +
        a k k * (obliqueV k m X k - ∑ j, m j * obliqueV k m X j) := by
  have e1 : ∑ i, ∑ j, obliqueTanCoeff k a m i j * X i j =
      ∑ i, ∑ j, a i j * X i j - a k k * X k k + a k k * ∑ i, ∑ j, m i * m j * X i j := by
    unfold obliqueTanCoeff
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_sum_ite_and, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∑ j, m j * obliqueV k m X j =
      ∑ j, m j * X k j + ∑ i, ∑ j, m i * m j * X i j := by
    unfold obliqueV
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have e3 : ∑ j, m j * X j k = ∑ j, m j * X k j :=
    Finset.sum_congr rfl fun j _ => by rw [hX j k]
  rw [e1, e2]
  unfold obliqueV
  rw [e3]
  ring

/-- `X_{kj} = V_j − ∑_i m^i X_{ij}`. -/
theorem oblique_X_row (k : Fin d) (m : Fin d → ℂ) (X : Fin d → Fin d → ℂ) (j : Fin d) :
    X k j = obliqueV k m X j - ∑ i, m i * X i j := by
  unfold obliqueV; ring

/-- `X_{kk} = V_k − ∑_j m^j V_j + ∑_{i,j} m^i m^j X_{ij}` (`X` symmetric). -/
theorem oblique_X_kk (k : Fin d) (m : Fin d → ℂ) (X : Fin d → Fin d → ℂ)
    (hX : ∀ i j, X i j = X j i) :
    X k k = obliqueV k m X k - ∑ j, m j * obliqueV k m X j +
      ∑ i, ∑ j, m i * m j * X i j := by
  have e2 : ∑ j, m j * obliqueV k m X j =
      ∑ j, m j * X k j + ∑ i, ∑ j, m i * m j * X i j := by
    unfold obliqueV
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have e3 : ∑ j, m j * X j k = ∑ j, m j * X k j :=
    Finset.sum_congr rfl fun j _ => by rw [hX j k]
  rw [e2]
  unfold obliqueV
  rw [e3]
  ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
