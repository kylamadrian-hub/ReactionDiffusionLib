module

public import PaperLib.LinearAlgebra.End.Projective

import PaperLib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Faddeev–Le Verrier Resolvent Operators, Jacobi's Derivative Formula, and Polynomial Inverses

For a square matrix `A : Matrix ι ι R` over a commutative ring `R`, or an endomorphism
`f : Module.End R M` of a finitely generated projective `R`-module `M`, this file develops the
Faddeev–Le Verrier / Fredholm resolvent operators, Jacobi's derivative formulas for `charpoly` and
`charpolyRev` / `projectiveCharpolyRev`, and the Cayley–Hamilton polynomial inverse and unit
subalgebra containment theorems:

1. **Faddeev–Le Verrier resolvent operators** (`Matrix.faddeevMatrix`, `LinearMap.faddeevEnd`):
   convolutions of `charpolyRev` / `projectiveCharpolyRev` coefficients with operator powers, Horner
   step recurrences, centralizer commutation, and transpose / ring-map / reindexing / base-change /
   matrix-representation functoriality.
2. **Adjugate expansions, boundary vanishing, and integral trace recurrences**:
   identification with the coefficients of `(1 - X • A.map C).adjugate` and `A.charmatrix.adjugate`,
   top-index identity `faddeevMatrix A m = (-1) ^ m • A.adjugate` (`m + 1 = Fintype.card ι`),
   vanishing above dimension / local rank, and integral trace recurrences over arbitrary `CommRing`.
3. **Jacobi's derivative formulas**:
   principal-submatrix sum and classical/reversed adjugate-trace derivative formulas, point
   evaluation, linear-coefficient identity, and basis-free / projective expansions.
4. **Cayley–Hamilton inverse polynomials and unit subalgebra containment**:
   explicit inverse polynomials `cayleyHamiltonInvPoly`, subalgebra containment `u⁻¹ ∈ R[u]` for
   matrix units and finite-projective module automorphisms, `u⁻¹`-invariance of `u`-stable
   submodules, and concrete `2 × 2` integral unimodular vs non-unimodular witnesses.

## Main declarations

* `Matrix.faddeevMatrix`, `Matrix.faddeevMatrix_def`, `Matrix.faddeevMatrix_zero`,
  `Matrix.faddeevMatrix_succ`, `Matrix.faddeevMatrix_succ_right`, `Matrix.commute_faddeevMatrix`,
  `Matrix.faddeevMatrix_transpose`, `Matrix.faddeevMatrix_map`, `Matrix.faddeevMatrix_reindex`
* `LinearMap.faddeevEnd`, `LinearMap.faddeevEnd_def`, `LinearMap.faddeevEnd_zero`,
  `LinearMap.faddeevEnd_succ`, `LinearMap.faddeevEnd_succ_right`, `LinearMap.commute_faddeevEnd`,
  `LinearMap.faddeevEnd_baseChange`, `LinearMap.toMatrix_faddeevEnd`
* `Matrix.coeff_matPolyEquiv_adjugate_one_sub_X_smul`, `Matrix.faddeevMatrix_eq_zero_of_card_le`,
  `Matrix.coeff_matPolyEquiv_adjugate_charmatrix`, `Matrix.faddeevMatrix_eq_sign_smul_adjugate`,
  `LinearMap.faddeevEnd_eq_zero_of_finrank_le`, `LinearMap.faddeevEnd_eq_zero_of_rankAtStalk_le`,
  `Matrix.mul_coeff_charpolyRev_succ_eq_neg_trace_mul_faddeevMatrix`,
  `LinearMap.mul_coeff_projectiveCharpolyRev_succ_eq_neg_projectiveTrace`
* `Matrix.derivative_charpoly_eq_trace_adjugate_charmatrix`,
  `Matrix.derivative_charpoly_eq_sum_erase`, `Matrix.eval_derivative_charpoly`,
  `Matrix.coeff_charpoly_one_of_card_eq_succ`,
  `Matrix.derivative_charpolyRev_eq_neg_trace_mul_adjugate`,
  `Matrix.derivative_charpolyRev_eq_neg_sum_trace_faddeevMatrix`,
  `LinearMap.derivative_projectiveCharpolyRev_eq_neg_sum_projectiveTrace`,
  `LinearMap.eval_derivative_charpoly`, `LinearMap.coeff_charpoly_one_of_finrank_eq_succ`
* `Matrix.cayleyHamiltonInvPoly`, `Matrix.aeval_cayleyHamiltonInvPoly_mul_self`,
  `Matrix.mul_aeval_cayleyHamiltonInvPoly`, `Matrix.aeval_cayleyHamiltonInvPoly_eq_smul_adjugate`,
  `Matrix.units_inv_mem_adjoin`, `LinearMap.cayleyHamiltonInvPoly`,
  `LinearMap.aeval_cayleyHamiltonInvPoly_mul_self`, `LinearMap.mul_aeval_cayleyHamiltonInvPoly`,
  `LinearMap.units_inv_mem_adjoin`, `LinearMap.mapsTo_units_inv_of_mapsTo`,
  `Matrix.unimodular_fin_two_int_witness`, `Matrix.non_unimodular_fin_two_int_witness`
-/

@[expose] public section

open Polynomial
open scoped TensorProduct

namespace Matrix

/-! ### Matrix Faddeev–Le Verrier operators and functoriality -/

section FaddeevMatrix

variable {ι κ R S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [CommRing R] [CommRing S]

/-- The `m`-th **Faddeev–Le Verrier matrix** `B_m(A) = ∑_{k=0}^m ([X^k] det(1 - X A)) • A^{m - k}`
of a square matrix `A : Matrix ι ι R` over a commutative ring `R`. -/
noncomputable def faddeevMatrix (A : Matrix ι ι R) (m : ℕ) : Matrix ι ι R :=
  ∑ k ∈ Finset.range (m + 1), A.charpolyRev.coeff k • A ^ (m - k)

/-- Definitional expansion of `Matrix.faddeevMatrix`. -/
theorem faddeevMatrix_def (A : Matrix ι ι R) (m : ℕ) :
    A.faddeevMatrix m = ∑ k ∈ Finset.range (m + 1), A.charpolyRev.coeff k • A ^ (m - k) :=
  rfl

/-- At `m = 0`, the Faddeev–Le Verrier matrix `B_0(A)` is the identity matrix `1`. -/
@[simp, grind =]
theorem faddeevMatrix_zero (A : Matrix ι ι R) : A.faddeevMatrix 0 = 1 := by
  simp [faddeevMatrix_def]

/-- **Faddeev–Le Verrier step recurrence** (left-multiplication form):
`B_{m + 1}(A) = A * B_m(A) + ([X^{m + 1}] det(1 - X A)) • 1`. -/
theorem faddeevMatrix_succ (A : Matrix ι ι R) (m : ℕ) :
    A.faddeevMatrix (m + 1) = A * A.faddeevMatrix m + A.charpolyRev.coeff (m + 1) • 1 := by
  rw [faddeevMatrix_def, faddeevMatrix_def, TauCeti.sum_range_succ_smul_pow_sub, add_comm]

/-- **Faddeev–Le Verrier step recurrence** (right-multiplication form):
`B_{m + 1}(A) = B_m(A) * A + ([X^{m + 1}] det(1 - X A)) • 1`. -/
theorem faddeevMatrix_succ_right (A : Matrix ι ι R) (m : ℕ) :
    A.faddeevMatrix (m + 1) = A.faddeevMatrix m * A + A.charpolyRev.coeff (m + 1) • 1 := by
  rw [faddeevMatrix_def, faddeevMatrix_def, TauCeti.sum_range_succ_smul_pow_sub', add_comm]

/-- Every matrix commuting with `A` commutes with `A.faddeevMatrix m`. -/
theorem commute_faddeevMatrix {A B : Matrix ι ι R} (h : Commute A B) (m : ℕ) :
    Commute (A.faddeevMatrix m) B := by
  rw [faddeevMatrix_def]; exact Commute.sum_left _ _ _ fun k _ ↦ (h.pow_left (m - k)).smul_left _

/-- In particular, `A` commutes with `A.faddeevMatrix m`. -/
theorem commute_self_faddeevMatrix (A : Matrix ι ι R) (m : ℕ) :
    Commute A (A.faddeevMatrix m) :=
  (commute_faddeevMatrix (Commute.refl A) m).symm

/-- `Matrix.faddeevMatrix` commutes with matrix transposition. -/
@[simp, grind =]
theorem faddeevMatrix_transpose (A : Matrix ι ι R) (m : ℕ) :
    Aᵀ.faddeevMatrix m = (A.faddeevMatrix m)ᵀ := by
  rw [faddeevMatrix_def, faddeevMatrix_def, charpolyRev_transpose, transpose_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [transpose_smul, transpose_pow]

/-- `Matrix.faddeevMatrix` commutes with ring homomorphisms applied entrywise. -/
theorem faddeevMatrix_map (A : Matrix ι ι R) (φ : R →+* S) (m : ℕ) :
    (A.map φ).faddeevMatrix m = (A.faddeevMatrix m).map φ := by
  rw [faddeevMatrix_def, faddeevMatrix_def, charpolyRev_map]
  have hsum : ∀ n : ℕ, ∀ g : ℕ → Matrix ι ι R,
      (∑ k ∈ Finset.range n, g k).map φ = ∑ k ∈ Finset.range n, (g k).map φ := by
    intro n g; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Matrix.map_add _ φ.map_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext i j; simp [← Matrix.map_pow]

/-- `Matrix.faddeevMatrix` commutes with simultaneous row and column reindexing. -/
theorem faddeevMatrix_reindex (e : ι ≃ κ) (A : Matrix ι ι R) (m : ℕ) :
    (reindex e e A).faddeevMatrix m = reindex e e (A.faddeevMatrix m) := by
  change (reindexAlgEquiv R R e A).faddeevMatrix m = reindexAlgEquiv R R e (A.faddeevMatrix m)
  rw [faddeevMatrix_def, faddeevMatrix_def, map_sum]
  have hcp : (reindexAlgEquiv R R e A).charpolyRev = A.charpolyRev := charpolyRev_reindex e A
  rw [hcp]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_pow]

/-- `Matrix.faddeevMatrix` commutes with simultaneous row and column equivalence submatrices. -/
@[simp, grind =]
theorem faddeevMatrix_submatrix_equiv_self (e : κ ≃ ι) (A : Matrix ι ι R) (m : ℕ) :
    (A.submatrix e e).faddeevMatrix m = (A.faddeevMatrix m).submatrix e e :=
  faddeevMatrix_reindex e.symm A m

/-! ### Fredholm and classical adjugate coefficients, vanishing, and trace recurrence -/

private lemma natDegree_adjugate_X_smul_add_map_C_lt [Nonempty ι] (B D : Matrix ι ι R) (i j : ι) :
    (((X : R[X]) • B.map C + D.map C).adjugate i j).natDegree < Fintype.card ι := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e : Fin (d + 1) ≃ ι := (Fintype.equivFinOfCardEq hd).symm
  let M : Matrix ι ι R[X] := (X : R[X]) • B.map C + D.map C
  have hsub : M.adjugate i j = (M.submatrix e e).adjugate (e.symm i) (e.symm j) := by
    rw [adjugate_submatrix_equiv_self, submatrix_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  change (M.adjugate i j).natDegree < Fintype.card ι
  rw [hsub, adjugate_fin_succ_eq_det_submatrix, hd]
  set u := e.symm j
  set v := e.symm i
  have hmat : (M.submatrix e e).submatrix u.succAbove v.succAbove =
      (X : R[X]) • (B.submatrix (e ∘ u.succAbove) (e ∘ v.succAbove)).map C +
        (D.submatrix (e ∘ u.succAbove) (e ∘ v.succAbove)).map C := by
    ext a b : 1; simp [M]
  have hsign : (-1 : R[X]) ^ ((u : ℕ) + v) = C ((-1 : R) ^ ((u : ℕ) + v)) := by simp
  rw [hmat, hsign]
  have hdeg := Polynomial.natDegree_det_X_add_C_le
    (B.submatrix (e ∘ u.succAbove) (e ∘ v.succAbove))
    (D.submatrix (e ∘ u.succAbove) (e ∘ v.succAbove))
  rw [Fintype.card_fin] at hdeg
  exact (natDegree_C_mul_le _ _).trans_lt (Nat.lt_succ_of_le hdeg)

/-- Entrywise Fredholm adjugate expansion: the degree-`m` coefficient of `(adj(1 - X A))_{i, j}`
equals `(A.faddeevMatrix m) i j`. -/
@[simp, grind =]
theorem coeff_adjugate_one_sub_X_smul_eq_faddeevMatrix (A : Matrix ι ι R) (m : ℕ) (i j : ι) :
    ((1 - (X : R[X]) • A.map C).adjugate i j).coeff m = A.faddeevMatrix m i j :=
  A.coeff_adjugate_one_sub_X_smul_apply m i j

/-- Matrix-polynomial Fredholm adjugate expansion: under `matPolyEquiv`, the `m`-th matrix
coefficient of `(1 - X • A.map C).adjugate` is `A.faddeevMatrix m`. -/
theorem coeff_matPolyEquiv_adjugate_one_sub_X_smul (A : Matrix ι ι R) (m : ℕ) :
    (matPolyEquiv (1 - (X : R[X]) • A.map C).adjugate).coeff m = A.faddeevMatrix m := by
  ext i j; rw [matPolyEquiv_coeff_apply, coeff_adjugate_one_sub_X_smul_eq_faddeevMatrix]

/-- **Cayley–Hamilton boundary vanishing**: for `Fintype.card ι ≤ m`, `A.faddeevMatrix m = 0`. -/
theorem faddeevMatrix_eq_zero_of_card_le (A : Matrix ι ι R) {m : ℕ} (hm : Fintype.card ι ≤ m) :
    A.faddeevMatrix m = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Subsingleton.elim _ _
  ext i j
  rw [Matrix.zero_apply, ← coeff_adjugate_one_sub_X_smul_eq_faddeevMatrix]
  have h1 : (1 - (X : R[X]) • A.map C : Matrix ι ι R[X]) =
      (X : R[X]) • (-A).map C + (1 : Matrix ι ι R).map C := by
    ext a b : 1
    by_cases hab : a = b <;> simp [hab, sub_eq_add_neg, add_comm]
  rw [h1]
  exact coeff_eq_zero_of_natDegree_lt
    ((natDegree_adjugate_X_smul_add_map_C_lt (-A) 1 i j).trans_le hm)

/-- Above index `Fintype.card ι - 1`, all matrix coefficients of `A.charmatrix.adjugate` vanish. -/
theorem coeff_matPolyEquiv_adjugate_charmatrix_eq_zero (A : Matrix ι ι R) {m : ℕ}
    (hm : Fintype.card ι ≤ m) :
    (matPolyEquiv A.charmatrix.adjugate).coeff m = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Subsingleton.elim _ _
  ext i j
  rw [matPolyEquiv_coeff_apply, Matrix.zero_apply]
  have hcm : A.charmatrix = (X : R[X]) • (1 : Matrix ι ι R).map C + (-A).map C := by
    ext a b : 1
    by_cases hab : a = b <;> simp [charmatrix, hab, sub_eq_add_neg]
  rw [hcm]
  exact coeff_eq_zero_of_natDegree_lt
    ((natDegree_adjugate_X_smul_add_map_C_lt 1 (-A) i j).trans_le hm)

/-- **Classical resolvent adjugate expansion**: for `k < Fintype.card ι`, the matrix coefficient of
`X ^ (Fintype.card ι - 1 - k)` in `A.charmatrix.adjugate` equals `A.faddeevMatrix k`. -/
theorem coeff_matPolyEquiv_adjugate_charmatrix (A : Matrix ι ι R) {k : ℕ}
    (hk : k < Fintype.card ι) :
    (matPolyEquiv A.charmatrix.adjugate).coeff (Fintype.card ι - 1 - k) = A.faddeevMatrix k := by
  have hQ : (X - Polynomial.C A) * matPolyEquiv A.charmatrix.adjugate =
      A.charpoly.map (algebraMap R (Matrix ι ι R)) := by
    have h := congrArg matPolyEquiv (mul_adjugate A.charmatrix)
    rwa [map_mul, matPolyEquiv_charmatrix, matPolyEquiv_smul_one, ← charpoly] at h
  induction k with
  | zero =>
    have hc := congrArg (fun p ↦ p.coeff (Fintype.card ι)) hQ
    have hsub1 : Fintype.card ι - 1 + 1 = Fintype.card ι := by omega
    rw [← hsub1] at hc
    simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_map,
      Algebra.algebraMap_eq_smul_one] at hc
    rw [hsub1, coeff_matPolyEquiv_adjugate_charmatrix_eq_zero A le_rfl, mul_zero, sub_zero] at hc
    nontriviality R
    have hmonic : A.charpoly.coeff (Fintype.card ι) = 1 := by
      rw [← charpoly_natDegree_eq_dim A]; exact A.charpoly_monic.leadingCoeff
    rw [hmonic, one_smul] at hc
    simpa using hc
  | succ m ih =>
    have hm : m < Fintype.card ι := by omega
    have hc := congrArg (fun p ↦ p.coeff (Fintype.card ι - 1 - m)) hQ
    have hidx : Fintype.card ι - 1 - (m + 1) + 1 = Fintype.card ι - 1 - m := by omega
    rw [← hidx] at hc
    simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_map,
      Algebra.algebraMap_eq_smul_one] at hc
    rw [hidx, ih hm, sub_eq_iff_eq_add] at hc
    have hrev : A.charpoly.coeff (Fintype.card ι - 1 - m) = A.charpolyRev.coeff (m + 1) := by
      rw [charpolyRev_eq_reflect, coeff_reflect, revAt_le (by omega)]
      congr 1; omega
    rw [hc, hrev, faddeevMatrix_succ, add_comm]

/-- Entrywise classical adjugate coefficient identity: for `k < Fintype.card ι`, the `X ^ k`
coefficient of `(A.charmatrix.adjugate) i j` equals `A.faddeevMatrix (Fintype.card ι - 1 - k) i j`.
-/
theorem coeff_adjugate_charmatrix_apply (A : Matrix ι ι R) {k : ℕ} (hk : k < Fintype.card ι)
    (i j : ι) :
    (A.charmatrix.adjugate i j).coeff k = A.faddeevMatrix (Fintype.card ι - 1 - k) i j := by
  have hk' : Fintype.card ι - 1 - k < Fintype.card ι := by omega
  have hsub : Fintype.card ι - 1 - (Fintype.card ι - 1 - k) = k := by omega
  have h := congrArg (fun M ↦ M i j) (A.coeff_matPolyEquiv_adjugate_charmatrix hk')
  rwa [hsub, matPolyEquiv_coeff_apply] at h

/-- **Top Faddeev–Le Verrier operator and the classical adjugate**: when `m + 1 = Fintype.card ι`,
`A.faddeevMatrix m = (-1) ^ m • A.adjugate`. -/
theorem faddeevMatrix_eq_sign_smul_adjugate (A : Matrix ι ι R) {m : ℕ}
    (hm : m + 1 = Fintype.card ι) :
    A.faddeevMatrix m = (-1 : R) ^ m • A.adjugate := by
  have hk : m < Fintype.card ι := by omega
  have hsub : Fintype.card ι - 1 - m = 0 := by omega
  rw [← A.coeff_matPolyEquiv_adjugate_charmatrix hk, hsub]
  ext i j
  rw [matPolyEquiv_coeff_apply, coeff_zero_eq_eval_zero]
  have heval : (evalRingHom (0 : R)).mapMatrix A.charmatrix.adjugate =
      ((evalRingHom (0 : R)).mapMatrix A.charmatrix).adjugate :=
    RingHom.map_adjugate (evalRingHom 0) A.charmatrix
  have hval : (A.charmatrix.adjugate i j).eval 0 =
      (A.charmatrix.map (eval 0)).adjugate i j := by
    simpa [RingHom.mapMatrix_apply, map_apply, coe_evalRingHom] using
      congrArg (fun M ↦ M i j) heval
  have hcm0 : A.charmatrix.map (eval 0) = (-1 : R) • A := by
    ext a b; by_cases hab : a = b <;> simp [charmatrix, hab]
  rw [hval, hcm0, adjugate_smul, ← hm, Nat.add_sub_cancel]

/-- **Integral Faddeev–Le Verrier trace recurrence** over any commutative ring `R`:
`((m + 1 : ℕ) : R) * A.charpolyRev.coeff (m + 1) = -(A * A.faddeevMatrix m).trace`. -/
theorem mul_coeff_charpolyRev_succ_eq_neg_trace_mul_faddeevMatrix (A : Matrix ι ι R) (m : ℕ) :
    ((m + 1 : ℕ) : R) * A.charpolyRev.coeff (m + 1) = -(A * A.faddeevMatrix m).trace := by
  rw [A.mul_coeff_charpolyRev_eq_neg_sum (m + 1), faddeevMatrix_def, Finset.mul_sum, trace_sum]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < m + 1 := Finset.mem_range.mp hj
  have hsub1 : m + 1 - 1 - j = m - j := by omega
  have hsub2 : m + 1 - (m - j + 1) = j := by omega
  rw [hsub1, hsub2, Matrix.mul_smul, trace_smul, smul_eq_mul, ← pow_succ']

/-- Characteristic-polynomial form of the Faddeev–Le Verrier trace recurrence: for
`m + 1 ≤ Fintype.card ι`,
`((m + 1 : ℕ) : R) * A.charpoly.coeff (Fintype.card ι - (m + 1)) =
  -(A * A.faddeevMatrix m).trace`. -/
theorem mul_coeff_charpoly_sub_succ_eq_neg_trace_mul_faddeevMatrix (A : Matrix ι ι R) {m : ℕ}
    (hm : m + 1 ≤ Fintype.card ι) :
    ((m + 1 : ℕ) : R) * A.charpoly.coeff (Fintype.card ι - (m + 1)) =
      -(A * A.faddeevMatrix m).trace := by
  have hrev : A.charpoly.coeff (Fintype.card ι - (m + 1)) = A.charpolyRev.coeff (m + 1) := by
    rw [charpolyRev_eq_reflect, coeff_reflect, revAt_le hm]
  rw [hrev, mul_coeff_charpolyRev_succ_eq_neg_trace_mul_faddeevMatrix]

end FaddeevMatrix

end Matrix

namespace LinearMap

/-! ### Projective-module Faddeev–Le Verrier operators and trace recurrence -/

section FaddeevEnd

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- The `m`-th **Faddeev–Le Verrier endomorphism**
`B_m(f) = ∑_{k=0}^m ([X^k] f.projectiveCharpolyRev) • f^{m - k}` of an endomorphism `f` of a
finitely generated projective `R`-module `M`. -/
noncomputable def faddeevEnd (f : Module.End R M) (m : ℕ) : Module.End R M :=
  ∑ k ∈ Finset.range (m + 1), f.projectiveCharpolyRev.coeff k • f ^ (m - k)

/-- Definitional expansion of `LinearMap.faddeevEnd`. -/
theorem faddeevEnd_def (f : Module.End R M) (m : ℕ) :
    f.faddeevEnd m = ∑ k ∈ Finset.range (m + 1), f.projectiveCharpolyRev.coeff k • f ^ (m - k) :=
  rfl

/-- At `m = 0`, `f.faddeevEnd 0 = 1` (`LinearMap.id`). -/
@[simp, grind =]
theorem faddeevEnd_zero (f : Module.End R M) : f.faddeevEnd 0 = 1 := by
  simp [faddeevEnd_def]

/-- **Projective Faddeev–Le Verrier step recurrence** (left-multiplication form):
`f.faddeevEnd (m + 1) = f * f.faddeevEnd m + (f.projectiveCharpolyRev.coeff (m + 1)) • 1`. -/
theorem faddeevEnd_succ (f : Module.End R M) (m : ℕ) :
    f.faddeevEnd (m + 1) =
      f * f.faddeevEnd m + f.projectiveCharpolyRev.coeff (m + 1) • 1 := by
  rw [faddeevEnd_def, faddeevEnd_def, TauCeti.sum_range_succ_smul_pow_sub, add_comm]

/-- **Projective Faddeev–Le Verrier step recurrence** (right-multiplication form):
`f.faddeevEnd (m + 1) = f.faddeevEnd m * f + (f.projectiveCharpolyRev.coeff (m + 1)) • 1`. -/
theorem faddeevEnd_succ_right (f : Module.End R M) (m : ℕ) :
    f.faddeevEnd (m + 1) =
      f.faddeevEnd m * f + f.projectiveCharpolyRev.coeff (m + 1) • 1 := by
  rw [faddeevEnd_def, faddeevEnd_def, TauCeti.sum_range_succ_smul_pow_sub', add_comm]

/-- Every endomorphism commuting with `f` commutes with `f.faddeevEnd m`. -/
theorem commute_faddeevEnd {f g : Module.End R M} (h : Commute f g) (m : ℕ) :
    Commute (f.faddeevEnd m) g := by
  rw [faddeevEnd_def]; exact Commute.sum_left _ _ _ fun k _ ↦ (h.pow_left (m - k)).smul_left _

/-- In particular, `f` commutes with `f.faddeevEnd m`. -/
theorem commute_self_faddeevEnd (f : Module.End R M) (m : ℕ) :
    Commute f (f.faddeevEnd m) :=
  (commute_faddeevEnd (Commute.refl f) m).symm

/-- `LinearMap.faddeevEnd` commutes with arbitrary commutative base change `R → S`. -/
@[simp, grind =]
theorem faddeevEnd_baseChange (S : Type*) [CommRing S] [Algebra R S]
    (f : Module.End R M) (m : ℕ) :
    (f.baseChange S).faddeevEnd m = (f.faddeevEnd m).baseChange S := by
  have hsum : ∀ n : ℕ, ∀ g : ℕ → Module.End R M,
      (∑ k ∈ Finset.range n, g k).baseChange S = ∑ k ∈ Finset.range n, (g k).baseChange S := by
    intro n g; induction n with
    | zero => simp [baseChange_zero]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, baseChange_add, ih]
  rw [faddeevEnd_def, faddeevEnd_def, projectiveCharpolyRev_baseChange, hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_map, baseChange_smul, baseChange_pow, algebraMap_smul]

/-- In any finite basis `b` of `M`, the matrix of `f.faddeevEnd m` equals
`(toMatrix b b f).faddeevMatrix m`. -/
@[simp, grind =]
theorem toMatrix_faddeevEnd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (f : Module.End R M) (m : ℕ) :
    toMatrix b b (f.faddeevEnd m) = (toMatrix b b f).faddeevMatrix m := by
  have : Module.Free R M := .of_basis b
  rw [faddeevEnd_def, Matrix.faddeevMatrix_def, projectiveCharpolyRev_eq_charpolyRev b, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, toMatrix_pow]

end FaddeevEnd

section FaddeevEndFree

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Free R M]

/-- On a finite free `R`-module `M`, `f.faddeevEnd m = 0` whenever `Module.finrank R M ≤ m`. -/
theorem faddeevEnd_eq_zero_of_finrank_le (f : Module.End R M) {m : ℕ}
    (hm : Module.finrank R M ≤ m) :
    f.faddeevEnd m = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton M := Module.subsingleton R M
    exact Subsingleton.elim _ _
  classical
  let b := Module.Free.chooseBasis R M
  apply (toMatrix b b).injective
  rw [map_zero, toMatrix_faddeevEnd]
  exact Matrix.faddeevMatrix_eq_zero_of_card_le _
    (by rwa [← Module.finrank_eq_card_chooseBasisIndex])

end FaddeevEndFree

section FaddeevEndProjectiveTrace

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- On a finitely generated projective `R`-module `M`, if `m` bounds the local ranks
`Module.rankAtStalk M p` across all `p : PrimeSpectrum R`, then `f.faddeevEnd m = 0`. -/
theorem faddeevEnd_eq_zero_of_rankAtStalk_le (f : Module.End R M) {m : ℕ}
    (hm : ∀ p, Module.rankAtStalk (R := R) M p ≤ m) :
    f.faddeevEnd m = 0 := by
  refine LinearMap.ext fun x ↦ ?_; rw [LinearMap.zero_apply]
  refine Module.eq_zero_of_localization_maximal
    (fun P _ ↦ Localization.AtPrime P ⊗[R] M)
    (fun P _ ↦ TensorProduct.mk R (Localization.AtPrime P) M 1) (f.faddeevEnd m x) fun J hJ ↦ ?_
  let A := Localization.AtPrime J
  have : Module.Free A (A ⊗[R] M) := Module.free_of_flat_of_isLocalRing
  have hr : Module.finrank A (A ⊗[R] M) ≤ m := by
    simpa [Module.rankAtStalk_eq_finrank_tensorProduct] using hm ⟨J, hJ.isPrime⟩
  have h0 : (f.baseChange A).faddeevEnd m = 0 :=
    faddeevEnd_eq_zero_of_finrank_le (f.baseChange A) hr
  rw [faddeevEnd_baseChange] at h0
  simpa using congr($(h0) (1 ⊗ₜ[R] x))

/-- **Projective Faddeev–Le Verrier trace recurrence**: for any endomorphism `f` of a finitely
generated projective `R`-module `M` over any commutative ring `R`,
`((m + 1 : ℕ) : R) * (f.projectiveCharpolyRev).coeff (m + 1) =
  -projectiveTrace R M (f * f.faddeevEnd m)`. -/
theorem mul_coeff_projectiveCharpolyRev_succ_eq_neg_projectiveTrace (f : Module.End R M)
    (m : ℕ) :
    ((m + 1 : ℕ) : R) * (f.projectiveCharpolyRev).coeff (m + 1) =
      -projectiveTrace R M (f * f.faddeevEnd m) := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have hx (y : M) : π (σ y) = y := congr($h y)
  let b := Pi.basisFun R (Fin n)
  let g : Module.End R (Fin n → R) := σ ∘ₗ f ∘ₗ π
  have hpow : ∀ r : ℕ, g ^ (r + 1) = σ ∘ₗ (f ^ (r + 1)) ∘ₗ π := by
    intro r; induction r with
    | zero => simp [g]
    | succ r ih =>
      rw [pow_succ g (r + 1), ih, pow_succ f (r + 1)]
      ext v; simp [g, hx]
  have htr_pow : ∀ r : ℕ, projectiveTrace R M (f ^ (r + 1)) =
      ((toMatrix b b g) ^ (r + 1)).trace := by
    intro r; rw [toMatrix_pow b g (r + 1), ← trace_eq_matrix_trace R b, ← projectiveTrace_eq_trace,
      hpow r, projectiveTrace_comp_of_comp_eq_id h]
  have hpoly : f.projectiveCharpolyRev = (toMatrix b b g).charpolyRev :=
    projectiveCharpolyRev_eq_charpolyRev_toMatrix b π σ h f
  rw [hpoly, (toMatrix b b g).mul_coeff_charpolyRev_succ_eq_neg_trace_mul_faddeevMatrix m]
  congr 1
  rw [faddeevEnd_def, Matrix.faddeevMatrix_def, hpoly, Finset.mul_sum, Finset.mul_sum, map_sum,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : f * f ^ (m - k) = f ^ (m - k + 1) := (pow_succ' f (m - k)).symm
  have hmulM : toMatrix b b g * toMatrix b b g ^ (m - k) = toMatrix b b g ^ (m - k + 1) :=
    (pow_succ' (toMatrix b b g) (m - k)).symm
  rw [mul_smul_comm _ f, Matrix.mul_smul, map_smul, Matrix.trace_smul, hmul, hmulM,
    smul_eq_mul, smul_eq_mul, htr_pow]

end FaddeevEndProjectiveTrace

end LinearMap

namespace Matrix

/-! ### Jacobi's derivative formulas for characteristic and reversed characteristic polynomials -/

section JacobiDerivative

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **Jacobi's derivative formula** (classical adjugate trace form): over any commutative ring `R`,
`A.charpoly.derivative = A.charmatrix.adjugate.trace`. -/
theorem derivative_charpoly_eq_trace_adjugate_charmatrix (A : Matrix ι ι R) :
    A.charpoly.derivative = A.charmatrix.adjugate.trace := by
  ext m
  rw [coeff_derivative, Matrix.trace, finsetSum_coeff]
  rcases le_or_gt (Fintype.card ι) m with hm | hm
  · nontriviality R
    have h1 : A.charpoly.coeff (m + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree_eq_dim]; omega)
    rw [h1, zero_mul]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [diag_apply, ← matPolyEquiv_coeff_apply,
      coeff_matPolyEquiv_adjugate_charmatrix_eq_zero A hm, Matrix.zero_apply]
  · set k := Fintype.card ι - 1 - m
    have hk_lt : k < Fintype.card ι := by omega
    have hm_eq : m = Fintype.card ι - 1 - k := by omega
    have hcoeff_adj : ∑ i : ι, (A.charmatrix.adjugate.diag i).coeff m =
        (A.faddeevMatrix k).trace := by
      rw [hm_eq, ← A.coeff_matPolyEquiv_adjugate_charmatrix hk_lt, Matrix.trace]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [diag_apply, diag_apply, matPolyEquiv_coeff_apply]
    rw [hcoeff_adj]
    have htr : (A.faddeevMatrix k).trace =
        A.charpolyRev.coeff k * (Fintype.card ι : R) +
          ∑ j ∈ Finset.range k, A.charpolyRev.coeff j * (A ^ (k - j)).trace := by
      rw [faddeevMatrix_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, trace_add, trace_smul,
        trace_one, smul_eq_mul, add_comm, trace_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [trace_smul, smul_eq_mul]
    have hnewton := A.mul_coeff_charpolyRev_eq_neg_sum k
    have hsum_newton :
        ∑ j ∈ Finset.range k, A.charpolyRev.coeff j * (A ^ (k - j)).trace =
          -((k : R) * A.charpolyRev.coeff k) := by
      rw [hnewton, neg_neg, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have h1 : k - 1 - j = k - (j + 1) := by omega
      have h2 : k - (k - (j + 1)) = j + 1 := by omega
      rw [h1, h2]
    have hrev : A.charpolyRev.coeff k = A.charpoly.coeff (m + 1) := by
      rw [charpolyRev_eq_reflect, coeff_reflect, revAt_le (by omega)]
      congr 1; omega
    have hcard_sub : (Fintype.card ι : R) - (k : R) = (m : R) + 1 := by
      have hsum_nat : m + 1 + k = Fintype.card ι := by omega
      rw [← hsum_nat]; push_cast; ring
    rw [htr, hsum_newton, hrev]
    linear_combination A.charpoly.coeff (m + 1) * hcard_sub.symm

/-- **Jacobi's derivative formula** (principal-submatrix sum form): over any commutative ring `R`,
`A.charpoly.derivative` equals the sum over `i : ι` of the characteristic polynomials of the
codimension-one principal submatrices obtained by deleting row and column `i`. -/
theorem derivative_charpoly_eq_sum_erase (A : Matrix ι ι R) :
    A.charpoly.derivative =
      ∑ i : ι, (A.submatrix (Subtype.val : Finset.univ.erase i → ι) Subtype.val).charpoly := by
  rw [derivative_charpoly_eq_trace_adjugate_charmatrix,
    A.charmatrix.trace_adjugate_eq_sum_principalMinor_erase]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [principalMinor_def, charpoly]
  congr 1
  ext a b : 1
  by_cases hab : a = b
  · subst hab; simp [charmatrix]
  · have hval : (a : ι) ≠ (b : ι) := Subtype.coe_ne_coe.mpr hab
    simp [charmatrix, hab, hval]

/-- Evaluating `A.charpoly.derivative` at `μ : R` gives the trace of the adjugate of
`algebraMap R (Matrix ι ι R) μ - A`. -/
theorem eval_derivative_charpoly (A : Matrix ι ι R) (μ : R) :
    A.charpoly.derivative.eval μ = (algebraMap R (Matrix ι ι R) μ - A).adjugate.trace := by
  rw [derivative_charpoly_eq_trace_adjugate_charmatrix, Matrix.trace, eval_finsetSum]
  have heval : (evalRingHom μ).mapMatrix A.charmatrix.adjugate =
      ((evalRingHom μ).mapMatrix A.charmatrix).adjugate :=
    RingHom.map_adjugate (evalRingHom μ) A.charmatrix
  have hcm : (evalRingHom μ).mapMatrix A.charmatrix = algebraMap R (Matrix ι ι R) μ - A := by
    ext i j
    by_cases hij : i = j <;> simp [charmatrix, hij, Algebra.algebraMap_eq_smul_one]
  rw [hcm] at heval
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [diag_apply] using congrArg (fun M ↦ M i i) heval

/-- Linear coefficient of `A.charpoly`: when `m + 1 = Fintype.card ι`,
`A.charpoly.coeff 1 = (-1) ^ m * A.adjugate.trace`. -/
theorem coeff_charpoly_one_of_card_eq_succ (A : Matrix ι ι R) {m : ℕ}
    (hm : m + 1 = Fintype.card ι) :
    A.charpoly.coeff 1 = (-1 : R) ^ m * A.adjugate.trace := by
  have hd0 : A.charpoly.derivative.eval 0 = A.charpoly.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one]
  rw [← hd0, eval_derivative_charpoly, map_zero, zero_sub]
  have hneg : (-A : Matrix ι ι R) = (-1 : R) • A := by simp
  rw [hneg, adjugate_smul, ← hm, Nat.add_sub_cancel, trace_smul, smul_eq_mul]

/-- **Jacobi's derivative formula for the reversed characteristic polynomial**:
`A.charpolyRev.derivative = -(A.map C * (1 - (X : R[X]) • A.map C).adjugate).trace`. -/
theorem derivative_charpolyRev_eq_neg_trace_mul_adjugate (A : Matrix ι ι R) :
    A.charpolyRev.derivative = -(A.map C * (1 - (X : R[X]) • A.map C).adjugate).trace := by
  ext m
  rw [coeff_derivative, coeff_neg, mul_comm (A.charpolyRev.coeff _),
    ← Nat.cast_add_one, mul_coeff_charpolyRev_succ_eq_neg_trace_mul_faddeevMatrix]
  congr 1
  rw [Matrix.trace, Matrix.trace, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, diag_apply, Matrix.mul_apply, Matrix.mul_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_apply, coeff_C_mul, coeff_adjugate_one_sub_X_smul_eq_faddeevMatrix]

/-- Expansion of `A.charpolyRev.derivative` in terms of traces of `A * A.faddeevMatrix m`. -/
theorem derivative_charpolyRev_eq_neg_sum_trace_faddeevMatrix (A : Matrix ι ι R) :
    A.charpolyRev.derivative =
      -∑ m ∈ Finset.range (Fintype.card ι), C (A * A.faddeevMatrix m).trace * X ^ m := by
  ext m
  rw [coeff_derivative, coeff_neg, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rcases lt_or_ge m (Fintype.card ι) with hm | hm
  · rw [Finset.sum_eq_single m
      (fun k _ hkm ↦ by rw [ite_eq_right hkm.symm, mul_zero])
      (fun hm' ↦ False.elim (hm' (Finset.mem_range.mpr hm))),
      ite_eq_left rfl, mul_one, mul_comm (A.charpolyRev.coeff _), ← Nat.cast_add_one,
      mul_coeff_charpolyRev_succ_eq_neg_trace_mul_faddeevMatrix]
  · rw [Finset.sum_eq_zero fun k hk ↦ by
      have hne : m ≠ k := by have := Finset.mem_range.mp hk; omega
      rw [ite_eq_right hne, mul_zero], neg_zero]
    rw [A.coeff_charpolyRev_eq_zero (by omega), zero_mul]

end JacobiDerivative

end Matrix

namespace LinearMap

/-! ### Basis-free and projective Jacobi derivative consequences -/

section JacobiEnd

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- On a finitely generated projective `R`-module `M`, whenever `(f.projectiveCharpolyRev).natDegree
≤ n`, the derivative `(f.projectiveCharpolyRev).derivative` expands as
`-∑ m ∈ range n, C (projectiveTrace R M (f * f.faddeevEnd m)) * X ^ m`. -/
theorem derivative_projectiveCharpolyRev_eq_neg_sum_projectiveTrace
    [Module.Finite R M] [Module.Projective R M] (f : Module.End R M) {n : ℕ}
    (hn : f.projectiveCharpolyRev.natDegree ≤ n) :
    f.projectiveCharpolyRev.derivative =
      -∑ m ∈ Finset.range n, C (projectiveTrace R M (f * f.faddeevEnd m)) * X ^ m := by
  ext m
  rw [coeff_derivative, coeff_neg, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rcases lt_or_ge m n with hm | hm
  · rw [Finset.sum_eq_single m
      (fun k _ hkm ↦ by rw [ite_eq_right hkm.symm, mul_zero])
      (fun hm' ↦ False.elim (hm' (Finset.mem_range.mpr hm))),
      ite_eq_left rfl, mul_one, mul_comm (f.projectiveCharpolyRev.coeff _), ← Nat.cast_add_one,
      mul_coeff_projectiveCharpolyRev_succ_eq_neg_projectiveTrace]
  · rw [Finset.sum_eq_zero fun k hk ↦ by
      have hne : m ≠ k := by have := Finset.mem_range.mp hk; omega
      rw [ite_eq_right hne, mul_zero], neg_zero]
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- Basis-free evaluation of `f.charpoly.derivative` on a finite free `R`-module `M` of rank
`m + 1`:
`f.charpoly.derivative.eval μ = (-1) ^ m * trace R M ((algebraMap R _ μ - f).faddeevEnd m)`. -/
theorem eval_derivative_charpoly [Module.Free R M] [Module.Finite R M]
    (f : Module.End R M) {m : ℕ} (hm : m + 1 = Module.finrank R M) (μ : R) :
    f.charpoly.derivative.eval μ =
      (-1 : R) ^ m * trace R M ((algebraMap R (Module.End R M) μ - f).faddeevEnd m) := by
  nontriviality R
  classical
  let b := Module.Free.chooseBasis R M
  have hcard : m + 1 = Fintype.card (Module.Free.ChooseBasisIndex R M) := by
    rwa [← Module.finrank_eq_card_chooseBasisIndex]
  have halg : toMatrix b b (algebraMap R (Module.End R M) μ) =
      algebraMap R (Matrix _ _ R) μ := (toMatrixAlgEquiv b).commutes μ
  rw [← charpoly_toMatrix f b, Matrix.eval_derivative_charpoly,
    trace_eq_matrix_trace R b, toMatrix_faddeevEnd, map_sub, halg,
    Matrix.faddeevMatrix_eq_sign_smul_adjugate _ hcard, Matrix.trace_smul, smul_eq_mul,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Basis-free linear coefficient of `f.charpoly` on a finite free `R`-module `M` of rank `m + 1`:
`f.charpoly.coeff 1 = trace R M (f.faddeevEnd m)`. -/
theorem coeff_charpoly_one_of_finrank_eq_succ [Module.Free R M] [Module.Finite R M]
    (f : Module.End R M) {m : ℕ} (hm : m + 1 = Module.finrank R M) :
    f.charpoly.coeff 1 = trace R M (f.faddeevEnd m) := by
  nontriviality R
  classical
  let b := Module.Free.chooseBasis R M
  have hcard : m + 1 = Fintype.card (Module.Free.ChooseBasisIndex R M) := by
    rwa [← Module.finrank_eq_card_chooseBasisIndex]
  rw [← charpoly_toMatrix f b, Matrix.coeff_charpoly_one_of_card_eq_succ _ hcard,
    trace_eq_matrix_trace R b, toMatrix_faddeevEnd,
    Matrix.faddeevMatrix_eq_sign_smul_adjugate _ hcard, Matrix.trace_smul, smul_eq_mul]

end JacobiEnd

end LinearMap

namespace Matrix

/-! ### Cayley–Hamilton inverse polynomial and unit subalgebra membership -/

section CayleyHamiltonInv

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The **Cayley–Hamilton inverse polynomial** of `A : Matrix ι ι R` with `h : IsUnit A.det`,
defined as `C (-((-1) ^ Fintype.card ι * ↑h.unit⁻¹)) * A.charpoly.divX`. -/
noncomputable def cayleyHamiltonInvPoly (A : Matrix ι ι R) (h : IsUnit A.det) : R[X] :=
  C (-((-1 : R) ^ Fintype.card ι * ↑h.unit⁻¹)) * A.charpoly.divX

/-- Definitional formula for `Matrix.cayleyHamiltonInvPoly`. -/
theorem cayleyHamiltonInvPoly_def (A : Matrix ι ι R) (h : IsUnit A.det) :
    A.cayleyHamiltonInvPoly h =
      C (-((-1 : R) ^ Fintype.card ι * ↑h.unit⁻¹)) * A.charpoly.divX :=
  rfl

/-- `Matrix.cayleyHamiltonInvPoly A h` has degree at most `Fintype.card ι - 1`. -/
theorem natDegree_cayleyHamiltonInvPoly_le (A : Matrix ι ι R) (h : IsUnit A.det) :
    (A.cayleyHamiltonInvPoly h).natDegree ≤ Fintype.card ι - 1 := by
  nontriviality R; rw [cayleyHamiltonInvPoly_def]; refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_divX_eq_natDegree_tsub_one, A.charpoly_natDegree_eq_dim]

/-- Evaluating `A.cayleyHamiltonInvPoly h` at `A` gives a left inverse of `A`. -/
@[simp]
theorem aeval_cayleyHamiltonInvPoly_mul_self (A : Matrix ι ι R) (h : IsUnit A.det) :
    aeval A (A.cayleyHamiltonInvPoly h) * A = 1 := by
  have hsplit := congrArg (aeval A) (divX_mul_X_add A.charpoly)
  have h0 : A.charpoly.coeff 0 = (-1 : R) ^ Fintype.card ι * A.det := by
    rw [A.det_eq_sign_charpoly_coeff, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_mul]
  rw [A.aeval_self_charpoly, map_add, map_mul, aeval_X, aeval_C, h0,
    Algebra.algebraMap_eq_smul_one] at hsplit
  have heq : aeval A A.charpoly.divX * A = -(((-1 : R) ^ Fintype.card ι * A.det) • 1) :=
    eq_neg_of_add_eq_zero_left hsplit
  rw [cayleyHamiltonInvPoly_def, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_one_mul,
    smul_mul_assoc, heq, smul_neg, neg_smul, neg_neg, smul_smul]
  have hd : (h.unit : R) = A.det := IsUnit.unit_spec h
  have hunit : (-1 : R) ^ Fintype.card ι * ↑h.unit⁻¹ * ((-1 : R) ^ Fintype.card ι * A.det) = 1 := by
    calc
      (-1 : R) ^ Fintype.card ι * ↑h.unit⁻¹ * ((-1 : R) ^ Fintype.card ι * A.det)
        = ((-1 : R) ^ Fintype.card ι * (-1 : R) ^ Fintype.card ι) * (↑h.unit⁻¹ * ↑h.unit) := by
            rw [hd]; ring
      _ = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow, Units.inv_mul, one_mul]
  rw [hunit, one_smul]

/-- Evaluating `A.cayleyHamiltonInvPoly h` at `A` gives a right inverse of `A`. -/
@[simp]
theorem mul_aeval_cayleyHamiltonInvPoly (A : Matrix ι ι R) (h : IsUnit A.det) :
    A * aeval A (A.cayleyHamiltonInvPoly h) = 1 := by
  set p := A.cayleyHamiltonInvPoly h
  have hcomm : A * aeval A p = aeval A p * A := by
    simpa only [map_mul, aeval_X] using congrArg (aeval A) (mul_comm X p)
  rw [hcomm, aeval_cayleyHamiltonInvPoly_mul_self]

/-- Evaluating `A.cayleyHamiltonInvPoly h` at `A` equals `(↑h.unit⁻¹ : R) • A.adjugate`. -/
theorem aeval_cayleyHamiltonInvPoly_eq_smul_adjugate (A : Matrix ι ι R) (h : IsUnit A.det) :
    aeval A (A.cayleyHamiltonInvPoly h) = (↑h.unit⁻¹ : R) • A.adjugate := by
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det A).mpr h; apply Units.mul_left_inj u |>.mp
  change aeval A (A.cayleyHamiltonInvPoly h) * (u : Matrix ι ι R) =
    ((↑h.unit⁻¹ : R) • A.adjugate) * (u : Matrix ι ι R)
  have hd : (↑h.unit⁻¹ : R) * A.det = 1 := by
    calc
      (↑h.unit⁻¹ : R) * A.det = ↑h.unit⁻¹ * ↑h.unit := by rw [IsUnit.unit_spec h]
      _ = 1 := Units.inv_mul h.unit
  rw [hu, aeval_cayleyHamiltonInvPoly_mul_self, Matrix.smul_mul, adjugate_mul, smul_smul,
    hd, one_smul]

/-- Evaluating `A.cayleyHamiltonInvPoly h` at `A` agrees with the NonsingInv inverse `A⁻¹`. -/
theorem aeval_cayleyHamiltonInvPoly_eq_inv (A : Matrix ι ι R) (h : IsUnit A.det) :
    aeval A (A.cayleyHamiltonInvPoly h) = A⁻¹ := by
  have hring : Ring.inverse A.det = (↑h.unit⁻¹ : R) := by
    conv_lhs => rw [← IsUnit.unit_spec h]
    exact Ring.inverse_unit h.unit
  rw [Matrix.inv_def, hring, aeval_cayleyHamiltonInvPoly_eq_smul_adjugate]

/-- For every unit `u : (Matrix ι ι R)ˣ` over any commutative ring `R`, its inverse `u⁻¹` lies in
the `R`-subalgebra generated by `u`. -/
theorem units_inv_mem_adjoin (u : (Matrix ι ι R)ˣ) :
    ((u⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) ∈ Algebra.adjoin R {(u : Matrix ι ι R)} := by
  have hdet : IsUnit (u : Matrix ι ι R).det := (isUnit_iff_isUnit_det _).mp u.isUnit
  have hinv : ((u⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) =
      aeval (u : Matrix ι ι R) ((u : Matrix ι ι R).cayleyHamiltonInvPoly hdet) :=
    Units.inv_eq_of_mul_eq_one_left (aeval_cayleyHamiltonInvPoly_mul_self _ hdet)
  rw [hinv, Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨_, rfl⟩

end CayleyHamiltonInv

end Matrix

namespace LinearMap

/-! ### Basis-free Cayley–Hamilton inverse polynomial and projective unit subalgebra membership -/

section CayleyHamiltonEnd

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

section Free

variable [Module.Free R M] [Module.Finite R M]

/-- The **Cayley–Hamilton inverse polynomial** of an endomorphism `f : Module.End R M` of a finite
free `R`-module `M` with `h : IsUnit (LinearMap.det f)`. -/
noncomputable def cayleyHamiltonInvPoly (f : Module.End R M) (h : IsUnit (LinearMap.det f)) :
    R[X] :=
  C (-((-1 : R) ^ Module.finrank R M * ↑h.unit⁻¹)) * f.charpoly.divX

/-- Definitional formula for `LinearMap.cayleyHamiltonInvPoly`. -/
theorem cayleyHamiltonInvPoly_def (f : Module.End R M) (h : IsUnit (LinearMap.det f)) :
    f.cayleyHamiltonInvPoly h =
      C (-((-1 : R) ^ Module.finrank R M * ↑h.unit⁻¹)) * f.charpoly.divX :=
  rfl

/-- `LinearMap.cayleyHamiltonInvPoly f h` has degree at most `Module.finrank R M - 1`. -/
theorem natDegree_cayleyHamiltonInvPoly_le (f : Module.End R M) (h : IsUnit (LinearMap.det f)) :
    (f.cayleyHamiltonInvPoly h).natDegree ≤ Module.finrank R M - 1 := by
  nontriviality R; rw [cayleyHamiltonInvPoly_def]; refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_divX_eq_natDegree_tsub_one, charpoly_natDegree]

/-- Evaluating `f.cayleyHamiltonInvPoly h` at `f` gives a left inverse of `f` in `Module.End R M`.
-/
@[simp]
theorem aeval_cayleyHamiltonInvPoly_mul_self (f : Module.End R M)
    (h : IsUnit (LinearMap.det f)) :
    aeval f (f.cayleyHamiltonInvPoly h) * f = 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton M := Module.subsingleton R M
    exact Subsingleton.elim _ _
  classical
  let b := Module.Free.chooseBasis R M
  apply (toMatrixAlgEquiv b).injective
  rw [map_mul, map_one, ← aeval_algHom_apply]
  have hdet : IsUnit (toMatrixAlgEquiv b f).det := by
    rwa [show toMatrixAlgEquiv b f = toMatrix b b f from rfl, det_toMatrix]
  have hcp : (toMatrixAlgEquiv b f).charpoly = f.charpoly := charpoly_toMatrix f b
  have hunit_eq : (↑h.unit⁻¹ : R) = ↑hdet.unit⁻¹ := by
    have hd : hdet.unit = h.unit := Units.ext ((IsUnit.unit_spec hdet).trans
      ((det_toMatrix b f).trans (IsUnit.unit_spec h).symm))
    rw [hd]
  have hpoly : f.cayleyHamiltonInvPoly h = (toMatrixAlgEquiv b f).cayleyHamiltonInvPoly hdet := by
    rw [cayleyHamiltonInvPoly_def, Matrix.cayleyHamiltonInvPoly_def,
      Module.finrank_eq_card_chooseBasisIndex, hcp, hunit_eq]
  rw [hpoly, Matrix.aeval_cayleyHamiltonInvPoly_mul_self]

/-- Evaluating `f.cayleyHamiltonInvPoly h` at `f` gives a right inverse of `f` in `Module.End R M`.
-/
@[simp]
theorem mul_aeval_cayleyHamiltonInvPoly (f : Module.End R M) (h : IsUnit (LinearMap.det f)) :
    f * aeval f (f.cayleyHamiltonInvPoly h) = 1 := by
  set p := f.cayleyHamiltonInvPoly h
  have hcomm : f * aeval f p = aeval f p * f := by
    simpa only [map_mul, aeval_X] using congrArg (aeval f) (mul_comm X p)
  rw [hcomm, aeval_cayleyHamiltonInvPoly_mul_self]

end Free

section Projective

variable [Module.Finite R M] [Module.Projective R M]

/-- **Polynomial subalgebra containment on finitely generated projective modules**: over any
commutative ring `R`, for any unit `u : (Module.End R M)ˣ`, `(u⁻¹ : (Module.End R M)ˣ).val` belongs
to `Algebra.adjoin R {(u : Module.End R M)}`. -/
theorem units_inv_mem_adjoin (u : (Module.End R M)ˣ) :
    ((u⁻¹ : (Module.End R M)ˣ) : Module.End R M) ∈
      Algebra.adjoin R {(u : Module.End R M)} := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  set f : Module.End R M := (u : Module.End R M)
  set F : Module.End R (Fin n → R) := splitEnd π σ h f
  have hF_det : IsUnit (LinearMap.det F) := by
    rw [← projectiveDet_eq_det, projectiveDet_splitEnd]
    exact (isUnit_iff_isUnit_projectiveDet f).mp u.isUnit
  set p : R[X] := F.cayleyHamiltonInvPoly hF_det
  have hFσ : F ∘ₗ σ = σ ∘ₗ f := by
    have hx (x : M) : π (σ x) = x := congr($h x)
    ext x; simp [F, splitEnd_apply, hx]
  have h1 := Module.End.aeval_comp_of_comp_eq hFσ p
  have h2 : (aeval F p * F) ∘ₗ σ = σ ∘ₗ (aeval f p * f) := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, comp_assoc, hFσ, ← comp_assoc, h1,
      comp_assoc]
  rw [aeval_cayleyHamiltonInvPoly_mul_self F hF_det, Module.End.one_eq_id, id_comp] at h2
  have h3 := congrArg (π ∘ₗ ·) h2
  rw [← comp_assoc, h, id_comp, ← Module.End.one_eq_id] at h3
  have hu_inv : ((u⁻¹ : (Module.End R M)ˣ) : Module.End R M) = aeval f p :=
    Units.inv_eq_of_mul_eq_one_left h3.symm
  rw [hu_inv, Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨p, rfl⟩

/-- On a finitely generated projective `R`-module `M`, every `R`-submodule `N ≤ M` preserved by a
unit `u : (Module.End R M)ˣ` is also preserved by `u⁻¹`. -/
theorem mapsTo_units_inv_of_mapsTo (u : (Module.End R M)ˣ) {N : Submodule R M}
    (hN : ∀ x ∈ N, (u : Module.End R M) x ∈ N) :
    ∀ x ∈ N, ((u⁻¹ : (Module.End R M)ˣ) : Module.End R M) x ∈ N := by
  have hmem := units_inv_mem_adjoin u
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hmem
  obtain ⟨p, hp⟩ := hmem
  rw [← hp]
  have haeval : ∀ q : R[X], ∀ x ∈ N, aeval (u : Module.End R M) q x ∈ N := by
    intro q; induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      intro x hx
      rw [map_add, LinearMap.add_apply]
      exact N.add_mem (h₁ x hx) (h₂ x hx)
    | monomial k a =>
      intro x hx
      rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
      exact N.smul_mem a (mapsTo_pow_of_mapsTo hN k x hx)
  exact haeval p
where
  mapsTo_pow_of_mapsTo {g : Module.End R M} (hg : ∀ x ∈ N, g x ∈ N) :
      ∀ k : ℕ, ∀ x ∈ N, (g ^ k) x ∈ N
    | 0, x, hx => by simpa using hx
    | k + 1, x, hx => by
      rw [pow_succ', Module.End.mul_eq_comp, comp_apply]
      exact hg _ (mapsTo_pow_of_mapsTo hg k x hx)

end Projective

end CayleyHamiltonEnd

end LinearMap

namespace Matrix

/-! ### Concrete `2 × 2` integral unimodular and non-unimodular witnesses -/

section IntWitnesses

/-- Unimodular `2 × 2` integer witness `A = ![![2, 1], ![1, 1]]`: `A.det = 1`,
`A.charpoly = X ^ 2 - 3 * X + 1`, `A.faddeevMatrix 1 = -A.adjugate = A - 3 • 1`, and
`cayleyHamiltonInvPoly` expresses `A⁻¹ = 3 • 1 - A ∈ ℤ[A]`. -/
theorem unimodular_fin_two_int_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 1], ![1, 1]]
    ∃ h : IsUnit A.det,
      A.det = 1 ∧
      A.charpoly = X ^ 2 - 3 * X + 1 ∧
      A.faddeevMatrix 1 = A - (3 : ℤ) • 1 ∧
      A.cayleyHamiltonInvPoly h = 3 - X ∧
      aeval A (A.cayleyHamiltonInvPoly h) = (3 : ℤ) • 1 - A ∧
      A * ((3 : ℤ) • 1 - A) = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 1], ![1, 1]]
  have hdet : A.det = 1 := by
    rw [det_fin_two]; norm_num [A]
  have hu : IsUnit A.det := hdet ▸ isUnit_one
  have htr : A.trace = 3 := by
    rw [trace_fin_two]; norm_num [A]
  have hcp : A.charpoly = X ^ 2 - 3 * X + 1 := by
    rw [charpoly_fin_two, htr, hdet]; simp
  have hfad : A.faddeevMatrix 1 = A - (3 : ℤ) • 1 := by
    rw [faddeevMatrix_succ, faddeevMatrix_zero, mul_one, coeff_charpolyRev_eq_neg_trace, htr,
      neg_smul, sub_eq_add_neg]
  have hunit_inv : (↑hu.unit⁻¹ : ℤ) = 1 := by
    have h1 : hu.unit = 1 := Units.ext ((IsUnit.unit_spec hu).trans hdet)
    simp [h1]
  have hdiv : (X ^ 2 - 3 * X + 1 : ℤ[X]).divX = X - 3 := by
    have hsplit := divX_mul_X_add (X ^ 2 - 3 * X + 1 : ℤ[X])
    have hc0 : (X ^ 2 - 3 * X + 1 : ℤ[X]).coeff 0 = 1 := by simp
    rw [hc0, map_one] at hsplit
    have hmul : ((X ^ 2 - 3 * X + 1 : ℤ[X]).divX - (X - 3)) * X = 0 := by
      linear_combination hsplit
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right X_ne_zero)
  have hinv_poly : A.cayleyHamiltonInvPoly hu = 3 - X := by
    rw [cayleyHamiltonInvPoly_def, Fintype.card_fin, hunit_inv, hcp, hdiv]; norm_num
  have haeval : aeval A (A.cayleyHamiltonInvPoly hu) = (3 : ℤ) • 1 - A := by
    rw [hinv_poly, map_sub, aeval_X]
    rw [show (3 : ℤ[X]) = C 3 from rfl, aeval_C, Algebra.algebraMap_eq_smul_one]
  refine ⟨hu, hdet, hcp, hfad, hinv_poly, haeval, ?_⟩
  rw [← haeval, mul_aeval_cayleyHamiltonInvPoly]

/-- Non-unimodular `2 × 2` integer witness `B = ![![2, 0], ![0, 1]]`: `B.det = 2 ≠ 0` (so `B` is
invertible over `ℚ`), yet `¬ IsUnit B.det` and `¬ IsUnit B` in `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem non_unimodular_fin_two_int_witness :
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 0], ![0, 1]]
    B.det = 2 ∧ ¬ IsUnit B.det ∧ ¬ IsUnit B := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 0], ![0, 1]]
  have hdet : B.det = 2 := by
    rw [det_fin_two]; norm_num [B]
  have hnu : ¬ IsUnit B.det := by
    rw [hdet, Int.isUnit_iff]; omega
  exact ⟨hdet, hnu, fun hB ↦ hnu ((isUnit_iff_isUnit_det B).mp hB)⟩

end IntWitnesses

end Matrix
