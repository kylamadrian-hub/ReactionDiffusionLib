/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueSliceEq
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.SliceAe
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff

/-!
# The tangential coefficients of the oblique slice equation

In Krylov's normal form (`a^{kj} = 0` for `j ≠ k`, `ℓ = e_k + m`, `m^k = 0`) the slice
equation has the `d × d` coefficients
`b^{ij}(t) = a^{k′(i) k′(j)}(t) + a^{kk}(t) m^{k′(i)} m^{k′(j)}`, `k′ = k.succAbove`
(`tanBlock`). They are Chapter 4 coefficients (Krylov, GSM 96, p. 93) with
`κ′ = κ / (1 + |m|²)` (`isCh4Coeff_tanBlock`), and on the slice `{x^k = s}` the tangential
operator of `ObliqueSliceEq` is `b^{ij} D_{k′(i) k′(j)}` (`tanResid_slice`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `b^{ij} = a^{k′(i) k′(j)} + a^{kk} m^{k′(i)} m^{k′(j)}`. -/
def tanBlock (k : Fin (d + 1)) (m : Fin (d + 1) → ℝ)
    (a : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    ℝ → Matrix (Fin d) (Fin d) ℝ :=
  fun t => Matrix.of fun i j =>
    a t (k.succAbove i) (k.succAbove j) + a t k k * m (k.succAbove i) * m (k.succAbove j)

/-- `|m′|² = ∑_i (m^{k′(i)})²`. -/
noncomputable def tanNormSq (k : Fin (d + 1)) (m : Fin (d + 1) → ℝ) : ℝ :=
  ∑ i, m (k.succAbove i) ^ 2

theorem tanNormSq_nonneg (k : Fin (d + 1)) (m : Fin (d + 1) → ℝ) : 0 ≤ tanNormSq k m :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The quadratic form of `a` on `η = insertNth k 0 ξ`. -/
theorem quad_insertNth_zero (k : Fin (d + 1)) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (ξ : Fin d → ℝ) :
    ∑ I, ∑ J, A I J * Fin.insertNth (α := fun _ => ℝ) k 0 ξ I *
      Fin.insertNth (α := fun _ => ℝ) k 0 ξ J =
      ∑ i, ∑ j, A (k.succAbove i) (k.succAbove j) * ξ i * ξ j := by
  simp [Fin.sum_univ_succAbove _ k]

theorem sumSq_insertNth_zero (k : Fin (d + 1)) (ξ : Fin d → ℝ) :
    ∑ I, Fin.insertNth (α := fun _ => ℝ) k 0 ξ I ^ 2 = ∑ i, ξ i ^ 2 := by
  simp [Fin.sum_univ_succAbove _ k]

/-- **The tangential block is a Chapter 4 coefficient** with `κ′ = κ / (1 + |m′|²)`. -/
theorem isCh4Coeff_tanBlock {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (ha : IsCh4Coeff κ a) (k : Fin (d + 1)) (m : Fin (d + 1) → ℝ) :
    IsCh4Coeff (κ / (1 + tanNormSq k m)) (tanBlock k m a) := by
  obtain ⟨hm, hs, he⟩ := ha
  have hM := tanNormSq_nonneg k m
  have hM1 : 0 < 1 + tanNormSq k m := by linarith
  refine ⟨fun i j => ?_, fun t i j => ?_, fun t ξ => ?_⟩
  · simp only [tanBlock, Matrix.of_apply]
    exact (hm _ _).add (((hm k k).mul_const _).mul_const _)
  · simp only [tanBlock, Matrix.of_apply]
    rw [hs t (k.succAbove i) (k.succAbove j)]
    ring
  · set S := ∑ i, ξ i ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set c := ∑ i, m (k.succAbove i) * ξ i
    have hq : ∑ i, ∑ j, tanBlock k m a t i j * ξ i * ξ j =
        ∑ i, ∑ j, a t (k.succAbove i) (k.succAbove j) * ξ i * ξ j + a t k k * c ^ 2 := by
      simp only [tanBlock, Matrix.of_apply, add_mul, Finset.sum_add_distrib, sq, c,
        Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    obtain ⟨hl, hu⟩ := he t (Fin.insertNth (α := fun _ => ℝ) k 0 ξ)
    rw [quad_insertNth_zero, sumSq_insertNth_zero] at hl hu
    have hkk := he t (Pi.single k 1)
    have hkk' : ∑ I, ∑ J, a t I J * (Pi.single k (1 : ℝ) : Fin (d + 1) → ℝ) I *
        (Pi.single k (1 : ℝ) : Fin (d + 1) → ℝ) J = a t k k := by
      simp [Pi.single_apply]
    have hss : ∑ I, (Pi.single k (1 : ℝ) : Fin (d + 1) → ℝ) I ^ 2 = 1 := by
      simp [Pi.single_apply]
    rw [hkk', hss, mul_one] at hkk
    have hc : c ^ 2 ≤ tanNormSq k m * S := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hak : 0 ≤ a t k k := hκ.le.trans hkk.1
    rw [hq]
    constructor
    · have h1 : κ / (1 + tanNormSq k m) * S ≤ κ * S := by
        gcongr
        exact div_le_self hκ.le (by linarith)
      nlinarith [mul_nonneg hak (sq_nonneg c)]
    · have h2 : a t k k * c ^ 2 ≤ κ⁻¹ * (tanNormSq k m * S) :=
        mul_le_mul (by simpa using hkk.2) hc (sq_nonneg c) (inv_nonneg.2 hκ.le)
      rw [inv_div]
      calc _ ≤ κ⁻¹ * S + κ⁻¹ * (tanNormSq k m * S) := add_le_add hu h2
        _ = (1 + tanNormSq k m) / κ * S := by field_simp

/-- On a slice, the tangential operator of `ObliqueSliceEq` is `b^{ij} D_{k′(i) k′(j)}`
(when `a^{kj} = 0`, `j ≠ k`, and `m^k = 0`). -/
theorem tanResid_slice {k : Fin (d + 1)} {m : Fin (d + 1) → ℝ} (hmk : m k = 0)
    {a : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hak : ∀ t j, j ≠ k → a t k j = 0)
    (has : ∀ t i j, a t i j = a t j i) (lam : ℝ) (u ut : ℝ × (Fin (d + 1) → ℝ) → ℂ)
    (uxx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ) (s : ℝ)
    (w : ℝ × (Fin d → ℝ)) :
    obliqueTanResid k m a lam u ut uxx (sliceIncl k s w) =
      modelOp (tanBlock k m a) (fun i j w => uxx (k.succAbove i) (k.succAbove j)
        (sliceIncl k s w)) w + ut (sliceIncl k s w) - (lam : ℂ) * u (sliceIncl k s w) := by
  have hrow := obliqueTanCoeff_row (k := k) (a := fun a' b => (a (sliceIncl k s w).1 a' b : ℂ))
    (m := fun j => (m j : ℂ)) (by simp [hmk]) (fun j hj => by simp [hak _ j hj])
  have hcol := obliqueTanCoeff_col (k := k) (a := fun a' b => (a (sliceIncl k s w).1 a' b : ℂ))
    (m := fun j => (m j : ℂ)) (by simp [hmk])
    (fun j hj => by simp [has _ j k, hak _ j hj])
  have hsum : ∑ I, ∑ J, obliqueTanCoeff k (fun a' b => (a (sliceIncl k s w).1 a' b : ℂ))
      (fun j => (m j : ℂ)) I J * uxx I J (sliceIncl k s w) =
      ∑ i, ∑ j, (tanBlock k m a w.1 i j : ℂ) *
        uxx (k.succAbove i) (k.succAbove j) (sliceIncl k s w) := by
    rw [Fin.sum_univ_succAbove _ k]
    simp only [hrow, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succAbove _ k, hcol, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [obliqueTanCoeff, tanBlock, Fin.succAbove_ne, sliceIncl]
  unfold obliqueTanResid modelOp
  rw [hsum]
  ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
