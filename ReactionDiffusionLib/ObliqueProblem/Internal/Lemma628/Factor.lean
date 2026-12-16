/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A factorisation of an elliptic constant coefficient matrix adapted to `xₙ = 0`

Let `A` be an `n × n` matrix (`n = m + 1`) with `λ |ξ|² ≤ Aⁱʲ ξᵢ ξⱼ ≤ Λ |ξ|²`, and let
`Aₛ = (A + Aᵀ)/2` be its symmetric part. We construct a linear map
`G : ℝ^{m+3} → ℝ^{m+1}` with columns `gₖ = G eₖ` such that

* `Σₖ gₖ gₖᵀ = Aₛ`, so that `Δ (u ∘ G) = (Aⁱʲ Dᵢⱼ u) ∘ G` for `u ∈ C²`;
* `(G y)ₙ = c y_{m+3}` with `c = Aₙₙ^{1/2} > 0`, so that `G` maps the half-space and the
  hyperplane `{y_{m+3} = 0}` of `ℝ^{m+3}` to those of `ℝ^{m+1}`;
* `G e₀ = 0` (a dummy direction);

together with a right inverse `V` of `G` (`G ∘ V = id`, `(V x)₀ = 0`) and bounds on `‖G‖`,
`‖V‖` depending only on `m`, `λ`, `Λ`. The columns are those of a factor `B Bᵀ` of the Schur
complement `Aₛ - r rᵀ`, `r = Aₛ eₙ / c` (from the spectral theorem), followed by `r` itself.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma628.exists_factor`: the maps `G`, `V`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma628

open Matrix

variable {m : ℕ}

/-- A positive semidefinite real matrix is of the form `B Bᵀ`. -/
theorem exists_eq_sum_mul {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, ∀ i j, S i j = ∑ k, B i k * B j k := by
  classical
  have h := hS.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  obtain ⟨U, e, he, h'⟩ : ∃ (U : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ), (∀ k, 0 ≤ e k) ∧
      S = U * diagonal e * Uᴴ := ⟨_, _, hS.eigenvalues_nonneg, h.trans rfl⟩
  refine ⟨U * diagonal (fun k ↦ √(e k)), fun i j ↦ ?_⟩
  rw [h']
  simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, conjTranspose_apply, star_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  linear_combination (-(U i k * U j k)) * Real.mul_self_sqrt (he k)

/-- The quadratic form of `A` is that of its symmetric part. -/
theorem quad_eq_dotProduct (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x : Fin (m + 1) → ℝ) :
    ∑ i, ∑ j, A i j * x i * x j = x ⬝ᵥ (of (fun i j ↦ (A i j + A j i) / 2) *ᵥ x) := by
  have h1 : ∑ i, ∑ j, A j i * x i * x j = ∑ i, ∑ j, A i j * x i * x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
  calc ∑ i, ∑ j, A i j * x i * x j
      = (∑ i, ∑ j, A i j * x i * x j + ∑ i, ∑ j, A j i * x i * x j) / 2 := by rw [h1]; ring
    _ = _ := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Expansion of `(x - t e) · S (x - t e)` for a symmetric `S`. -/
theorem dotProduct_sub_smul {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S)
    (x e : Fin n → ℝ) (t : ℝ) :
    (x - t • e) ⬝ᵥ (S *ᵥ (x - t • e)) =
      x ⬝ᵥ (S *ᵥ x) - 2 * t * (x ⬝ᵥ (S *ᵥ e)) + t ^ 2 * (e ⬝ᵥ (S *ᵥ e)) := by
  have hsym : e ⬝ᵥ (S *ᵥ x) = x ⬝ᵥ (S *ᵥ e) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hS, dotProduct_comm]
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hsym]
  ring

/-- **The adapted factorisation.** See the module docstring. -/
theorem exists_factor (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {lam Lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧ ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2) :
    ∃ (G : EuclideanSpace ℝ (Fin (m + 2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
      (V : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2 + 1))) (c : ℝ),
      0 < c ∧ c ≤ Lam + 1 ∧
      (∀ i j, ∑ k, G (EuclideanSpace.single k 1) i * G (EuclideanSpace.single k 1) j =
        (A i j + A j i) / 2) ∧
      (∀ y, G y (Fin.last m) = c * y (Fin.last (m + 2))) ∧
      G (EuclideanSpace.single 0 1) = 0 ∧
      (∀ x, G (V x) = x) ∧ (∀ x, V x 0 = 0) ∧
      (∀ y, ‖G y‖ ≤ (m + 3) * ((m + 1) * Lam + 1) * ‖y‖) ∧
      (∀ x, ‖V x‖ ≤ (1 + lam⁻¹) * ‖x‖) := by
  classical
  set As : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := of fun i j ↦ (A i j + A j i) / 2 with hAs
  have hAsT : Asᵀ = As := by ext i j; simp [hAs, add_comm]
  have hnorm : ∀ x : Fin (m + 1) → ℝ, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2
      = x ⬝ᵥ x := by
    intro x; rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have hq : ∀ x, lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ (As *ᵥ x) := fun x ↦ by
    have := (hA (WithLp.toLp 2 x)).1
    rwa [hnorm, WithLp.ofLp_toLp, quad_eq_dotProduct] at this
  have hqU : ∀ x, x ⬝ᵥ (As *ᵥ x) ≤ Lam * (x ⬝ᵥ x) := fun x ↦ by
    have := (hA (WithLp.toLp 2 x)).2
    rwa [hnorm, WithLp.ofLp_toLp, quad_eq_dotProduct] at this
  have hdiag : ∀ i, Pi.single i 1 ⬝ᵥ (As *ᵥ Pi.single i 1) = As i i := fun i ↦ by
    simp
  have hdd : ∀ i, (Pi.single i 1 : Fin (m + 1) → ℝ) ⬝ᵥ Pi.single i 1 = 1 := fun i ↦ by
    simp
  set ℓ := Fin.last m
  set a := As ℓ ℓ with ha_def
  have ha : lam ≤ a := by simpa [hdiag, hdd] using hq (Pi.single ℓ 1)
  have haU : a ≤ Lam := by simpa [hdiag, hdd] using hqU (Pi.single ℓ 1)
  have ha0 : 0 < a := hlam.trans_le ha
  set c := √a with hc_def
  have hc : 0 < c := Real.sqrt_pos.2 ha0
  have hcc : c * c = a := Real.mul_self_sqrt ha0.le
  set r : Fin (m + 1) → ℝ := fun i ↦ As i ℓ / c with hr
  set S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := As - vecMulVec r r with hS_def
  have hS : S.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      have := congrFun (congrFun hAsT i) j
      simp only [transpose_apply] at this
      simp [hS_def, vecMulVec_apply, this, mul_comm]
    · rw [star_trivial]
      set p := x ⬝ᵥ (As *ᵥ Pi.single ℓ 1)
      have hrx : vecMulVec r r *ᵥ x = (r ⬝ᵥ x) • r := by
        ext i
        simp only [vecMulVec_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hrp : r ⬝ᵥ x = p / c := by
        simp only [p, mulVec_single_one, dotProduct, hr, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ by simp; ring
      have h0 := hq (x - (p / a) • Pi.single ℓ 1)
      rw [dotProduct_sub_smul hAsT, hdiag] at h0
      have hxx : 0 ≤ (x - (p / a) • Pi.single ℓ 1) ⬝ᵥ (x - (p / a) • Pi.single ℓ 1) :=
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hS_eq : x ⬝ᵥ (S *ᵥ x) = x ⬝ᵥ (As *ᵥ x) - p ^ 2 / a := by
        rw [hS_def, sub_mulVec, dotProduct_sub, hrx, dotProduct_smul, smul_eq_mul,
          dotProduct_comm x r, hrp, ← hcc]
        field_simp
      rw [hS_eq]
      have : x ⬝ᵥ (As *ᵥ x) - 2 * (p / a) * p + (p / a) ^ 2 * a = x ⬝ᵥ (As *ᵥ x) - p ^ 2 / a := by
        field_simp; ring
      nlinarith [mul_nonneg hlam.le hxx]
  obtain ⟨B, hB⟩ := exists_eq_sum_mul hS
  have hBℓ : ∀ k, B ℓ k = 0 := by
    have hSℓ : S ℓ ℓ = 0 := by
      rw [hS_def, Matrix.sub_apply, vecMulVec_apply]
      change a - a / c * (a / c) = 0
      rw [div_mul_div_comm, hcc]; field_simp; ring
    rw [hB] at hSℓ
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_self_nonneg (B ℓ k))).1 hSℓ k
      (Finset.mem_univ _)
    exact mul_self_eq_zero.1 this
  -- The columns `gₖ = G eₖ`: `0`, the columns of `Bᵀ`, and `r`.
  set col : Fin (m + 2 + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
    Fin.cons 0 (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (m + 1)))
      (fun k ↦ WithLp.toLp 2 (fun i ↦ B i k)) (WithLp.toLp 2 r)) with hcol_def
  have hcol0 : col 0 = 0 := rfl
  have hcolB : ∀ k : Fin (m + 1), col k.castSucc.succ = WithLp.toLp 2 (fun i ↦ B i k) := by
    intro k; simp [col]
  have hcolr : col (Fin.last (m + 2)) = WithLp.toLp 2 r := by
    rw [← Fin.succ_last]; simp [col]
  have hsum : ∀ F : Fin (m + 2 + 1) → ℝ,
      ∑ k, F k = F 0 + ∑ k : Fin (m + 1), F k.castSucc.succ + F (Fin.last (m + 2)) := by
    intro F; rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last]; ring
  set G : EuclideanSpace ℝ (Fin (m + 2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ∑ k, (EuclideanSpace.proj k).smulRight (col k) with hG_def
  have hGi : ∀ y i, G y i = ∑ k, y k * col k i := by
    intro y i; simp [G]
  have hGs : ∀ k, G (EuclideanSpace.single k 1) = col k := by
    intro k; ext i; rw [hGi]; simp [PiLp.single_apply]
  have hcolsum : ∀ i j, ∑ k, col k i * col k j = As i j := by
    intro i j
    rw [hsum]
    simp only [hcol0, hcolB, hcolr, PiLp.zero_apply, mul_zero, zero_add]
    have := hB i j
    simp only [hS_def, Matrix.sub_apply, vecMulVec_apply] at this
    linarith
  -- A right inverse of `G`.
  have hinj : Function.Injective (mulVecLin As) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro η hη
    have h1 := hq η
    rw [show As *ᵥ η = 0 from hη, dotProduct_zero] at h1
    have h2 : 0 ≤ η ⬝ᵥ η := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    exact dotProduct_self_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h1 hlam) h2)
  choose ξ hξ using fun i ↦ (LinearMap.injective_iff_surjective.1 hinj) (Pi.single i 1)
  set η : EuclideanSpace ℝ (Fin (m + 1)) → Fin (m + 1) → ℝ := fun x ↦ ∑ i, x i • ξ i
  have hη : ∀ x, As *ᵥ η x = x.ofLp := by
    intro x
    simp only [η, mulVec_sum, mulVec_smul]
    simp only [mulVecLin_apply] at hξ
    simp only [hξ]
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  set V : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2 + 1)) :=
    ∑ i, (EuclideanSpace.proj i).smulRight
      (WithLp.toLp 2 (fun k ↦ ∑ j, col k j * ξ i j)) with hV_def
  have hVk : ∀ x k, V x k = ∑ j, col k j * η x j := by
    intro x k
    simp only [V, η, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hGV : ∀ x, G (V x) = x := by
    intro x; ext i
    rw [hGi]
    simp_rw [hVk, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ k, col k j * η x j * col k i = ∑ j, As i j * η x j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← congrFun (congrFun hAsT i) j, transpose_apply, ← hcolsum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = x i := congrFun (hη x) i
  have hV0 : ∀ x, V x 0 = 0 := by
    intro x; rw [hVk]; simp [hcol0]
  refine ⟨G, V, c, hc, ?_, ?_, ?_, ?_, hGV, hV0, ?_, ?_⟩
  · rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  · intro i j; simp_rw [hGs, hcolsum]; rfl
  · intro y
    rw [hGi, hsum]
    simp only [hcol0, hcolB, hcolr, hBℓ, PiLp.zero_apply, WithLp.ofLp_toLp, mul_zero,
      Finset.sum_const_zero, zero_add, hr]
    change y (Fin.last (m + 2)) * (a / c) = c * y (Fin.last (m + 2))
    rw [← hcc]; field_simp
  · rw [hGs, hcol0]
  · -- `‖G‖`
    have hcolk : ∀ k, ‖col k‖ ≤ (m + 1) * Lam + 1 := by
      intro k
      have h1 : ‖col k‖ ^ 2 ≤ ∑ k', ‖col k'‖ ^ 2 :=
        Finset.single_le_sum (f := fun k' ↦ ‖col k'‖ ^ 2) (fun _ _ ↦ by positivity)
          (Finset.mem_univ k)
      have h2 : ∑ k', ‖col k'‖ ^ 2 = ∑ i, As i i := by
        simp_rw [EuclideanSpace.real_norm_sq_eq]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← hcolsum]; simp [sq]
      have h3 : ∑ i, As i i ≤ ∑ _i : Fin (m + 1), Lam :=
        Finset.sum_le_sum fun i _ ↦ by simpa [hdiag, hdd] using hqU (Pi.single i 1)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      push_cast at h3
      nlinarith [sq_nonneg (‖col k‖ - 1)]
    intro y
    rw [show G y = ∑ k, y k • col k by ext i; rw [hGi]; simp]
    calc ‖∑ k, y k • col k‖ ≤ ∑ k, ‖y k • col k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin (m + 2 + 1), ‖y‖ * ((m + 1) * Lam + 1) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le y k) (hcolk k) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp; ring
  · -- `‖V‖`
    intro x
    have hP : lam * (η x ⬝ᵥ η x) ≤ η x ⬝ᵥ x.ofLp := by rw [← hη]; exact hq _
    have hVV : ‖V x‖ ^ 2 = η x ⬝ᵥ x.ofLp := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ k, V x k ^ 2 = ∑ k, ∑ j, V x k * col k j * η x j := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [sq]; nth_rw 2 [hVk]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ j, η x j * G (V x) j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hGi, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [hGV]; rfl
    have hsq : 0 ≤ ∑ j, (lam * η x j - x j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ j, (lam * η x j - x j) ^ 2 =
        lam ^ 2 * (η x ⬝ᵥ η x) - 2 * lam * (η x ⬝ᵥ x.ofLp) + x.ofLp ⬝ᵥ x.ofLp := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hX : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    have hQ : lam * (η x ⬝ᵥ x.ofLp) ≤ ‖x‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hP hlam.le]
    have hfin : ‖V x‖ ^ 2 ≤ ((1 + lam⁻¹) * ‖x‖) ^ 2 := by
      rw [hVV]
      have hinv : 0 < lam⁻¹ := inv_pos.2 hlam
      have h1 : η x ⬝ᵥ x.ofLp ≤ lam⁻¹ * ‖x‖ ^ 2 := by
        rw [← div_eq_inv_mul, le_div_iff₀ hlam]; linarith
      nlinarith [sq_nonneg ‖x‖, mul_nonneg hinv.le (sq_nonneg ‖x‖)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hfin

end ReactionDiffusionLib.ObliqueProblem.Lemma628

end
