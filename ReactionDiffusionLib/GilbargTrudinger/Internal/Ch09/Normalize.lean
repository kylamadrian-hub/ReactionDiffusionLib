/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import TauCeti.Analysis.PDE.Ellipticity.Basic

/-!
# Normalising the coefficients of the setting (9.47)

Under (9.47) (`ReactionDiffusionLib.GilbargTrudinger.Condition947`) the coefficients may be
divided pointwise by an ellipticity bound `l(x) ≥ λ`: the symmetric part of `a / l` is uniformly
elliptic with constants `1` and `1 + n² γ`, `‖b / l‖ ≤ √ν` and `|c / l| ≤ ν`. This is the
normalisation behind the dependence of the constants of Gilbarg–Trudinger §9.7 on `n`, `γ` and
`νR²` only.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.exists_normalizer_of_condition947`
* `ReactionDiffusionLib.GilbargTrudinger.uniformlyEllipticOn_normalized`
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open TauCeti.PDE

variable {n : ℕ}

/-- The quadratic form of a matrix as a double sum. -/
theorem toQuadraticForm'_eq_sum_fin (A : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    A.toQuadraticForm' ξ = ∑ i, ∑ j, A i j * ξ i * ξ j := by
  simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Entry bounds `|aᵢⱼ| ≤ Λ` and the lower bound give uniform ellipticity with upper constant
`λ + n² Λ`. -/
theorem uniformlyEllipticOn_of_entries_fin {s : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : 0 ≤ Lam)
    (hell : ∀ x ∈ s, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (ha : ∀ x ∈ s, ∀ i j, |a x i j| ≤ Lam) :
    UniformlyEllipticOn s a lam (lam + (n : ℝ) ^ 2 * Lam) := by
  rw [uniformlyEllipticOn_iff]
  refine ⟨hlam, le_add_of_nonneg_right (by positivity), fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · rw [toQuadraticForm'_eq_sum_fin]; exact hell x hx ξ
  · have hη : ∀ i, |η i| ≤ ‖η‖ := fun i ↦ by simpa using PiLp.norm_apply_le η i
    have hξ : ∀ i, |ξ i| ≤ ‖ξ‖ := fun i ↦ by simpa using PiLp.norm_apply_le ξ i
    have hexp : dotProduct η.ofLp ((a x).mulVec ξ.ofLp) = ∑ i, ∑ j, η i * a x i j * ξ j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hexp]
    calc |∑ i, ∑ j, η i * a x i j * ξ j| ≤ ∑ i : Fin n, ∑ j : Fin n, ‖η‖ * Lam * ‖ξ‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hη i) (ha x hx i j) (abs_nonneg _) (norm_nonneg _))
            (hξ j) (abs_nonneg _) (by positivity)
      _ = (n : ℝ) ^ 2 * Lam * ‖η‖ * ‖ξ‖ := by simp; ring
      _ ≤ (lam + (n : ℝ) ^ 2 * Lam) * ‖η‖ * ‖ξ‖ := by
          gcongr
          linarith

/-- The quadratic form at a unit coordinate vector is a diagonal entry. -/
theorem sum_mul_single_mul_single (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ k, ∑ l, A k l * (EuclideanSpace.single i (1 : ℝ)) k *
      (EuclideanSpace.single i (1 : ℝ)) l = A i i := by
  simp

/-- The quadratic form at `eᵢ + eⱼ`, `i ≠ j`. -/
theorem sum_mul_single_add_mul_single_add (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ∑ k, ∑ l, A k l *
      (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n)) k *
      (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n)) l =
      A i i + A j j + A i j + A j i := by
  simp only [PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  simp
  ring

/-- For a matrix with `0 ≤ ξᵀ A ξ ≤ L ‖ξ‖²`, the entries of the symmetric part are at most
`L` in absolute value. -/
theorem abs_symm_entry_le {A : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (h0 : ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ ∑ k, ∑ l, A k l * ξ k * ξ l)
    (hL : ∀ ξ : EuclideanSpace ℝ (Fin n), ∑ k, ∑ l, A k l * ξ k * ξ l ≤ L * ‖ξ‖ ^ 2)
    (i j : Fin n) : |(A i j + A j i) / 2| ≤ L := by
  have hnorm1 (k : Fin n) : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by simp
  have hd (k : Fin n) : 0 ≤ A k k ∧ A k k ≤ L := by
    have h1 := h0 (EuclideanSpace.single k 1)
    have h2 := hL (EuclideanSpace.single k 1)
    rw [sum_mul_single_mul_single] at h1 h2
    rw [hnorm1, mul_one] at h2
    exact ⟨h1, h2⟩
  rcases eq_or_ne i j with rfl | hij
  · rw [abs_le]
    constructor <;> linarith [hd i]
  · have hs := h0 (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)
    have hs' := hL (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)
    rw [sum_mul_single_add_mul_single_add] at hs hs'
    have hn2 : ‖EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [PiLp.add_apply]
      simp [add_sq, Finset.sum_add_distrib, hij.symm]
      norm_num
    rw [hn2] at hs'
    rw [abs_le]
    constructor <;> linarith [hd i, hd j]

/-- **The normaliser of (9.47).** Under `Condition947`, `n ≥ 1`, there is `l` with `l ≥ λ` on `Ω`
and, at each `x ∈ Ω`, `l |ξ|² ≤ aⁱʲξᵢξⱼ ≤ γ l |ξ|²`, `‖b‖ ≤ √ν l`, `|c| ≤ ν l`. -/
theorem exists_normalizer_of_condition947 (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam γ ν : ℝ} (h : Condition947 Ω a b c lam γ ν) :
    ∃ l : EuclideanSpace ℝ (Fin n) → ℝ, ∀ x ∈ Ω, lam ≤ l x ∧
      (∀ ξ : EuclideanSpace ℝ (Fin n), l x * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin n), ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ γ * l x * ‖ξ‖ ^ 2) ∧
      ‖b x‖ ≤ √ν * l x ∧ |c x| ≤ ν * l x := by
  obtain ⟨hlam, hell, -, hpt⟩ := h
  choose! l₀ L₀ hl₀ hbd hLl hbl hcl using hpt
  refine ⟨fun x ↦ max (l₀ x) lam, fun x hx ↦ ?_⟩
  have hl0 := hl₀ x hx
  have hl : 0 < max (l₀ x) lam := lt_max_of_lt_left hl0
  -- `L₀ ≥ l₀ > 0`, from a unit vector.
  have hLpos : 0 < L₀ x := by
    have e : ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ ^ 2 = 1 := by simp
    have h1 := hbd x hx (EuclideanSpace.single ⟨0, hn⟩ 1)
    rw [e] at h1
    linarith [h1.1, h1.2]
  have hγL : L₀ x ≤ γ * l₀ x := (div_le_iff₀ hl0).1 (hLl x hx)
  have hγ : 0 ≤ γ := by
    by_contra hγ'
    nlinarith
  have hν : 0 ≤ ν := (div_nonneg (abs_nonneg _) hl0.le).trans (hcl x hx)
  refine ⟨le_max_right _ _, fun ξ ↦ ?_, fun ξ ↦ ?_, ?_, ?_⟩
  · dsimp only
    rcases le_total (l₀ x) lam with h' | h'
    · rw [max_eq_right h']
      exact hell x hx ξ
    · rw [max_eq_left h']
      exact (hbd x hx ξ).1
  · dsimp only
    calc ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ L₀ x * ‖ξ‖ ^ 2 := (hbd x hx ξ).2
      _ ≤ γ * l₀ x * ‖ξ‖ ^ 2 := by gcongr
      _ ≤ γ * max (l₀ x) lam * ‖ξ‖ ^ 2 := by gcongr; exact le_max_left _ _
  · dsimp only
    have h1 : ‖b x‖ / l₀ x ≤ √ν := Real.le_sqrt_of_sq_le (hbl x hx)
    rw [div_le_iff₀ hl0] at h1
    exact h1.trans (by gcongr; exact le_max_left _ _)
  · dsimp only
    have h1 := hcl x hx
    rw [div_le_iff₀ hl0] at h1
    exact h1.trans (by gcongr; exact le_max_left _ _)

/-- The normalised principal coefficients `(a / l)ˢʸᵐ` are uniformly elliptic with constants `1`
and `1 + n² γ`. -/
theorem uniformlyEllipticOn_normalized {s : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {l : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ x ∈ s, 0 < l x)
    (hlow : ∀ x ∈ s, ∀ ξ : EuclideanSpace ℝ (Fin n),
      l x * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hup : ∀ x ∈ s, ∀ ξ : EuclideanSpace ℝ (Fin n),
      ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ γ * l x * ‖ξ‖ ^ 2) :
    UniformlyEllipticOn s (fun x ↦ (l x)⁻¹ • coefficientSymmetricPart (a x)) 1
      (1 + (n : ℝ) ^ 2 * γ) := by
  refine uniformlyEllipticOn_of_entries_fin one_pos hγ (fun x hx ξ ↦ ?_) (fun x hx i j ↦ ?_)
  · have hq : ∑ i, ∑ j, ((l x)⁻¹ • coefficientSymmetricPart (a x)) i j * ξ i * ξ j =
        (l x)⁻¹ * ∑ i, ∑ j, a x i j * ξ i * ξ j := by
      rw [← toQuadraticForm'_eq_sum_fin, ← toQuadraticForm'_eq_sum_fin,
        Matrix.toQuadraticForm'_smul, smul_apply,
        toQuadraticForm'_coefficientSymmetricPart, smul_eq_mul]
    rw [hq, one_mul, le_inv_mul_iff₀ (hl x hx)]
    exact hlow x hx ξ
  · have h := abs_symm_entry_le (A := a x) (L := γ * l x)
      (fun ξ ↦ (mul_nonneg (hl x hx).le (sq_nonneg _)).trans (hlow x hx ξ)) (hup x hx) i j
    rw [Matrix.smul_apply, coefficientSymmetricPart_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.2 (hl x hx)), inv_mul_le_iff₀ (hl x hx), mul_comm]
    exact h

end ReactionDiffusionLib.GilbargTrudinger

end
