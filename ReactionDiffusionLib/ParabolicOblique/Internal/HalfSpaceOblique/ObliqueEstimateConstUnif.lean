/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueEstimateUnif
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueEstimateConst

/-!
# The oblique estimate with a constant independent of the coefficient (`T = −∞`)

Our own result. For `κ ∈ (0, 1)`, `1 < p < ∞`, `k` and a constant `ℓ` with `ℓ^k ≠ 0` there is
one finite `N` such that for every constant Chapter 4 coefficient `A` (ellipticity `κ`), every
`λ > 0` and every `R_ℓ`-invariant `u ∈ W^{1,2}_p(ℝ × ℝ^{d+1})`,
`‖u_t‖ + ‖D²u‖ + λ‖u‖ ≤ N ‖u_t + A^{ij} D_{ij} u − λu‖` in `L_p(Q)`
(`oblique_estimate_const_bot_unif`). The conormal shear of `A` and the transformed direction are
bounded in terms of `κ`, `d` and `ℓ` (`abs_coeff_le` and the bounds below), so
`oblique_estimate_bot_unif` applies with one constant.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

theorem quad_two {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (s : ℝ) :
    ∑ a, ∑ b, A a b * ((if a = i then 1 else 0) + s * (if a = j then 1 else 0)) *
      ((if b = i then 1 else 0) + s * (if b = j then 1 else 0)) =
      A i i + s * (A i j + A j i) + s ^ 2 * A j j := by
  simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem sq_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) (s : ℝ) :
    ∑ a, ((if a = i then (1 : ℝ) else 0) + s * (if a = j then 1 else 0)) ^ 2 = 1 + s ^ 2 := by
  simp only [add_sq, Finset.sum_add_distrib, ite_pow, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_pow]
  simp [Ne.symm hij]

/-- **Entries of a Chapter 4 coefficient are bounded by `κ⁻¹`.** -/
theorem abs_coeff_le {n : ℕ} {κ : ℝ} (hκ : 0 < κ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCh4Coeff κ (fun _ => A)) (i j : Fin n) : |A i j| ≤ κ⁻¹ := by
  have hdiag : ∀ i, κ ≤ A i i ∧ A i i ≤ κ⁻¹ := fun i => by
    have h := (hA.2.2 0 (Pi.single i 1))
    have h1 : ∑ I, ∑ J, A I J * (Pi.single i (1 : ℝ) : Fin n → ℝ) I *
        (Pi.single i (1 : ℝ) : Fin n → ℝ) J = A i i := by
      simp [Pi.single_apply]
    have h2 : ∑ I, (Pi.single i (1 : ℝ) : Fin n → ℝ) I ^ 2 = 1 := by
      simp [Pi.single_apply]
    rw [h1, h2, mul_one, mul_one] at h
    exact h
  by_cases hij : i = j
  · subst hij
    rw [abs_of_nonneg (hκ.le.trans (hdiag i).1)]
    exact (hdiag i).2
  have hsym : A j i = A i j := hA.2.1 0 j i
  have hq : ∀ s : ℝ, A i i + s * (A i j + A j i) + s ^ 2 * A j j ≤ κ⁻¹ * (1 + s ^ 2) :=
    fun s => by
      have h := (hA.2.2 0 fun a => (if a = i then 1 else 0) + s * (if a = j then 1 else 0)).2
      rwa [quad_two, sq_two hij] at h
  have h1 := hq 1
  have h2 := hq (-1)
  rw [hsym] at h1 h2
  have hi := (hdiag i).1
  have hj := (hdiag j).1
  rw [abs_le]
  constructor <;> nlinarith

/-- **The oblique estimate with a constant independent of `A`** (`T = −∞`). -/
theorem oblique_estimate_const_bot_unif {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (k : Fin (d + 1)) {ℓ : Fin (d + 1) → ℝ} (hℓ : ℓ k ≠ 0) :
    ∃ N : ℝ≥0∞, N ≠ ∞ ∧ ∀ A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      IsCh4Coeff κ (fun _ => A) → ∀ lam : ℝ, 0 < lam →
      ∀ u ut ux uxx, IsW12pSobolev p (halfSpace (d + 1) ⊥) u ut ux uxx →
      (fun z => u (linX (obliqueRefl k ℓ) z)) =ᵐ[volume.restrict (halfSpace (d + 1) ⊥)] u →
      eLpNorm ut p (volume.restrict (neumannCyl k ⊥)) +
          eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k ⊥)) +
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k ⊥)) ≤
        N * eLpNorm (fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) p
          (volume.restrict (neumannCyl k ⊥)) := by
  -- bounds depending only on `κ`, `d`, `ℓ`
  set B : ℝ := κ⁻¹ * κ⁻¹
  have hB : 0 ≤ B := mul_self_nonneg _
  set n : ℝ := ((d + 1 : ℕ) : ℝ)
  have hn : 0 ≤ n := by positivity
  set K₁ : ℝ := 2 * (1 + n * B ^ 2)
  have hK₁ : 1 ≤ K₁ := by nlinarith [mul_nonneg hn (sq_nonneg B)]
  set C₁ : ℝ := n * (n * (1 + B)) ^ 2
  set L : ℝ := ∑ j, |ℓ j| / |ℓ k|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => by positivity
  set E : ℝ := L + B
  have hE : 0 ≤ E := by positivity
  set M : ℝ := n * E ^ 2 + n * E
  have hM : 0 ≤ M := by positivity
  set κ₁ : ℝ := κ / K₁
  have hκ₁ : 0 < κ₁ ∧ κ₁ < 1 :=
    ⟨div_pos hκ.1 (by linarith), (div_le_self hκ.1.le hK₁).trans_lt hκ.2⟩
  obtain ⟨N₀, hN₀, hest⟩ := oblique_estimate_bot_unif hκ₁ hp hp' k hM
  refine ⟨(1 + ENNReal.ofReal C₁) * N₀,
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩) hN₀,
    fun A hA lam hlam u ut ux uxx hu hinv => ?_⟩
  set w : Fin (d + 1) → ℝ := fun i => A i k
  have hkk : κ ≤ A k k := (coeff_kk_le hA k 0).1
  have hkk0 : A k k ≠ 0 := (hκ.1.trans_le hkk).ne'
  have hsym : ∀ i j, A i j = A j i := fun i j => hA.2.1 0 i j
  -- the shear vector is bounded by `B`
  have hc : ∀ j, |shearVec k w j| ≤ B := fun j => by
    unfold shearVec
    split_ifs
    · simp [hB]
    · rw [abs_div, abs_of_pos (hκ.1.trans_le hkk), div_eq_mul_inv]
      exact mul_le_mul (abs_coeff_le hκ.1 hA j k) (inv_anti₀ hκ.1 hkk)
        (inv_nonneg.2 (hκ.1.le.trans hkk)) (inv_pos.2 hκ.1).le
  -- ellipticity of the sheared coefficient
  have hEll : shearEllK k w ≤ K₁ := by
    unfold shearEllK shearNormSq
    have : ∑ i, shearVec k w i ^ 2 ≤ n * B ^ 2 := by
      calc ∑ i, shearVec k w i ^ 2 ≤ ∑ _i : Fin (d + 1), B ^ 2 :=
            Finset.sum_le_sum fun i _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
        _ = n * B ^ 2 := by simp [n]
    linarith
  have hÃ : IsCh4Coeff κ₁ (fun _ => conormalCoeff k A) :=
    IsCh4Coeff.mono (isCh4Coeff_shearCoeff hκ.1 hA k w) hκ₁.1
      (div_le_div_of_nonneg_left hκ.1.le (by linarith [one_le_shearEllK k w]) hEll)
  -- the transformed direction is bounded by `E`
  have hm' : ∀ j, |conormalDir k A ℓ j| ≤ E := fun j => by
    by_cases hj : j = k
    · rw [hj, conormalDir_self k A hℓ, abs_zero]; exact hE
    · have e : conormalDir k A ℓ j = ℓ j / ℓ k - shearVec k w j := by
        simp only [conormalDir, shearMat_mulVec, Pi.single_apply, hj, ite_false, sub_zero]
        field_simp
        ring
      rw [e]
      refine (abs_sub _ _).trans (add_le_add ?_ (hc j))
      rw [abs_div]
      exact Finset.single_le_sum (f := fun j => |ℓ j| / |ℓ k|) (fun _ _ => by positivity)
        (Finset.mem_univ j)
  have htan : tanNormSq k (conormalDir k A ℓ) ≤ M := by
    unfold tanNormSq
    calc ∑ i, conormalDir k A ℓ (k.succAbove i) ^ 2 ≤ ∑ _i : Fin d, E ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hm' _) 2
      _ = d * E ^ 2 := by simp
      _ ≤ M := by
          have : (d : ℝ) ≤ n := by simp [n]
          nlinarith [sq_nonneg E, mul_nonneg hn hE]
  have hsum : mSum (conormalDir k A ℓ) ≤ ENNReal.ofReal M := by
    unfold mSum
    calc ∑ i, ‖((conormalDir k A ℓ i : ℝ) : ℂ)‖ₑ ≤ ∑ _i : Fin (d + 1), ENNReal.ofReal E :=
          Finset.sum_le_sum fun i _ => by
            rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (hm' i)
      _ = ENNReal.ofReal (n * E) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul hn, show n = ((d + 1 : ℕ) : ℝ) from rfl, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal M :=
          ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hn (sq_nonneg E)])
  -- the shear constant is bounded by `C₁`
  have hC : shearConst k w ≤ C₁ := by
    unfold shearConst
    have hS : absSum (shearMat k w (-1)) ≤ n * (1 + B) := by
      unfold absSum
      calc ∑ i, ∑ j, |shearMat k w (-1) i j|
          ≤ ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
              ((if i = j then 1 else 0) + if j = k then B else 0) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [shearMat_apply]
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · split_ifs <;> simp
              · split_ifs
                · rw [abs_mul, abs_neg, abs_one, one_mul]; exact hc i
                · simp
        _ ≤ n * (1 + B) := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
              Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            simp [n]
            nlinarith
    have hS0 : 0 ≤ absSum (shearMat k w (-1)) := absSum_nonneg _
    have : ((d + 1 : ℕ) : ℝ) = n := rfl
    calc ((d + 1 : ℕ) : ℝ) * absSum (shearMat k w (-1)) ^ 2 ≤ n * (n * (1 + B)) ^ 2 := by
          rw [this]; gcongr
      _ = C₁ := rfl
  have h := oblique_estimate_shear hp k A hℓ (N₀ := N₀)
    (fun lam hlam u ut ux uxx hu hi => hest (conormalDir k A ℓ) (conormalDir_self k A hℓ)
      htan hsum (conormalCoeff k A) hÃ (fun j hj => conormalCoeff_row hsym hkk0 hj)
      lam hlam u ut ux uxx hu hi) lam hlam u ut ux uxx hu hinv
  refine h.trans ?_
  gcongr

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
