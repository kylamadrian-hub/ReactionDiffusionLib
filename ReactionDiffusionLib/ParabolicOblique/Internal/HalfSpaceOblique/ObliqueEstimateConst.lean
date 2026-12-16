/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueEstimateBot
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ShearCoeff

/-!
# The a-priori estimate for every constant coefficient and every oblique direction (`T = −∞`)

Our own result. Let `A` be a constant Chapter 4 coefficient (no structure) and `ℓ` a constant
vector with `ℓ^k ≠ 0`. Shearing by the conormal `w = A e_k`, `y = S x`, `S = I − c e_kᵀ`,
`c = (w − w^k e_k)/w^k`, makes the coefficient block diagonal (`shearCoeff_conormal_row`), turns
`R_ℓ`-invariance into `R_{Sℓ}`-invariance (`shear_obliqueRefl_conj`), and preserves `Q`; the
estimate of `oblique_estimate_bot` then transfers back (`oblique_estimate_const_bot`): there is a
finite `N` (depending on `A`, `ℓ`, `κ`, `p`, `d`) with
`‖u_t‖ + ‖D²u‖ + λ‖u‖ ≤ N ‖u_t + A^{ij} D_{ij} u − λu‖` in `L_p(Q)` for every `λ > 0` and every
`R_ℓ`-invariant `u ∈ W^{1,2}_p(ℝ × ℝ^{d+1})`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `R_{cℓ} = R_ℓ` for `c ≠ 0`. -/
theorem obliqueRefl_smul (k : Fin d) (ℓ : Fin d → ℝ) {c : ℝ} (hc : c ≠ 0) :
    obliqueRefl k (c • ℓ) = obliqueRefl k ℓ := by
  ext i j
  simp only [obliqueRefl_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> first | rfl | (field_simp)

/-- `S R_ℓ = R_{Sℓ} S` for every shear `S` fixing the `k`-th coordinate. -/
theorem shear_obliqueRefl_conj (k : Fin d) (w : Fin d → ℝ) (s : ℝ) {ℓ : Fin d → ℝ}
    (hℓ : ℓ k ≠ 0) (x : Fin d → ℝ) :
    (shearMat k w s).mulVec ((obliqueRefl k ℓ).mulVec x) =
      (obliqueRefl k ((shearMat k w s).mulVec ℓ)).mulVec ((shearMat k w s).mulVec x) := by
  ext i
  rw [obliqueRefl_mulVec_apply, shearMat_mulVec_self, shearMat_mulVec_self]
  simp only [shearMat_mulVec, obliqueRefl_mulVec_apply]
  field_simp
  ring

/-- Shearing by the conormal `w = A e_k` makes the `k`-th row vanish off the diagonal. -/
theorem shearCoeff_conormal_row {k : Fin d} {A : Matrix (Fin d) (Fin d) ℝ}
    (hsym : ∀ i j, A i j = A j i) (hkk : A k k ≠ 0) {j : Fin d} (hj : j ≠ k) (t : ℝ) :
    shearCoeff k (fun i => A i k) (fun _ => A) t k j = 0 := by
  simp only [shearCoeff, Matrix.of_apply, shearMat_apply, shearVec]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    hj, ite_false, add_zero]
  simp only [hsym k j]
  field_simp
  ring

/-- The coefficient after the conormal shear, `S A Sᵀ`. -/
noncomputable def conormalCoeff {n : ℕ} (k : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  shearCoeff k (fun i => A i k) (fun _ => A) 0

/-- The tangential part `m′ = S ℓ / ℓ^k − e_k` of the direction after the conormal shear. -/
noncomputable def conormalDir {n : ℕ} (k : Fin n) (A : Matrix (Fin n) (Fin n) ℝ)
    (ℓ : Fin n → ℝ) : Fin n → ℝ :=
  fun j => (shearMat k (fun i => A i k) (-1)).mulVec ℓ j / ℓ k -
    (Pi.single k (1 : ℝ) : Fin n → ℝ) j

theorem conormalDir_self {n : ℕ} (k : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) {ℓ : Fin n → ℝ}
    (hℓ : ℓ k ≠ 0) : conormalDir k A ℓ k = 0 := by
  simp [conormalDir, shearMat_mulVec_self, div_self hℓ]

theorem conormalCoeff_row {n : ℕ} {k : Fin n} {A : Matrix (Fin n) (Fin n) ℝ}
    (hsym : ∀ i j, A i j = A j i) (hkk : A k k ≠ 0) {j : Fin n} (hj : j ≠ k) :
    conormalCoeff k A k j = 0 :=
  shearCoeff_conormal_row hsym hkk hj 0

/-- **Transfer of the oblique estimate through the conormal shear.** If the estimate holds with
constant `N₀` for the block-diagonal coefficient `conormalCoeff k A` and the direction
`e_k + conormalDir k A ℓ`, it holds for `A` and `ℓ` with constant `(1 + C) N₀`, `C` the shear
constant. -/
theorem oblique_estimate_shear {p : ℝ≥0∞} (hp : 1 < p) (k : Fin (d + 1))
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) {ℓ : Fin (d + 1) → ℝ} (hℓ : ℓ k ≠ 0)
    {N₀ : ℝ≥0∞}
    (hest : ∀ lam : ℝ, 0 < lam → ∀ u ut ux uxx,
      IsW12pSobolev p (halfSpace (d + 1) ⊥) u ut ux uxx →
      (fun z => u (linX (obliqueRefl k (Pi.single k 1 + conormalDir k A ℓ)) z))
        =ᵐ[volume.restrict (halfSpace (d + 1) ⊥)] u →
      eLpNorm ut p (volume.restrict (neumannCyl k ⊥)) +
          eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k ⊥)) +
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k ⊥)) ≤
        N₀ * eLpNorm (fun z => modelOp (fun _ => conormalCoeff k A) uxx z + ut z -
          (lam : ℂ) * u z) p (volume.restrict (neumannCyl k ⊥)))
    (lam : ℝ) (hlam : 0 < lam) (u ut : ℝ × (Fin (d + 1) → ℝ) → ℂ)
    (ux : Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ)
    (uxx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ)
    (hu : IsW12pSobolev p (halfSpace (d + 1) ⊥) u ut ux uxx)
    (hinv : (fun z => u (linX (obliqueRefl k ℓ) z)) =ᵐ[volume.restrict (halfSpace (d + 1) ⊥)] u) :
    eLpNorm ut p (volume.restrict (neumannCyl k ⊥)) +
        eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k ⊥)) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k ⊥)) ≤
      (1 + ENNReal.ofReal (shearConst k (fun i => A i k))) * N₀ *
        eLpNorm (fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) p
          (volume.restrict (neumannCyl k ⊥)) := by
  set w : Fin (d + 1) → ℝ := fun i => A i k
  set Ã : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := conormalCoeff k A
  set ℓ' : Fin (d + 1) → ℝ := (shearMat k w (-1)).mulVec ℓ
  have hℓ'k : ℓ' k = ℓ k := shearMat_mulVec_self k w (-1) ℓ
  set m' : Fin (d + 1) → ℝ := conormalDir k A ℓ
  have hR' : obliqueRefl k (Pi.single k 1 + m') = obliqueRefl k ℓ' := by
    have e : Pi.single k 1 + m' = (ℓ k)⁻¹ • ℓ' := by
      funext j; simp [m', conormalDir, ℓ', w, div_eq_inv_mul]
    rw [e, obliqueRefl_smul k ℓ' (inv_ne_zero hℓ)]
  have hp1 : 1 ≤ p := hp.le
  have hSSi := shear_mul_inv k w
  have hSiS := shear_inv_mul k w
  have dS := abs_det_shearMat k w (-1)
  have dSi := abs_det_shearMat k w 1
  have pQS : linX (shearMat k w (-1)) ⁻¹' neumannCyl k ⊥ = neumannCyl k ⊥ :=
    preimage_shear_neumannCyl k w _ ⊥
  have pQSi : linX (shearMat k w 1) ⁻¹' neumannCyl k ⊥ = neumannCyl k ⊥ :=
    preimage_shear_neumannCyl k w _ ⊥
  have pHSi : linX (shearMat k w 1) ⁻¹' halfSpace (d + 1) ⊥ = halfSpace (d + 1) ⊥ :=
    preimage_shear_halfSpace k w _ ⊥
  have hQH : volume.restrict (neumannCyl k ⊥) ≤ volume.restrict (halfSpace (d + 1) ⊥) :=
    Measure.restrict_mono (neumannCyl_subset k ⊥) le_rfl
  obtain ⟨hw, hrel⟩ := shear_transfer hp1 k w hu
  set wxx := hessComp (shearMat k w 1) uxx with hwxx
  -- invariance of `u ∘ S⁻¹` under `R_{ℓ'}`
  have hconj : ∀ z, linX (shearMat k w 1) (linX (obliqueRefl k ℓ') z) =
      linX (obliqueRefl k ℓ) (linX (shearMat k w 1) z) := fun z => by
    have hℓ1 : (shearMat k w 1).mulVec ℓ' = ℓ := by
      rw [Matrix.mulVec_mulVec, hSiS, Matrix.one_mulVec]
    have hℓ'0 : ℓ' k ≠ 0 := hℓ'k ▸ hℓ
    simp only [linX, Prod.mk.injEq, true_and]
    rw [shear_obliqueRefl_conj k w 1 hℓ'0, hℓ1]
  have hinv' : (fun z => u (linX (shearMat k w 1) (linX (obliqueRefl k (Pi.single k 1 + m'))
      z))) =ᵐ[volume.restrict (halfSpace (d + 1) ⊥)] fun z => u (linX (shearMat k w 1) z) := by
    have h := ae_comp_linX hSiS hSSi dSi (halfSpace (d + 1) ⊥) hinv
    rw [pHSi] at h
    filter_upwards [h] with z hz
    rw [hR', hconj]
    exact hz
  have est := hest lam hlam _ _ _ _ hw hinv'
  set c := shearConst k w with hc
  have hc0 : 0 ≤ c := shearConst_nonneg k w
  have n1 : eLpNorm (fun z => ut (linX (shearMat k w 1) z)) p
      (volume.restrict (neumannCyl k ⊥)) = eLpNorm ut p (volume.restrict (neumannCyl k ⊥)) := by
    rw [← eLpNorm_comp_linX hSiS hSSi dSi (neumannCyl k ⊥) ut p, pQSi]
  have n3 : eLpNorm (fun z => u (linX (shearMat k w 1) z)) p
      (volume.restrict (neumannCyl k ⊥)) = eLpNorm u p (volume.restrict (neumannCyl k ⊥)) := by
    rw [← eLpNorm_comp_linX hSiS hSSi dSi (neumannCyl k ⊥) u p, pQSi]
  have n2 : eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k ⊥)) ≤
      ENNReal.ofReal c * eLpNorm (hessNorm wxx) p (volume.restrict (neumannCyl k ⊥)) := by
    have hb : ∀ᵐ z ∂volume.restrict (neumannCyl k ⊥),
        ‖hessNorm uxx z‖ ≤ ‖(c • fun y => hessNorm wxx (linX (shearMat k w (-1)) y)) z‖ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (neumannCyl_subset k ⊥)
        (ae_all_iff.2 fun i => ae_all_iff.2 fun j => hrel i j)] with z hz
      have hz' : hessNorm uxx z = hessNorm (hessComp (shearMat k w (-1)) wxx) z := by
        unfold hessNorm; simp only [hz]
      have h0 : 0 ≤ hessNorm uxx z := Real.sqrt_nonneg _
      have h1 : 0 ≤ c * hessNorm wxx (linX (shearMat k w (-1)) z) :=
        mul_nonneg hc0 (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, Pi.smul_apply, smul_eq_mul,
        abs_of_nonneg h1, hz']
      exact hessNorm_hessComp_le (shearMat k w (-1)) wxx z
    have hm : AEStronglyMeasurable (hessNorm uxx) (volume.restrict (neumannCyl k ⊥)) :=
      aestronglyMeasurable_hessNorm' fun i j =>
        (hu.2.2.2.1 i j).aestronglyMeasurable.mono_measure hQH
    refine (eLpNorm_mono_ae hm hb).trans (le_of_eq ?_)
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc0]
    congr 1
    rw [← eLpNorm_comp_linX hSSi hSiS dS (neumannCyl k ⊥) (hessNorm wxx) p, pQS]
  have n4 : eLpNorm (fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) p
        (volume.restrict (neumannCyl k ⊥)) =
      eLpNorm (fun z => modelOp (fun _ => Ã) wxx z + ut (linX (shearMat k w 1) z) -
        (lam : ℂ) * u (linX (shearMat k w 1) z)) p (volume.restrict (neumannCyl k ⊥)) := by
    rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset (neumannCyl_subset k ⊥)
      (shear_resid hp1 k w (fun _ => A) lam hu))]
    have h := eLpNorm_comp_linX hSSi hSiS dS (neumannCyl k ⊥) (p := p)
      (fun y => modelOp (fun _ => Ã) wxx y + ut (linX (shearMat k w 1) y) -
        (lam : ℂ) * u (linX (shearMat k w 1) y))
    rw [pQS] at h
    exact h
  set Aa := eLpNorm (fun z => ut (linX (shearMat k w 1) z)) p (volume.restrict (neumannCyl k ⊥))
  set B := eLpNorm (hessNorm wxx) p (volume.restrict (neumannCyl k ⊥))
  set E := ENNReal.ofReal lam * eLpNorm (fun z => u (linX (shearMat k w 1) z)) p
    (volume.restrict (neumannCyl k ⊥))
  calc eLpNorm ut p (volume.restrict (neumannCyl k ⊥)) +
        eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k ⊥)) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k ⊥))
      ≤ Aa + ENNReal.ofReal c * B + E := by
        rw [← n1, ← n3]; gcongr
    _ = (Aa + E) + ENNReal.ofReal c * B := by ring
    _ ≤ (Aa + B + E) + ENNReal.ofReal c * (Aa + B + E) := by
        refine add_le_add (add_le_add le_self_add le_rfl) ?_
        gcongr
        exact le_add_self.trans le_self_add
    _ = (1 + ENNReal.ofReal c) * (Aa + B + E) := by ring
    _ ≤ (1 + ENNReal.ofReal c) * (N₀ * eLpNorm (fun z =>
          modelOp (fun _ => Ã) wxx z + ut (linX (shearMat k w 1) z) -
            (lam : ℂ) * u (linX (shearMat k w 1) z)) p
          (volume.restrict (neumannCyl k ⊥))) := by gcongr
    _ = _ := by rw [← n4]; ring

/-- **The oblique estimate for an arbitrary constant coefficient and direction** (`T = −∞`). -/
theorem oblique_estimate_const_bot {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (k : Fin (d + 1)) {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : IsCh4Coeff κ (fun _ => A)) {ℓ : Fin (d + 1) → ℝ} (hℓ : ℓ k ≠ 0) :
    ∃ N : ℝ≥0∞, N ≠ ∞ ∧ ∀ lam : ℝ, 0 < lam →
      ∀ u ut ux uxx, IsW12pSobolev p (halfSpace (d + 1) ⊥) u ut ux uxx →
      (fun z => u (linX (obliqueRefl k ℓ) z)) =ᵐ[volume.restrict (halfSpace (d + 1) ⊥)] u →
      eLpNorm ut p (volume.restrict (neumannCyl k ⊥)) +
          eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k ⊥)) +
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k ⊥)) ≤
        N * eLpNorm (fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) p
          (volume.restrict (neumannCyl k ⊥)) := by
  have hkk : A k k ≠ 0 := (hκ.1.trans_le (coeff_kk_le hA k 0).1).ne'
  have hsym : ∀ i j, A i j = A j i := fun i j => hA.2.1 0 i j
  have hÃ : IsCh4Coeff (κ / shearEllK k (fun i => A i k)) (fun _ => conormalCoeff k A) :=
    isCh4Coeff_shearCoeff hκ.1 hA k (fun i => A i k)
  have hκ' := shearCoeff_kappa_lt_one hκ k (fun i => A i k)
  obtain ⟨N₀, hN₀, hest⟩ := oblique_estimate_bot hκ' hp hp' k (conormalDir k A ℓ)
    (conormalDir_self k A hℓ)
  exact ⟨(1 + ENNReal.ofReal (shearConst k (fun i => A i k))) * N₀,
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩) hN₀,
    oblique_estimate_shear hp k A hℓ
      (hest (conormalCoeff k A) hÃ fun j hj => conormalCoeff_row hsym hkk hj)⟩

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
