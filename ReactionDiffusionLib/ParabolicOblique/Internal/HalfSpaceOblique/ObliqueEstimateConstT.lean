/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueEstimateT
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueEstimateConstUnif

/-!
# The oblique estimate on `ℝ^{d+2}_T` for every constant coefficient and direction

Our own result: `oblique_estimate_shear` and `oblique_estimate_const_bot_unif` for every
`T ∈ [−∞, ∞)` (`oblique_estimate_shear_all`, `oblique_estimate_const_all_unif`); same proofs,
with `oblique_estimate_all_unif`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Transfer of the oblique estimate through the conormal shear.** If the estimate holds with
constant `N₀` for the block-diagonal coefficient `conormalCoeff k A` and the direction
`e_k + conormalDir k A ℓ`, it holds for `A` and `ℓ` with constant `(1 + C) N₀`, `C` the shear
constant. -/
theorem oblique_estimate_shear_all {p : ℝ≥0∞} (hp : 1 < p) (k : Fin (d + 1)) (T : WithBot ℝ)
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) {ℓ : Fin (d + 1) → ℝ} (hℓ : ℓ k ≠ 0)
    {N₀ : ℝ≥0∞}
    (hest : ∀ lam : ℝ, 0 < lam → ∀ u ut ux uxx,
      IsW12pSobolev p (halfSpace (d + 1) T) u ut ux uxx →
      (fun z => u (linX (obliqueRefl k (Pi.single k 1 + conormalDir k A ℓ)) z))
        =ᵐ[volume.restrict (halfSpace (d + 1) T)] u →
      eLpNorm ut p (volume.restrict (neumannCyl k T)) +
          eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k T)) +
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k T)) ≤
        N₀ * eLpNorm (fun z => modelOp (fun _ => conormalCoeff k A) uxx z + ut z -
          (lam : ℂ) * u z) p (volume.restrict (neumannCyl k T)))
    (lam : ℝ) (hlam : 0 < lam) (u ut : ℝ × (Fin (d + 1) → ℝ) → ℂ)
    (ux : Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ)
    (uxx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ)
    (hu : IsW12pSobolev p (halfSpace (d + 1) T) u ut ux uxx)
    (hinv : (fun z => u (linX (obliqueRefl k ℓ) z)) =ᵐ[volume.restrict (halfSpace (d + 1) T)] u) :
    eLpNorm ut p (volume.restrict (neumannCyl k T)) +
        eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k T)) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k T)) ≤
      (1 + ENNReal.ofReal (shearConst k (fun i => A i k))) * N₀ *
        eLpNorm (fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) p
          (volume.restrict (neumannCyl k T)) := by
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
  have pQS : linX (shearMat k w (-1)) ⁻¹' neumannCyl k T = neumannCyl k T :=
    preimage_shear_neumannCyl k w _ T
  have pQSi : linX (shearMat k w 1) ⁻¹' neumannCyl k T = neumannCyl k T :=
    preimage_shear_neumannCyl k w _ T
  have pHSi : linX (shearMat k w 1) ⁻¹' halfSpace (d + 1) T = halfSpace (d + 1) T :=
    preimage_shear_halfSpace k w _ T
  have hQH : volume.restrict (neumannCyl k T) ≤ volume.restrict (halfSpace (d + 1) T) :=
    Measure.restrict_mono (neumannCyl_subset k T) le_rfl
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
      z))) =ᵐ[volume.restrict (halfSpace (d + 1) T)] fun z => u (linX (shearMat k w 1) z) := by
    have h := ae_comp_linX hSiS hSSi dSi (halfSpace (d + 1) T) hinv
    rw [pHSi] at h
    filter_upwards [h] with z hz
    rw [hR', hconj]
    exact hz
  have est := hest lam hlam _ _ _ _ hw hinv'
  set c := shearConst k w with hc
  have hc0 : 0 ≤ c := shearConst_nonneg k w
  have n1 : eLpNorm (fun z => ut (linX (shearMat k w 1) z)) p
      (volume.restrict (neumannCyl k T)) = eLpNorm ut p (volume.restrict (neumannCyl k T)) := by
    rw [← eLpNorm_comp_linX hSiS hSSi dSi (neumannCyl k T) ut p, pQSi]
  have n3 : eLpNorm (fun z => u (linX (shearMat k w 1) z)) p
      (volume.restrict (neumannCyl k T)) = eLpNorm u p (volume.restrict (neumannCyl k T)) := by
    rw [← eLpNorm_comp_linX hSiS hSSi dSi (neumannCyl k T) u p, pQSi]
  have n2 : eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k T)) ≤
      ENNReal.ofReal c * eLpNorm (hessNorm wxx) p (volume.restrict (neumannCyl k T)) := by
    have hb : ∀ᵐ z ∂volume.restrict (neumannCyl k T),
        ‖hessNorm uxx z‖ ≤ ‖(c • fun y => hessNorm wxx (linX (shearMat k w (-1)) y)) z‖ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (neumannCyl_subset k T)
        (ae_all_iff.2 fun i => ae_all_iff.2 fun j => hrel i j)] with z hz
      have hz' : hessNorm uxx z = hessNorm (hessComp (shearMat k w (-1)) wxx) z := by
        unfold hessNorm; simp only [hz]
      have h0 : 0 ≤ hessNorm uxx z := Real.sqrt_nonneg _
      have h1 : 0 ≤ c * hessNorm wxx (linX (shearMat k w (-1)) z) :=
        mul_nonneg hc0 (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, Pi.smul_apply, smul_eq_mul,
        abs_of_nonneg h1, hz']
      exact hessNorm_hessComp_le (shearMat k w (-1)) wxx z
    have hm : AEStronglyMeasurable (hessNorm uxx) (volume.restrict (neumannCyl k T)) :=
      aestronglyMeasurable_hessNorm' fun i j =>
        (hu.2.2.2.1 i j).aestronglyMeasurable.mono_measure hQH
    refine (eLpNorm_mono_ae hm hb).trans (le_of_eq ?_)
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc0]
    congr 1
    rw [← eLpNorm_comp_linX hSSi hSiS dS (neumannCyl k T) (hessNorm wxx) p, pQS]
  have n4 : eLpNorm (fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) p
        (volume.restrict (neumannCyl k T)) =
      eLpNorm (fun z => modelOp (fun _ => Ã) wxx z + ut (linX (shearMat k w 1) z) -
        (lam : ℂ) * u (linX (shearMat k w 1) z)) p (volume.restrict (neumannCyl k T)) := by
    rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset (neumannCyl_subset k T)
      (shear_resid hp1 k w (fun _ => A) lam hu))]
    have h := eLpNorm_comp_linX hSSi hSiS dS (neumannCyl k T) (p := p)
      (fun y => modelOp (fun _ => Ã) wxx y + ut (linX (shearMat k w 1) y) -
        (lam : ℂ) * u (linX (shearMat k w 1) y))
    rw [pQS] at h
    exact h
  set Aa := eLpNorm (fun z => ut (linX (shearMat k w 1) z)) p (volume.restrict (neumannCyl k T))
  set B := eLpNorm (hessNorm wxx) p (volume.restrict (neumannCyl k T))
  set E := ENNReal.ofReal lam * eLpNorm (fun z => u (linX (shearMat k w 1) z)) p
    (volume.restrict (neumannCyl k T))
  calc eLpNorm ut p (volume.restrict (neumannCyl k T)) +
        eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k T)) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k T))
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
          (volume.restrict (neumannCyl k T))) := by gcongr
    _ = _ := by rw [← n4]; ring

/-- **The oblique estimate with a constant independent of `A` and `T`.** -/
theorem oblique_estimate_const_all_unif {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (k : Fin (d + 1)) {ℓ : Fin (d + 1) → ℝ} (hℓ : ℓ k ≠ 0) :
    ∃ N : ℝ≥0∞, N ≠ ∞ ∧ ∀ A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      IsCh4Coeff κ (fun _ => A) → ∀ lam : ℝ, 0 < lam → ∀ T : WithBot ℝ,
      ∀ u ut ux uxx, IsW12pSobolev p (halfSpace (d + 1) T) u ut ux uxx →
      (fun z => u (linX (obliqueRefl k ℓ) z)) =ᵐ[volume.restrict (halfSpace (d + 1) T)] u →
      eLpNorm ut p (volume.restrict (neumannCyl k T)) +
          eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k T)) +
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k T)) ≤
        N * eLpNorm (fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) p
          (volume.restrict (neumannCyl k T)) := by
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
  obtain ⟨N₀, hN₀, hest⟩ := oblique_estimate_all_unif hκ₁ hp hp' k hM
  refine ⟨(1 + ENNReal.ofReal C₁) * N₀,
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩) hN₀,
    fun A hA lam hlam T u ut ux uxx hu hinv => ?_⟩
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
  have h := oblique_estimate_shear_all hp k T A hℓ (N₀ := N₀)
    (fun lam hlam u ut ux uxx hu hi => hest (conormalDir k A ℓ) (conormalDir_self k A hℓ)
      htan hsum (conormalCoeff k A) hÃ (fun j hj => conormalCoeff_row hsym hkk0 hj)
      lam hlam T u ut ux uxx hu hi) lam hlam u ut ux uxx hu hinv
  refine h.trans ?_
  gcongr

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
