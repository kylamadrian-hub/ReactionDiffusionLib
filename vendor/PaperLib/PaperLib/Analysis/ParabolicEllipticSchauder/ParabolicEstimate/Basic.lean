module

public import PaperLib.Analysis.Holder.Equiv
public import TauCeti.Analysis.PDE.Parabolic.Holder.Operator

import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicEstimate.Localization
import TauCeti.Analysis.PDE.Parabolic.Holder.Cutoff
import TauCeti.Analysis.PDE.Parabolic.Holder.Freezing
import TauCeti.Analysis.PDE.Parabolic.Holder.Localization
import TauCeti.Analysis.PDE.Parabolic.Holder.Patching

/-!
# Global Forward Variable-Coefficient Parabolic Schauder Estimates

This module proves the global variable-coefficient forward parabolic Schauder a priori estimates on
closed Euclidean space-time slabs `ℝⁿ × [t₀, t₁]` (`EuclideanSpace ℝ ι`, `0 < α < 1`, `t₀ < t₁`)
in `TauCeti.ParabolicC2HolderSpace`:

1. **Uncoerced global Schauder estimate** (`exists_norm_le_euclideanParabolicOperatorL_add_valueL`
   and its max-norm `C2HolderSpace` trace companion `_c2`): combines the Stage-1 cutoff radius and
   freezing absorption helpers from
   `PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicEstimate.Localization` with Stage-2
   commutator absorption and global patching (`norm_le_of_forall_eqOn_ball`) to bound `‖u‖` by
   `C * (‖P u‖ + ‖u.spatialTrace t₀‖ + ‖valueL u‖)` uniformly over the `(lam, Lam, M_coeff, T_max)`
   operator class.
2. **Forward Cauchy Schauder estimate**
   (`exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate`, `_c2`, and the single-operator
   specialization `exists_norm_le_of_euclideanParabolicOperatorL`): eliminates
   `‖valueL u‖` via the whole-space parabolic maximum principle
   (`abs_le_exp_mul_mul_add_mul_of_abs_euclideanParabolicOperatorL_le`), and supplies the reusable
   fixed-coefficient bound helper `coeff_bounds_of_fixed`.

## Main declarations

* `TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_add_valueL`: uniform
  global variable-coefficient uncoerced parabolic Schauder estimate with `‖valueL u‖` remainder.
* `TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_add_valueL_c2`:
  `C2HolderSpace` initial-trace companion to the uncoerced estimate.
* `TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate`:
  uniform global variable-coefficient forward Cauchy Schauder estimate eliminating `‖valueL u‖`.
* `TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_c2`:
  `C2HolderSpace` initial-trace companion to the forward Cauchy estimate.
* `TauCeti.ParabolicC2HolderSpace.coeff_bounds_of_fixed`: derives uniform Hölder norm and upper
  ellipticity bounds `M_coeff`, `Lam` from a fixed tuple of Euclidean Hölder coefficients.
* `TauCeti.ParabolicC2HolderSpace.exists_norm_le_of_euclideanParabolicOperatorL`: single-operator
  forward Cauchy Schauder estimate with automatic upper ellipticity, coefficient, and horizon
  bounds.
-/

public section

noncomputable section

namespace TauCeti.ParabolicC2HolderSpace

open Metric Set ParabolicSpaceTime PaperLib.ParabolicC2HolderSpace
open scoped NNReal BoundedContinuousFunction

section ForwardSchauder

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]

private local instance : NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
  inferInstance
private local instance : NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
  inferInstance

attribute [local instance] instNormedAddCommGroupContinuousLinearMapRealId
  instNormedSpaceRealContinuousLinearMapId

private lemma local_piece_bound {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hα : α ≤ 1) {K_const K_BC η₁ η₂ C_frz' C_low' C_χ η_comm K_comm : ℝ}
    (hK_const : 0 ≤ K_const) (hK_BC : 0 ≤ K_BC)
    (hη_half : K_const * (η₁ + K_BC * η₂) ≤ 1 / 2)
    (hC_frz' : 0 ≤ C_frz') (hC_low' : 0 ≤ C_low')
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {p : slab (E := EuclideanSpace ℝ ι) t₀ t₁}
    {χ w u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht}
    (hw : w = (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα χ u)
    (hχ_norm : ‖χ‖ ≤ C_χ) (hχ_Icc : ∀ q, χ q ∈ Icc 0 1)
    (hconst :
      ‖w‖ ≤ K_const *
        (‖euclideanParabolicOperatorL hα
            (fun i j ↦ HolderSpace.const ((Matrix.of fun i' j' ↦ a i' j' p) i j)) 0 0 w‖ +
          ‖w.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖))
    (hfrz :
      ‖spatialOperatorL hα
          (euclideanSecondOrderCoeff a - HolderSpace.const (euclideanSecondOrderCoeff a p)) 0 0 w‖ ≤
        η₁ * ‖w‖ + C_frz' * ‖valueL w‖)
    (hlow :
      ‖valueHolderL hα w‖ + ‖spatialFDerivHolderL hα w‖ ≤ η₂ * ‖w‖ + C_low' * ‖valueL w‖)
    (hBC_le : ‖euclideanFirstOrderCoeff b‖ + ‖euclideanZerothOrderCoeff c‖ ≤ K_BC)
    (hcomm :
      ‖parabolicOperatorL hα (euclideanSecondOrderCoeff a) (euclideanFirstOrderCoeff b)
          (euclideanZerothOrderCoeff c) w -
        (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hα χ)
          (parabolicOperatorL hα (euclideanSecondOrderCoeff a) (euclideanFirstOrderCoeff b)
            (euclideanZerothOrderCoeff c) u)‖ ≤
        η_comm * ‖u‖ + K_comm * ‖valueL u‖) :
    ‖w‖ ≤
      2 * K_const *
        (24 * C_χ * ‖euclideanParabolicOperatorL hα a b c u‖ +
          η_comm * ‖u‖ +
          (C_frz' + K_BC * C_low' + K_comm) * ‖valueL u‖ +
          1200 * C_χ * ‖u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖) := by
  have hloc := norm_localized_le_of_frozen_and_comm hα hK_const hK_BC
    hη_half (by norm_num : (1 / 2 : ℝ) < 1) hC_frz' hC_low' hw hχ_Icc hconst hfrz hlow hBC_le
    (by simpa only [euclideanParabolicOperatorL_def] using hcomm)
  have hvalχ : ‖valueHolderL hα χ‖ ≤ 24 * C_χ := by
    have h := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα χ
    linarith [norm_nonneg (spatialFDerivHolderL hα χ)]
  have htr_p : ‖w.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖ ≤
      1200 * C_χ * ‖u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖ := by
    have h1 : ‖w.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖ ≤
        36 * ‖χ‖ * ‖u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖ :=
      hw ▸ norm_spatialTrace_compParabolicC2Holder₂_le hα χ u ⟨t₀, left_mem_Icc.2 ht.le⟩
    have h2 : 36 * ‖χ‖ ≤ 1200 * C_χ := by linarith [norm_nonneg χ]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hinv : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  rw [hinv] at hloc
  have hmul_val : ‖valueHolderL hα χ‖ * ‖euclideanParabolicOperatorL hα a b c u‖ ≤
      24 * C_χ * ‖euclideanParabolicOperatorL hα a b c u‖ :=
    mul_le_mul_of_nonneg_right hvalχ (norm_nonneg _)
  refine hloc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith

/-- **Global variable-coefficient uncoerced parabolic Schauder estimate.** For `0 < α < 1`,
ellipticity bounds `0 < lam` and `Lam`, coefficient Hölder bound `0 ≤ M_coeff`, and maximum
duration `0 ≤ T_max`, there exists `C > 0` depending only on `ι`, `α`, `lam`, `Lam`, `M_coeff`,
and `T_max` such that on every closed slab `ℝⁿ × [t₀, t₁]` (`t₀ < t₁`, `t₁ - t₀ ≤ T_max`), every
uniformly parabolic operator `P u = ∂ₜ u - aⁱʲ ∂ᵢ∂ⱼ u - bⁱ ∂ᵢ u - c u` in the class satisfies
`‖u‖ ≤ C * (‖P u‖ + ‖u.spatialTrace t₀‖ + ‖valueL u‖)`. -/
theorem exists_norm_le_euclideanParabolicOperatorL_add_valueL
    (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ)
    {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ M_coeff) →
        (∀ i, ‖b i‖ ≤ M_coeff) →
        ‖c‖ ≤ M_coeff →
        ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          ‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα1.le a b c u‖ +
            ‖u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖ + ‖valueL u‖) := by
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_const_slab (ι := ι) hα hα1 (Lam := Lam) hlam
  let K_const : ℝ := (C₀ + 1) * (1 + T_max)
  have hK_const_pos : 0 < K_const := by positivity
  let K_A : ℝ := (Fintype.card ι : ℝ) ^ 2 * M_coeff
  let K_B : ℝ := (Fintype.card ι : ℝ) * M_coeff
  let K_BC : ℝ := K_B + M_coeff + 1
  have hK_A_nonneg : 0 ≤ K_A := by positivity
  have hK_B_nonneg : 0 ≤ K_B := by positivity
  have hK_BC_pos : 0 < K_BC := by positivity
  -- Stage 1: Choose tolerances `η₁, η₂ > 0` and cutoff radius `ρ > 0` BEFORE patching!
  let η₁ : ℝ := 1 / (4 * K_const)
  let η₂ : ℝ := 1 / (4 * K_const * K_BC)
  have hη₁ : 0 < η₁ := by positivity
  have hη₂ : 0 < η₂ := by positivity
  obtain ⟨r₀, hr₀, C_frz, hfrz⟩ :=
    exists_norm_spatialOperatorL_sub_const_apply_le (E := EuclideanSpace ℝ ι) (F := ℝ) hα hα1.le
      K_A.toNNReal hη₁
  obtain ⟨C_low, hlow⟩ :=
    exists_norm_valueHolderL_add_norm_spatialFDerivHolderL_le (E := EuclideanSpace ℝ ι) (F := ℝ)
      hα1 hη₂
  let ρ : ℝ := r₀ / 3
  have hρ : 0 < ρ := by positivity
  have h2ρ_nonneg : 0 ≤ 2 * ρ := by positivity
  have h2ρ_le : 2 * ρ ≤ r₀ := by dsimp only [ρ]; linarith
  obtain ⟨C_χ, hC_χ_nonneg, hcutoff⟩ :=
    exists_cutoff_family (E := EuclideanSpace ℝ ι) hα1.le hρ
  -- Stage 2: With `ρ` and `C_χ` fixed, choose commutator tolerance `η_comm` against `P_ρ`.
  let P_ρ : ℝ := 6 + 4 * (ρ / 2) ^ (-(α : ℝ))
  have hP_ρ_pos : 0 < P_ρ := by positivity
  let M_cut : ℝ := (1 + K_A + 24 * (K_B + 2 * K_A)) * C_χ
  have hM_cut_nonneg : 0 ≤ M_cut := by positivity
  let η_comm : ℝ := 1 / (4 * P_ρ * K_const)
  have hη_comm : 0 < η_comm := by positivity
  obtain ⟨K_comm, hK_comm_nonneg, hcomm⟩ :=
    exists_norm_parabolicOperatorL_mul_sub_mul_parabolicOperatorL_le (E := EuclideanSpace ℝ ι)
      hα1 hM_cut_nonneg hη_comm
  let C_frz' : ℝ := max C_frz 0
  let C_low' : ℝ := max C_low 0
  let C_val : ℝ := C_frz' + K_BC * C_low' + K_comm
  have hC_val_nonneg : 0 ≤ C_val := by positivity
  let C_rhs : ℝ := max (24 * C_χ) (max (1200 * C_χ) C_val) + 1
  have hC_rhs_pos : 0 < C_rhs := by positivity
  have hη_half : K_const * (η₁ + K_BC * η₂) = 1 / 2 := by
    dsimp only [η₁, η₂]
    field_simp [hK_const_pos.ne', hK_BC_pos.ne']
    ring
  have hcomm_half : P_ρ * (2 * K_const * η_comm) = 1 / 2 := by
    dsimp only [η_comm]
    field_simp [hP_ρ_pos.ne', hK_const_pos.ne']
    ring
  refine ⟨4 * P_ρ * K_const * C_rhs, by positivity,
    fun {t₀ t₁} ht hT a b c ha_low ha_high ha_norm hb_norm hc_norm u ↦ ?_⟩
  obtain ⟨χ, hχ_norm, hχ_Icc, hχ_one, hχ_zero⟩ := hcutoff t₀ t₁ ht
  have hA_norm : ‖euclideanSecondOrderCoeff a‖ ≤ K_A :=
    norm_euclideanSecondOrderCoeff_le_card_sq_mul hM a ha_norm
  have hB_norm : ‖euclideanFirstOrderCoeff b‖ ≤ K_B :=
    norm_euclideanFirstOrderCoeff_le_card_mul hM b hb_norm
  have hC_norm : ‖euclideanZerothOrderCoeff c‖ ≤ M_coeff :=
    norm_euclideanZerothOrderCoeff_le_of_norm_le hM c hc_norm
  have hA_semi :
      nnHolderNorm α (euclideanSecondOrderCoeff a : slab (E := EuclideanSpace ℝ ι) t₀ t₁ → _) ≤
        K_A.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal K_A hK_A_nonneg,
      ← HolderSpace.coe_toBoundedContinuousFunction]
    exact (HolderSpace.nnHolderNorm_le _).trans hA_norm
  have hBC_le : ‖euclideanFirstOrderCoeff b‖ + ‖euclideanZerothOrderCoeff c‖ ≤ K_BC := by
    dsimp only [K_BC]
    linarith
  have hK_const_ge : C₀ * (1 + (t₁ - t₀)) ≤ K_const := by
    dsimp only [K_const]
    have h1 : 0 ≤ 1 + (t₁ - t₀) := by linarith
    exact mul_le_mul (by linarith) (by linarith) h1 (by positivity)
  have hlocal : ∀ p : slab (E := EuclideanSpace ℝ ι) t₀ t₁,
      ‖(ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα1.le (χ p) u‖ ≤
        2 * K_const * (24 * C_χ * ‖euclideanParabolicOperatorL hα1.le a b c u‖ +
          η_comm * ‖u‖ + C_val * ‖valueL u‖ +
          1200 * C_χ * ‖u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖) := fun p ↦
    local_piece_bound hα1.le hK_const_pos.le hK_BC_pos.le hη_half.le
      (le_max_right _ _) (le_max_right _ _) rfl (hχ_norm p) (hχ_Icc p)
      ((hC₀ ht _ (ha_low p) (ha_high p) _).trans
        (mul_le_mul_of_nonneg_right hK_const_ge (by positivity)))
      ((hfrz (euclideanSecondOrderCoeff a) p _ hA_semi h2ρ_nonneg h2ρ_le
          (spatialSecondFDerivL_mul_eq_zero_of_lt_dist hα1.le
            (fun q hq ↦ hχ_zero p q hq.le))).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))))
      ((hlow _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))))
      hBC_le
      (hcomm (euclideanSecondOrderCoeff a) (euclideanFirstOrderCoeff b)
        (euclideanZerothOrderCoeff c) (χ p)
        ((norm_commutator_coeff_le hα1.le (euclideanSecondOrderCoeff a)
          (euclideanFirstOrderCoeff b) (χ p)).trans
          (mul_le_mul (by linarith) (hχ_norm p) (norm_nonneg _) (by positivity))) u)
  have hpatch := norm_le_of_forall_eqOn_ball (f := u) (r := ρ / 2) (by positivity) fun p ↦
    ⟨(ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα1.le (χ p) u, hlocal p, fun q hq ↦ by
      rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
        hχ_one p q hq, one_mul]⟩
  let Pu := euclideanParabolicOperatorL hα1.le a b c u
  let t_init : Icc t₀ t₁ := ⟨t₀, left_mem_Icc.2 ht.le⟩
  have hpatch' : ‖u‖ ≤ P_ρ * (2 * K_const *
      (24 * C_χ * ‖Pu‖ + η_comm * ‖u‖ + C_val * ‖valueL u‖ +
        1200 * C_χ * ‖u.spatialTrace t_init‖)) := hpatch
  have hexpand : P_ρ * (2 * K_const *
      (24 * C_χ * ‖Pu‖ + η_comm * ‖u‖ + C_val * ‖valueL u‖ +
        1200 * C_χ * ‖u.spatialTrace t_init‖)) =
      P_ρ * (2 * K_const * η_comm) * ‖u‖ + 2 * P_ρ * K_const *
        (24 * C_χ * ‖Pu‖ + 1200 * C_χ * ‖u.spatialTrace t_init‖ + C_val * ‖valueL u‖) := by ring
  rw [hexpand, hcomm_half] at hpatch'
  have hu_abs : ‖u‖ ≤ 4 * P_ρ * K_const *
      (24 * C_χ * ‖Pu‖ + 1200 * C_χ * ‖u.spatialTrace t_init‖ + C_val * ‖valueL u‖) := by
    linarith
  have h1 : 24 * C_χ * ‖Pu‖ ≤ C_rhs * ‖Pu‖ :=
    mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (by dsimp only [C_rhs]; linarith)) (norm_nonneg Pu)
  have h2 : 1200 * C_χ * ‖u.spatialTrace t_init‖ ≤ C_rhs * ‖u.spatialTrace t_init‖ :=
    mul_le_mul_of_nonneg_right
      (((le_max_left _ _).trans (le_max_right _ _)).trans (by dsimp only [C_rhs]; linarith))
      (norm_nonneg (u.spatialTrace t_init))
  have h3 : C_val * ‖valueL u‖ ≤ C_rhs * ‖valueL u‖ :=
    mul_le_mul_of_nonneg_right
      (((le_max_right _ _).trans (le_max_right _ _)).trans (by dsimp only [C_rhs]; linarith))
      (norm_nonneg (valueL u))
  have hinner : 24 * C_χ * ‖Pu‖ + 1200 * C_χ * ‖u.spatialTrace t_init‖ + C_val * ‖valueL u‖ ≤
      C_rhs * (‖Pu‖ + ‖u.spatialTrace t_init‖ + ‖valueL u‖) := by
    linarith
  calc ‖u‖ ≤ 4 * P_ρ * K_const *
          (24 * C_χ * ‖Pu‖ + 1200 * C_χ * ‖u.spatialTrace t_init‖ + C_val * ‖valueL u‖) := hu_abs
    _ ≤ 4 * P_ρ * K_const * (C_rhs * (‖Pu‖ + ‖u.spatialTrace t_init‖ + ‖valueL u‖)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 4 * P_ρ * K_const * C_rhs * (‖Pu‖ + ‖u.spatialTrace t_init‖ + ‖valueL u‖) := by ring

/-- Max-norm `C2HolderSpace` initial-trace companion to
`exists_norm_le_euclideanParabolicOperatorL_add_valueL`: bounds `‖u‖` in terms of
`‖CkHolderSpace.equivC2HolderSpaceCLE (u.spatialTrace t₀)‖`. -/
theorem exists_norm_le_euclideanParabolicOperatorL_add_valueL_c2
    (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ)
    {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ M_coeff) →
        (∀ i, ‖b i‖ ≤ M_coeff) →
        ‖c‖ ≤ M_coeff →
        ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          ‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα1.le a b c u‖ +
            ‖CkHolderSpace.equivC2HolderSpaceCLE (u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩)‖ +
            ‖valueL u‖) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_add_valueL (ι := ι) hα hα1 hlam Lam hM hT_max
  refine ⟨3 * C₀, by positivity,
    fun {t₀ t₁} ht hT a b c ha_low ha_high ha_n hb_n hc_n u ↦ ?_⟩
  have hest := hC₀ ht hT a b c ha_low ha_high ha_n hb_n hc_n u
  have htr := CkHolderSpace.norm_le_three_mul_norm_equivC2HolderSpaceCLE
    (u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩)
  nlinarith [norm_nonneg (euclideanParabolicOperatorL hα1.le a b c u), norm_nonneg (valueL u)]

/-- **Global variable-coefficient forward Cauchy Schauder estimate.** Eliminates the lower-order
`‖valueL u‖` term from `exists_norm_le_euclideanParabolicOperatorL_add_valueL` via the whole-space
parabolic maximum principle (`abs_le_exp_mul_mul_add_mul_of_abs_euclideanParabolicOperatorL_le`),
yielding `‖u‖ ≤ C_par * (‖P u‖ + ‖u.spatialTrace t₀‖)` uniformly across the `(lam, Lam, M_coeff,
T_max)` operator class. -/
theorem exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate
    (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ)
    {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C_par : ℝ, 0 < C_par ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ M_coeff) →
        (∀ i, ‖b i‖ ≤ M_coeff) →
        ‖c‖ ≤ M_coeff →
        ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          ‖u‖ ≤ C_par * (‖euclideanParabolicOperatorL hα1.le a b c u‖ +
            ‖u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_add_valueL (ι := ι) hα hα1 hlam Lam hM hT_max
  set K_mp : ℝ := Real.exp (M_coeff * T_max) * (1 + T_max)
  have hK_mp_pos : 0 < K_mp := by positivity
  refine ⟨C * (1 + K_mp), by positivity,
    fun {t₀ t₁} ht hT a b c ha_low ha_high ha_norm hb_norm hc_norm u ↦ ?_⟩
  set Pu := euclideanParabolicOperatorL hα1.le a b c u
  set t_init : Icc t₀ t₁ := ⟨t₀, left_mem_Icc.2 ht.le⟩
  have hval : ‖valueL u‖ ≤ K_mp * (‖Pu‖ + ‖u.spatialTrace t_init‖) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
    rw [valueL_apply, Real.norm_eq_abs]
    have hdeg : ∀ q (ξ : EuclideanSpace ℝ ι),
        0 ≤ (Matrix.of fun i j ↦ a i j q).toQuadraticForm' ξ := fun q ξ ↦
      (mul_nonneg hlam.le (sq_nonneg ‖ξ‖)).trans (ha_low q ξ)
    have hc_le : ∀ q, c q ≤ M_coeff := fun q ↦
      (le_abs_self (c q)).trans ((c.norm_apply_le q).trans hc_norm)
    have hP_pt : ∀ q, |Pu q| ≤ ‖Pu‖ := fun q ↦ by
      simpa [Real.norm_eq_abs] using Pu.norm_apply_le q
    have hinit_pt : ∀ x, |u (slabMk x t_init)| ≤ ‖u.spatialTrace t_init‖ := fun x ↦ by
      simpa [Real.norm_eq_abs] using (u.spatialTrace t_init).norm_apply_le x
    have hmp := abs_le_exp_mul_mul_add_mul_of_abs_euclideanParabolicOperatorL_le hα1.le
      hdeg hc_le hM u hP_pt hinit_pt p
    have hdt_nonneg : 0 ≤ (slabTime p : ℝ) - t₀ := sub_nonneg.2 (slabTime p).2.1
    have hdt_le : (slabTime p : ℝ) - t₀ ≤ T_max :=
      (sub_le_sub_right (slabTime p).2.2 t₀).trans hT
    have hexp : Real.exp (M_coeff * ((slabTime p : ℝ) - t₀)) ≤ Real.exp (M_coeff * T_max) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hdt_le hM)
    have hlin : ‖u.spatialTrace t_init‖ + ((slabTime p : ℝ) - t₀) * ‖Pu‖ ≤
        (1 + T_max) * (‖Pu‖ + ‖u.spatialTrace t_init‖) := by
      nlinarith [norm_nonneg Pu, norm_nonneg (u.spatialTrace t_init)]
    calc |u p|
        ≤ Real.exp (M_coeff * ((slabTime p : ℝ) - t₀)) *
            (‖u.spatialTrace t_init‖ + ((slabTime p : ℝ) - t₀) * ‖Pu‖) := hmp
      _ ≤ Real.exp (M_coeff * T_max) * ((1 + T_max) * (‖Pu‖ + ‖u.spatialTrace t_init‖)) :=
            mul_le_mul hexp hlin (by positivity) (Real.exp_nonneg _)
      _ = K_mp * (‖Pu‖ + ‖u.spatialTrace t_init‖) := by dsimp only [K_mp]; ring
  have hunc := hC ht hT a b c ha_low ha_high ha_norm hb_norm hc_norm u
  calc ‖u‖ ≤ C * (‖Pu‖ + ‖u.spatialTrace t_init‖ + ‖valueL u‖) := hunc
    _ ≤ C * (‖Pu‖ + ‖u.spatialTrace t_init‖ + K_mp * (‖Pu‖ + ‖u.spatialTrace t_init‖)) := by
          gcongr
    _ = C * (1 + K_mp) * (‖Pu‖ + ‖u.spatialTrace t_init‖) := by ring

/-- Max-norm `C2HolderSpace` initial-trace companion to
`exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate`. -/
theorem exists_norm_le_euclideanParabolicOperatorL_c2
    (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ)
    {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C_par : ℝ, 0 < C_par ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ M_coeff) →
        (∀ i, ‖b i‖ ≤ M_coeff) →
        ‖c‖ ≤ M_coeff →
        ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          ‖u‖ ≤ C_par * (‖euclideanParabolicOperatorL hα1.le a b c u‖ +
            ‖CkHolderSpace.equivC2HolderSpaceCLE (u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩)‖) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate (ι := ι) hα hα1 hlam Lam hM hT_max
  refine ⟨3 * C₀, by positivity,
    fun {t₀ t₁} ht hT a b c ha_low ha_high ha_n hb_n hc_n u ↦ ?_⟩
  have hest := hC₀ ht hT a b c ha_low ha_high ha_n hb_n hc_n u
  have htr := CkHolderSpace.norm_le_three_mul_norm_equivC2HolderSpaceCLE
    (u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩)
  nlinarith [norm_nonneg (euclideanParabolicOperatorL hα1.le a b c u)]

/-- Derives a uniform Hölder norm bound `M_coeff ≥ 0` and upper ellipticity constant `Lam` for a
fixed tuple `(a, b, c)` of Euclidean Hölder coefficients on `ℝⁿ × [t₀, t₁]`. -/
lemma coeff_bounds_of_fixed {t₀ t₁ : ℝ}
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    ∃ M_coeff Lam : ℝ, 0 ≤ M_coeff ∧
      (∀ p (ξ : EuclideanSpace ℝ ι),
        (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) ∧
      (∀ i j, ‖a i j‖ ≤ M_coeff) ∧
      (∀ i, ‖b i‖ ≤ M_coeff) ∧
      ‖c‖ ≤ M_coeff := by
  let M_coeff : ℝ := max (∑ i, ∑ j, ‖a i j‖) (max (∑ i, ‖b i‖) ‖c‖)
  have hM : 0 ≤ M_coeff :=
    (norm_nonneg c).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ha_norm : ∀ i j, ‖a i j‖ ≤ M_coeff := fun i j ↦ by
    have h1 : ‖a i j‖ ≤ ∑ j', ‖a i j'‖ :=
      Finset.single_le_sum (fun k _ ↦ norm_nonneg (a i k)) (Finset.mem_univ j)
    have h2 : ∑ j', ‖a i j'‖ ≤ ∑ i', ∑ j', ‖a i' j'‖ :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg (a i' k))
        (Finset.mem_univ i)
    exact (h1.trans h2).trans (le_max_left _ _)
  have hb_norm : ∀ i, ‖b i‖ ≤ M_coeff := fun i ↦
    (Finset.single_le_sum (fun k _ ↦ norm_nonneg (b k)) (Finset.mem_univ i)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hc_norm : ‖c‖ ≤ M_coeff := (le_max_right _ _).trans (le_max_right _ _)
  let Lam : ℝ := (Fintype.card ι : ℝ) ^ 2 * M_coeff
  have ha_high : ∀ p (ξ : EuclideanSpace ℝ ι),
      (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := by
    intro p ξ
    let A_p := Matrix.of fun i j ↦ a i j p
    have hsum : ∑ i, ∑ j, |A_p i j| ≤ Lam := by
      calc ∑ i : ι, ∑ j : ι, |A_p i j|
          ≤ ∑ _i : ι, ∑ _j : ι, M_coeff :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              simpa [A_p, Real.norm_eq_abs] using ((a i j).norm_apply_le p).trans (ha_norm i j)
        _ = Lam := by simp only [Lam, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    exact (PDE.toQuadraticForm'_le_norm_matrixBilinearForm_mul_sq A_p ξ).trans
      (mul_le_mul_of_nonneg_right
        ((PDE.norm_matrixBilinearForm_le_sum_abs A_p).trans hsum) (sq_nonneg ‖ξ‖))
  exact ⟨M_coeff, Lam, hM, ha_high, ha_norm, hb_norm, hc_norm⟩

/-- **Single-operator global forward Cauchy Schauder estimate.** Given fixed Hölder coefficients
`a, b, c` on `ℝⁿ × [t₀, t₁]` (`t₀ < t₁`) whose principal part satisfies the lower ellipticity
bound `lam * ‖ξ‖ ^ 2 ≤ (a p).toQuadraticForm' ξ` with `0 < lam`, there exists `C_par > 0` such that
`‖u‖ ≤ C_par * (‖euclideanParabolicOperatorL hα1.le a b c u‖ + ‖u.spatialTrace t₀‖)` for all `u`. -/
theorem exists_norm_le_of_euclideanParabolicOperatorL
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα : 0 < α) (hα1 : α < 1)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    ∃ C_par : ℝ, 0 < C_par ∧
      ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
        ‖u‖ ≤ C_par * (‖euclideanParabolicOperatorL hα1.le a b c u‖ +
          ‖u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖) := by
  obtain ⟨M_coeff, Lam, hM, ha_high, ha_norm, hb_norm, hc_norm⟩ := coeff_bounds_of_fixed a b c
  obtain ⟨C_par, hC_pos, hC⟩ := exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate
    (ι := ι) hα hα1 hlam Lam hM (sub_nonneg.2 ht.le)
  exact ⟨C_par, hC_pos, hC ht le_rfl a b c ha_low ha_high ha_norm hb_norm hc_norm⟩

end ForwardSchauder

end TauCeti.ParabolicC2HolderSpace
