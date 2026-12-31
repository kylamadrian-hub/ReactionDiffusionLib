module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear
public import TauCeti.Analysis.PDE.Parabolic.Holder.Operator

import TauCeti.Analysis.Holder.Product
import TauCeti.Analysis.PDE.Parabolic.Holder.ConstantCoefficient.CauchyProblem
import TauCeti.Analysis.PDE.Parabolic.Holder.Freezing

/-!
# Localization, Freezing, and Constant-Coefficient Helpers for Parabolic Schauder Estimates

This module collects the reusable localization, freezing, and slab-translation ingredients
underlying global variable-coefficient parabolic Schauder a priori estimates on closed Euclidean
space-time slabs `ℝⁿ × [t₀, t₁]` (`0 < α < 1`, `t₀ < t₁`) in `TauCeti.ParabolicC2HolderSpace`:

1. **Localized trace and value bounds**: commuting the spatial trace with pointwise multiplication
   yields the `C_b^{2, α}` product bound `‖(χ · u).spatialTrace t‖ ≤ 36 * ‖χ‖ * ‖u.spatialTrace t‖`,
   while a `[0, 1]`-valued cutoff never increases `‖valueL u‖`.
2. **Time-shifted constant-coefficient model bound and Euclidean coefficient bounds**: composing
   two involutive time reversals translates `[t₀, t₁]` isometrically onto `[0, t₁ - t₀]`,
   transporting the global constant-coefficient Cauchy Schauder bound uniformly across all
   `(lam, Lam)`-elliptic matrices `A`; entrywise Hölder bounds on `(a, b, c)` bound the operator
   norms of `euclideanSecondOrderCoeff a`, `euclideanFirstOrderCoeff b`, and
   `euclideanZerothOrderCoeff c`.
3. **Support vanishing, commutator bounds, and freezing absorption**: exterior vanishing of a cutoff
   `χ` outside a ball of radius `R` kills the spatial Hessian of `χ · u` outside the same ball; the
   commutator coefficient combination is bounded by `(1 + ‖A‖ + 24 * (‖B‖ + 2 * ‖A‖)) * ‖χ‖`; and
   at a single center `p`, freezing the principal part `A(p)` on `χ · u` absorbs the frozen
   principal and lower-order errors whenever the combined absorption factor is at most `θ < 1`.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.ParabolicC2HolderSpace.norm_spatialTrace_compParabolicC2Holder₂_le`: spatial trace norm
  bound for a scalar cutoff product `χ · u`.
* `PaperLib.ParabolicC2HolderSpace.norm_valueL_compParabolicC2Holder₂_le_of_mem_Icc`: uniform value
  norm non-expansion under multiplication by a `[0, 1]`-valued cutoff.
* `PaperLib.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_const_slab`:
  constant-coefficient parabolic Schauder estimate on an arbitrary closed slab `[t₀, t₁]`.
* `PaperLib.ParabolicC2HolderSpace.norm_euclideanSecondOrderCoeff_le_card_sq_mul`,
  `PaperLib.ParabolicC2HolderSpace.norm_euclideanFirstOrderCoeff_le_card_mul`,
  `PaperLib.ParabolicC2HolderSpace.norm_euclideanZerothOrderCoeff_le_of_norm_le`: operator-norm
  bounds for Euclidean coefficient maps from a uniform entrywise Hölder bound `M_coeff`.
* `PaperLib.ParabolicC2HolderSpace.spatialSecondFDerivL_mul_eq_zero_of_lt_dist`: vanishing of the
  spatial Hessian of `χ · u` strictly outside a closed ball of radius `R`.
* `PaperLib.ParabolicC2HolderSpace.norm_commutator_coeff_le`: commutator coefficient norm bound in
  terms of `‖A‖`, `‖B‖`, and `‖χ‖`.
* `PaperLib.ParabolicC2HolderSpace.norm_localized_le_of_frozen_and_comm`: single-center freezing
  and absorption estimate on a localized product `χ · u`.

## References

* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasi-linear Equations of
  Parabolic Type*, Transl. Math. Monogr. **23**, Amer. Math. Soc., 1968.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Grad. Stud. Math.
  **12**, Amer. Math. Soc., 1996.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996.
* L. Simon, *Schauder estimates by scaling*, Calc. Var. Partial Differential Equations **5** (1997),
  391–407.
-/

public section

noncomputable section

namespace PaperLib.ParabolicC2HolderSpace

open Metric Set TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped NNReal BoundedContinuousFunction

/-! ### Localized trace and uniform value bounds -/

section CutoffTrace

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t₀ t₁ : ℝ} {ht : t₀ < t₁}

/-- Spatial trace norm bound for a scalar cutoff product `χ · u`: since spatial traces commute with
pointwise multiplication and the `C_b^{2, α}` bilinear product constant is `(2 + 7) * 2 ^ 2 = 36`,
`‖(χ · u).spatialTrace t‖ ≤ 36 * ‖χ‖ * ‖u.spatialTrace t‖`. -/
lemma norm_spatialTrace_compParabolicC2Holder₂_le (hα : α ≤ 1)
    (χ u : ParabolicC2HolderSpace α E ℝ ht) (t : Icc t₀ t₁) :
    ‖spatialTrace ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα χ u) t‖ ≤
      36 * ‖χ‖ * ‖spatialTrace u t‖ := by
  have htr : spatialTrace ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα χ u) t =
      (ContinuousLinearMap.mul ℝ ℝ).compCkHolder₂ hα (χ.spatialTrace t) (u.spatialTrace t) := by
    ext x
    simp
  rw [htr]
  have hprod := (ContinuousLinearMap.mul ℝ ℝ).norm_compCkHolder₂_apply_le hα
    (χ.spatialTrace t) (u.spatialTrace t)
  have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have hχ : ‖χ.spatialTrace t‖ ≤ ‖χ‖ := χ.norm_spatialTrace_le t
  calc ‖(ContinuousLinearMap.mul ℝ ℝ).compCkHolder₂ hα (χ.spatialTrace t) (u.spatialTrace t)‖
      ≤ ((2 : ℕ) + 7) * 2 ^ (2 : ℕ) * ‖ContinuousLinearMap.mul ℝ ℝ‖ *
          ‖χ.spatialTrace t‖ * ‖u.spatialTrace t‖ := hprod
    _ ≤ ((2 : ℕ) + 7) * 2 ^ (2 : ℕ) * 1 * ‖χ‖ * ‖u.spatialTrace t‖ := by gcongr
    _ = 36 * ‖χ‖ * ‖u.spatialTrace t‖ := by ring

/-- Multiplying by a `[0, 1]`-valued cutoff does not increase the uniform value norm. -/
lemma norm_valueL_compParabolicC2Holder₂_le_of_mem_Icc (hα : α ≤ 1)
    {χ : ParabolicC2HolderSpace α E ℝ ht} (hχ : ∀ q, χ q ∈ Icc 0 1)
    (u : ParabolicC2HolderSpace α E ℝ ht) :
    ‖valueL ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα χ u)‖ ≤ ‖valueL u‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg (valueL u))).mpr fun q ↦ ?_
  rw [valueL_apply, ContinuousLinearMap.compParabolicC2Holder₂_apply,
    ContinuousLinearMap.mul_apply', norm_mul, Real.norm_eq_abs (χ q),
    abs_of_nonneg (hχ q).1]
  exact (mul_le_of_le_one_left (norm_nonneg (u q)) (hχ q).2).trans
    ((valueL u).norm_coe_le_norm q)

end CutoffTrace

/-! ### Constant-coefficient estimate on arbitrary closed slabs and Euclidean coefficient bounds -/

section EuclideanHelpers

variable {α : ℝ≥0} {ι : Type*} [Fintype ι]

private local instance instNormedAddCommGroupGradLoc :
    NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance
private local instance instNormedSpaceGradLoc :
    NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance
private local instance instNormedAddCommGroupHessLoc :
    NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance
private local instance instNormedSpaceHessLoc :
    NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

/-- Constant-coefficient Schauder estimate transported from `[0, t₁ - t₀]` to an arbitrary slab
`[t₀, t₁]` by composing two involutive time reversals. -/
theorem exists_norm_le_euclideanParabolicOperatorL_const_slab [DecidableEq ι]
    (hα₀ : 0 < α) (hα₁ : α < 1) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁) (A : Matrix ι ι ℝ),
      (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      (∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
      ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
        ‖u‖ ≤ C * (1 + (t₁ - t₀)) *
          (‖euclideanParabolicOperatorL hα₁.le (fun i j ↦ HolderSpace.const (A i j)) 0 0 u‖ +
            ‖u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖) := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_const (ι := ι) hα₀ hα₁ (Lam := Lam) hlam
  refine ⟨C, hC₀, fun {t₀ t₁} ht A hA hA' u ↦ ?_⟩
  set T : ℝ≥0 := (t₁ - t₀).toNNReal
  have hT_coe : (T : ℝ) = t₁ - t₀ := Real.coe_toNNReal _ (sub_nonneg.2 ht.le)
  have ha₁ : -t₁ = 0 - t₁ := by ring
  have hb₁ : -t₀ = 0 - t₀ := by ring
  have ha₂ : (0 : ℝ) = (T : ℝ) - t₁ - -t₀ := by rw [hT_coe]; ring
  have hb₂ : (T : ℝ) = (T : ℝ) - t₁ - -t₁ := by ring
  -- Compose two involutive time reversals to translate `[t₀, t₁]` onto `[0, T]`:
  let w₁ := timeReverseLIE 0 ha₁ hb₁ u
  let w₂ := timeReverseLIE ((T : ℝ) - t₁) ha₂ hb₂ w₁
  have hT_pos : (0 : ℝ) < T := by rw [hT_coe]; linarith
  have hnorm : ‖u‖ = ‖w₂‖ := by
    dsimp only [w₂, w₁]
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have htr : w₂.spatialTrace ⟨0, left_mem_Icc.2 hT_pos.le⟩ =
      u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩ := by
    ext x
    simp only [w₂, w₁, spatialTrace_apply, timeReverseLIE_apply, slabTimeReverse_slabMk]
    congr 2
    ext
    simp [hT_coe]
  let Pu := euclideanParabolicOperatorL hα₁.le (fun i j ↦ HolderSpace.const (A i j)) 0 0 u
  have hP : ‖euclideanParabolicOperatorL hα₁.le (fun i j ↦ HolderSpace.const (A i j)) 0 0 w₂‖ ≤
      ‖Pu‖ := by
    let R₁ := slabTimeReverse (E := EuclideanSpace ℝ ι) 0 ha₁ hb₁
    let R₂ := slabTimeReverse (E := EuclideanSpace ℝ ι) ((T : ℝ) - t₁) ha₂ hb₂
    have heq : euclideanParabolicOperatorL hα₁.le (fun i j ↦ HolderSpace.const (A i j)) 0 0 w₂ =
        HolderSpace.compLipschitzL _ R₂.isometry.lipschitzWith
          (HolderSpace.compLipschitzL _ R₁.isometry.lipschitzWith Pu) := by
      apply HolderSpace.ext
      intro p
      simp only [w₂, w₁, Pu, euclideanParabolicOperatorL_apply, timeDerivL_timeReverseLIE,
        spatialSecondFDerivL_timeReverseLIE, spatialFDerivL_timeReverseLIE, timeReverseLIE_apply,
        HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply,
        HolderSpace.compLipschitzL_apply, R₁, R₂]
      ring
    rw [heq]
    have hop₂ := HolderSpace.norm_compLipschitzL_le_one (α := α) (Y := ℝ) R₂.isometry.lipschitzWith
    have hop₁ := HolderSpace.norm_compLipschitzL_le_one (α := α) (Y := ℝ) R₁.isometry.lipschitzWith
    have hb₂' := (HolderSpace.compLipschitzL _ R₂.isometry.lipschitzWith).le_of_opNorm_le hop₂
      (HolderSpace.compLipschitzL _ R₁.isometry.lipschitzWith Pu)
    have hb₁' := (HolderSpace.compLipschitzL _ R₁.isometry.lipschitzWith).le_of_opNorm_le hop₁ Pu
    linarith
  have est := hC A hA hA' T hT_pos w₂
  rw [← hnorm, htr] at est
  have hCT : C * (1 + (T : ℝ)) = C * (1 + (t₁ - t₀)) := by rw [hT_coe]
  rw [hCT] at est
  have hCT₀ : 0 ≤ C * (1 + (t₁ - t₀)) := by
    have hpos : 0 ≤ 1 + (t₁ - t₀) := by linarith
    positivity
  exact est.trans (mul_le_mul_of_nonneg_left (add_le_add_left hP _) hCT₀)

omit [Fintype ι] in
private lemma norm_lsmul_const_le {X G : Type*} [MetricSpace X] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {M : ℝ} (hM : 0 ≤ M) {f : HolderSpace α X ℝ} (hf : ‖f‖ ≤ M)
    {L : G} (hL : ‖L‖ ≤ 1) :
    ‖(ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ f (HolderSpace.const L)‖ ≤ M := by
  have h1 := (ContinuousLinearMap.lsmul ℝ ℝ).norm_compHolder₂_apply_le f (HolderSpace.const L)
  have hlsmul : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := G)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have hconst : ‖HolderSpace.const (α := α) (X := X) L‖ ≤ 1 :=
    (HolderSpace.norm_const_le L).trans hL
  exact h1.trans ((mul_le_mul (mul_le_mul hlsmul hf (norm_nonneg f) zero_le_one) hconst
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- Bounds the Hölder norm of `euclideanSecondOrderCoeff a` by `(Fintype.card ι) ^ 2 * M_coeff`
when every scalar entry `a i j` has Hölder norm at most `M_coeff`. -/
lemma norm_euclideanSecondOrderCoeff_le_card_sq_mul [DecidableEq ι] {t₀ t₁ M_coeff : ℝ}
    (hM : 0 ≤ M_coeff)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (ha : ∀ i j, ‖a i j‖ ≤ M_coeff) :
    ‖euclideanSecondOrderCoeff a‖ ≤ (Fintype.card ι : ℝ) ^ 2 * M_coeff := by
  let ev (i j : ι) : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)))
  have hev (i j : ι) : ‖ev i j‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun H ↦ by
    simpa [ev, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1] using
      H.le_opNorm₂ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have heq : euclideanSecondOrderCoeff a =
      ∑ i, ∑ j, (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ (a i j) (HolderSpace.const (ev i j)) :=
    HolderSpace.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [ev]
  rw [heq]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ norm_lsmul_const_le hM (ha i j) (hev i j)))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Bounds the Hölder norm of `euclideanFirstOrderCoeff b` by `(Fintype.card ι) * M_coeff` when
every scalar entry `b i` has Hölder norm at most `M_coeff`. -/
lemma norm_euclideanFirstOrderCoeff_le_card_mul [DecidableEq ι] {t₀ t₁ M_coeff : ℝ}
    (hM : 0 ≤ M_coeff)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (hb : ∀ i, ‖b i‖ ≤ M_coeff) :
    ‖euclideanFirstOrderCoeff b‖ ≤ (Fintype.card ι : ℝ) * M_coeff := by
  let ev (i : ι) : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
  have hev (i : ι) : ‖ev i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [ev, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1] using
      v.le_opNorm (EuclideanSpace.single i 1)
  have heq : euclideanFirstOrderCoeff b =
      ∑ i, (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ (b i) (HolderSpace.const (ev i)) :=
    HolderSpace.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [ev]
  rw [heq]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    norm_lsmul_const_le hM (hb i) (hev i))).trans_eq ?_
  simp [nsmul_eq_mul]

/-- Bounds the Hölder norm of `euclideanZerothOrderCoeff c` by `M_coeff` whenever `‖c‖ ≤ M_coeff`.
-/
lemma norm_euclideanZerothOrderCoeff_le_of_norm_le {t₀ t₁ M_coeff : ℝ} (hM : 0 ≤ M_coeff)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) (hc : ‖c‖ ≤ M_coeff) :
    ‖euclideanZerothOrderCoeff c‖ ≤ M_coeff := by
  have heq : euclideanZerothOrderCoeff c =
      (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ c
        (HolderSpace.const (ContinuousLinearMap.id ℝ ℝ)) :=
    HolderSpace.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
  rw [heq]
  exact norm_lsmul_const_le hM hc ContinuousLinearMap.norm_id_le

end EuclideanHelpers

/-! ### Freezing, commutator, and single-center localization absorption -/

section FreezingLocalization

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]

private local instance instNormedAddCommGroupGradFrz :
    NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance
private local instance instNormedSpaceGradFrz :
    NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance
private local instance instNormedAddCommGroupHessFrz :
    NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance
private local instance instNormedSpaceHessFrz :
    NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

attribute [local instance] instNormedAddCommGroupContinuousLinearMapRealId
  instNormedSpaceRealContinuousLinearMapId

omit [Fintype ι] [DecidableEq ι] in
private lemma parabolicOperatorL_const_eq_add {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hα : α ≤ 1)
    (A : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F))
    (C : HolderSpace α (slab (E := E) t₀ t₁) (F →L[ℝ] F))
    (p : slab (E := E) t₀ t₁) (w : ParabolicC2HolderSpace α E F ht) :
    parabolicOperatorL hα (HolderSpace.const (A p)) 0 0 w =
      parabolicOperatorL hα A B C w +
        spatialOperatorL hα (A - HolderSpace.const (A p)) 0 0 w +
        spatialOperatorL hα 0 B C w := by
  apply HolderSpace.ext
  intro q
  simp only [HolderSpace.add_apply, parabolicOperatorL_apply, spatialOperatorL_apply,
    HolderSpace.const_apply, HolderSpace.zero_apply, _root_.zero_apply, HolderSpace.sub_apply,
    _root_.sub_apply, add_zero, zero_add]
  abel

private lemma frozen_euclideanParabolicOperatorL_eq {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hα : α ≤ 1)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) :
    euclideanParabolicOperatorL hα
        (fun i j ↦ HolderSpace.const ((Matrix.of fun i' j' ↦ a i' j' p) i j)) 0 0 w =
      parabolicOperatorL hα (HolderSpace.const (euclideanSecondOrderCoeff a p)) 0 0 w := by
  apply HolderSpace.ext
  intro q
  rw [euclideanParabolicOperatorL_apply, parabolicOperatorL_apply]
  simp only [Matrix.of_apply, HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply,
    zero_mul, Finset.sum_const_zero, _root_.zero_apply, add_zero, euclideanSecondOrderCoeff_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- If a cutoff `χ` vanishes strictly outside the closed ball of radius `R` centered at `p`, then
the spatial Hessian of `χ · u` vanishes strictly outside the same closed ball. -/
lemma spatialSecondFDerivL_mul_eq_zero_of_lt_dist {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hα : α ≤ 1)
    {χ u : ParabolicC2HolderSpace α E ℝ ht} {p : slab (E := E) t₀ t₁} {R : ℝ}
    (hχ : ∀ q, R < dist q p → χ q = 0) :
    ∀ q : slab (E := E) t₀ t₁, R < dist q p →
      spatialSecondFDerivL ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα χ u) q = 0 := by
  refine spatialSecondFDerivL_eq_zero_of_forall_lt_dist (fun q hq ↦ ?_)
  rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
    hχ q hq, zero_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- Bounds the localization commutator coefficient combination
`‖timeDerivL χ‖ + ‖A‖ * ‖spatialSecondFDerivL χ‖ + (‖B‖ + 2 * ‖A‖) * ‖spatialFDerivHolderL hα χ‖`
directly in terms of `‖A‖`, `‖B‖`, and `‖χ‖`. -/
lemma norm_commutator_coeff_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hα : α ≤ 1)
    (A : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F))
    (χ : ParabolicC2HolderSpace α E ℝ ht) :
    ‖timeDerivL χ‖ + ‖A‖ * ‖spatialSecondFDerivL χ‖ +
      (‖B‖ + 2 * ‖A‖) * ‖spatialFDerivHolderL hα χ‖ ≤
        (1 + ‖A‖ + 24 * (‖B‖ + 2 * ‖A‖)) * ‖χ‖ := by
  have ht_χ : ‖timeDerivL χ‖ ≤ ‖χ‖ := norm_timeDerivL_le χ
  have hxx_χ : ‖spatialSecondFDerivL χ‖ ≤ ‖χ‖ := norm_spatialSecondFDerivL_le χ
  have hx_χ : ‖spatialFDerivHolderL hα χ‖ ≤ 24 * ‖χ‖ := by
    have h := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα χ
    linarith [norm_nonneg (valueHolderL hα χ)]
  have h1 : ‖A‖ * ‖spatialSecondFDerivL χ‖ ≤ ‖A‖ * ‖χ‖ :=
    mul_le_mul_of_nonneg_left hxx_χ (norm_nonneg A)
  have h2 : (‖B‖ + 2 * ‖A‖) * ‖spatialFDerivHolderL hα χ‖ ≤ (‖B‖ + 2 * ‖A‖) * (24 * ‖χ‖) :=
    mul_le_mul_of_nonneg_left hx_χ (by positivity)
  linarith

/-- Single-center freezing and absorption estimate on a localized product `χ · u`: freezing the
principal part at `p` splits the constant-coefficient frozen operator into the variable-coefficient
operator, the frozen principal error, and the lower-order spatial terms; whenever the combined
absorption factor satisfies `K_const * (η₁ + K_BC * η₂) ≤ θ < 1`, absorbing `θ * ‖χ · u‖` onto the
left-hand side yields an explicit a priori bound on `‖χ · u‖`. -/
lemma norm_localized_le_of_frozen_and_comm {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hα : α ≤ 1) {K_const K_BC η₁ η₂ θ C_frz C_low R_comm : ℝ}
    (hK_const : 0 ≤ K_const) (hK_BC : 0 ≤ K_BC)
    (hθ : K_const * (η₁ + K_BC * η₂) ≤ θ) (hθ1 : θ < 1)
    (hC_frz : 0 ≤ C_frz) (hC_low : 0 ≤ C_low)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {p : slab (E := EuclideanSpace ℝ ι) t₀ t₁}
    {χ w u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht}
    (hw : w = (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα χ u)
    (hχ_Icc : ∀ q, χ q ∈ Icc 0 1)
    (hconst :
      ‖w‖ ≤ K_const *
        (‖euclideanParabolicOperatorL hα
            (fun i j ↦ HolderSpace.const ((Matrix.of fun i' j' ↦ a i' j' p) i j)) 0 0 w‖ +
          ‖w.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖))
    (hfrz :
      ‖spatialOperatorL hα
          (euclideanSecondOrderCoeff a - HolderSpace.const (euclideanSecondOrderCoeff a p)) 0 0 w‖ ≤
        η₁ * ‖w‖ + C_frz * ‖valueL w‖)
    (hlow :
      ‖valueHolderL hα w‖ + ‖spatialFDerivHolderL hα w‖ ≤ η₂ * ‖w‖ + C_low * ‖valueL w‖)
    (hBC : ‖euclideanFirstOrderCoeff b‖ + ‖euclideanZerothOrderCoeff c‖ ≤ K_BC)
    (hcomm :
      ‖euclideanParabolicOperatorL hα a b c w -
        (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hα χ)
          (euclideanParabolicOperatorL hα a b c u)‖ ≤ R_comm) :
    ‖w‖ ≤ (1 - θ)⁻¹ * K_const *
      (‖valueHolderL hα χ‖ * ‖euclideanParabolicOperatorL hα a b c u‖ +
        R_comm +
        (C_frz + K_BC * C_low) * ‖valueL u‖ +
        ‖w.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖) := by
  have hval_w : ‖valueL w‖ ≤ ‖valueL u‖ :=
    hw ▸ norm_valueL_compParabolicC2Holder₂_le_of_mem_Icc hα hχ_Icc u
  have hsp :
      ‖spatialOperatorL hα 0 (euclideanFirstOrderCoeff b) (euclideanZerothOrderCoeff c) w‖ ≤
        K_BC * (η₂ * ‖w‖ + C_low * ‖valueL w‖) := by
    have h0 := norm_spatialOperatorL_apply_le (A := 0) (B := euclideanFirstOrderCoeff b)
      (C := euclideanZerothOrderCoeff c) hα w
    rw [norm_zero, zero_mul, zero_add] at h0
    have hB_le : ‖euclideanFirstOrderCoeff b‖ ≤ K_BC := by
      linarith [norm_nonneg (euclideanZerothOrderCoeff c)]
    have hC_le : ‖euclideanZerothOrderCoeff c‖ ≤ K_BC := by
      linarith [norm_nonneg (euclideanFirstOrderCoeff b)]
    have hB_term : ‖euclideanFirstOrderCoeff b‖ * ‖spatialFDerivHolderL hα w‖ ≤
        K_BC * ‖spatialFDerivHolderL hα w‖ :=
      mul_le_mul_of_nonneg_right hB_le (norm_nonneg _)
    have hC_term : ‖euclideanZerothOrderCoeff c‖ * ‖valueHolderL hα w‖ ≤
        K_BC * ‖valueHolderL hα w‖ :=
      mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)
    have hsum : ‖euclideanFirstOrderCoeff b‖ * ‖spatialFDerivHolderL hα w‖ +
        ‖euclideanZerothOrderCoeff c‖ * ‖valueHolderL hα w‖ ≤
        K_BC * (‖valueHolderL hα w‖ + ‖spatialFDerivHolderL hα w‖) := by
      rw [mul_add]
      linarith
    exact (h0.trans hsum).trans (mul_le_mul_of_nonneg_left hlow hK_BC)
  have hP_frozen :
      ‖euclideanParabolicOperatorL hα
          (fun i j ↦ HolderSpace.const ((Matrix.of fun i' j' ↦ a i' j' p) i j)) 0 0 w‖ ≤
        ‖euclideanParabolicOperatorL hα a b c w‖ +
          (η₁ + K_BC * η₂) * ‖w‖ + (C_frz + K_BC * C_low) * ‖valueL u‖ := by
    rw [frozen_euclideanParabolicOperatorL_eq hα a p w,
      parabolicOperatorL_const_eq_add hα (euclideanSecondOrderCoeff a)
        (euclideanFirstOrderCoeff b) (euclideanZerothOrderCoeff c) p w,
      ← euclideanParabolicOperatorL_def]
    have htri := (norm_add_le
      (euclideanParabolicOperatorL hα a b c w +
        spatialOperatorL hα
          (euclideanSecondOrderCoeff a - HolderSpace.const (euclideanSecondOrderCoeff a p)) 0 0 w)
      (spatialOperatorL hα 0 (euclideanFirstOrderCoeff b)
        (euclideanZerothOrderCoeff c) w)).trans
      (add_le_add_left (norm_add_le _ _) _)
    have hrem : (C_frz + K_BC * C_low) * ‖valueL w‖ ≤
        (C_frz + K_BC * C_low) * ‖valueL u‖ :=
      mul_le_mul_of_nonneg_left hval_w (by positivity)
    have hdist : K_BC * (η₂ * ‖w‖ + C_low * ‖valueL w‖) =
        K_BC * η₂ * ‖w‖ + K_BC * C_low * ‖valueL w‖ := by ring
    have hdist2 : (η₁ + K_BC * η₂) * ‖w‖ = η₁ * ‖w‖ + K_BC * η₂ * ‖w‖ := by ring
    have hdist3 : (C_frz + K_BC * C_low) * ‖valueL w‖ =
        C_frz * ‖valueL w‖ + K_BC * C_low * ‖valueL w‖ := by ring
    linarith
  have hmul_Pu :
      ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hα χ)
          (euclideanParabolicOperatorL hα a b c u)‖ ≤
        ‖valueHolderL hα χ‖ * ‖euclideanParabolicOperatorL hα a b c u‖ := by
    have h1 := (ContinuousLinearMap.mul ℝ ℝ).norm_compHolder₂_apply_le (valueHolderL hα χ)
      (euclideanParabolicOperatorL hα a b c u)
    have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    have h2 : ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖valueHolderL hα χ‖ ≤ ‖valueHolderL hα χ‖ := by
      have h2' := mul_le_mul_of_nonneg_right hmul (norm_nonneg (valueHolderL hα χ))
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hP_w :
      ‖euclideanParabolicOperatorL hα a b c w‖ ≤
        ‖valueHolderL hα χ‖ * ‖euclideanParabolicOperatorL hα a b c u‖ + R_comm := by
    have hsum_eq := add_sub_cancel
      ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hα χ)
        (euclideanParabolicOperatorL hα a b c u))
      (euclideanParabolicOperatorL hα a b c w)
    have htri := norm_add_le
      ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hα χ)
        (euclideanParabolicOperatorL hα a b c u))
      (euclideanParabolicOperatorL hα a b c w -
        (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hα χ)
          (euclideanParabolicOperatorL hα a b c u))
    rw [hsum_eq] at htri
    linarith
  let RHS :=
    ‖valueHolderL hα χ‖ * ‖euclideanParabolicOperatorL hα a b c u‖ +
      R_comm +
      (C_frz + K_BC * C_low) * ‖valueL u‖ +
      ‖w.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖
  have hstep :
      ‖euclideanParabolicOperatorL hα
          (fun i j ↦ HolderSpace.const ((Matrix.of fun i' j' ↦ a i' j' p) i j)) 0 0 w‖ +
        ‖w.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖ ≤
      (η₁ + K_BC * η₂) * ‖w‖ + RHS := by
    dsimp only [RHS]
    linarith
  have hmul_step := mul_le_mul_of_nonneg_left hstep hK_const
  have hmul_dist : K_const * ((η₁ + K_BC * η₂) * ‖w‖ + RHS) =
      K_const * (η₁ + K_BC * η₂) * ‖w‖ + K_const * RHS := by ring
  rw [hmul_dist] at hmul_step
  have habs_term : K_const * (η₁ + K_BC * η₂) * ‖w‖ ≤ θ * ‖w‖ :=
    mul_le_mul_of_nonneg_right hθ (norm_nonneg w)
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ1
  have hsub : (1 - θ) * ‖w‖ ≤ K_const * RHS := by linarith
  have hfinal := mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 h1θ_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ h1θ_pos.ne', one_mul, ← mul_assoc] at hfinal
  exact hfinal

end FreezingLocalization

end PaperLib.ParabolicC2HolderSpace
