module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.Analysis.CStarAlgebra.Quotient
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Norm.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# The Calkin Algebra, Essential Norm, and Algebraic Atkinson Theory

For bounded linear operators `T : E →L[𝕜] F` between seminormed spaces over a nontrivially
normed field `𝕜`, the *essential norm* `T.essentialNorm` is the quotient seminorm of `T` modulo
the subspace `compactOperator (RingHom.id 𝕜) E F` of compact operators, equivalently the
operator-norm distance `sInf ((fun K ↦ ‖T - K‖) '' {K | IsCompactOperator K})`. On a single space
`E`, compact endomorphisms form a two-sided ideal `ContinuousLinearMap.compactTwoSidedIdeal 𝕜 E`
of `E →L[𝕜] E` that is closed whenever `E` is complete, and the *Calkin algebra*
`ContinuousLinearMap.CalkinAlgebra 𝕜 E` inherits its quotient seminormed/normed algebra, Banach
algebra, and (on complex Hilbert spaces) unital `C⋆`-algebra structures from `TauCeti`.

Over real or complex Banach spaces (`[IsRCLikeNormedField 𝕜] [CompleteSpace E]`), Atkinson's
parametrix theorem identifies Fredholm endomorphisms with units of `CalkinAlgebra 𝕜 E`, and the
Fredholm index descends uniquely to a locally constant group homomorphism
`ContinuousLinearMap.calkinIndexHom`. Finally, we connect `essentialNorm` to the approximation
numbers `ContinuousLinearMap.singularValue`: over locally compact scalar fields,
`T.essentialNorm ≤ T.singularValue n` for all `n : ℕ`, and for inner-product-space targets over
`ℝ` or `ℂ`, `T.singularValue n` converges monotonically to `T.essentialNorm`.

## Main declarations

* `ContinuousLinearMap.essentialNorm`, `ContinuousLinearMap.essentialNorm_def`,
  `ContinuousLinearMap.essentialNorm_eq_sInf_norm_sub`: essential seminorm on `E →L[𝕜] F`, its
  infimum characterization, `1`-Lipschitz continuity, bimodule submultiplicativity, invariance
  under compact perturbations, and `ContinuousLinearMap.essentialNorm_eq_zero_iff`.
* `ContinuousLinearMap.compactTwoSidedIdeal`, `ContinuousLinearMap.CalkinAlgebra`,
  `ContinuousLinearMap.calkinMk`, `ContinuousLinearMap.instCStarAlgebraCalkinAlgebra`,
  `ContinuousLinearMap.calkinStarAlgHom`: compact operator ideal, Calkin quotient algebra,
  canonical `𝕜`-algebra and complex unital `⋆`-algebra projections, quotient norm equality
  `ContinuousLinearMap.norm_calkinMk`, Hilbert `C⋆`-identity
  `ContinuousLinearMap.essentialNorm_adjoint_comp_self`, and Banach non-degeneracy
  (`ContinuousLinearMap.nontrivial_calkinAlgebra_iff`,
  `ContinuousLinearMap.norm_one_calkinAlgebra_iff`,
  `ContinuousLinearMap.essentialNorm_id_eq_one_iff`).
* `ContinuousLinearMap.isUnit_calkinMk_iff_isFredholm`,
  `ContinuousLinearMap.calkinMk_parametrix_iff`, `ContinuousLinearMap.calkinIndex`,
  `ContinuousLinearMap.calkinIndexHom`, `ContinuousLinearMap.isLocallyConstant_calkinIndex`:
  Calkin--Atkinson unit characterization, coset invariance of Fredholmness and index, and locally
  constant index homomorphism on `(CalkinAlgebra 𝕜 E)ˣ`.
* `ContinuousLinearMap.essentialNorm_le_singularValue`,
  `ContinuousLinearMap.essentialNorm_eq_sInf_singularValue`,
  `ContinuousLinearMap.tendsto_singularValue_essentialNorm`: comparison and asymptotic equality
  between essential norm and approximation numbers.
* `ContinuousLinearMap.instNontrivialCalkinAlgebraL2Complex`,
  `ContinuousLinearMap.exists_compact_and_unit_l2Complex`: concrete non-vacuity witnesses on
  `lp (fun _ : ℕ ↦ ℂ) 2`.
-/

public section

open Filter
open scoped Topology NNReal ENNReal InnerProduct lp

namespace ContinuousLinearMap

/-! ### Essential seminorm of a bounded linear operator -/

section EssentialNorm

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The **essential norm** (or essential seminorm) of a continuous linear map `T : E →L[𝕜] F`,
defined as the quotient norm of `T` modulo `compactOperator (RingHom.id 𝕜) E F`. -/
noncomputable def essentialNorm (T : E →L[𝕜] F) : ℝ :=
  ‖Submodule.Quotient.mk (p := compactOperator (RingHom.id 𝕜) E F) T‖

/-- Definitional unfolding of `ContinuousLinearMap.essentialNorm`. -/
theorem essentialNorm_def (T : E →L[𝕜] F) :
    T.essentialNorm =
      ‖Submodule.Quotient.mk (p := compactOperator (RingHom.id 𝕜) E F) T‖ :=
  (rfl)

/-- Additive infimum formula for the essential norm: `‖T‖_ess = inf {‖T + K‖ : K compact}`. -/
theorem essentialNorm_eq_sInf_norm_add (T : E →L[𝕜] F) :
    T.essentialNorm =
      sInf ((fun K : E →L[𝕜] F ↦ ‖T + K‖) '' {K | IsCompactOperator K}) :=
  quotient_norm_mk_eq (compactOperator (RingHom.id 𝕜) E F).toAddSubgroup T

/-- Distance-to-compacts formula: `‖T‖_ess = inf {‖T - K‖ : K compact}`. -/
theorem essentialNorm_eq_sInf_norm_sub (T : E →L[𝕜] F) :
    T.essentialNorm =
      sInf ((fun K : E →L[𝕜] F ↦ ‖T - K‖) '' {K | IsCompactOperator K}) := by
  rw [essentialNorm_eq_sInf_norm_add]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨K, hK, hr⟩ ↦ ⟨-K, by simpa only [FunLike.coe_neg] using hK.neg,
    by simpa [sub_eq_add_neg] using hr⟩, fun ⟨K, hK, hr⟩ ↦ ⟨-K,
    by simpa only [FunLike.coe_neg] using hK.neg, by simpa [sub_eq_add_neg] using hr⟩⟩

/-- The zero continuous linear operator has essential norm `0`. -/
@[simp, grind =]
theorem essentialNorm_zero : (0 : E →L[𝕜] F).essentialNorm = 0 := by
  let _ : SeminormedAddCommGroup ((E →L[𝕜] F) ⧸ compactOperator (RingHom.id 𝕜) E F) :=
    Submodule.Quotient.seminormedAddCommGroup (compactOperator (RingHom.id 𝕜) E F)
  rw [essentialNorm_def, Submodule.Quotient.mk_zero, norm_zero]

/-- Negation preserves the essential norm of a continuous linear operator. -/
@[simp, grind =]
theorem essentialNorm_neg (T : E →L[𝕜] F) : (-T).essentialNorm = T.essentialNorm := by
  let _ : SeminormedAddCommGroup ((E →L[𝕜] F) ⧸ compactOperator (RingHom.id 𝕜) E F) :=
    Submodule.Quotient.seminormedAddCommGroup (compactOperator (RingHom.id 𝕜) E F)
  rw [essentialNorm_def, essentialNorm_def, Submodule.Quotient.mk_neg, norm_neg]

/-- The essential norm of any continuous linear operator is nonnegative. -/
@[simp]
theorem essentialNorm_nonneg (T : E →L[𝕜] F) : 0 ≤ T.essentialNorm :=
  norm_nonneg (Submodule.Quotient.mk (p := compactOperator (RingHom.id 𝕜) E F) T)

/-- The essential norm is bounded above by the operator norm. -/
theorem essentialNorm_le_opNorm (T : E →L[𝕜] F) : T.essentialNorm ≤ ‖T‖ :=
  Submodule.Quotient.norm_mk_le _ T

/-- Compatibility alias for `ContinuousLinearMap.essentialNorm_le_opNorm`. -/
alias essentialNorm_le_norm := essentialNorm_le_opNorm

/-- Every compact approximation `K` bounds the essential norm of `T` via `‖T - K‖`. -/
theorem essentialNorm_le_norm_sub (T : E →L[𝕜] F) {K : E →L[𝕜] F}
    (hK : IsCompactOperator K) : T.essentialNorm ≤ ‖T - K‖ := by
  have hmem : K ∈ compactOperator (RingHom.id 𝕜) E F := hK
  have hq : Submodule.Quotient.mk (p := compactOperator (RingHom.id 𝕜) E F) T =
      Submodule.Quotient.mk (p := compactOperator (RingHom.id 𝕜) E F) (T - K) := by
    rw [Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero _).mpr hmem, sub_zero]
  rw [essentialNorm_def, hq]
  exact Submodule.Quotient.norm_mk_le _ _

/-- Lower-bound characterization of the essential norm against all compact operators. -/
theorem le_essentialNorm_iff {T : E →L[𝕜] F} {c : ℝ} :
    c ≤ T.essentialNorm ↔
      ∀ K : E →L[𝕜] F, IsCompactOperator K → c ≤ ‖T - K‖ := by
  rw [essentialNorm_eq_sInf_norm_sub]
  have hbdd : BddBelow ((fun K : E →L[𝕜] F ↦ ‖T - K‖) '' {K | IsCompactOperator K}) :=
    ⟨0, by rintro _ ⟨K, -, rfl⟩; exact norm_nonneg _⟩
  have hne : ((fun K : E →L[𝕜] F ↦ ‖T - K‖) '' {K | IsCompactOperator K}).Nonempty :=
    ⟨‖T - 0‖, 0, isCompactOperator_zero, rfl⟩
  exact (le_csInf_iff hbdd hne).trans (by simp)

/-- Strict upper-bound characterization of `T.essentialNorm`. -/
theorem essentialNorm_lt_iff {T : E →L[𝕜] F} {c : ℝ} :
    T.essentialNorm < c ↔ ∃ K : E →L[𝕜] F, IsCompactOperator K ∧ ‖T - K‖ < c := by
  rw [essentialNorm_eq_sInf_norm_sub]
  have hbdd : BddBelow ((fun K : E →L[𝕜] F ↦ ‖T - K‖) '' {K | IsCompactOperator K}) :=
    ⟨0, by rintro _ ⟨K, -, rfl⟩; exact norm_nonneg _⟩
  have hne : ((fun K : E →L[𝕜] F ↦ ‖T - K‖) '' {K | IsCompactOperator K}).Nonempty :=
    ⟨‖T - 0‖, 0, isCompactOperator_zero, rfl⟩
  exact (csInf_lt_iff hbdd hne).trans (by simp)

/-- Absolute scalar homogeneity of the essential norm. -/
@[simp]
theorem essentialNorm_smul (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).essentialNorm = ‖c‖ * T.essentialNorm := by
  let _ : NormedSpace 𝕜 ((E →L[𝕜] F) ⧸ compactOperator (RingHom.id 𝕜) E F) :=
    Submodule.Quotient.normedSpace (compactOperator (RingHom.id 𝕜) E F) 𝕜
  rw [essentialNorm_def, essentialNorm_def, Submodule.Quotient.mk_smul, norm_smul]

/-- Triangle inequality for the essential norm. -/
theorem essentialNorm_add_le (S T : E →L[𝕜] F) :
    (S + T).essentialNorm ≤ S.essentialNorm + T.essentialNorm := by
  let _ : SeminormedAddCommGroup ((E →L[𝕜] F) ⧸ compactOperator (RingHom.id 𝕜) E F) :=
    Submodule.Quotient.seminormedAddCommGroup (compactOperator (RingHom.id 𝕜) E F)
  rw [essentialNorm_def, essentialNorm_def, essentialNorm_def, Submodule.Quotient.mk_add]
  exact norm_add_le _ _

/-- Subadditivity of the essential norm for operator differences. -/
theorem essentialNorm_sub_le (S T : E →L[𝕜] F) :
    (S - T).essentialNorm ≤ S.essentialNorm + T.essentialNorm := by
  simpa [sub_eq_add_neg] using essentialNorm_add_le S (-T)

/-- Reverse triangle inequality bounding differences of essential norms by operator norm. -/
theorem abs_essentialNorm_sub_essentialNorm_le (S T : E →L[𝕜] F) :
    |S.essentialNorm - T.essentialNorm| ≤ ‖S - T‖ := by
  let _ : SeminormedAddCommGroup ((E →L[𝕜] F) ⧸ compactOperator (RingHom.id 𝕜) E F) :=
    Submodule.Quotient.seminormedAddCommGroup (compactOperator (RingHom.id 𝕜) E F)
  rw [essentialNorm_def, essentialNorm_def]
  exact (abs_norm_sub_norm_le _ _).trans
    (by rw [← Submodule.Quotient.mk_sub]; exact Submodule.Quotient.norm_mk_le _ _)

/-- The map `T ↦ T.essentialNorm` is `1`-Lipschitz with respect to the operator norm. -/
theorem lipschitzWith_essentialNorm :
    LipschitzWith 1 (essentialNorm : (E →L[𝕜] F) → ℝ) :=
  LipschitzWith.of_dist_le_mul fun S T ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_essentialNorm_sub_essentialNorm_le S T

/-- Continuity of `T ↦ T.essentialNorm` in the operator-norm topology. -/
@[fun_prop]
theorem continuous_essentialNorm :
    Continuous (essentialNorm : (E →L[𝕜] F) → ℝ) :=
  lipschitzWith_essentialNorm.continuous

/-- Adding a compact operator leaves the essential norm unchanged. -/
@[simp]
theorem essentialNorm_add_of_isCompactOperator (T : E →L[𝕜] F) {K : E →L[𝕜] F}
    (hK : IsCompactOperator K) : (T + K).essentialNorm = T.essentialNorm := by
  have hmem : K ∈ compactOperator (RingHom.id 𝕜) E F := hK
  rw [essentialNorm_def, essentialNorm_def, Submodule.Quotient.mk_add,
    (Submodule.Quotient.mk_eq_zero _).mpr hmem, add_zero]

/-- Subtracting a compact operator leaves the essential norm unchanged. -/
@[simp]
theorem essentialNorm_sub_of_isCompactOperator (T : E →L[𝕜] F) {K : E →L[𝕜] F}
    (hK : IsCompactOperator K) : (T - K).essentialNorm = T.essentialNorm := by
  have hmem : K ∈ compactOperator (RingHom.id 𝕜) E F := hK
  rw [essentialNorm_def, essentialNorm_def, Submodule.Quotient.mk_sub,
    (Submodule.Quotient.mk_eq_zero _).mpr hmem, sub_zero]

/-- Every compact operator has zero essential norm. -/
@[simp]
theorem essentialNorm_eq_zero_of_isCompactOperator {K : E →L[𝕜] F}
    (hK : IsCompactOperator K) : K.essentialNorm = 0 := by
  simpa using essentialNorm_add_of_isCompactOperator (0 : E →L[𝕜] F) hK

/-- Postcomposing `T` with a bounded operator `A` scales the essential norm by at most `‖A‖`. -/
theorem essentialNorm_comp_le_left (A : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (A.comp T).essentialNorm ≤ ‖A‖ * T.essentialNorm := by
  by_cases hA : ‖A‖ = 0
  · rw [hA, zero_mul]
    exact (essentialNorm_le_opNorm (A.comp T)).trans
      ((opNorm_comp_le A T).trans (by rw [hA, zero_mul]))
  · have hApos : 0 < ‖A‖ := (norm_nonneg A).lt_of_ne' hA
    rw [← div_le_iff₀' hApos, le_essentialNorm_iff]
    intro K hK
    rw [div_le_iff₀' hApos]
    calc
      (A.comp T).essentialNorm ≤ ‖A.comp T - A.comp K‖ :=
        essentialNorm_le_norm_sub _ (hK.clm_comp A)
      _ = ‖A.comp (T - K)‖ := by rw [comp_sub]
      _ ≤ ‖A‖ * ‖T - K‖ := opNorm_comp_le A (T - K)

/-- Precomposing `T` with a bounded operator `B` scales the essential norm by at most `‖B‖`. -/
theorem essentialNorm_comp_le_right (T : E →L[𝕜] F) (B : G →L[𝕜] E) :
    (T.comp B).essentialNorm ≤ T.essentialNorm * ‖B‖ := by
  by_cases hB : ‖B‖ = 0
  · rw [hB, mul_zero]
    exact (essentialNorm_le_opNorm (T.comp B)).trans
      ((opNorm_comp_le T B).trans (by rw [hB, mul_zero]))
  · have hBpos : 0 < ‖B‖ := (norm_nonneg B).lt_of_ne' hB
    rw [← div_le_iff₀ hBpos, le_essentialNorm_iff]
    intro K hK
    rw [div_le_iff₀ hBpos]
    calc
      (T.comp B).essentialNorm ≤ ‖T.comp B - K.comp B‖ :=
        essentialNorm_le_norm_sub _ (hK.comp_clm B)
      _ = ‖(T - K).comp B‖ := by rw [sub_comp]
      _ ≤ ‖T - K‖ * ‖B‖ := opNorm_comp_le (T - K) B

end EssentialNorm

section EssentialNormComplete

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Into a Banach space `F`, an operator has zero essential norm if and only if it is compact. -/
@[simp, grind =]
theorem essentialNorm_eq_zero_iff {T : E →L[𝕜] F} :
    T.essentialNorm = 0 ↔ IsCompactOperator T := by
  let S := (compactOperator (RingHom.id 𝕜) E F).toAddSubgroup
  have hclosed : IsClosed (S : Set (E →L[𝕜] F)) := isClosed_setOfPred_isCompactOperator
  rw [essentialNorm_def]
  exact QuotientAddGroup.norm_mk_eq_zero (S := S)

end EssentialNormComplete

/-! ### Compact two-sided ideal, Calkin algebra, and Hilbert C⋆-structure -/

section CalkinAlgebra

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The two-sided ideal `𝓚(E)` of compact continuous linear endomorphisms in `E →L[𝕜] E`. -/
def compactTwoSidedIdeal : TwoSidedIdeal (E →L[𝕜] E) :=
  TwoSidedIdeal.mk'
    {K : E →L[𝕜] E | IsCompactOperator K}
    isCompactOperator_zero
    (fun h₁ h₂ ↦ h₁.add h₂)
    (fun {K} (h : IsCompactOperator K) ↦ by
      change IsCompactOperator (-K : E →L[𝕜] E)
      rw [FunLike.coe_neg]
      exact h.neg)
    (fun {A K} hK ↦ hK.mul_left A)
    (fun {K B} hK ↦ hK.mul_right B)

variable {𝕜 E}

/-- An endomorphism belongs to `compactTwoSidedIdeal 𝕜 E` iff it is compact. -/
@[simp, grind =]
theorem mem_compactTwoSidedIdeal_iff {T : E →L[𝕜] E} :
    T ∈ compactTwoSidedIdeal 𝕜 E ↔ IsCompactOperator T := by
  simp [compactTwoSidedIdeal]

/-- Set coercion of `compactTwoSidedIdeal 𝕜 E` to `{K | IsCompactOperator K}`. -/
theorem coe_compactTwoSidedIdeal :
    (compactTwoSidedIdeal 𝕜 E : Set (E →L[𝕜] E)) =
      {K : E →L[𝕜] E | IsCompactOperator K} := by
  ext T
  exact mem_compactTwoSidedIdeal_iff

variable (𝕜 E)

/-- The **Calkin algebra** `(E →L[𝕜] E) ⧸ compactTwoSidedIdeal 𝕜 E` of bounded linear
endomorphisms modulo compact operators. -/
abbrev CalkinAlgebra : Type _ :=
  (E →L[𝕜] E) ⧸ compactTwoSidedIdeal 𝕜 E

/-- The canonical surjective `𝕜`-algebra quotient homomorphism
`(E →L[𝕜] E) →ₐ[𝕜] CalkinAlgebra 𝕜 E`. -/
noncomputable def calkinMk : (E →L[𝕜] E) →ₐ[𝕜] CalkinAlgebra 𝕜 E :=
  Ideal.Quotient.mkₐ 𝕜 (compactTwoSidedIdeal 𝕜 E).asIdeal

variable {𝕜 E}

/-- Definitional unfolding of `ContinuousLinearMap.calkinMk`. -/
theorem calkinMk_def (T : E →L[𝕜] E) :
    calkinMk 𝕜 E T = Ideal.Quotient.mkₐ 𝕜 (compactTwoSidedIdeal 𝕜 E).asIdeal T :=
  (rfl)

/-- Agreement between `calkinMk` and `TwoSidedIdeal.Quotient.mk`. -/
theorem calkinMk_eq_quotientMk (T : E →L[𝕜] E) :
    calkinMk 𝕜 E T = TwoSidedIdeal.Quotient.mk (compactTwoSidedIdeal 𝕜 E) T :=
  TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk (compactTwoSidedIdeal 𝕜 E) T

/-- The canonical projection `calkinMk 𝕜 E` onto the Calkin algebra is surjective. -/
theorem calkinMk_surjective : Function.Surjective (calkinMk 𝕜 E) := by
  intro x
  obtain ⟨T, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (compactTwoSidedIdeal 𝕜 E) x
  exact ⟨T, calkinMk_eq_quotientMk T⟩

/-- The ring-homomorphism kernel of `calkinMk 𝕜 E` is `(compactTwoSidedIdeal 𝕜 E).asIdeal`. -/
@[simp]
theorem ker_calkinMk :
    RingHom.ker (calkinMk 𝕜 E) = (compactTwoSidedIdeal 𝕜 E).asIdeal := by
  ext T
  rw [RingHom.mem_ker, calkinMk_eq_quotientMk, TwoSidedIdeal.Quotient.eq_zero_iff_mem,
    TwoSidedIdeal.mem_asIdeal]

/-- The Calkin coset of `T` vanishes iff `T` is a compact operator. -/
@[simp, grind =]
theorem calkinMk_eq_zero_iff {T : E →L[𝕜] E} :
    calkinMk 𝕜 E T = 0 ↔ IsCompactOperator T := by
  rw [calkinMk_eq_quotientMk, TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_compactTwoSidedIdeal_iff]

/-- Two endomorphisms have the same Calkin coset iff their difference is compact. -/
@[simp]
theorem calkinMk_eq_iff {S T : E →L[𝕜] E} :
    calkinMk 𝕜 E S = calkinMk 𝕜 E T ↔ IsCompactOperator (S - T : E →L[𝕜] E) := by
  rw [calkinMk_eq_quotientMk, calkinMk_eq_quotientMk, TwoSidedIdeal.Quotient.eq,
    mem_compactTwoSidedIdeal_iff]

/-- The quotient seminorm in `CalkinAlgebra 𝕜 E` coincides with the essential norm. -/
@[simp]
theorem norm_calkinMk (T : E →L[𝕜] E) :
    ‖calkinMk 𝕜 E T‖ = T.essentialNorm := by
  rw [calkinMk_eq_quotientMk, TwoSidedIdeal.Quotient.norm_mk_eq, coe_compactTwoSidedIdeal,
    essentialNorm_eq_sInf_norm_add]

/-- Submultiplicativity of the essential norm for composable endomorphisms. -/
theorem essentialNorm_comp_le_mul (S T : E →L[𝕜] E) :
    (S.comp T).essentialNorm ≤ S.essentialNorm * T.essentialNorm := by
  rw [← norm_calkinMk, ← norm_calkinMk, ← norm_calkinMk]
  change ‖calkinMk 𝕜 E (S * T)‖ ≤ ‖calkinMk 𝕜 E S‖ * ‖calkinMk 𝕜 E T‖
  rw [map_mul]
  exact norm_mul_le _ _

/-- Submultiplicativity of the essential norm under ring multiplication of endomorphisms. -/
theorem essentialNorm_mul_le (S T : E →L[𝕜] E) :
    (S * T).essentialNorm ≤ S.essentialNorm * T.essentialNorm :=
  essentialNorm_comp_le_mul S T

/-- Single-sided parametrix equation in the Calkin algebra. -/
theorem calkinMk_mul_eq_one_iff {S T : E →L[𝕜] E} :
    calkinMk 𝕜 E S * calkinMk 𝕜 E T = 1 ↔
      IsCompactOperator (S.comp T - 1 : E →L[𝕜] E) := by
  rw [← map_mul, ← map_one (calkinMk 𝕜 E), calkinMk_eq_iff]
  rfl

/-- Two-sided parametrix characterization of mutually inverse Calkin cosets. -/
theorem calkinMk_parametrix_iff {S T : E →L[𝕜] E} :
    calkinMk 𝕜 E S * calkinMk 𝕜 E T = 1 ∧ calkinMk 𝕜 E T * calkinMk 𝕜 E S = 1 ↔
      IsCompactOperator (S.comp T - 1 : E →L[𝕜] E) ∧
        IsCompactOperator (T.comp S - 1 : E →L[𝕜] E) :=
  calkinMk_mul_eq_one_iff.and calkinMk_mul_eq_one_iff

/-- `compactTwoSidedIdeal 𝕜 E = ⊤` iff the identity operator on `E` is compact. -/
theorem compactTwoSidedIdeal_eq_top_iff_isCompactOperator_id :
    compactTwoSidedIdeal 𝕜 E = ⊤ ↔ IsCompactOperator (ContinuousLinearMap.id 𝕜 E) := by
  rw [← mem_compactTwoSidedIdeal_iff]
  refine ⟨fun h ↦ by rw [h]; trivial, fun h ↦ ?_⟩
  rw [eq_top_iff]
  intro T _
  simpa only [mul_one] using (compactTwoSidedIdeal 𝕜 E).mul_mem_left T (1 : E →L[𝕜] E) h

/-- The compact ideal is proper if and only if the identity operator is not compact. -/
theorem compactTwoSidedIdeal_ne_top_iff_not_isCompactOperator_id :
    compactTwoSidedIdeal 𝕜 E ≠ ⊤ ↔ ¬ IsCompactOperator (ContinuousLinearMap.id 𝕜 E) :=
  compactTwoSidedIdeal_eq_top_iff_isCompactOperator_id.not

/-- `CalkinAlgebra 𝕜 E` is nontrivial if and only if `compactTwoSidedIdeal 𝕜 E` is proper. -/
theorem nontrivial_calkinAlgebra_iff_compactTwoSidedIdeal_ne_top :
    Nontrivial (CalkinAlgebra 𝕜 E) ↔ compactTwoSidedIdeal 𝕜 E ≠ ⊤ := by
  constructor
  · intro hnt htop
    obtain ⟨x, y, hxy⟩ := hnt
    obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (compactTwoSidedIdeal 𝕜 E) x
    obtain ⟨b, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (compactTwoSidedIdeal 𝕜 E) y
    refine hxy (TwoSidedIdeal.Quotient.eq.mpr ?_)
    rw [htop]
    trivial
  · intro hne
    refine ⟨0, 1, fun h01 ↦ hne (eq_top_iff.mpr fun T _ ↦ ?_)⟩
    have h1 : (1 : E →L[𝕜] E) ∈ compactTwoSidedIdeal 𝕜 E := by
      rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.Quotient.mk_one]
      exact h01.symm
    simpa only [mul_one] using (compactTwoSidedIdeal 𝕜 E).mul_mem_left T 1 h1

end CalkinAlgebra

section CalkinClosed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- On a Banach space `E`, `compactTwoSidedIdeal 𝕜 E` is closed in the operator-norm topology. -/
instance instIsClosedCompactTwoSidedIdeal :
    IsClosed (compactTwoSidedIdeal 𝕜 E : Set (E →L[𝕜] E)) := by
  rw [coe_compactTwoSidedIdeal]
  exact isClosed_setOfPred_isCompactOperator

end CalkinClosed

section CalkinHilbert

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- On any complex Hilbert space `E`, the Calkin algebra `CalkinAlgebra ℂ E` carries a canonical
unital `C⋆`-algebra structure inherited from `(E →L[ℂ] E) ⧸ compactTwoSidedIdeal ℂ E`. -/
noncomputable instance instCStarAlgebraCalkinAlgebra :
    CStarAlgebra (CalkinAlgebra ℂ E) :=
  TwoSidedIdeal.Quotient.cstarAlgebra (compactTwoSidedIdeal ℂ E)

/-- On a complex Hilbert space `E`, the canonical projection
`(E →L[ℂ] E) →⋆ₐ[ℂ] CalkinAlgebra ℂ E` bundled as a unital `⋆`-algebra homomorphism. -/
noncomputable def calkinStarAlgHom : (E →L[ℂ] E) →⋆ₐ[ℂ] CalkinAlgebra ℂ E :=
  TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (compactTwoSidedIdeal ℂ E)

variable {E}

/-- Definitional unfolding of `ContinuousLinearMap.calkinStarAlgHom`. -/
theorem calkinStarAlgHom_def :
    calkinStarAlgHom E = TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (compactTwoSidedIdeal ℂ E) :=
  (rfl)

/-- Evaluating `calkinStarAlgHom E` on `T` agrees with the algebra quotient map `calkinMk ℂ E`. -/
@[simp, grind =]
theorem calkinStarAlgHom_apply (T : E →L[ℂ] E) :
    calkinStarAlgHom E T = calkinMk ℂ E T := by
  rw [calkinStarAlgHom_def, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply, calkinMk_eq_quotientMk]

/-- The Calkin projection on a complex Hilbert space intertwines `star`. -/
@[simp]
theorem star_calkinMk (T : E →L[ℂ] E) :
    star (calkinMk ℂ E T) = calkinMk ℂ E (star T) := by
  rw [← calkinStarAlgHom_apply, ← calkinStarAlgHom_apply, map_star]

/-- `C⋆`-identity in the Calkin algebra of a complex Hilbert space:
`‖star (π T) * π T‖ = ‖T‖_ess ^ 2`. -/
theorem norm_star_calkinMk_mul_self (T : E →L[ℂ] E) :
    ‖star (calkinMk ℂ E T) * calkinMk ℂ E T‖ = T.essentialNorm ^ 2 := by
  rw [CStarRing.norm_star_mul_self, norm_calkinMk, sq]

/-- Essential-norm `C⋆`-identity on a complex Hilbert space:
`‖T† ∘ T‖_ess = ‖T‖_ess ^ 2`. -/
theorem essentialNorm_adjoint_comp_self (T : E →L[ℂ] E) :
    (T†.comp T).essentialNorm = T.essentialNorm ^ 2 := by
  rw [← norm_calkinMk]
  change ‖calkinMk ℂ E (star T * T)‖ = T.essentialNorm ^ 2
  rw [map_mul, ← star_calkinMk, norm_star_calkinMk_mul_self]

end CalkinHilbert

/-! ### Banach non-degeneracy and unit norm in the Calkin algebra -/

section BanachNonDegeneracy

private lemma one_le_norm_one_quotient {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    {I : TwoSidedIdeal R} (hI : I ≠ ⊤) : 1 ≤ ‖(1 : R ⧸ I)‖ := by
  by_contra! h
  obtain ⟨m, hm, hm1⟩ := TwoSidedIdeal.Quotient.exists_norm_mk_lt (1 : R ⧸ I) (sub_pos.mpr h)
  rw [add_sub_cancel] at hm1
  have hm_mem : 1 - m ∈ I := by
    rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, map_sub, TwoSidedIdeal.Quotient.mk_one, hm,
      sub_self]
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one (x := m) hm1
  have h1_mem : (1 : R) ∈ I := by
    have hrw : (1 : R) = (u⁻¹ : Rˣ) * (1 - m) := by rw [← hu, Units.inv_mul]
    rw [hrw]
    exact I.mul_mem_left (u⁻¹ : Rˣ) (1 - m) hm_mem
  refine hI (eq_top_iff.mpr fun x _ ↦ ?_)
  simpa only [mul_one] using I.mul_mem_left x 1 h1_mem

/-- On a Banach space `E` whose compact operator ideal is proper, the unit of `CalkinAlgebra 𝕜 E`
has norm `1`. -/
theorem norm_one_calkinAlgebra_of_compactTwoSidedIdeal_ne_top {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hI : compactTwoSidedIdeal 𝕜 E ≠ ⊤) : ‖(1 : CalkinAlgebra 𝕜 E)‖ = 1 := by
  have hE_nt : Nontrivial E := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    refine hI (eq_top_iff.mpr fun T _ ↦ ?_)
    rw [Subsingleton.elim T 0]
    exact (compactTwoSidedIdeal 𝕜 E).zero_mem
  refine le_antisymm ?_ (one_le_norm_one_quotient hI)
  rw [← TwoSidedIdeal.Quotient.mk_one (compactTwoSidedIdeal 𝕜 E)]
  exact (TwoSidedIdeal.Quotient.norm_mk_le (compactTwoSidedIdeal 𝕜 E) 1).trans_eq norm_one

/-- On a Banach space `E`, `‖(1 : CalkinAlgebra 𝕜 E)‖ = 1` iff `compactTwoSidedIdeal 𝕜 E ≠ ⊤`. -/
theorem norm_one_calkinAlgebra_iff_compactTwoSidedIdeal_ne_top {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    ‖(1 : CalkinAlgebra 𝕜 E)‖ = 1 ↔ compactTwoSidedIdeal 𝕜 E ≠ ⊤ := by
  refine ⟨fun h1 htop ↦ ?_, norm_one_calkinAlgebra_of_compactTwoSidedIdeal_ne_top⟩
  have h0 : (1 : CalkinAlgebra 𝕜 E) = 0 := by
    rw [← TwoSidedIdeal.Quotient.mk_one (compactTwoSidedIdeal 𝕜 E),
      TwoSidedIdeal.Quotient.eq_zero_iff_mem, htop]
    trivial
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

section CompleteScalar

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Over complete `𝕜`, infinite dimensionality of `E` implies `compactTwoSidedIdeal 𝕜 E ≠ ⊤`. -/
theorem compactTwoSidedIdeal_ne_top_of_not_finiteDimensional
    (hE : ¬ FiniteDimensional 𝕜 E) : compactTwoSidedIdeal 𝕜 E ≠ ⊤ := by
  rw [compactTwoSidedIdeal_ne_top_iff_not_isCompactOperator_id]
  intro hid
  exact hE (FiniteDimensional.of_isCompactOperator_id hid)

/-- Over complete `𝕜`, infinite dimensionality of `E` makes `CalkinAlgebra 𝕜 E` nontrivial. -/
theorem nontrivial_calkinAlgebra_of_not_finiteDimensional
    (hE : ¬ FiniteDimensional 𝕜 E) : Nontrivial (CalkinAlgebra 𝕜 E) :=
  nontrivial_calkinAlgebra_iff_compactTwoSidedIdeal_ne_top.mpr
    (compactTwoSidedIdeal_ne_top_of_not_finiteDimensional hE)

/-- On an infinite-dimensional Banach space over complete `𝕜`, `‖(1 : CalkinAlgebra 𝕜 E)‖ = 1`. -/
theorem norm_one_calkinAlgebra [CompleteSpace E] (hE : ¬ FiniteDimensional 𝕜 E) :
    ‖(1 : CalkinAlgebra 𝕜 E)‖ = 1 :=
  norm_one_calkinAlgebra_of_compactTwoSidedIdeal_ne_top
    (compactTwoSidedIdeal_ne_top_of_not_finiteDimensional hE)

/-- On an infinite-dimensional Banach space over complete `𝕜`, `(id 𝕜 E).essentialNorm = 1`. -/
theorem essentialNorm_id [CompleteSpace E] (hE : ¬ FiniteDimensional 𝕜 E) :
    (ContinuousLinearMap.id 𝕜 E).essentialNorm = 1 := by
  rw [← norm_calkinMk]
  change ‖calkinMk 𝕜 E 1‖ = 1
  rw [map_one]
  exact norm_one_calkinAlgebra hE

end CompleteScalar

section LocallyCompactScalar

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Over locally compact `𝕜`, `compactTwoSidedIdeal 𝕜 E = ⊤` iff `FiniteDimensional 𝕜 E`. -/
theorem compactTwoSidedIdeal_eq_top_iff :
    compactTwoSidedIdeal 𝕜 E = ⊤ ↔ FiniteDimensional 𝕜 E := by
  have : CompleteSpace 𝕜 :=
    IsLeftUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace 𝕜
  exact compactTwoSidedIdeal_eq_top_iff_isCompactOperator_id.trans
    isCompactOperator_id_iff_finiteDimensional

/-- Over locally compact `𝕜`, `compactTwoSidedIdeal 𝕜 E ≠ ⊤` iff `¬ FiniteDimensional 𝕜 E`. -/
theorem compactTwoSidedIdeal_ne_top_iff :
    compactTwoSidedIdeal 𝕜 E ≠ ⊤ ↔ ¬ FiniteDimensional 𝕜 E :=
  compactTwoSidedIdeal_eq_top_iff.not

/-- Over a locally compact nontrivially normed field `𝕜` (in particular any `RCLike` field),
`CalkinAlgebra 𝕜 E` is nontrivial if and only if `E` is infinite-dimensional over `𝕜`. -/
theorem nontrivial_calkinAlgebra_iff :
    Nontrivial (CalkinAlgebra 𝕜 E) ↔ ¬ FiniteDimensional 𝕜 E :=
  nontrivial_calkinAlgebra_iff_compactTwoSidedIdeal_ne_top.trans compactTwoSidedIdeal_ne_top_iff

/-- On a Banach space `E` over locally compact `𝕜`, `‖(1 : CalkinAlgebra 𝕜 E)‖ = 1` iff `E` is
infinite-dimensional over `𝕜`. -/
theorem norm_one_calkinAlgebra_iff [CompleteSpace E] :
    ‖(1 : CalkinAlgebra 𝕜 E)‖ = 1 ↔ ¬ FiniteDimensional 𝕜 E :=
  norm_one_calkinAlgebra_iff_compactTwoSidedIdeal_ne_top.trans compactTwoSidedIdeal_ne_top_iff

/-- On a Banach space `E` over locally compact `𝕜`, `(id 𝕜 E).essentialNorm = 1` iff `E` is
infinite-dimensional over `𝕜`. -/
theorem essentialNorm_id_eq_one_iff [CompleteSpace E] :
    (ContinuousLinearMap.id 𝕜 E).essentialNorm = 1 ↔ ¬ FiniteDimensional 𝕜 E := by
  rw [← norm_calkinMk]
  change ‖calkinMk 𝕜 E 1‖ = 1 ↔ ¬ FiniteDimensional 𝕜 E
  rw [map_one]
  exact norm_one_calkinAlgebra_iff

end LocallyCompactScalar

section PadicCounterexample

open Polynomial

private lemma not_locallyCompactSpace_padicComplex : ¬ LocallyCompactSpace ℂ_[2] := by
  intro hlc
  have hfin : FiniteDimensional ℚ_[2] ℂ_[2] := FiniteDimensional.of_locallyCompactSpace ℚ_[2]
  set d := Module.finrank ℚ_[2] ℂ_[2]
  have hd_pos : 0 < d + 1 := Nat.succ_pos d
  have hdeg : ((X : ℂ_[2][X]) ^ (d + 1) - C (2 : ℂ_[2])).degree ≠ 0 := by
    rw [degree_X_pow_sub_C hd_pos]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root ((X : ℂ_[2][X]) ^ (d + 1) - C (2 : ℂ_[2])) hdeg
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hz
  have hN_pow : Algebra.norm ℚ_[2] (z ^ (d + 1)) = (Algebra.norm ℚ_[2] z) ^ (d + 1) :=
    map_pow (Algebra.norm ℚ_[2]) z (d + 1)
  have h2_eq : z ^ (d + 1) = algebraMap ℚ_[2] ℂ_[2] 2 := by
    rw [hz, map_ofNat]
  rw [h2_eq, Algebra.norm_algebraMap] at hN_pow
  have hnorm_eq : ‖((2 : ℕ) : ℚ_[2]) ^ d‖ = ‖(Algebra.norm ℚ_[2] z) ^ (d + 1)‖ := by
    simpa only [Nat.cast_ofNat] using congrArg Norm.norm hN_pow
  have h2_ne : (2 : ℚ_[2]) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  have hNz_ne : Algebra.norm ℚ_[2] z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero d)] at hN_pow
    exact h2_ne hN_pow
  rw [norm_pow, Padic.norm_p (p := 2), norm_pow,
    Padic.norm_eq_zpow_neg_valuation hNz_ne] at hnorm_eq
  have h1 : (((2 : ℕ) : ℝ)⁻¹) ^ d = (2 : ℝ) ^ (-(d : ℤ)) := by
    rw [Nat.cast_ofNat, inv_pow, zpow_neg, zpow_natCast]
  have h2 : (((2 : ℕ) : ℝ) ^ (-(Algebra.norm ℚ_[2] z).valuation)) ^ (d + 1) =
      (2 : ℝ) ^ (-(Algebra.norm ℚ_[2] z).valuation * (d + 1 : ℤ)) := by
    rw [Nat.cast_ofNat, ← zpow_natCast, ← zpow_mul]
    push_cast
    rfl
  rw [h1, h2] at hnorm_eq
  have hexp : -(d : ℤ) = -(Algebra.norm ℚ_[2] z).valuation * (d + 1 : ℤ) :=
    (zpow_right_inj₀ (by norm_num) (by norm_num)).mp hnorm_eq
  have hd0 : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr Module.finrank_pos
  rcases le_or_gt (Algebra.norm ℚ_[2] z).valuation 0 with hv0 | hv0 <;> nlinarith

/-- Counterexample showing that `[LocallyCompactSpace 𝕜]` cannot be dropped in
`ContinuousLinearMap.nontrivial_calkinAlgebra_iff`: over the complete nontrivially normed field
`ℂ_[2]`, `E = ℂ_[2]` is `1`-dimensional over `ℂ_[2]` yet `CalkinAlgebra ℂ_[2] ℂ_[2]` is
nontrivial with unit norm `1`. -/
theorem nontrivial_and_finiteDimensional_padicComplex :
    FiniteDimensional ℂ_[2] ℂ_[2] ∧ Nontrivial (CalkinAlgebra ℂ_[2] ℂ_[2]) ∧
      ‖(1 : CalkinAlgebra ℂ_[2] ℂ_[2])‖ = 1 := by
  have hnot_id : ¬ IsCompactOperator (ContinuousLinearMap.id ℂ_[2] ℂ_[2]) := by
    rw [coe_id', isCompactOperator_id_iff_locallyCompactSpace]
    exact not_locallyCompactSpace_padicComplex
  have hne_top : compactTwoSidedIdeal ℂ_[2] ℂ_[2] ≠ ⊤ :=
    compactTwoSidedIdeal_ne_top_iff_not_isCompactOperator_id.mpr hnot_id
  exact ⟨inferInstance,
    nontrivial_calkinAlgebra_iff_compactTwoSidedIdeal_ne_top.mpr hne_top,
    norm_one_calkinAlgebra_of_compactTwoSidedIdeal_ne_top hne_top⟩

end PadicCounterexample

end BanachNonDegeneracy

/-! ### Calkin--Atkinson theorem and the Fredholm index homomorphism on Calkin units -/

section CalkinAtkinson

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **Calkin--Atkinson theorem**: a bounded linear endomorphism `T` of a real or complex Banach
space `E` is Fredholm if and only if its Calkin coset `calkinMk 𝕜 E T` is a two-sided unit in
`CalkinAlgebra 𝕜 E`. -/
@[simp]
theorem isUnit_calkinMk_iff_isFredholm {T : E →L[𝕜] E} :
    IsUnit (calkinMk 𝕜 E T) ↔ T.IsFredholm := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  rw [TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨S, hS⟩ := calkinMk_surjective (u.inv : CalkinAlgebra 𝕜 E)
    refine ⟨S, (calkinMk_parametrix_iff (S := S) (T := T)).mp ⟨?_, ?_⟩⟩
    · rw [hS, ← hu]
      exact u.inv_val
    · rw [hS, ← hu]
      exact u.val_inv
  · rintro ⟨S, hST, hTS⟩
    obtain ⟨h1, h2⟩ := (calkinMk_parametrix_iff (S := S) (T := T)).mpr ⟨hST, hTS⟩
    exact ⟨⟨calkinMk 𝕜 E T, calkinMk 𝕜 E S, h2, h1⟩, rfl⟩

/-- If `S` and `T` have mutually inverse Calkin cosets, both `T` and `S` are Fredholm and
`S.index = -T.index`. -/
theorem isFredholm_and_index_eq_neg_of_calkinMk_mul_eq_one {S T : E →L[𝕜] E}
    (hST : calkinMk 𝕜 E S * calkinMk 𝕜 E T = 1)
    (hTS : calkinMk 𝕜 E T * calkinMk 𝕜 E S = 1) :
    T.IsFredholm ∧ S.IsFredholm ∧ S.index = -T.index := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  obtain ⟨hcST, hcTS⟩ := calkinMk_parametrix_iff.mp ⟨hST, hTS⟩
  exact ⟨.of_isCompactOperator_comp_sub_one hcST hcTS,
    .of_isCompactOperator_comp_sub_one hcTS hcST,
    index_eq_neg_of_isCompactOperator_comp_sub_one hcST hcTS⟩

/-- Fredholmness is preserved along equality of Calkin cosets. -/
theorem IsFredholm.of_calkinMk_eq {T₁ T₂ : E →L[𝕜] E} (h₁ : T₁.IsFredholm)
    (heq : calkinMk 𝕜 E T₁ = calkinMk 𝕜 E T₂) : T₂.IsFredholm := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  have hK : IsCompactOperator (T₂ - T₁ : E →L[𝕜] E) := calkinMk_eq_iff.mp heq.symm
  simpa only [add_sub_cancel] using h₁.add_of_isCompactOperator hK

/-- Two bounded operators in the same Calkin coset are simultaneously Fredholm. -/
theorem isFredholm_iff_of_calkinMk_eq {T₁ T₂ : E →L[𝕜] E}
    (heq : calkinMk 𝕜 E T₁ = calkinMk 𝕜 E T₂) : T₁.IsFredholm ↔ T₂.IsFredholm :=
  ⟨fun h ↦ h.of_calkinMk_eq heq, fun h ↦ h.of_calkinMk_eq heq.symm⟩

/-- Two Fredholm operators in the same Calkin coset have equal Fredholm index. -/
theorem index_eq_of_calkinMk_eq {T₁ T₂ : E →L[𝕜] E} (h₁ : T₁.IsFredholm)
    (heq : calkinMk 𝕜 E T₁ = calkinMk 𝕜 E T₂) : T₁.index = T₂.index := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  have hK : IsCompactOperator (T₂ - T₁ : E →L[𝕜] E) := calkinMk_eq_iff.mp heq.symm
  have hadd := index_add_of_isCompactOperator h₁ hK
  rwa [add_sub_cancel, eq_comm] at hadd

end CalkinAtkinson

section CalkinIndexDef

/-- The **Fredholm index** of a unit `u` in `(CalkinAlgebra 𝕜 E)ˣ`, defined as the Fredholm index
of any bounded operator lifting `u` along `calkinMk 𝕜 E`. -/
noncomputable def calkinIndex {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (u : (CalkinAlgebra 𝕜 E)ˣ) : ℤ :=
  (Classical.choose (calkinMk_surjective (u : CalkinAlgebra 𝕜 E))).index

/-- Definitional unfolding of `ContinuousLinearMap.calkinIndex`. -/
theorem calkinIndex_def {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (u : (CalkinAlgebra 𝕜 E)ˣ) :
    calkinIndex u = (Classical.choose (calkinMk_surjective (u : CalkinAlgebra 𝕜 E))).index :=
  (rfl)

end CalkinIndexDef

section CalkinIndex

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Evaluating `calkinIndex` on a Calkin unit `u` represented by `T : E →L[𝕜] E` recovers
`T.index`, independently of the chosen lift. -/
theorem calkinIndex_eq_index_of_calkinMk {u : (CalkinAlgebra 𝕜 E)ˣ} {T : E →L[𝕜] E}
    (hu : (u : CalkinAlgebra 𝕜 E) = calkinMk 𝕜 E T) :
    calkinIndex u = T.index := by
  rw [calkinIndex_def]
  have hchoose := Classical.choose_spec (calkinMk_surjective (u : CalkinAlgebra 𝕜 E))
  have hT_fred : T.IsFredholm := isUnit_calkinMk_iff_isFredholm.mp (hu ▸ u.isUnit)
  exact (index_eq_of_calkinMk_eq hT_fred (hu.symm.trans hchoose.symm)).symm

/-- The Calkin index of the unit associated with `IsUnit (calkinMk 𝕜 E T)` equals `T.index`. -/
@[simp]
theorem calkinIndex_isUnit_unit {T : E →L[𝕜] E} (hu : IsUnit (calkinMk 𝕜 E T)) :
    calkinIndex hu.unit = T.index :=
  calkinIndex_eq_index_of_calkinMk (IsUnit.unit_spec hu)

/-- The identity unit in the Calkin algebra has Fredholm index `0`. -/
@[simp, grind =]
theorem calkinIndex_one : calkinIndex (1 : (CalkinAlgebra 𝕜 E)ˣ) = 0 := by
  rw [calkinIndex_eq_index_of_calkinMk (T := ContinuousLinearMap.id 𝕜 E)
    (map_one (calkinMk 𝕜 E)).symm, index_id]

/-- Additivity of `calkinIndex` under multiplication of units in the Calkin algebra. -/
@[simp, grind =]
theorem calkinIndex_mul (u v : (CalkinAlgebra 𝕜 E)ˣ) :
    calkinIndex (u * v) = calkinIndex u + calkinIndex v := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  obtain ⟨S, hS⟩ := calkinMk_surjective (u : CalkinAlgebra 𝕜 E)
  obtain ⟨T, hT⟩ := calkinMk_surjective (v : CalkinAlgebra 𝕜 E)
  have hS_fred : S.IsFredholm := isUnit_calkinMk_iff_isFredholm.mp (hS ▸ u.isUnit)
  have hT_fred : T.IsFredholm := isUnit_calkinMk_iff_isFredholm.mp (hT ▸ v.isUnit)
  rw [calkinIndex_eq_index_of_calkinMk hS.symm, calkinIndex_eq_index_of_calkinMk hT.symm,
    calkinIndex_eq_index_of_calkinMk (T := S.comp T)]
  · simpa only [index_def] using hS_fred.index_comp hT_fred
  · rw [Units.val_mul, ← hS, ← hT, ← map_mul]
    rfl

/-- The **Fredholm index homomorphism** `(CalkinAlgebra 𝕜 E)ˣ →* Multiplicative ℤ` sending
multiplication of Calkin units to integer addition of Fredholm indices. -/
noncomputable def calkinIndexHom : (CalkinAlgebra 𝕜 E)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (calkinIndex u)
  map_one' := by rw [calkinIndex_one, ofAdd_zero]
  map_mul' u v := by rw [calkinIndex_mul, ofAdd_add]

/-- Definitional unfolding of `ContinuousLinearMap.calkinIndexHom`. -/
theorem calkinIndexHom_def (u : (CalkinAlgebra 𝕜 E)ˣ) :
    calkinIndexHom u = Multiplicative.ofAdd (calkinIndex u) :=
  (rfl)

/-- Unwrapping `Multiplicative.toAdd` on `calkinIndexHom u` recovers `calkinIndex u`. -/
@[simp, grind =]
theorem toAdd_calkinIndexHom (u : (CalkinAlgebra 𝕜 E)ˣ) :
    Multiplicative.toAdd (calkinIndexHom u) = calkinIndex u :=
  (rfl)

/-- Inversion of a Calkin unit negates its Fredholm index. -/
@[simp, grind =]
theorem calkinIndex_inv (u : (CalkinAlgebra 𝕜 E)ˣ) :
    calkinIndex u⁻¹ = -calkinIndex u := by
  have h := congrArg Multiplicative.toAdd (map_inv calkinIndexHom u)
  rwa [toAdd_inv, toAdd_calkinIndexHom, toAdd_calkinIndexHom] at h

/-- Natural-number powers of a Calkin unit scale its Fredholm index multiplicatively. -/
@[simp, grind =]
theorem calkinIndex_pow (u : (CalkinAlgebra 𝕜 E)ˣ) (n : ℕ) :
    calkinIndex (u ^ n) = n * calkinIndex u := by
  have h := congrArg Multiplicative.toAdd (map_pow calkinIndexHom u n)
  rwa [toAdd_pow, toAdd_calkinIndexHom, toAdd_calkinIndexHom, nsmul_eq_mul] at h

/-- Integer powers of a Calkin unit scale its Fredholm index multiplicatively. -/
@[simp, grind =]
theorem calkinIndex_zpow (u : (CalkinAlgebra 𝕜 E)ˣ) (n : ℤ) :
    calkinIndex (u ^ n) = n * calkinIndex u := by
  have h := congrArg Multiplicative.toAdd (map_zpow calkinIndexHom u n)
  rwa [toAdd_zpow, toAdd_calkinIndexHom, toAdd_calkinIndexHom, zsmul_eq_mul] at h

/-- Uniqueness of the Fredholm index descent: any map `f : (CalkinAlgebra 𝕜 E)ˣ → ℤ` satisfying
`f u = T.index` whenever `(u : CalkinAlgebra 𝕜 E) = calkinMk 𝕜 E T` equals `calkinIndex`. -/
theorem eq_calkinIndex_of_forall_calkinMk {f : (CalkinAlgebra 𝕜 E)ˣ → ℤ}
    (hf : ∀ (u : (CalkinAlgebra 𝕜 E)ˣ) (T : E →L[𝕜] E),
      (u : CalkinAlgebra 𝕜 E) = calkinMk 𝕜 E T → f u = T.index) :
    f = calkinIndex := by
  funext u
  obtain ⟨T, hT⟩ := calkinMk_surjective (u : CalkinAlgebra 𝕜 E)
  exact (hf u T hT.symm).trans (calkinIndex_eq_index_of_calkinMk hT.symm).symm

/-- The Fredholm index `calkinIndex : (CalkinAlgebra 𝕜 E)ˣ → ℤ` is locally constant on the group
of units of the Calkin algebra. -/
theorem isLocallyConstant_calkinIndex :
    IsLocallyConstant (calkinIndex (𝕜 := 𝕜) (E := E)) := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  obtain ⟨T, hT⟩ := calkinMk_surjective (u : CalkinAlgebra 𝕜 E)
  have hT_fred : T.IsFredholm := isUnit_calkinMk_iff_isFredholm.mp (hT ▸ u.isUnit)
  obtain ⟨ε, hε, hball⟩ := hT_fred.exists_pos_isFredholm_and_index_eq_of_norm_sub_lt
  have hcont : Continuous (Units.val : (CalkinAlgebra 𝕜 E)ˣ → CalkinAlgebra 𝕜 E) :=
    Units.continuous_val
  have hev : ∀ᶠ v : (CalkinAlgebra 𝕜 E)ˣ in 𝓝 u,
      ‖(v : CalkinAlgebra 𝕜 E) - (u : CalkinAlgebra 𝕜 E)‖ < ε := by
    have hball_mem :
        Metric.ball (u : CalkinAlgebra 𝕜 E) ε ∈ 𝓝 (u : CalkinAlgebra 𝕜 E) :=
      Metric.ball_mem_nhds _ hε
    filter_upwards [hcont.continuousAt hball_mem] with v hv
    simpa [Metric.mem_ball, dist_eq_norm] using hv
  filter_upwards [hev] with v hv
  obtain ⟨D, hD_mk, hD_norm⟩ :=
    TwoSidedIdeal.Quotient.exists_norm_mk_lt
      ((v : CalkinAlgebra 𝕜 E) - (u : CalkinAlgebra 𝕜 E)) (sub_pos.mpr hv)
  rw [add_sub_cancel] at hD_norm
  have hv_mk : (v : CalkinAlgebra 𝕜 E) = calkinMk 𝕜 E (T + D) := by
    rw [map_add, hT, calkinMk_eq_quotientMk D, hD_mk, add_sub_cancel]
  have hTD : (T + D).index = T.index := (hball (T + D) (by simpa using hD_norm)).2
  rw [calkinIndex_eq_index_of_calkinMk hv_mk, calkinIndex_eq_index_of_calkinMk hT.symm, hTD]

end CalkinIndex

/-! ### Essential norm and approximation numbers -/

section ApproximationNumber

/-- Over a locally compact scalar field `𝕜`, every approximation number `T.singularValue n`
bounds `T.essentialNorm` from above because finite-rank operators are compact. -/
theorem essentialNorm_le_singularValue {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [LocallyCompactSpace 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (n : ℕ) : T.essentialNorm ≤ T.singularValue n := by
  let c : ℝ≥0 := ⟨T.essentialNorm, T.essentialNorm_nonneg⟩
  have hnn : c ≤ T.singularValue n := by
    rw [le_singularValue_iff]
    intro R hR
    rw [← NNReal.coe_le_coe]
    have hfin : Module.Finite 𝕜 (LinearMap.range (R : E →ₗ[𝕜] F)) :=
      Module.rank_lt_aleph0_iff.mp (hR.trans_lt Cardinal.natCast_lt_aleph0)
    have hK : IsCompactOperator R :=
      LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfin)
    exact essentialNorm_le_norm_sub T hK
  exact NNReal.coe_le_coe.mpr hnn

/-- Over a locally compact scalar field `𝕜`, the essential norm is bounded above by the infimum
of all approximation numbers. -/
theorem essentialNorm_le_sInf_singularValue {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [LocallyCompactSpace 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) :
    T.essentialNorm ≤ sInf (Set.range fun n : ℕ ↦ (T.singularValue n : ℝ)) := by
  refine le_csInf ⟨(T.singularValue 0 : ℝ), 0, rfl⟩ ?_
  rintro _ ⟨n, rfl⟩
  exact essentialNorm_le_singularValue T n

/-- When the target `F` is an inner product space over `ℝ` or `ℂ`, the essential norm of `T`
equals the infimum of its approximation numbers `a_n(T)`. -/
theorem essentialNorm_eq_sInf_singularValue {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (T : E →L[𝕜] F) :
    T.essentialNorm = sInf (Set.range fun n : ℕ ↦ (T.singularValue n : ℝ)) := by
  refine le_antisymm (essentialNorm_le_sInf_singularValue T) ?_
  rw [le_essentialNorm_iff]
  intro K hK
  have hlimK : Tendsto (fun n : ℕ ↦ (K.singularValue n : ℝ)) atTop (𝓝 0) :=
    NNReal.tendsto_coe.mpr hK.tendsto_singularValue
  have hlim :
      Tendsto (fun n : ℕ ↦ ‖T - K‖ + (K.singularValue n : ℝ)) atTop (𝓝 ‖T - K‖) := by
    simpa using tendsto_const_nhds.add hlimK
  refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  have hbdd : BddBelow (Set.range fun m : ℕ ↦ (T.singularValue m : ℝ)) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact NNReal.coe_nonneg _⟩
  refine (csInf_le hbdd ⟨n, rfl⟩).trans ?_
  have hadd := (T - K).singularValue_add_index_le K 0 n
  rw [sub_add_cancel, zero_add, singularValue_zero] at hadd
  exact_mod_cast hadd

/-- When the target `F` is an inner product space over `ℝ` or `ℂ`, the approximation numbers
`a_n(T)` converge as `n → ∞` to the essential norm `T.essentialNorm`. -/
theorem tendsto_singularValue_essentialNorm {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (T : E →L[𝕜] F) :
    Tendsto (fun n : ℕ ↦ (T.singularValue n : ℝ)) atTop (𝓝 T.essentialNorm) := by
  rw [essentialNorm_eq_sInf_singularValue]
  have hant : Antitone fun n : ℕ ↦ (T.singularValue n : ℝ) :=
    fun _ _ hmn ↦ NNReal.coe_le_coe.mpr (T.antitone_singularValue hmn)
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ (T.singularValue n : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact NNReal.coe_nonneg _⟩
  exact tendsto_atTop_ciInf hant hbdd

/-- Between Hilbert spaces over `ℝ` or `ℂ`, the essential norm is invariant under taking the
Hilbert-space adjoint: `(T†).essentialNorm = T.essentialNorm`. -/
@[simp]
theorem essentialNorm_adjoint {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) : (T†).essentialNorm = T.essentialNorm := by
  rw [essentialNorm_eq_sInf_singularValue, essentialNorm_eq_sInf_singularValue]
  simp only [singularValue_adjoint]

/-- On a Hilbert space over `ℝ` or `ℂ`, the essential norm is invariant under `star`. -/
@[simp]
theorem essentialNorm_star {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (T : H →L[𝕜] H) : (star T).essentialNorm = T.essentialNorm := by
  rw [star_eq_adjoint, essentialNorm_adjoint]

end ApproximationNumber

/-! ### Non-vacuity witnesses on `ℓ²(ℕ, ℂ)` -/

section Witnesses

/-- The Calkin `C⋆`-algebra `CalkinAlgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` on `ℓ²(ℕ, ℂ)` is
nontrivial. -/
instance instNontrivialCalkinAlgebraL2Complex :
    Nontrivial (CalkinAlgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
  nontrivial_calkinAlgebra_iff.mpr fun _ ↦
    Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℂ)).finite

/-- Concrete witness on `lp (fun _ : ℕ ↦ ℂ) 2` exhibiting both a nonzero compact operator (with
essential norm `0` and non-invertible Calkin coset) and a Fredholm operator (the identity, with
essential norm `1` and invertible Calkin coset). -/
theorem exists_compact_and_unit_l2Complex :
    ∃ K U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      K ≠ 0 ∧ IsCompactOperator K ∧ K.essentialNorm = 0 ∧
        ¬ IsUnit (calkinMk ℂ (lp (fun _ : ℕ ↦ ℂ) 2) K) ∧
        U.essentialNorm = 1 ∧ IsUnit (calkinMk ℂ (lp (fun _ : ℕ ↦ ℂ) 2) U) := by
  let K : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    lp.diagonalTruncation (p := 2) (1 : ℓ^∞(ℕ, ℂ)) {0}
  have hK_ne : K ≠ 0 := by
    intro h0
    have heval :=
      congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
        T (lp.single 2 0 (1 : ℂ)) 0) h0
    simp [K] at heval
  have hK_cpt : IsCompactOperator K := by
    have h0 : Tendsto (fun n : ℕ ↦ ‖(lp.single ∞ 0 (1 : ℂ) : ℓ^∞(ℕ, ℂ)) n‖)
        cofinite (𝓝 0) := by
      rw [Nat.cofinite_eq_atTop]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp [lp.single_apply, hn.ne']
    have heq : K = lp.diagonalCLM (p := 2) (lp.single ∞ 0 (1 : ℂ)) := by
      simpa [K] using (lp.diagonalTruncation_eq_diagonalCLM (p := 2) (1 : ℓ^∞(ℕ, ℂ)) {0})
    rw [heq]
    exact lp.isCompactOperator_diagonalCLM _ h0
  have hK_not_unit : ¬ IsUnit (calkinMk ℂ (lp (fun _ : ℕ ↦ ℂ) 2) K) := by
    rw [calkinMk_eq_zero_iff.mpr hK_cpt]
    exact not_isUnit_zero
  refine ⟨K, ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2), hK_ne, hK_cpt,
    essentialNorm_eq_zero_of_isCompactOperator hK_cpt, hK_not_unit,
    essentialNorm_id (nontrivial_calkinAlgebra_iff.mp inferInstance), ?_⟩
  rw [isUnit_calkinMk_iff_isFredholm]
  exact .id

end Witnesses

end ContinuousLinearMap

end
