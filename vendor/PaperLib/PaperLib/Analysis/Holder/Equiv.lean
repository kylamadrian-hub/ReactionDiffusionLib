module

public import TauCeti.Analysis.Holder.Iterated
public import TauCeti.Analysis.Holder.Two

import TauCeti.Topology.MetricSpace.Holder

/-!
# Functoriality, Binary Products, and Low-Order Jet Equivalences for Bounded Hölder Spaces

Building on `TauCeti.HolderSpace`, `TauCeti.C1HolderSpace`, `TauCeti.C2HolderSpace`, and
`TauCeti.CkHolderSpace`, this module establishes three structural results for bounded global Hölder
spaces:

1. **Functoriality and isometric equivalences on `HolderSpace`**: identity and composition laws for
   Lipschitz precomposition (`compLipschitzL`) and continuous linear postcomposition (`compLeftL`),
   their commutation, continuous linear equivalences induced by bi-Lipschitz domain bijections
   (`compBiLipschitzCLE`) and continuous linear codomain equivalences (`compLeftCLE`), and linear
   isometric equivalences induced by domain isometries (`compIsometryLIE`) and codomain linear
   isometries (`compLeftLIE`).
2. **Binary product equivalence for `HolderSpace`**: pointwise pairing `prod`, bounded linear
   packaging `prodL`, and the continuous linear equivalence
   `prodCLE : HolderSpace α X (Y₁ × Y₂) ≃L[ℝ] HolderSpace α X Y₁ × HolderSpace α X Y₂`, with exact
   maximum decompositions for the uniform norm and global `α`-Hölder seminorm and sharp two-sided
   norm bounds with constants `1` and `2`.
3. **Canonical low-order jet equivalences**: underlying-function identifications between the
   arbitrary-order `ℓ¹`-sum jet space `CkHolderSpace k α E F` at orders `k = 0, 1, 2` and
   `HolderSpace α E F` (`equivHolderSpaceLIE`), `C1HolderSpace α E F` (`equivC1HolderSpaceCLE` with
   sharp bounds `1` and `2`), and `C2HolderSpace α E F` (`equivC2HolderSpaceCLE` with sharp bounds
   `1` and `3`), together with `Nontrivial` instances and concrete non-vacuity witnesses over `ℝ`.

## Main declarations
- `TauCeti.HolderSpace.compBiLipschitzCLE`, `TauCeti.HolderSpace.compIsometryLIE`: domain
  bi-Lipschitz and isometric equivalences on `HolderSpace`.
- `TauCeti.HolderSpace.compLeftCLE`, `TauCeti.HolderSpace.compLeftLIE`: codomain continuous linear
  and linear isometric equivalences on `HolderSpace`.
- `TauCeti.HolderSpace.prod`, `TauCeti.HolderSpace.prodL`, `TauCeti.HolderSpace.prodCLE`: binary
  codomain pairing and product continuous linear equivalence on `HolderSpace`.
- `TauCeti.HolderSpace.norm_toBoundedContinuousFunction_prod_eq_max`,
  `TauCeti.HolderSpace.nnHolderNorm_prod_eq_max`: exact componentwise maximum identities for the
  uniform norm and global `α`-Hölder seminorm.
- `TauCeti.CkHolderSpace.equivHolderSpaceLIE`, `TauCeti.CkHolderSpace.equivC1HolderSpaceCLE`,
  `TauCeti.CkHolderSpace.equivC2HolderSpaceCLE`: canonical jet equivalences at orders `0`, `1`, `2`.

## Source correspondence
- `prop:holder-functorial-equiv`:
  `TauCeti.HolderSpace.compLipschitzL_comp`, `TauCeti.HolderSpace.compBiLipschitzCLE`,
  `TauCeti.HolderSpace.compIsometryLIE`, `TauCeti.HolderSpace.norm_compIsometry`,
  `TauCeti.HolderSpace.compLeftL_id`, `TauCeti.HolderSpace.compLeftL_comp`,
  `TauCeti.HolderSpace.compLeftL_comp_compLipschitzL`, `TauCeti.HolderSpace.compLeftCLE`,
  `TauCeti.HolderSpace.nnHolderNorm_comp_linearIsometryEquiv`,
  `TauCeti.HolderSpace.compLeftLIE`, `TauCeti.HolderSpace.norm_compLeftLIE`.
- `thm:holder-prod-equiv`: `TauCeti.HolderSpace.prod`, `TauCeti.HolderSpace.prodL`,
  `TauCeti.HolderSpace.prodCLE`,
  `TauCeti.HolderSpace.norm_toBoundedContinuousFunction_prod_eq_max`,
  `TauCeti.HolderSpace.nnHolderNorm_prod_eq_max`, `TauCeti.HolderSpace.norm_prodCLE_apply_le`,
  `TauCeti.HolderSpace.norm_le_add_norm_fst_snd`,
  `TauCeti.HolderSpace.norm_le_two_mul_max_norm_fst_snd`, `TauCeti.HolderSpace.norm_prodCLE_le_one`,
  `TauCeti.HolderSpace.norm_prodCLE_symm_le_two`.
- `thm:holder-low-order-jet-equiv`: `TauCeti.CkHolderSpace.equivHolderSpaceLIE`,
  `TauCeti.CkHolderSpace.norm_equivHolderSpaceLIE`, `TauCeti.CkHolderSpace.equivC1HolderSpaceCLE`,
  `TauCeti.CkHolderSpace.norm_equivC1HolderSpaceCLE_le`,
  `TauCeti.CkHolderSpace.norm_le_two_mul_norm_equivC1HolderSpaceCLE`,
  `TauCeti.CkHolderSpace.equivC2HolderSpaceCLE`,
  `TauCeti.CkHolderSpace.norm_equivC2HolderSpaceCLE_le`,
  `TauCeti.CkHolderSpace.norm_le_three_mul_norm_equivC2HolderSpaceCLE`.
-/

public section

noncomputable section

open scoped NNReal ENNReal BoundedContinuousFunction

namespace TauCeti

/-- Postcomposing a bounded continuous map `u : X →ᵇ G` with a linear isometric equivalence
preserves the uniform norm (including when `X` is empty, where both norms are `0`). -/
private theorem norm_compLeftContinuousBounded_linearIsometryEquiv {X G G' : Type*}
    [TopologicalSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] (e : G ≃ₗᵢ[ℝ] G') (u : X →ᵇ G) :
    ‖(e.toContinuousLinearEquiv : G →L[ℝ] G').compLeftContinuousBounded X u‖ = ‖u‖ := by
  have hpt : ∀ x, ((e.toContinuousLinearEquiv : G →L[ℝ] G').compLeftContinuousBounded X u) x =
      e (u x) := fun x ↦ by simp
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr fun x ↦ ?_)
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ ?_)
  · rw [hpt x, e.norm_map]; exact u.norm_coe_le_norm x
  · have hx :=
      ((e.toContinuousLinearEquiv : G →L[ℝ] G').compLeftContinuousBounded X u).norm_coe_le_norm x
    rwa [hpt x, e.norm_map] at hx

namespace HolderSpace

/-! ### Functoriality and Isometric Equivalences on `HolderSpace` -/

section Functoriality

variable {α : ℝ≥0} {X X' X'' Y Y' Y'' : Type*}
  [MetricSpace X] [MetricSpace X'] [MetricSpace X'']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup Y''] [NormedSpace ℝ Y'']

/-- Contravariant functoriality of Lipschitz precomposition on `HolderSpace`: precomposing with
`φ` and then `ψ` agrees with precomposing by `φ ∘ ψ`. -/
@[simp] theorem compLipschitzL_comp {K₁ K₂ : ℝ≥0} {φ : X' → X} {ψ : X'' → X'}
    (hφ : LipschitzWith K₁ φ) (hψ : LipschitzWith K₂ ψ) :
    (compLipschitzL (α := α) (Y := Y) ψ hψ).comp (compLipschitzL φ hφ) =
      compLipschitzL (φ ∘ ψ) (hφ.comp hψ) := by ext f x; simp

/-- A bi-Lipschitz equivalence `e : X' ≃ X` of metric spaces induces a continuous `ℝ`-linear
equivalence `HolderSpace α X Y ≃L[ℝ] HolderSpace α X' Y` by precomposition. -/
def compBiLipschitzCLE {K₁ K₂ : ℝ≥0} (e : X' ≃ X) (he : LipschitzWith K₁ e)
    (he_symm : LipschitzWith K₂ e.symm) : HolderSpace α X Y ≃L[ℝ] HolderSpace α X' Y :=
  ContinuousLinearEquiv.equivOfInverse
    (compLipschitzL (α := α) (Y := Y) e he) (compLipschitzL (α := α) (Y := Y) e.symm he_symm)
    (fun f ↦ by ext x; simp) (fun f ↦ by ext x; simp)

theorem compBiLipschitzCLE_def {K₁ K₂ : ℝ≥0} (e : X' ≃ X) (he : LipschitzWith K₁ e)
    (he_symm : LipschitzWith K₂ e.symm) (f : HolderSpace α X Y) :
    compBiLipschitzCLE (α := α) (Y := Y) e he he_symm f = compLipschitzL e he f := by rfl

@[simp, grind =] theorem compBiLipschitzCLE_apply {K₁ K₂ : ℝ≥0} (e : X' ≃ X)
    (he : LipschitzWith K₁ e) (he_symm : LipschitzWith K₂ e.symm) (f : HolderSpace α X Y)
    (x : X') : compBiLipschitzCLE (α := α) (Y := Y) e he he_symm f x = f (e x) := by
  rw [compBiLipschitzCLE_def, compLipschitzL_apply]

@[simp, grind =] theorem compBiLipschitzCLE_symm_apply {K₁ K₂ : ℝ≥0} (e : X' ≃ X)
    (he : LipschitzWith K₁ e) (he_symm : LipschitzWith K₂ e.symm) (f : HolderSpace α X' Y)
    (x : X) : (compBiLipschitzCLE (α := α) (Y := Y) e he he_symm).symm f x = f (e.symm x) :=
  compLipschitzL_apply he_symm f x

/-- The inverse of `compBiLipschitzCLE e` is `compBiLipschitzCLE e.symm`. -/
theorem compBiLipschitzCLE_symm {K₁ K₂ : ℝ≥0} (e : X' ≃ X) (he : LipschitzWith K₁ e)
    (he_symm : LipschitzWith K₂ e.symm) :
    (compBiLipschitzCLE (α := α) (Y := Y) e he he_symm).symm =
      compBiLipschitzCLE e.symm he_symm he := by ext f x; simp

/-- Precomposition with an isometric equivalence `e : X' ≃ᵢ X` preserves the `HolderSpace` norm. -/
theorem norm_compIsometry (e : X' ≃ᵢ X) (f : HolderSpace α X Y) :
    ‖compLipschitzL (e : X' → X) e.isometry.lipschitzWith f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · simpa using
      (compLipschitzL (α := α) (Y := Y) (e : X' → X) e.isometry.lipschitzWith).le_of_opNorm_le
        (norm_compLipschitzL_le_one e.isometry.lipschitzWith) f
  · have hinv : compLipschitzL (e.symm : X → X') e.symm.isometry.lipschitzWith
        (compLipschitzL (e : X' → X) e.isometry.lipschitzWith f) = f := by ext x; simp
    calc
      ‖f‖ = ‖compLipschitzL (e.symm : X → X') e.symm.isometry.lipschitzWith
          (compLipschitzL (e : X' → X) e.isometry.lipschitzWith f)‖ := by rw [hinv]
      _ ≤ ‖compLipschitzL (e : X' → X) e.isometry.lipschitzWith f‖ := by
        simpa using (compLipschitzL (α := α) (Y := Y) (e.symm : X → X')
          e.symm.isometry.lipschitzWith).le_of_opNorm_le
          (norm_compLipschitzL_le_one e.symm.isometry.lipschitzWith) _

/-- An isometric equivalence `e : X' ≃ᵢ X` of metric spaces induces a linear isometric equivalence
`HolderSpace α X Y ≃ₗᵢ[ℝ] HolderSpace α X' Y` by precomposition. -/
def compIsometryLIE (e : X' ≃ᵢ X) : HolderSpace α X Y ≃ₗᵢ[ℝ] HolderSpace α X' Y :=
  LinearIsometryEquiv.mk
    (compBiLipschitzCLE (α := α) (Y := Y) e.toEquiv
      e.isometry.lipschitzWith e.symm.isometry.lipschitzWith).toLinearEquiv (norm_compIsometry e)

theorem compIsometryLIE_def (e : X' ≃ᵢ X) (f : HolderSpace α X Y) :
    compIsometryLIE (α := α) (Y := Y) e f =
      compLipschitzL (e : X' → X) e.isometry.lipschitzWith f := by rfl

@[simp, grind =] theorem compIsometryLIE_apply (e : X' ≃ᵢ X) (f : HolderSpace α X Y) (x : X') :
    compIsometryLIE (α := α) (Y := Y) e f x = f (e x) := by
  rw [compIsometryLIE_def, compLipschitzL_apply]

@[simp, grind =] theorem compIsometryLIE_symm_apply (e : X' ≃ᵢ X) (f : HolderSpace α X' Y)
    (x : X) : (compIsometryLIE (α := α) (Y := Y) e).symm f x = f (e.symm x) :=
  compLipschitzL_apply e.symm.isometry.lipschitzWith f x

/-- Precomposition by `compIsometryLIE e` preserves the `HolderSpace` norm. -/
theorem norm_compIsometryLIE (e : X' ≃ᵢ X) (f : HolderSpace α X Y) :
    ‖compIsometryLIE (α := α) (Y := Y) e f‖ = ‖f‖ := (compIsometryLIE e).norm_map f

@[simp] theorem compIsometryLIE_refl :
    compIsometryLIE (α := α) (Y := Y) (IsometryEquiv.refl X) =
      LinearIsometryEquiv.refl ℝ (HolderSpace α X Y) := by ext f x; rw [compIsometryLIE_apply]; rfl

@[simp] theorem compIsometryLIE_trans (e₁ : X'' ≃ᵢ X') (e₂ : X' ≃ᵢ X) :
    compIsometryLIE (α := α) (Y := Y) (e₁.trans e₂) =
      (compIsometryLIE e₂).trans (compIsometryLIE e₁) := by ext f x; simp

/-- Postcomposition with the identity continuous linear map on `Y` is the identity on
`HolderSpace α X Y`. -/
@[simp] theorem compLeftL_id :
    compLeftL (α := α) (X := X) (.id ℝ Y) = ContinuousLinearMap.id ℝ (HolderSpace α X Y) := by
  ext f x; simp

/-- Covariant functoriality of continuous linear postcomposition on `HolderSpace`. -/
@[simp] theorem compLeftL_comp (S : Y' →L[ℝ] Y'') (T : Y →L[ℝ] Y') :
    (compLeftL (α := α) (X := X) S).comp (compLeftL T) = compLeftL (S.comp T) := by ext f x; simp

/-- Continuous linear postcomposition commutes with Lipschitz precomposition on `HolderSpace`. -/
theorem compLeftL_comp_compLipschitzL {K : ℝ≥0} (T : Y →L[ℝ] Y') (φ : X' → X)
    (hφ : LipschitzWith K φ) :
    (compLeftL (α := α) (X := X') T).comp (compLipschitzL φ hφ) =
      (compLipschitzL φ hφ).comp (compLeftL T) := by ext f x; simp

/-- A continuous `ℝ`-linear equivalence `e : Y ≃L[ℝ] Y'` of codomains induces a continuous
`ℝ`-linear equivalence `HolderSpace α X Y ≃L[ℝ] HolderSpace α X Y'` by postcomposition. -/
def compLeftCLE (e : Y ≃L[ℝ] Y') : HolderSpace α X Y ≃L[ℝ] HolderSpace α X Y' :=
  ContinuousLinearEquiv.equivOfInverse
    (compLeftL (α := α) (X := X) (e : Y →L[ℝ] Y'))
    (compLeftL (α := α) (X := X) (e.symm : Y' →L[ℝ] Y))
    (fun f ↦ by ext x; simp) (fun f ↦ by ext x; simp)

theorem compLeftCLE_def (e : Y ≃L[ℝ] Y') (f : HolderSpace α X Y) :
    compLeftCLE (α := α) (X := X) e f = compLeftL (e : Y →L[ℝ] Y') f := by rfl

@[simp, grind =] theorem compLeftCLE_apply (e : Y ≃L[ℝ] Y') (f : HolderSpace α X Y) (x : X) :
    compLeftCLE (α := α) (X := X) e f x = e (f x) := by simp [compLeftCLE_def]

@[simp, grind =] theorem compLeftCLE_symm_apply (e : Y ≃L[ℝ] Y') (f : HolderSpace α X Y') (x : X) :
    (compLeftCLE (α := α) (X := X) e).symm f x = e.symm (f x) :=
  compLeftL_apply (e.symm : Y' →L[ℝ] Y) f x

@[simp] theorem compLeftCLE_refl :
    compLeftCLE (α := α) (X := X) (ContinuousLinearEquiv.refl ℝ Y) =
      ContinuousLinearEquiv.refl ℝ (HolderSpace α X Y) := by ext f x; simp

@[simp] theorem compLeftCLE_trans (e₁ : Y ≃L[ℝ] Y') (e₂ : Y' ≃L[ℝ] Y'') :
    compLeftCLE (α := α) (X := X) (e₁.trans e₂) =
      (compLeftCLE e₁).trans (compLeftCLE e₂) := by ext f x; simp

/-- Postcomposing a map `f : X → F` with a linear isometric equivalence `e : F ≃ₗᵢ[𝕜] F'` preserves
the global `α`-Hölder seminorm `nnHolderNorm`. -/
@[simp] theorem nnHolderNorm_comp_linearIsometryEquiv {𝕜 F F' : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup F] [SeminormedAddCommGroup F'] [Module 𝕜 F] [Module 𝕜 F']
    (e : F ≃ₗᵢ[𝕜] F') (f : X → F) :
    nnHolderNorm α (fun x ↦ e (f x)) = nnHolderNorm α f := by
  have he : eHolderNorm α (fun x ↦ e (f x)) = eHolderNorm α f := by
    refine le_antisymm (eHolderNorm_le_iff.mpr fun x y ↦ ?_) (eHolderNorm_le_iff.mpr fun x y ↦ ?_)
    · rw [e.isometry.edist_eq]; exact edist_le_eHolderNorm_mul α f x y
    · rw [← e.isometry.edist_eq]; exact edist_le_eHolderNorm_mul α (fun z ↦ e (f z)) x y
  exact congrArg ENNReal.toNNReal he

/-- A linear isometric equivalence `e : Y ≃ₗᵢ[ℝ] Y'` of normed codomains induces a linear isometric
equivalence `HolderSpace α X Y ≃ₗᵢ[ℝ] HolderSpace α X Y'` by postcomposition. -/
def compLeftLIE (e : Y ≃ₗᵢ[ℝ] Y') : HolderSpace α X Y ≃ₗᵢ[ℝ] HolderSpace α X Y' :=
  LinearIsometryEquiv.mk (compLeftCLE (α := α) (X := X) e.toContinuousLinearEquiv).toLinearEquiv
    fun f ↦ by
      change ‖compLeftCLE (α := α) (X := X) e.toContinuousLinearEquiv f‖ = ‖f‖
      rw [norm_def, norm_def f]; congr 1
      · have hbcf : (compLeftCLE (α := α) (X := X)
            e.toContinuousLinearEquiv f).toBoundedContinuousFunction =
            (e.toContinuousLinearEquiv : Y →L[ℝ] Y').compLeftContinuousBounded X
              f.toBoundedContinuousFunction := by ext x; simp
        rw [hbcf, norm_compLeftContinuousBounded_linearIsometryEquiv]
      · have hfun : (((compLeftCLE (α := α) (X := X)
            e.toContinuousLinearEquiv f).toBoundedContinuousFunction : X → Y')) =
            fun x ↦ e (f.toBoundedContinuousFunction x) := by ext x; simp
        rw [hfun, nnHolderNorm_comp_linearIsometryEquiv]

theorem compLeftLIE_def (e : Y ≃ₗᵢ[ℝ] Y') (f : HolderSpace α X Y) :
    compLeftLIE (α := α) (X := X) e f =
      compLeftL (e.toContinuousLinearEquiv : Y →L[ℝ] Y') f := by rfl

@[simp, grind =] theorem compLeftLIE_apply (e : Y ≃ₗᵢ[ℝ] Y') (f : HolderSpace α X Y) (x : X) :
    compLeftLIE (α := α) (X := X) e f x = e (f x) := by simp [compLeftLIE_def]

@[simp, grind =] theorem compLeftLIE_symm_apply (e : Y ≃ₗᵢ[ℝ] Y') (f : HolderSpace α X Y') (x : X) :
    (compLeftLIE (α := α) (X := X) e).symm f x = e.symm (f x) :=
  compLeftL_apply (e.symm.toContinuousLinearEquiv : Y' →L[ℝ] Y) f x

/-- Postcomposition by `compLeftLIE e` preserves the `HolderSpace` norm. -/
theorem norm_compLeftLIE (e : Y ≃ₗᵢ[ℝ] Y') (f : HolderSpace α X Y) :
    ‖compLeftLIE (α := α) (X := X) e f‖ = ‖f‖ := (compLeftLIE e).norm_map f

@[simp] theorem compLeftLIE_refl :
    compLeftLIE (α := α) (X := X) (LinearIsometryEquiv.refl ℝ Y) =
      LinearIsometryEquiv.refl ℝ (HolderSpace α X Y) := by ext f x; simp

@[simp] theorem compLeftLIE_trans (e₁ : Y ≃ₗᵢ[ℝ] Y') (e₂ : Y' ≃ₗᵢ[ℝ] Y'') :
    compLeftLIE (α := α) (X := X) (e₁.trans e₂) =
      (compLeftLIE e₁).trans (compLeftLIE e₂) := by ext f x; simp

end Functoriality

/-! ### Binary Product Equivalence for `HolderSpace` -/

section Prod

variable {α : ℝ≥0} {X Y₁ Y₂ : Type*} [MetricSpace X]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

private theorem holderWith_prod_mk (f₁ : HolderSpace α X Y₁) (f₂ : HolderSpace α X Y₂) :
    HolderWith (max (nnHolderNorm α (f₁ : X → Y₁)) (nnHolderNorm α (f₂ : X → Y₂))) α
      (fun x ↦ (f₁ x, f₂ x)) := fun x y ↦ by
  rw [Prod.edist_eq, max_le_iff]
  exact ⟨(f₁.holderWith x y).trans (by gcongr; exact le_max_left _ _),
    (f₂.holderWith x y).trans (by gcongr; exact le_max_right _ _)⟩

/-- Pointwise pairing `(f₁, f₂) ↦ (x ↦ (f₁ x, f₂ x))` of two bounded `α`-Hölder functions into a
product normed space `Y₁ × Y₂`. -/
def prod (f₁ : HolderSpace α X Y₁) (f₂ : HolderSpace α X Y₂) : HolderSpace α X (Y₁ × Y₂) :=
  compLeftL (.inl ℝ Y₁ Y₂) f₁ + compLeftL (.inr ℝ Y₁ Y₂) f₂

@[simp, grind =] theorem prod_apply (f₁ : HolderSpace α X Y₁) (f₂ : HolderSpace α X Y₂) (x : X) :
    prod f₁ f₂ x = (f₁ x, f₂ x) := by simp [prod]

theorem prod_def (f₁ : HolderSpace α X Y₁) (f₂ : HolderSpace α X Y₂) :
    (prod f₁ f₂ : X → Y₁ × Y₂) = fun x ↦ (f₁ x, f₂ x) := funext (prod_apply f₁ f₂)

@[simp, grind =] theorem fst_prod (f₁ : HolderSpace α X Y₁) (f₂ : HolderSpace α X Y₂) :
    compLeftL (.fst ℝ Y₁ Y₂) (prod f₁ f₂) = f₁ := by ext x; simp

@[simp, grind =] theorem snd_prod (f₁ : HolderSpace α X Y₁) (f₂ : HolderSpace α X Y₂) :
    compLeftL (.snd ℝ Y₁ Y₂) (prod f₁ f₂) = f₂ := by ext x; simp

@[simp] theorem prod_fst_snd (f : HolderSpace α X (Y₁ × Y₂)) :
    prod (compLeftL (.fst ℝ Y₁ Y₂) f) (compLeftL (.snd ℝ Y₁ Y₂) f) = f := by ext x <;> simp

@[simp] theorem prod_zero_zero : prod (0 : HolderSpace α X Y₁) (0 : HolderSpace α X Y₂) = 0 := by
  ext x <;> simp

@[simp] theorem prod_add_add (f₁ g₁ : HolderSpace α X Y₁) (f₂ g₂ : HolderSpace α X Y₂) :
    prod (f₁ + g₁) (f₂ + g₂) = prod f₁ f₂ + prod g₁ g₂ := by ext x <;> simp

@[simp] theorem prod_smul_smul (c : ℝ) (f₁ : HolderSpace α X Y₁) (f₂ : HolderSpace α X Y₂) :
    prod (c • f₁) (c • f₂) = c • prod f₁ f₂ := by ext x <;> simp

/-- For `f : HolderSpace α X (Y₁ × Y₂)`, the uniform norm `‖f.toBoundedContinuousFunction‖` equals
the maximum of the uniform norms of its coordinate projections, including when `X` is empty (where
both sides equal `0`). -/
theorem norm_toBoundedContinuousFunction_prod_eq_max (f : HolderSpace α X (Y₁ × Y₂)) :
    ‖f.toBoundedContinuousFunction‖ =
      max ‖(compLeftL (.fst ℝ Y₁ Y₂) f).toBoundedContinuousFunction‖
        ‖(compLeftL (.snd ℝ Y₁ Y₂) f).toBoundedContinuousFunction‖ := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine (BoundedContinuousFunction.norm_le (le_max_of_le_left (norm_nonneg _))).mpr fun x ↦ ?_
    rw [toBoundedContinuousFunction_apply, Prod.norm_def]
    exact max_le_max
      (by simpa using (compLeftL (.fst ℝ Y₁ Y₂) f).toBoundedContinuousFunction.norm_coe_le_norm x)
      (by simpa using (compLeftL (.snd ℝ Y₁ Y₂) f).toBoundedContinuousFunction.norm_coe_le_norm x)
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ ?_
    have hfx : max ‖(f x).1‖ ‖(f x).2‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
      simpa only [toBoundedContinuousFunction_apply, Prod.norm_def] using
        f.toBoundedContinuousFunction.norm_coe_le_norm x
    simpa using (le_max_left ‖(f x).1‖ ‖(f x).2‖).trans hfx
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ ?_
    have hfx : max ‖(f x).1‖ ‖(f x).2‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
      simpa only [toBoundedContinuousFunction_apply, Prod.norm_def] using
        f.toBoundedContinuousFunction.norm_coe_le_norm x
    simpa using (le_max_right ‖(f x).1‖ ‖(f x).2‖).trans hfx

@[simp] theorem norm_toBoundedContinuousFunction_prod (f₁ : HolderSpace α X Y₁)
    (f₂ : HolderSpace α X Y₂) :
    ‖(prod f₁ f₂).toBoundedContinuousFunction‖ =
      max ‖f₁.toBoundedContinuousFunction‖ ‖f₂.toBoundedContinuousFunction‖ := by
  simpa using norm_toBoundedContinuousFunction_prod_eq_max (prod f₁ f₂)

/-- For `f : HolderSpace α X (Y₁ × Y₂)`, the global `α`-Hölder seminorm equals the maximum of the
global `α`-Hölder seminorms of its coordinate projections. -/
theorem nnHolderNorm_prod_eq_max (f : HolderSpace α X (Y₁ × Y₂)) :
    nnHolderNorm α (f : X → Y₁ × Y₂) =
      max (nnHolderNorm α (compLeftL (.fst ℝ Y₁ Y₂) f : X → Y₁))
        (nnHolderNorm α (compLeftL (.snd ℝ Y₁ Y₂) f : X → Y₂)) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · have hpair := holderWith_prod_mk (compLeftL (.fst ℝ Y₁ Y₂) f) (compLeftL (.snd ℝ Y₁ Y₂) f)
    have hfun : (fun x ↦ (compLeftL (.fst ℝ Y₁ Y₂) f x, compLeftL (.snd ℝ Y₁ Y₂) f x)) =
        (f : X → Y₁ × Y₂) := by ext x <;> simp
    rw [hfun] at hpair; exact hpair.nnholderNorm_le
  · exact HolderWith.nnholderNorm_le fun x y ↦ by
      simpa [Prod.edist_eq] using le_trans (le_max_left _ _) (f.holderWith x y)
  · exact HolderWith.nnholderNorm_le fun x y ↦ by
      simpa [Prod.edist_eq] using le_trans (le_max_right _ _) (f.holderWith x y)

@[simp] theorem nnHolderNorm_prod (f₁ : HolderSpace α X Y₁) (f₂ : HolderSpace α X Y₂) :
    nnHolderNorm α (prod f₁ f₂ : X → Y₁ × Y₂) =
      max (nnHolderNorm α (f₁ : X → Y₁)) (nnHolderNorm α (f₂ : X → Y₂)) := by
  simpa using nnHolderNorm_prod_eq_max (prod f₁ f₂)

/-- The `HolderSpace` norm of `f : HolderSpace α X (Y₁ × Y₂)` is bounded above by the sum of the
`HolderSpace` norms of its two coordinate projections. -/
theorem norm_le_add_norm_fst_snd (f : HolderSpace α X (Y₁ × Y₂)) :
    ‖f‖ ≤ ‖compLeftL (.fst ℝ Y₁ Y₂) f‖ + ‖compLeftL (.snd ℝ Y₁ Y₂) f‖ := by
  set f₁ := compLeftL (.fst ℝ Y₁ Y₂) f
  set f₂ := compLeftL (.snd ℝ Y₁ Y₂) f
  rw [norm_def f, norm_def f₁, norm_def f₂, coe_toBoundedContinuousFunction,
    coe_toBoundedContinuousFunction, coe_toBoundedContinuousFunction,
    norm_toBoundedContinuousFunction_prod_eq_max f, nnHolderNorm_prod_eq_max f, NNReal.coe_max]
  linarith [max_le (le_add_of_nonneg_right (norm_nonneg f₂.toBoundedContinuousFunction))
      (le_add_of_nonneg_left (norm_nonneg f₁.toBoundedContinuousFunction)),
    max_le (le_add_of_nonneg_right (NNReal.coe_nonneg (nnHolderNorm α (f₂ : X → Y₂))))
      (le_add_of_nonneg_left (NNReal.coe_nonneg (nnHolderNorm α (f₁ : X → Y₁))))]

/-- The `HolderSpace` norm of `f : HolderSpace α X (Y₁ × Y₂)` is at most twice the maximum of the
`HolderSpace` norms of its two coordinate projections. -/
theorem norm_le_two_mul_max_norm_fst_snd (f : HolderSpace α X (Y₁ × Y₂)) :
    ‖f‖ ≤ 2 * max ‖compLeftL (.fst ℝ Y₁ Y₂) f‖ ‖compLeftL (.snd ℝ Y₁ Y₂) f‖ := by
  linarith [norm_le_add_norm_fst_snd f,
    le_max_left ‖compLeftL (.fst ℝ Y₁ Y₂) f‖ ‖compLeftL (.snd ℝ Y₁ Y₂) f‖,
    le_max_right ‖compLeftL (.fst ℝ Y₁ Y₂) f‖ ‖compLeftL (.snd ℝ Y₁ Y₂) f‖]

/-- The `HolderSpace` norm of `prod f₁ f₂` is at most `‖f₁‖ + ‖f₂‖`. -/
theorem norm_prod_le_add (f₁ : HolderSpace α X Y₁) (f₂ : HolderSpace α X Y₂) :
    ‖prod f₁ f₂‖ ≤ ‖f₁‖ + ‖f₂‖ := by simpa using norm_le_add_norm_fst_snd (prod f₁ f₂)

/-- The `HolderSpace` norm of `prod f₁ f₂` is at most `2 * max ‖f₁‖ ‖f₂‖`. -/
theorem norm_prod_le_two_mul_max (f₁ : HolderSpace α X Y₁) (f₂ : HolderSpace α X Y₂) :
    ‖prod f₁ f₂‖ ≤ 2 * max ‖f₁‖ ‖f₂‖ := by simpa using norm_le_two_mul_max_norm_fst_snd (prod f₁ f₂)

/-- Pointwise pairing of bounded `α`-Hölder functions as a continuous `ℝ`-linear map of operator
norm at most `2`. -/
def prodL : HolderSpace α X Y₁ × HolderSpace α X Y₂ →L[ℝ] HolderSpace α X (Y₁ × Y₂) :=
  LinearMap.mkContinuous
    { toFun p := prod p.1 p.2
      map_add' p q := prod_add_add p.1 q.1 p.2 q.2
      map_smul' c p := prod_smul_smul c p.1 p.2 }
    2 fun p ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Prod.norm_def]
      exact norm_prod_le_two_mul_max p.1 p.2

theorem prodL_def :
    prodL (α := α) (X := X) (Y₁ := Y₁) (Y₂ := Y₂) =
      LinearMap.mkContinuous
        { toFun p := prod p.1 p.2
          map_add' p q := prod_add_add p.1 q.1 p.2 q.2
          map_smul' c p := prod_smul_smul c p.1 p.2 }
        2 (fun p ↦ by
          rw [LinearMap.coe_mk, AddHom.coe_mk, Prod.norm_def]
          exact norm_prod_le_two_mul_max p.1 p.2) := by rfl

@[simp, grind =] theorem prodL_apply (p : HolderSpace α X Y₁ × HolderSpace α X Y₂) :
    prodL p = prod p.1 p.2 := by rfl

/-- The pairing continuous linear map `prodL` has operator norm at most `2`. -/
theorem norm_prodL_le : ‖prodL (α := α) (X := X) (Y₁ := Y₁) (Y₂ := Y₂)‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- The canonical continuous `ℝ`-linear equivalence between `HolderSpace α X (Y₁ × Y₂)` and
`HolderSpace α X Y₁ × HolderSpace α X Y₂` given by coordinate projections and pointwise pairing. -/
def prodCLE : HolderSpace α X (Y₁ × Y₂) ≃L[ℝ] HolderSpace α X Y₁ × HolderSpace α X Y₂ :=
  ContinuousLinearEquiv.equivOfInverse
    ((compLeftL (α := α) (X := X) (.fst ℝ Y₁ Y₂)).prod
      (compLeftL (α := α) (X := X) (.snd ℝ Y₁ Y₂)))
    prodL prod_fst_snd (fun p ↦ Prod.ext (fst_prod p.1 p.2) (snd_prod p.1 p.2))

theorem prodCLE_def :
    (prodCLE (α := α) (X := X) (Y₁ := Y₁) (Y₂ := Y₂) :
        HolderSpace α X (Y₁ × Y₂) →L[ℝ] HolderSpace α X Y₁ × HolderSpace α X Y₂) =
      (compLeftL (α := α) (X := X) (.fst ℝ Y₁ Y₂)).prod
        (compLeftL (α := α) (X := X) (.snd ℝ Y₁ Y₂)) := by rfl

@[simp, grind =] theorem prodCLE_apply (f : HolderSpace α X (Y₁ × Y₂)) :
    prodCLE f = (compLeftL (.fst ℝ Y₁ Y₂) f, compLeftL (.snd ℝ Y₁ Y₂) f) := by rfl

@[simp, grind =] theorem prodCLE_symm_apply (p : HolderSpace α X Y₁ × HolderSpace α X Y₂) :
    prodCLE.symm p = prod p.1 p.2 := by rfl

/-- Evaluating `prodCLE.symm` on an explicit pair `(f₁, f₂)` gives `prod f₁ f₂`. -/
@[grind =] theorem prodCLE_symm_mk (f₁ : HolderSpace α X Y₁) (f₂ : HolderSpace α X Y₂) :
    prodCLE.symm (f₁, f₂) = prod f₁ f₂ := by rfl

/-- Each coordinate projection of `f : HolderSpace α X (Y₁ × Y₂)` has `HolderSpace` norm at most
`‖f‖`; equivalently, `max ‖f₁‖ ‖f₂‖ = ‖prodCLE f‖ ≤ ‖f‖`. -/
theorem norm_prodCLE_apply_le (f : HolderSpace α X (Y₁ × Y₂)) :
    max ‖compLeftL (.fst ℝ Y₁ Y₂) f‖ ‖compLeftL (.snd ℝ Y₁ Y₂) f‖ ≤ ‖f‖ := by
  set f₁ := compLeftL (.fst ℝ Y₁ Y₂) f
  set f₂ := compLeftL (.snd ℝ Y₁ Y₂) f
  rw [norm_def f, coe_toBoundedContinuousFunction, norm_toBoundedContinuousFunction_prod_eq_max f,
    nnHolderNorm_prod_eq_max f, NNReal.coe_max]
  refine max_le ?_ ?_
  · rw [norm_def f₁, coe_toBoundedContinuousFunction]
    exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · rw [norm_def f₂, coe_toBoundedContinuousFunction]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Applying `prodCLE` does not increase the norm. -/
theorem norm_prodCLE_le (f : HolderSpace α X (Y₁ × Y₂)) : ‖prodCLE f‖ ≤ ‖f‖ := by
  rw [prodCLE_apply, Prod.norm_def]; exact norm_prodCLE_apply_le f

/-- The `HolderSpace` norm on `Y₁ × Y₂` is at most twice the product norm of `prodCLE f`. -/
theorem norm_le_two_mul_norm_prodCLE (f : HolderSpace α X (Y₁ × Y₂)) : ‖f‖ ≤ 2 * ‖prodCLE f‖ := by
  rw [prodCLE_apply, Prod.norm_def]; exact norm_le_two_mul_max_norm_fst_snd f

/-- Applying `prodCLE.symm` increases the norm by a factor of at most `2`. -/
theorem norm_prodCLE_symm_apply_le (p : HolderSpace α X Y₁ × HolderSpace α X Y₂) :
    ‖prodCLE.symm p‖ ≤ 2 * ‖p‖ := by
  rw [prodCLE_symm_apply, Prod.norm_def]; exact norm_prod_le_two_mul_max p.1 p.2

/-- The product decomposition `prodCLE` has operator norm at most `1`. -/
theorem norm_prodCLE_le_one :
    ‖(prodCLE (α := α) (X := X) (Y₁ := Y₁) (Y₂ := Y₂) :
        HolderSpace α X (Y₁ × Y₂) →L[ℝ] HolderSpace α X Y₁ × HolderSpace α X Y₂)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]; exact norm_prodCLE_le f

/-- The inverse pairing equivalence `prodCLE.symm` has operator norm at most `2`. -/
theorem norm_prodCLE_symm_le_two :
    ‖((prodCLE (α := α) (X := X) (Y₁ := Y₁) (Y₂ := Y₂)).symm :
        HolderSpace α X Y₁ × HolderSpace α X Y₂ →L[ℝ] HolderSpace α X (Y₁ × Y₂))‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_prodCLE_symm_apply_le

end Prod

/-- On a nonempty metric space with nontrivial normed codomain, `HolderSpace α X Y` is
nontrivial. -/
instance instNontrivial {α : ℝ≥0} {X Y : Type*} [MetricSpace X] [Nonempty X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y] :
    Nontrivial (HolderSpace α X Y) := by
  obtain ⟨x⟩ := ‹Nonempty X›; obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  exact ⟨const y, 0, fun h ↦ hy (by simpa using congrArg (fun f : HolderSpace α X Y ↦ f x) h)⟩

end HolderSpace

/-! ### Canonical Jet Equivalences at Orders `0`, `1`, and `2` -/

namespace C1HolderSpace

/-- When the target space `F` is nontrivial, `C1HolderSpace α E F` is nontrivial. -/
instance instNontrivial {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] : Nontrivial (C1HolderSpace α E F) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  exact ⟨const y, 0, fun h ↦ hy (by simpa using congrArg (fun f : C1HolderSpace α E F ↦ f 0) h)⟩

end C1HolderSpace

namespace C2HolderSpace

/-- When the target space `F` is nontrivial, `C2HolderSpace α E F` is nontrivial. -/
instance instNontrivial {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] : Nontrivial (C2HolderSpace α E F) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  exact ⟨const y, 0, fun h ↦ hy (by simpa using congrArg (fun f : C2HolderSpace α E F ↦ f 0) h)⟩

end C2HolderSpace

namespace CkHolderSpace

section JetEquiv

variable {α : ℝ≥0} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local shortcut normed group instance on bounded continuous multilinear fields. -/
local instance instNormedAddCommGroupBoundedContinuousMultilinear (n : ℕ) :
    NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] F)) := inferInstance

/-- Local shortcut normed space instance on bounded continuous multilinear fields. -/
local instance instNormedSpaceBoundedContinuousMultilinear (n : ℕ) :
    NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] F)) := inferInstance

private def valueBCF {k : ℕ} (f : CkHolderSpace k α E F) : E →ᵇ F :=
  ((continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv :
      (E [×0]→L[ℝ] F) →L[ℝ] F).compLeftContinuousBounded E (f.iteratedFDeriv ⟨0, k.succ_pos⟩)

private theorem valueBCF_apply {k : ℕ} (f : CkHolderSpace k α E F) (x : E) :
    valueBCF f x = f x := by
  rw [valueBCF, ContinuousLinearMap.compLeftContinuousBounded_apply, ← iteratedFDeriv_eq]
  simp [iteratedFDeriv_zero_eq_comp]

private theorem norm_valueBCF {k : ℕ} (f : CkHolderSpace k α E F) :
    ‖valueBCF f‖ = ‖f.iteratedFDeriv ⟨0, k.succ_pos⟩‖ :=
  norm_compLeftContinuousBounded_linearIsometryEquiv (continuousMultilinearCurryFin0 ℝ E F) _

private theorem continuousMultilinearCurryFin1_iteratedFDeriv_one (g : E → F) (x : E) :
    continuousMultilinearCurryFin1 ℝ E F (_root_.iteratedFDeriv ℝ 1 g x) = _root_.fderiv ℝ g x := by
  ext v; simp

private theorem fderivBCF_apply (f : CkHolderSpace 2 α E F) (x : E) :
    fderivBCF f x = _root_.fderiv ℝ f x :=
  congrFun f.coe_fderivBCF x

/-! #### Order `0`: Isometric Equivalence with `HolderSpace` -/

private def toHolderSpace (f : CkHolderSpace 0 α E F) : HolderSpace α E F :=
  HolderSpace.compLeftLIE (continuousMultilinearCurryFin0 ℝ E F) f.iteratedFDerivHolder

private theorem toHolderSpace_apply (f : CkHolderSpace 0 α E F) (x : E) :
    toHolderSpace f x = f x := by
  rw [toHolderSpace, HolderSpace.compLeftLIE_apply, iteratedFDerivHolder_apply,
    iteratedFDeriv_zero_eq_comp]; simp

private def ofHolderSpace (g : HolderSpace α E F) : CkHolderSpace 0 α E F :=
  ofContDiff (g : E → F) (by exact_mod_cast contDiff_zero.mpr g.continuous)
    (fun i hi ↦ ⟨‖g‖, fun x ↦ by
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      rw [norm_iteratedFDeriv_zero]; exact g.norm_apply_le x⟩)
    (by
      rw [iteratedFDeriv_zero_eq_comp]
      exact ((continuousMultilinearCurryFin0 ℝ E F).symm.isometry.comp_holderWith
        g.holderWith).memHolder)

private theorem ofHolderSpace_apply (g : HolderSpace α E F) (x : E) : ofHolderSpace g x = g x :=
  congrFun (coe_ofContDiff (g : E → F) _ _ _) x

/-- Canonical `ℝ`-linear isometric equivalence between the order-zero jet space
`CkHolderSpace 0 α E F` and `HolderSpace α E F`, preserving underlying functions. -/
def equivHolderSpaceLIE : CkHolderSpace 0 α E F ≃ₗᵢ[ℝ] HolderSpace α E F :=
  LinearIsometryEquiv.mk
    { toFun := toHolderSpace, invFun := ofHolderSpace
      left_inv f := ext fun x ↦ by rw [ofHolderSpace_apply, toHolderSpace_apply]
      right_inv g := HolderSpace.ext fun x ↦ by rw [toHolderSpace_apply, ofHolderSpace_apply]
      map_add' f g := HolderSpace.ext fun x ↦ by simp [toHolderSpace_apply]
      map_smul' c f := HolderSpace.ext fun x ↦ by simp [toHolderSpace_apply] }
    fun f ↦ by
      change ‖toHolderSpace f‖ = ‖f‖
      rw [toHolderSpace, HolderSpace.norm_compLeftLIE, HolderSpace.norm_def,
        HolderSpace.coe_toBoundedContinuousFunction, coe_iteratedFDerivHolder,
        toBoundedContinuousFunction_iteratedFDerivHolder, norm_eq, Fin.sum_univ_one]; rfl

theorem equivHolderSpaceLIE_def (f : CkHolderSpace 0 α E F) :
    equivHolderSpaceLIE f =
      HolderSpace.compLeftLIE (continuousMultilinearCurryFin0 ℝ E F) f.iteratedFDerivHolder := by
  rfl

@[simp, grind =] theorem equivHolderSpaceLIE_apply (f : CkHolderSpace 0 α E F) (x : E) :
    equivHolderSpaceLIE f x = f x := toHolderSpace_apply f x

@[simp, grind =] theorem equivHolderSpaceLIE_symm_apply (g : HolderSpace α E F) (x : E) :
    equivHolderSpaceLIE.symm g x = g x := ofHolderSpace_apply g x

/-- The order-zero jet equivalence `equivHolderSpaceLIE` preserves norms exactly. -/
theorem norm_equivHolderSpaceLIE (f : CkHolderSpace 0 α E F) :
    ‖equivHolderSpaceLIE f‖ = ‖f‖ := equivHolderSpaceLIE.norm_map f

/-- The inverse order-zero jet equivalence `equivHolderSpaceLIE.symm` preserves norms exactly. -/
theorem norm_equivHolderSpaceLIE_symm (g : HolderSpace α E F) :
    ‖equivHolderSpaceLIE.symm g‖ = ‖g‖ := equivHolderSpaceLIE.symm.norm_map g

/-! #### Order `1`: Continuous Linear Equivalence with `C1HolderSpace` -/

private def toC1HolderSpace (f : CkHolderSpace 1 α E F) : C1HolderSpace α E F :=
  C1HolderSpace.mk (valueBCF f)
    (HolderSpace.compLeftLIE (continuousMultilinearCurryFin1 ℝ E F) f.iteratedFDerivHolder)
    fun x ↦ by
      have hfun : (valueBCF f : E → F) = f := funext (valueBCF_apply f)
      rw [hfun, HolderSpace.compLeftLIE_apply, iteratedFDerivHolder_apply,
        continuousMultilinearCurryFin1_iteratedFDeriv_one]
      exact (f.contDiff.differentiable one_ne_zero x).hasFDerivAt

private theorem toC1HolderSpace_apply (f : CkHolderSpace 1 α E F) (x : E) :
    toC1HolderSpace f x = f x := by
  rw [← C1HolderSpace.toBoundedContinuousFunction_apply, toC1HolderSpace,
    C1HolderSpace.toBoundedContinuousFunction_mk, valueBCF_apply]

private theorem norm_toC1HolderSpace_eq (f : CkHolderSpace 1 α E F) :
    ‖toC1HolderSpace f‖ = max ‖f.iteratedFDeriv 0‖
      (‖f.iteratedFDeriv 1‖ + nnHolderNorm α (_root_.iteratedFDeriv ℝ 1 f)) := by
  rw [C1HolderSpace.norm_eq_max, toC1HolderSpace, C1HolderSpace.toBoundedContinuousFunction_mk,
    C1HolderSpace.fderiv_mk, norm_valueBCF, HolderSpace.norm_compLeftLIE, HolderSpace.norm_def,
    HolderSpace.coe_toBoundedContinuousFunction, coe_iteratedFDerivHolder,
    toBoundedContinuousFunction_iteratedFDerivHolder]; rfl

private theorem norm_toC1HolderSpace_le (f : CkHolderSpace 1 α E F) :
    ‖toC1HolderSpace f‖ ≤ ‖f‖ := by
  rw [norm_toC1HolderSpace_eq, norm_eq, Fin.sum_univ_two, add_assoc]
  exact max_le (le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (NNReal.coe_nonneg _)))
    (le_add_of_nonneg_left (norm_nonneg _))

private theorem norm_le_two_mul_norm_toC1HolderSpace (f : CkHolderSpace 1 α E F) :
    ‖f‖ ≤ 2 * ‖toC1HolderSpace f‖ := by
  rw [norm_toC1HolderSpace_eq, norm_eq, Fin.sum_univ_two, add_assoc]
  set A := ‖f.iteratedFDeriv 0‖
  set B := ‖f.iteratedFDeriv 1‖ + (nnHolderNorm α (_root_.iteratedFDeriv ℝ 1 f) : ℝ)
  linarith [le_max_left A B, le_max_right A B]

private def ofC1HolderSpace (g : C1HolderSpace α E F) : CkHolderSpace 1 α E F :=
  ofContDiff (g : E → F) (by exact_mod_cast g.contDiff_one)
    (fun i hi ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · refine ⟨‖g.toBoundedContinuousFunction‖, fun x ↦ ?_⟩
        rw [norm_iteratedFDeriv_zero, ← C1HolderSpace.toBoundedContinuousFunction_apply]
        exact g.toBoundedContinuousFunction.norm_coe_le_norm x
      · refine ⟨‖g.fderiv‖, fun x ↦ ?_⟩
        rw [norm_iteratedFDeriv_one, C1HolderSpace.fderiv_eq]; exact g.fderiv.norm_apply_le x)
    (by
      have hfun : _root_.iteratedFDeriv ℝ 1 (g : E → F) =
          (continuousMultilinearCurryFin1 ℝ E F).symm ∘ fun x ↦ _root_.fderiv ℝ (g : E → F) x := by
        ext1 x; rw [Function.comp_apply, ← continuousMultilinearCurryFin1_iteratedFDeriv_one,
          LinearIsometryEquiv.symm_apply_apply]
      rw [hfun]; exact ((continuousMultilinearCurryFin1 ℝ E F).symm.isometry.comp_holderWith
        g.memHolder_fderiv.holderWith).memHolder)

private theorem ofC1HolderSpace_apply (g : C1HolderSpace α E F) (x : E) :
    ofC1HolderSpace g x = g x := congrFun (coe_ofContDiff (g : E → F) _ _ _) x

/-- Canonical continuous `ℝ`-linear equivalence between the `ℓ¹`-normed space
`CkHolderSpace 1 α E F` and the max-normed space `C1HolderSpace α E F`, preserving underlying
functions with sharp two-sided constants `1` and `2`. -/
def equivC1HolderSpaceCLE : CkHolderSpace 1 α E F ≃L[ℝ] C1HolderSpace α E F :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := toC1HolderSpace
        map_add' f g := C1HolderSpace.ext fun x ↦ by simp [toC1HolderSpace_apply]
        map_smul' c f := C1HolderSpace.ext fun x ↦ by simp [toC1HolderSpace_apply] }
      1 fun f ↦ by rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]; exact norm_toC1HolderSpace_le f)
    (LinearMap.mkContinuous
      { toFun := ofC1HolderSpace
        map_add' f g := ext fun x ↦ by simp [ofC1HolderSpace_apply]
        map_smul' c f := ext fun x ↦ by simp [ofC1HolderSpace_apply] }
      2 fun g ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk]
        have hinv : toC1HolderSpace (ofC1HolderSpace g) = g :=
          C1HolderSpace.ext fun x ↦ by rw [toC1HolderSpace_apply, ofC1HolderSpace_apply]
        simpa only [hinv] using norm_le_two_mul_norm_toC1HolderSpace (ofC1HolderSpace g))
    (fun f ↦ ext fun x ↦ (ofC1HolderSpace_apply _ x).trans (toC1HolderSpace_apply f x))
    (fun g ↦ C1HolderSpace.ext fun x ↦
      (toC1HolderSpace_apply _ x).trans (ofC1HolderSpace_apply g x))

@[simp, grind =] theorem equivC1HolderSpaceCLE_apply (f : CkHolderSpace 1 α E F) (x : E) :
    equivC1HolderSpaceCLE f x = f x := toC1HolderSpace_apply f x

theorem equivC1HolderSpaceCLE_def (f : CkHolderSpace 1 α E F) :
    (equivC1HolderSpaceCLE f : E → F) = f := funext (equivC1HolderSpaceCLE_apply f)

@[simp, grind =] theorem equivC1HolderSpaceCLE_symm_apply (g : C1HolderSpace α E F) (x : E) :
    equivC1HolderSpaceCLE.symm g x = g x := ofC1HolderSpace_apply g x

/-- The max-normed `C1HolderSpace` norm is bounded above by the `ℓ¹`-sum `CkHolderSpace 1` norm. -/
theorem norm_equivC1HolderSpaceCLE_le (f : CkHolderSpace 1 α E F) :
    ‖equivC1HolderSpaceCLE f‖ ≤ ‖f‖ := norm_toC1HolderSpace_le f

/-- The `ℓ¹`-sum `CkHolderSpace 1` norm is bounded above by twice the max-normed `C1HolderSpace`
norm. -/
theorem norm_le_two_mul_norm_equivC1HolderSpaceCLE (f : CkHolderSpace 1 α E F) :
    ‖f‖ ≤ 2 * ‖equivC1HolderSpaceCLE f‖ := norm_le_two_mul_norm_toC1HolderSpace f

/-- Applying `equivC1HolderSpaceCLE.symm` increases the norm by a factor of at most `2`. -/
theorem norm_equivC1HolderSpaceCLE_symm_le (g : C1HolderSpace α E F) :
    ‖equivC1HolderSpaceCLE.symm g‖ ≤ 2 * ‖g‖ := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    norm_le_two_mul_norm_equivC1HolderSpaceCLE (equivC1HolderSpaceCLE.symm g)

/-- The forward equivalence `equivC1HolderSpaceCLE` has operator norm at most `1`. -/
theorem norm_equivC1HolderSpaceCLE_opNorm_le_one :
    ‖(equivC1HolderSpaceCLE (α := α) (E := E) (F := F) :
        CkHolderSpace 1 α E F →L[ℝ] C1HolderSpace α E F)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]; exact norm_equivC1HolderSpaceCLE_le f

/-- The inverse equivalence `equivC1HolderSpaceCLE.symm` has operator norm at most `2`. -/
theorem norm_equivC1HolderSpaceCLE_symm_opNorm_le_two :
    ‖((equivC1HolderSpaceCLE (α := α) (E := E) (F := F)).symm :
        C1HolderSpace α E F →L[ℝ] CkHolderSpace 1 α E F)‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_equivC1HolderSpaceCLE_symm_le

/-! #### Order `2`: Continuous Linear Equivalence with `C2HolderSpace` -/

private def toC2HolderSpace (f : CkHolderSpace 2 α E F) : C2HolderSpace α E F :=
  C2HolderSpace.mk (valueBCF f) (fderivBCF f)
    (HolderSpace.compLeftLIE (continuousMultilinearCurryFin2 ℝ E F) f.iteratedFDerivHolder)
    (fun x ↦ by
      have hfun : (valueBCF f : E → F) = f := funext (valueBCF_apply f)
      rw [hfun, fderivBCF_apply f x]; exact (f.contDiff.differentiable (by decide) x).hasFDerivAt)
    (fun x ↦ by
      have hfun₁ : (fderivBCF f : E → E →L[ℝ] F) = _root_.fderiv ℝ f := funext (fderivBCF_apply f)
      rw [hfun₁, HolderSpace.compLeftLIE_apply, iteratedFDerivHolder_apply,
        continuousMultilinearCurryFin2_iteratedFDeriv_two]
      exact (f.contDiff_fderiv.differentiable one_ne_zero x).hasFDerivAt)

private theorem toC2HolderSpace_apply (f : CkHolderSpace 2 α E F) (x : E) :
    toC2HolderSpace f x = f x := by
  rw [← C2HolderSpace.toBoundedContinuousFunction_apply, toC2HolderSpace,
    C2HolderSpace.toBoundedContinuousFunction_mk, valueBCF_apply]

private theorem norm_toC2HolderSpace_eq (f : CkHolderSpace 2 α E F) :
    ‖toC2HolderSpace f‖ = max ‖f.iteratedFDeriv 0‖
      (max ‖f.iteratedFDeriv 1‖
        (‖f.iteratedFDeriv 2‖ + nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 f))) := by
  rw [C2HolderSpace.norm_eq_max, toC2HolderSpace, C2HolderSpace.toBoundedContinuousFunction_mk,
    C2HolderSpace.fderiv_mk, C2HolderSpace.secondFDeriv_mk, norm_valueBCF, norm_fderivBCF,
    HolderSpace.norm_compLeftLIE, HolderSpace.norm_def,
    HolderSpace.coe_toBoundedContinuousFunction, coe_iteratedFDerivHolder,
    toBoundedContinuousFunction_iteratedFDerivHolder]; rfl

private theorem norm_toC2HolderSpace_le (f : CkHolderSpace 2 α E F) :
    ‖toC2HolderSpace f‖ ≤ ‖f‖ := by
  rw [norm_toC2HolderSpace_eq, norm_eq, Fin.sum_univ_three, add_assoc]
  have h0 : 0 ≤ ‖f.iteratedFDeriv 0‖ := norm_nonneg _
  have h1 : 0 ≤ ‖f.iteratedFDeriv 1‖ := norm_nonneg _
  have h2 : 0 ≤ ‖f.iteratedFDeriv 2‖ + (nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 f) : ℝ) :=
    add_nonneg (norm_nonneg _) (NNReal.coe_nonneg _)
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

private theorem norm_le_three_mul_norm_toC2HolderSpace (f : CkHolderSpace 2 α E F) :
    ‖f‖ ≤ 3 * ‖toC2HolderSpace f‖ := by
  rw [norm_toC2HolderSpace_eq, norm_eq, Fin.sum_univ_three, add_assoc]
  set A₀ := ‖f.iteratedFDeriv 0‖; set A₁ := ‖f.iteratedFDeriv 1‖
  set A₂ := ‖f.iteratedFDeriv 2‖ + (nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 f) : ℝ)
  linarith [le_max_left A₀ (max A₁ A₂), (le_max_left A₁ A₂).trans (le_max_right A₀ _),
    (le_max_right A₁ A₂).trans (le_max_right A₀ _)]

private def ofC2HolderSpace (g : C2HolderSpace α E F) : CkHolderSpace 2 α E F :=
  ofContDiff (g : E → F) (by exact_mod_cast g.contDiff_two)
    (fun i hi ↦ by
      match i with
      | 0 =>
        refine ⟨‖g.toBoundedContinuousFunction‖, fun x ↦ ?_⟩
        rw [norm_iteratedFDeriv_zero, ← C2HolderSpace.toBoundedContinuousFunction_apply]
        exact g.toBoundedContinuousFunction.norm_coe_le_norm x
      | 1 =>
        refine ⟨‖g.fderiv‖, fun x ↦ ?_⟩
        rw [norm_iteratedFDeriv_one, C2HolderSpace.fderiv_eq]; exact g.fderiv.norm_coe_le_norm x
      | 2 =>
        refine ⟨‖g.secondFDeriv‖, fun x ↦ ?_⟩
        rw [← LinearIsometryEquiv.norm_map (continuousMultilinearCurryFin2 ℝ E F),
          continuousMultilinearCurryFin2_iteratedFDeriv_two, g.fderiv_eq_fderiv,
          C2HolderSpace.fderiv_fderiv_eq]
        exact g.secondFDeriv.norm_apply_le x
      | n + 3 => omega)
    g.memHolder_iteratedFDeriv_two

private theorem ofC2HolderSpace_apply (g : C2HolderSpace α E F) (x : E) :
    ofC2HolderSpace g x = g x := congrFun (coe_ofContDiff (g : E → F) _ _ _) x

/-- Canonical continuous `ℝ`-linear equivalence between the `ℓ¹`-normed space
`CkHolderSpace 2 α E F` and the nested max-normed space `C2HolderSpace α E F`, preserving
underlying functions with sharp two-sided constants `1` and `3`. -/
def equivC2HolderSpaceCLE : CkHolderSpace 2 α E F ≃L[ℝ] C2HolderSpace α E F :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := toC2HolderSpace
        map_add' f g := C2HolderSpace.ext fun x ↦ by simp [toC2HolderSpace_apply]
        map_smul' c f := C2HolderSpace.ext fun x ↦ by simp [toC2HolderSpace_apply] }
      1 fun f ↦ by rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]; exact norm_toC2HolderSpace_le f)
    (LinearMap.mkContinuous
      { toFun := ofC2HolderSpace
        map_add' f g := ext fun x ↦ by simp [ofC2HolderSpace_apply]
        map_smul' c f := ext fun x ↦ by simp [ofC2HolderSpace_apply] }
      3 fun g ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk]
        have hinv : toC2HolderSpace (ofC2HolderSpace g) = g :=
          C2HolderSpace.ext fun x ↦ by rw [toC2HolderSpace_apply, ofC2HolderSpace_apply]
        simpa only [hinv] using norm_le_three_mul_norm_toC2HolderSpace (ofC2HolderSpace g))
    (fun f ↦ ext fun x ↦ (ofC2HolderSpace_apply _ x).trans (toC2HolderSpace_apply f x))
    (fun g ↦ C2HolderSpace.ext fun x ↦
      (toC2HolderSpace_apply _ x).trans (ofC2HolderSpace_apply g x))

@[simp, grind =] theorem equivC2HolderSpaceCLE_apply (f : CkHolderSpace 2 α E F) (x : E) :
    equivC2HolderSpaceCLE f x = f x := toC2HolderSpace_apply f x

theorem equivC2HolderSpaceCLE_def (f : CkHolderSpace 2 α E F) :
    (equivC2HolderSpaceCLE f : E → F) = f := funext (equivC2HolderSpaceCLE_apply f)

@[simp, grind =] theorem equivC2HolderSpaceCLE_symm_apply (g : C2HolderSpace α E F) (x : E) :
    equivC2HolderSpaceCLE.symm g x = g x := ofC2HolderSpace_apply g x

/-- The nested max-normed `C2HolderSpace` norm is bounded above by the `ℓ¹`-sum `CkHolderSpace 2`
norm. -/
theorem norm_equivC2HolderSpaceCLE_le (f : CkHolderSpace 2 α E F) :
    ‖equivC2HolderSpaceCLE f‖ ≤ ‖f‖ := norm_toC2HolderSpace_le f

/-- The `ℓ¹`-sum `CkHolderSpace 2` norm is bounded above by three times the nested max-normed
`C2HolderSpace` norm. -/
theorem norm_le_three_mul_norm_equivC2HolderSpaceCLE (f : CkHolderSpace 2 α E F) :
    ‖f‖ ≤ 3 * ‖equivC2HolderSpaceCLE f‖ := norm_le_three_mul_norm_toC2HolderSpace f

/-- Applying `equivC2HolderSpaceCLE.symm` increases the norm by a factor of at most `3`. -/
theorem norm_equivC2HolderSpaceCLE_symm_le (g : C2HolderSpace α E F) :
    ‖equivC2HolderSpaceCLE.symm g‖ ≤ 3 * ‖g‖ := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    norm_le_three_mul_norm_equivC2HolderSpaceCLE (equivC2HolderSpaceCLE.symm g)

/-- The forward equivalence `equivC2HolderSpaceCLE` has operator norm at most `1`. -/
theorem norm_equivC2HolderSpaceCLE_opNorm_le_one :
    ‖(equivC2HolderSpaceCLE (α := α) (E := E) (F := F) :
        CkHolderSpace 2 α E F →L[ℝ] C2HolderSpace α E F)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]; exact norm_equivC2HolderSpaceCLE_le f

/-- The inverse equivalence `equivC2HolderSpaceCLE.symm` has operator norm at most `3`. -/
theorem norm_equivC2HolderSpaceCLE_symm_opNorm_le_three :
    ‖((equivC2HolderSpaceCLE (α := α) (E := E) (F := F)).symm :
        C2HolderSpace α E F →L[ℝ] CkHolderSpace 2 α E F)‖ ≤ 3 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_equivC2HolderSpaceCLE_symm_le

end JetEquiv

/-- For every order `k : ℕ`, when the target space `F` is nontrivial, `CkHolderSpace k α E F` is
nontrivial. -/
instance instNontrivial {k : ℕ} {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] :
    Nontrivial (CkHolderSpace k α E F) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  let c : CkHolderSpace k α E F :=
    ofContDiff (fun _ ↦ y) contDiff_const
      (fun i _ ↦ ⟨‖y‖, fun x ↦ by
        rcases eq_or_ne i 0 with rfl | hi0 <;> simp [iteratedFDeriv_const_of_ne, *]⟩)
      (by
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [iteratedFDeriv_zero_eq_comp]; exact memHolder_const'
        · rw [iteratedFDeriv_const_of_ne hk0]; exact memHolder_zero)
  refine ⟨c, 0, fun h ↦ hy ?_⟩
  simpa [c] using congrArg (fun f : CkHolderSpace k α E F ↦ f 0) h

/-! #### Non-Vacuity Witnesses on `ℝ` -/

private theorem halfRamp_lipschitz : LipschitzWith 1 (fun x : ℝ ↦ max 0 (min (1 / 2) x)) := by
  have hmax : LipschitzWith (max 0 (max 0 1)) (fun x : ℝ ↦ max 0 (min (1 / 2) x)) :=
    (LipschitzWith.const (0 : ℝ)).max ((LipschitzWith.const (1 / 2 : ℝ)).min LipschitzWith.id)
  simpa only [zero_le, max_eq_right] using hmax

private def halfRampHolder : HolderSpace 1 ℝ ℝ :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ max 0 (min (1 / 2) x))
      halfRamp_lipschitz.continuous (1 / 2) fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le (by norm_num) (min_le_left _ _))
    (by
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      exact (holderWith_one.mpr halfRamp_lipschitz).memHolder)

private theorem halfRampHolder_apply (x : ℝ) : halfRampHolder x = max 0 (min (1 / 2) x) := by
  rw [halfRampHolder, HolderSpace.ofBoundedContinuousFunction_apply]
  exact congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _) x

private theorem norm_halfRampHolder_le : ‖halfRampHolder‖ ≤ 3 / 2 := by
  have hsup : ‖halfRampHolder.toBoundedContinuousFunction‖ ≤ 1 / 2 :=
    (BoundedContinuousFunction.norm_le (by norm_num)).mpr fun x ↦ by
      rw [HolderSpace.toBoundedContinuousFunction_apply, halfRampHolder_apply, Real.norm_eq_abs,
        abs_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) (min_le_left _ _)
  have hhol : (nnHolderNorm 1 (halfRampHolder : ℝ → ℝ) : ℝ) ≤ 1 := by
    rw [(funext halfRampHolder_apply : (halfRampHolder : ℝ → ℝ) = _)]
    exact_mod_cast (holderWith_one.mpr halfRamp_lipschitz).nnholderNorm_le
  rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]; linarith

/-- Concrete non-vacuity witness over `ℝ` simultaneously exercising `HolderSpace.prodCLE` (with a
nonconstant `1`-Lipschitz ramp component where the product `HolderSpace` norm strictly exceeds the
product max-norm `‖HolderSpace.prodCLE f‖`) and the low-order jet equivalences at orders `0`, `1`,
and `2`. -/
theorem exists_real_witness_prod_and_jet_equiv :
    (∃ f : HolderSpace 1 ℝ (ℝ × ℝ), f ≠ 0 ∧ ‖HolderSpace.prodCLE f‖ < ‖f‖) ∧
      (∃ (f₀ : CkHolderSpace 0 1 ℝ ℝ) (f₁ : CkHolderSpace 1 1 ℝ ℝ)
          (f₂ : CkHolderSpace 2 1 ℝ ℝ),
        f₀ ≠ 0 ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
          ‖equivHolderSpaceLIE f₀‖ = 1 ∧
          equivC1HolderSpaceCLE f₁ 0 = 1 ∧
          equivC2HolderSpaceCLE f₂ 0 = 1) := by
  constructor
  · refine ⟨HolderSpace.prod (HolderSpace.const 1) halfRampHolder, ?_, ?_⟩
    · intro hf0
      have hval : (HolderSpace.prod (HolderSpace.const (1 : ℝ)) halfRampHolder 0).1 = 0 := by
        rw [hf0]; rfl
      simp at hval
    · set f := HolderSpace.prod (HolderSpace.const (1 : ℝ)) halfRampHolder
      have hf_sup : (1 : ℝ) ≤ ‖f.toBoundedContinuousFunction‖ := by
        have hval := f.toBoundedContinuousFunction.norm_coe_le_norm 0
        rw [HolderSpace.toBoundedContinuousFunction_apply, HolderSpace.prod_apply,
          HolderSpace.const_apply, halfRampHolder_apply, Prod.norm_def] at hval
        norm_num at hval; exact hval
      have hf_hol : (1 : ℝ) ≤ (nnHolderNorm 1 (f : ℝ → ℝ × ℝ) : ℝ) := by
        have hquot := f.holderWith.dist_le (1 / 2 : ℝ) 0
        have hdf : dist (f (1 / 2)) (f 0) = 1 / 2 := by
          have hf1 : f (1 / 2) = (1, 1 / 2) := by simp [f, halfRampHolder_apply]
          have hf2 : f 0 = (1, 0) := by simp [f, halfRampHolder_apply]
          rw [hf1, hf2, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
        have hdx : dist (1 / 2 : ℝ) 0 ^ ((1 : ℝ≥0) : ℝ) = 1 / 2 := by
          rw [Real.dist_eq, NNReal.coe_one, Real.rpow_one]; norm_num
        rw [hdf, hdx] at hquot; linarith
      have hf_norm : (2 : ℝ) ≤ ‖f‖ := by
        rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]; linarith
      have hcle_norm : ‖HolderSpace.prodCLE f‖ ≤ 3 / 2 := by
        rw [HolderSpace.prodCLE_apply, HolderSpace.fst_prod, HolderSpace.snd_prod, Prod.norm_def,
          HolderSpace.norm_const]
        exact max_le (by norm_num) norm_halfRampHolder_le
      linarith
  · let f₀ : CkHolderSpace 0 1 ℝ ℝ := equivHolderSpaceLIE.symm (HolderSpace.const 1)
    let f₁ : CkHolderSpace 1 1 ℝ ℝ := equivC1HolderSpaceCLE.symm (C1HolderSpace.const 1)
    let f₂ : CkHolderSpace 2 1 ℝ ℝ := equivC2HolderSpaceCLE.symm (C2HolderSpace.const 1)
    refine ⟨f₀, f₁, f₂, ?_, ?_, ?_, by simp [f₀], by simp [f₁], by simp [f₂]⟩
    · intro h; have h0 : f₀ (0 : ℝ) = 0 := by simp [h]
      simp [f₀] at h0
    · intro h; have h0 : f₁ (0 : ℝ) = 0 := by simp [h]
      simp [f₁] at h0
    · intro h; have h0 : f₂ (0 : ℝ) = 0 := by simp [h]
      simp [f₂] at h0

end CkHolderSpace

end TauCeti

end
