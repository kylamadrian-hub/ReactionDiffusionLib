/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Spectral Theory of Banach-Space Complexification

Extending `TauCeti.Complexification` and `ContinuousLinearMap.complexify` from
`TauCeti.Analysis.Normed.Module.Complexification`, this module develops product subsets and cones,
dimension invariance, compactness, exact essential norm, Gelfand and essential spectral radii,
conjugation symmetry, real-spectrum embedding, and generalized eigenspace transfer.

## Main declarations

* `TauCeti.Complexification.prodSet`, `prodSet_def`, `mem_prodSet_iff`,
  `prodSet_eq_preimage_equivProd`, `isClosed_prodSet`, `isOpen_prodSet`, `interior_prodSet`,
  `closure_prodSet`, `nonempty_interior_prodSet_iff`, `convex_prodSet`, `prodConvexCone`,
  `pointed_prodConvexCone_iff`, `salient_prodConvexCone`, `salient_prodConvexCone_iff`,
  `ContinuousLinearMap.mapsTo_complexify_prodSet`: product subsets `P + i Q` and cones.
* `TauCeti.Complexification.rank_eq`, `finrank_eq`, `finiteDimensional_iff`: dimension invariance.
* `IsCompactOperator.complexify`, `ContinuousLinearMap.isCompactOperator_complexify_iff`,
  `ContinuousLinearMap.essentialNorm_complexify`: compactness and exact essential norm transfer.
* `ContinuousLinearMap.gelfandRadius_complexify`,
  `ContinuousLinearMap.spectralRadius_complexify_eq_gelfandRadius`,
  `ContinuousLinearMap.gelfandRadius_calkinMk_complexify`,
  `ContinuousLinearMap.spectralRadius_calkinMk_complexify`: Gelfand and essential spectral radii.
* `ContinuousLinearMap.isUnit_complexify_iff`, `conj_mem_resolventSet_complexify_iff`,
  `conj_mem_spectrum_complexify_iff`, `ofReal_mem_spectrum_complexify_iff`,
  `complexify_sub_smul_pow_apply`, `mem_eigenspace_complexify_ofReal_iff`,
  `mem_genEigenspace_complexify_ofReal_iff`, `mem_maxGenEigenspace_complexify_ofReal_iff`,
  `conj_mem_genEigenspace_complexify_iff`, `complexificationGenEigenspaceEquiv`,
  `finrank_genEigenspace_complexify_ofReal`, `finrank_eigenspace_complexify_ofReal`,
  `finrank_maxGenEigenspace_complexify_ofReal`,
  `finiteDimensional_genEigenspace_complexify_ofReal_iff`,
  `norm_le_gelfandRadius_of_eigenvalue_complexify`,
  `norm_le_gelfandRadius_of_mem_spectrum_complexify`: spectrum and generalized eigenspaces.
* `TauCeti.Complexification.nonnegCone_prodSet_witness`,
  `ContinuousLinearMap.rotationFinTwo_complexify_witness`,
  `ContinuousLinearMap.jordanShearFinTwo_complexify_witness`,
  `ContinuousLinearMap.l2Real_id_complexify_witness`: concrete non-vacuity witnesses.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Product subsets, cones, and dimension of `TauCeti.Complexification` -/

namespace TauCeti.Complexification

section ProdSet

variable {X : Type*}

/-- The product subset `P + i Q = {z : Complexification X | z.re ∈ P ∧ z.im ∈ Q}`. -/
def prodSet (P Q : Set X) : Set (Complexification X) :=
  {z | z.re ∈ P ∧ z.im ∈ Q}

/-- Definitional unfolding of `TauCeti.Complexification.prodSet`. -/
theorem prodSet_def (P Q : Set X) :
    prodSet P Q = {z : Complexification X | z.re ∈ P ∧ z.im ∈ Q} :=
  (rfl)

@[simp, grind =]
theorem mem_prodSet_iff {P Q : Set X} {z : Complexification X} :
    z ∈ prodSet P Q ↔ z.re ∈ P ∧ z.im ∈ Q :=
  Iff.rfl

@[simp]
theorem prodSet_nonempty_iff {P Q : Set X} :
    (prodSet P Q).Nonempty ↔ P.Nonempty ∧ Q.Nonempty :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨⟨z.re, hz.1⟩, ⟨z.im, hz.2⟩⟩, fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨⟨x, y⟩, hx, hy⟩⟩

/-- A real-embedded vector `ofReal x` lies in `prodSet P Q` iff `x ∈ P` and `0 ∈ Q`. -/
theorem ofReal_mem_prodSet_iff [Zero X] {P Q : Set X} {x : X} :
    ofReal x ∈ prodSet P Q ↔ x ∈ P ∧ (0 : X) ∈ Q := by
  simp [mem_prodSet_iff]

/-- The conjugate `conj X z` lies in `prodSet P Q` iff `z.re ∈ P` and `-z.im ∈ Q`. -/
theorem conj_mem_prodSet_iff [AddCommGroup X] [Module ℝ X] {P Q : Set X}
    {z : Complexification X} :
    conj X z ∈ prodSet P Q ↔ z.re ∈ P ∧ -z.im ∈ Q := by
  simp [mem_prodSet_iff]

end ProdSet

section ProdSetAlgebra

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- If `P` and `Q` are convex subsets of `X`, then `prodSet P Q` is convex over `ℝ`. -/
theorem convex_prodSet {P Q : Set X} (hP : Convex ℝ P) (hQ : Convex ℝ Q) :
    Convex ℝ (prodSet P Q) := fun _ hz _ hw _ _ ha hb hab ↦
  ⟨by simpa using hP hz.1 hw.1 ha hb hab, by simpa using hQ hz.2 hw.2 ha hb hab⟩

/-- The product convex cone `C + i D` in `Complexification X` of two real convex cones. -/
def prodConvexCone (C D : ConvexCone ℝ X) : ConvexCone ℝ (Complexification X) where
  carrier := prodSet (C : Set X) (D : Set X)
  smul_mem' _ hc _ hz := ⟨by simpa using C.smul_mem hc hz.1, by simpa using D.smul_mem hc hz.2⟩
  add_mem' _ hz _ hw := ⟨C.add_mem hz.1 hw.1, D.add_mem hz.2 hw.2⟩

/-- The carrier of `prodConvexCone C D` is `prodSet (C : Set X) (D : Set X)`. -/
theorem coe_prodConvexCone (C D : ConvexCone ℝ X) :
    (prodConvexCone C D : Set (Complexification X)) = prodSet (C : Set X) (D : Set X) :=
  (rfl)

@[simp, grind =]
theorem mem_prodConvexCone_iff {C D : ConvexCone ℝ X} {z : Complexification X} :
    z ∈ prodConvexCone C D ↔ z.re ∈ C ∧ z.im ∈ D :=
  Iff.rfl

/-- `prodConvexCone C D` is pointed if and only if both `C` and `D` are pointed. -/
theorem pointed_prodConvexCone_iff {C D : ConvexCone ℝ X} :
    (prodConvexCone C D).Pointed ↔ C.Pointed ∧ D.Pointed :=
  Iff.rfl

/-- The product of two salient real convex cones is salient in `Complexification X`. -/
theorem salient_prodConvexCone {C D : ConvexCone ℝ X} (hC : C.Salient) (hD : D.Salient) :
    (prodConvexCone C D).Salient := by
  intro z hz hz0 hneg
  rcases ne_or_eq z.re 0 with hre | hre
  · exact hC z.re hz.1 hre hneg.1
  · exact hD z.im hz.2 (fun him ↦ hz0 (Complexification.ext hre him)) hneg.2

/-- For pointed real convex cones `C` and `D`, `prodConvexCone C D` is salient if and only if both
`C` and `D` are salient. -/
theorem salient_prodConvexCone_iff {C D : ConvexCone ℝ X} (hC0 : C.Pointed) (hD0 : D.Pointed) :
    (prodConvexCone C D).Salient ↔ C.Salient ∧ D.Salient := by
  have hC0' : (0 : X) ∈ C := hC0
  have hD0' : (0 : X) ∈ D := hD0
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hC, hD⟩ ↦ salient_prodConvexCone hC hD⟩
  · intro x hx hx0 hnx
    exact h ⟨x, 0⟩ ⟨hx, hD0'⟩ (fun h0 ↦ hx0 (congrArg re h0)) ⟨hnx, by simpa using hD0'⟩
  · intro y hy hy0 hny
    exact h ⟨0, y⟩ ⟨hC0', hy⟩ (fun h0 ↦ hy0 (congrArg im h0)) ⟨by simpa using hC0', hny⟩

end ProdSetAlgebra

section ProdSetTopology

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- `prodSet P Q` is the preimage of `P ×ˢ Q` under `equivProd X`. -/
theorem prodSet_eq_preimage_equivProd (P Q : Set X) :
    prodSet P Q = (equivProd X) ⁻¹' (P ×ˢ Q) := by
  ext z; simp [equivProd_apply]

/-- If `P` and `Q` are closed in `X`, then `prodSet P Q` is closed in `Complexification X`. -/
theorem isClosed_prodSet {P Q : Set X} (hP : IsClosed P) (hQ : IsClosed Q) :
    IsClosed (prodSet P Q) := by
  rw [prodSet_eq_preimage_equivProd]
  exact (hP.prod hQ).preimage (equivProd X).continuous

/-- If `P` and `Q` are open in `X`, then `prodSet P Q` is open in `Complexification X`. -/
theorem isOpen_prodSet {P Q : Set X} (hP : IsOpen P) (hQ : IsOpen Q) :
    IsOpen (prodSet P Q) := by
  rw [prodSet_eq_preimage_equivProd]
  exact (hP.prod hQ).preimage (equivProd X).continuous

/-- The interior of `prodSet P Q` is `prodSet (interior P) (interior Q)`. -/
theorem interior_prodSet (P Q : Set X) :
    interior (prodSet P Q) = prodSet (interior P) (interior Q) := by
  rw [prodSet_eq_preimage_equivProd, prodSet_eq_preimage_equivProd, ← interior_prod_eq]
  exact ((equivProd X).toHomeomorph.preimage_interior (P ×ˢ Q)).symm

/-- The closure of `prodSet P Q` is `prodSet (closure P) (closure Q)`. -/
theorem closure_prodSet (P Q : Set X) :
    closure (prodSet P Q) = prodSet (closure P) (closure Q) := by
  rw [prodSet_eq_preimage_equivProd, prodSet_eq_preimage_equivProd, ← closure_prod_eq]
  exact ((equivProd X).toHomeomorph.preimage_closure (P ×ˢ Q)).symm

/-- `prodSet P Q` has nonempty interior if and only if both `P` and `Q` have nonempty interior. -/
theorem nonempty_interior_prodSet_iff {P Q : Set X} :
    (interior (prodSet P Q)).Nonempty ↔ (interior P).Nonempty ∧ (interior Q).Nonempty := by
  rw [interior_prodSet, prodSet_nonempty_iff]

end ProdSetTopology

section Dimension

/-- Complexification preserves cardinal rank:
`Module.rank ℂ (Complexification W) = Module.rank ℝ W`. -/
theorem rank_eq (W : Type*) [AddCommGroup W] [Module ℝ W] :
    Module.rank ℂ (Complexification W) = Module.rank ℝ W := by
  rw [← (tensorEquivComplexification W).rank_eq]
  let b := Module.Basis.ofVectorSpace ℝ W
  let bC := b.baseChange ℂ
  rw [← bC.mk_eq_rank'', ← b.mk_eq_rank'']

/-- Complexification preserves `Module.finrank` unconditionally. -/
@[simp]
theorem finrank_eq (W : Type*) [AddCommGroup W] [Module ℝ W] :
    Module.finrank ℂ (Complexification W) = Module.finrank ℝ W := by
  simp only [Module.finrank, rank_eq]

/-- `Complexification W` is finite-dimensional over `ℂ` iff `W` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_iff (W : Type*) [AddCommGroup W] [Module ℝ W] :
    FiniteDimensional ℂ (Complexification W) ↔ FiniteDimensional ℝ W := by
  change Module.Finite ℂ (Complexification W) ↔ Module.Finite ℝ W
  rw [← Module.rank_lt_aleph0_iff, ← Module.rank_lt_aleph0_iff, rank_eq]

end Dimension

end TauCeti.Complexification

/-! ### Compactness, exact essential norm, and Gelfand spectral radii -/

namespace ContinuousLinearMap

open TauCeti TauCeti.Complexification

section AlgebraicHelpers

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

@[simp]
theorem complexify_zero : (0 : X →L[ℝ] Y).complexify = 0 := by
  simpa only [complexifyₗᵢ_apply] using (complexifyₗᵢ X Y).map_zero

@[simp]
theorem complexify_add (S T : X →L[ℝ] Y) :
    (S + T).complexify = S.complexify + T.complexify := by
  simpa only [complexifyₗᵢ_apply] using (complexifyₗᵢ X Y).map_add S T

@[simp]
theorem complexify_neg (T : X →L[ℝ] Y) : (-T).complexify = -T.complexify := by
  simpa only [complexifyₗᵢ_apply] using (complexifyₗᵢ X Y).map_neg T

@[simp]
theorem complexify_sub (S T : X →L[ℝ] Y) :
    (S - T).complexify = S.complexify - T.complexify := by
  simpa only [complexifyₗᵢ_apply] using (complexifyₗᵢ X Y).map_sub S T

@[simp]
theorem complexify_smul (r : ℝ) (T : X →L[ℝ] Y) :
    (r • T).complexify = (r : ℂ) • T.complexify := by
  ext z <;> simp

/-- If `T` maps `P` into `P'` and `Q` into `Q'`, then `T.complexify` maps `prodSet P Q` into
`prodSet P' Q'`. -/
theorem mapsTo_complexify_prodSet {T : X →L[ℝ] Y} {P Q : Set X} {P' Q' : Set Y}
    (hP : MapsTo T P P') (hQ : MapsTo T Q Q') :
    MapsTo T.complexify (prodSet P Q) (prodSet P' Q') :=
  fun _ hz ↦ ⟨by simpa using hP hz.1, by simpa using hQ hz.2⟩

private lemma reCLM_comp_complexify_comp_ofRealLI (T : X →L[ℝ] Y) :
    (reCLM Y).comp ((T.complexify.restrictScalars ℝ).comp (ofRealLI X).toContinuousLinearMap) =
      T := by
  ext x; simp

end AlgebraicHelpers

section CompactAndEssentialNorm

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Complexification of a compact bounded real operator is compact. -/
theorem _root_.IsCompactOperator.complexify {T : X →L[ℝ] Y} (hT : IsCompactOperator T) :
    IsCompactOperator T.complexify := by
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact] at hT ⊢
  obtain ⟨s, hs, K, hK, hTs⟩ := hT
  refine ⟨prodSet s s, ?_, prodSet K K, ?_, ?_⟩
  · rw [prodSet_eq_preimage_equivProd]
    have h0 : equivProd X (0 : Complexification X) = (0, 0) := by simp
    have hprod : s ×ˢ s ∈ 𝓝 ((0, 0) : X × X) := by
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod hs hs
    exact (equivProd X).continuous.continuousAt.preimage_mem_nhds (h0 ▸ hprod)
  · have heq : prodSet K K = (equivProd Y).symm '' (K ×ˢ K) := by
      ext z
      exact ⟨fun hz ↦ ⟨(z.re, z.im), ⟨hz.1, hz.2⟩, by simp⟩,
        fun ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ ↦ h ▸ ⟨by simpa using hx, by simpa using hy⟩⟩
    rw [heq]
    exact (hK.prod hK).image (equivProd Y).symm.continuous
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨by simpa using hTs ⟨z.re, hz.1, rfl⟩, by simpa using hTs ⟨z.im, hz.2, rfl⟩⟩

/-- A bounded real operator is compact if and only if its complexification is compact. -/
theorem isCompactOperator_complexify_iff {T : X →L[ℝ] Y} :
    IsCompactOperator T.complexify ↔ IsCompactOperator T := by
  refine ⟨fun h ↦ ?_, IsCompactOperator.complexify⟩
  rw [← reCLM_comp_complexify_comp_ofRealLI T]
  have hres : IsCompactOperator (T.complexify.restrictScalars ℝ) := h
  exact (hres.comp_clm (ofRealLI X).toContinuousLinearMap).clm_comp (reCLM Y)

/-- Complexification preserves the essential norm identically:
`T.complexify.essentialNorm = T.essentialNorm`. -/
@[simp]
theorem essentialNorm_complexify (T : X →L[ℝ] Y) :
    T.complexify.essentialNorm = T.essentialNorm := by
  apply le_antisymm
  · rw [le_essentialNorm_iff]
    intro K hK
    calc
      T.complexify.essentialNorm ≤ ‖T.complexify - K.complexify‖ :=
        essentialNorm_le_norm_sub T.complexify hK.complexify
      _ = ‖(T - K).complexify‖ := by rw [complexify_sub]
      _ = ‖T - K‖ := norm_complexify (T - K)
  · rw [le_essentialNorm_iff]
    intro L hL
    let K : X →L[ℝ] Y :=
      (reCLM Y).comp ((L.restrictScalars ℝ).comp (ofRealLI X).toContinuousLinearMap)
    have hK : IsCompactOperator K := by
      have hres : IsCompactOperator (L.restrictScalars ℝ) := hL
      exact (hres.comp_clm (ofRealLI X).toContinuousLinearMap).clm_comp (reCLM Y)
    refine (essentialNorm_le_norm_sub T hK).trans ?_
    refine opNorm_le_bound (T - K) (norm_nonneg (T.complexify - L)) fun x ↦ ?_
    have hsub : (T - K) x = ((T.complexify - L) (ofReal x)).re := by simp [K]
    rw [hsub]
    calc
      ‖((T.complexify - L) (ofReal x)).re‖ ≤ ‖(T.complexify - L) (ofReal x)‖ := norm_re_le _
      _ ≤ ‖T.complexify - L‖ * ‖ofReal x‖ := (T.complexify - L).le_opNorm (ofReal x)
      _ = ‖T.complexify - L‖ * ‖x‖ := by rw [norm_ofReal]

end CompactAndEssentialNorm

section GelfandRadius

/-- Complexification preserves the Gelfand spectral radius identically. -/
@[simp]
theorem gelfandRadius_complexify {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) :
    gelfandRadius T.complexify = gelfandRadius T :=
  tendsto_nhds_unique (tendsto_gelfandRadius T.complexify) <|
    (tendsto_gelfandRadius T).congr fun k ↦ by rw [← complexify_pow, norm_complexify]

/-- On a real Banach space `X`,
`spectralRadius ℂ T.complexify = ENNReal.ofReal (gelfandRadius T)`. -/
theorem spectralRadius_complexify_eq_gelfandRadius {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (T : X →L[ℝ] X) :
    spectralRadius ℂ T.complexify = ENNReal.ofReal (gelfandRadius T) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, gelfandRadius_complexify]

/-- On a real normed space `X`, complexification preserves the essential (Calkin) Gelfand spectral
radius identically. -/
@[simp]
theorem gelfandRadius_calkinMk_complexify {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) :
    gelfandRadius (calkinMk ℂ (Complexification X) T.complexify) =
      gelfandRadius (calkinMk ℝ X T) :=
  tendsto_nhds_unique (tendsto_gelfandRadius (calkinMk ℂ (Complexification X) T.complexify)) <|
    (tendsto_gelfandRadius (calkinMk ℝ X T)).congr fun k ↦ by
      rw [← map_pow, ← map_pow, norm_calkinMk, norm_calkinMk, ← complexify_pow,
        essentialNorm_complexify]

/-- On a real Banach space `X`, the complex essential spectral radius of `T.complexify` equals
`ENNReal.ofReal (gelfandRadius (calkinMk ℝ X T))`. -/
theorem spectralRadius_calkinMk_complexify {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (T : X →L[ℝ] X) :
    spectralRadius ℂ (calkinMk ℂ (Complexification X) T.complexify) =
      ENNReal.ofReal (gelfandRadius (calkinMk ℝ X T)) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, gelfandRadius_calkinMk_complexify]

end GelfandRadius

/-! ### Spectrum, conjugation symmetry, and generalized eigenspaces -/

section SpectrumAndEigenspaces

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

private def conjEndCLM (U : Complexification X →L[ℂ] Complexification X) :
    Complexification X →L[ℂ] Complexification X where
  toFun z := conj X (U (conj X z))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  cont := by
    simpa only [Function.comp_def, coe_conjCLE] using
      (conjCLE X).continuous.comp (U.continuous.comp (conjCLE X).continuous)

private lemma isUnit_sub_complexify_of_conj (T : X →L[ℝ] X) (μ : ℂ)
    (h : IsUnit (algebraMap ℂ (Complexification X →L[ℂ] Complexification X) μ - T.complexify)) :
    IsUnit (algebraMap ℂ (Complexification X →L[ℂ] Complexification X) (starRingEnd ℂ μ) -
      T.complexify) := by
  obtain ⟨u, hu⟩ := h
  let v : Complexification X →L[ℂ] Complexification X := ↑u⁻¹
  have huv : ∀ z, (algebraMap ℂ _ μ - T.complexify) (v z) = z := fun z ↦ by
    simpa [hu, v, mul_apply_eq_comp] using
      congrArg (fun f : Complexification X →L[ℂ] Complexification X ↦ f z) u.mul_inv
  have hvu : ∀ z, v ((algebraMap ℂ _ μ - T.complexify) z) = z := fun z ↦ by
    simpa [hu, v, mul_apply_eq_comp] using
      congrArg (fun f : Complexification X →L[ℂ] Complexification X ↦ f z) u.inv_mul
  refine ⟨⟨algebraMap ℂ _ (starRingEnd ℂ μ) - T.complexify, conjEndCLM v, ?_, ?_⟩, rfl⟩
  · apply ContinuousLinearMap.ext; intro z
    rw [mul_apply_eq_comp, one_apply_eq_self]
    have hcomm :
        (algebraMap ℂ _ (starRingEnd ℂ μ) - T.complexify) (conj X (v (conj X z))) =
          conj X ((algebraMap ℂ _ μ - T.complexify) (v (conj X z))) := by
      simp [Algebra.algebraMap_eq_smul_one, conj_complexify]
    change (algebraMap ℂ _ (starRingEnd ℂ μ) - T.complexify) (conj X (v (conj X z))) = z
    rw [hcomm, huv, conj_conj]
  · apply ContinuousLinearMap.ext; intro z
    rw [mul_apply_eq_comp, one_apply_eq_self]
    have hcomm :
        conj X ((algebraMap ℂ _ (starRingEnd ℂ μ) - T.complexify) z) =
          (algebraMap ℂ _ μ - T.complexify) (conj X z) := by
      simp [Algebra.algebraMap_eq_smul_one, conj_complexify]
    change conj X (v (conj X ((algebraMap ℂ _ (starRingEnd ℂ μ) - T.complexify) z))) = z
    rw [hcomm, hvu, conj_conj]

/-- A bounded real endomorphism `T` is invertible iff `T.complexify` is invertible. -/
theorem isUnit_complexify_iff {T : X →L[ℝ] X} :
    IsUnit T.complexify ↔ IsUnit T := by
  refine ⟨?_, fun h ↦ by simpa only [complexifyAlgHom_apply] using h.map (complexifyAlgHom X)⟩
  rintro ⟨u, hu⟩
  let v : Complexification X →L[ℂ] Complexification X := ↑u⁻¹
  let S : X →L[ℝ] X :=
    (reCLM X).comp ((v.restrictScalars ℝ).comp (ofRealLI X).toContinuousLinearMap)
  refine ⟨⟨T, S, ?_, ?_⟩, rfl⟩
  · ext x
    have hmul : T.complexify (v (ofReal x)) = ofReal x := by
      simpa [hu, v, mul_apply_eq_comp] using
        congrArg (fun f : Complexification X →L[ℂ] Complexification X ↦ f (ofReal x)) u.mul_inv
    rw [mul_apply_eq_comp, one_apply_eq_self]
    simp [S, ← complexify_apply_re, hmul]
  · ext x
    have hmul : v (T.complexify (ofReal x)) = ofReal x := by
      simpa [hu, v, mul_apply_eq_comp] using
        congrArg (fun f : Complexification X →L[ℂ] Complexification X ↦ f (ofReal x)) u.inv_mul
    rw [mul_apply_eq_comp, one_apply_eq_self]
    simp [S, ← complexify_ofReal, hmul]

/-- The complex resolvent set of `T.complexify` is invariant under complex conjugation. -/
theorem conj_mem_resolventSet_complexify_iff (T : X →L[ℝ] X) (μ : ℂ) :
    starRingEnd ℂ μ ∈ resolventSet ℂ T.complexify ↔ μ ∈ resolventSet ℂ T.complexify :=
  ⟨fun h ↦ by simpa [resolventSet] using isUnit_sub_complexify_of_conj T (starRingEnd ℂ μ) h,
    fun h ↦ isUnit_sub_complexify_of_conj T μ h⟩

/-- The complex spectrum of `T.complexify` is invariant under complex conjugation. -/
theorem conj_mem_spectrum_complexify_iff (T : X →L[ℝ] X) (μ : ℂ) :
    starRingEnd ℂ μ ∈ spectrum ℂ T.complexify ↔ μ ∈ spectrum ℂ T.complexify :=
  (conj_mem_resolventSet_complexify_iff T μ).not

/-- A real scalar `r : ℝ` belongs to `spectrum ℂ T.complexify` iff `r ∈ spectrum ℝ T`. -/
theorem ofReal_mem_spectrum_complexify_iff (T : X →L[ℝ] X) (r : ℝ) :
    (r : ℂ) ∈ spectrum ℂ T.complexify ↔ r ∈ spectrum ℝ T := by
  have heq :
      algebraMap ℂ (Complexification X →L[ℂ] Complexification X) (r : ℂ) - T.complexify =
        (algebraMap ℝ (X →L[ℝ] X) r - T).complexify := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, complexify_sub,
      complexify_smul]
    change (r : ℂ) • ContinuousLinearMap.id ℂ _ - T.complexify =
      (r : ℂ) • (ContinuousLinearMap.id ℝ X).complexify - T.complexify
    rw [complexify_id]
  rw [spectrum.mem_iff, spectrum.mem_iff, heq, isUnit_complexify_iff]

/-- For `r : ℝ`, `((T - r • 1) ^ k).complexify = (T.complexify - (r : ℂ) • 1) ^ k`. -/
theorem complexify_sub_ofReal_smul_one_pow (T : X →L[ℝ] X) (r : ℝ) (k : ℕ) :
    ((T - r • (1 : X →L[ℝ] X)) ^ k).complexify =
      (T.complexify - (r : ℂ) • (1 : Complexification X →L[ℂ] Complexification X)) ^ k := by
  rw [complexify_pow, complexify_sub, complexify_smul]
  change (T.complexify - (r : ℂ) • (ContinuousLinearMap.id ℝ X).complexify) ^ k =
    (T.complexify - (r : ℂ) • ContinuousLinearMap.id ℂ _) ^ k
  rw [complexify_id]

/-- Explicit real and imaginary part formula for `((T.complexify - (r : ℂ) • 1) ^ k) z`. -/
theorem complexify_sub_smul_pow_apply (T : X →L[ℝ] X) (r : ℝ) (k : ℕ) (z : Complexification X) :
    ((T.complexify - (r : ℂ) • (1 : Complexification X →L[ℂ] Complexification X)) ^ k) z =
      ⟨((T - r • (1 : X →L[ℝ] X)) ^ k) z.re, ((T - r • (1 : X →L[ℝ] X)) ^ k) z.im⟩ := by
  rw [← complexify_sub_ofReal_smul_one_pow]
  exact Complexification.ext (complexify_apply_re _ z) (complexify_apply_im _ z)

private lemma linearMap_sub_smul_one_pow_apply {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (S : E →L[𝕜] E) (μ : 𝕜) (k : ℕ) (x : E) :
    ((S.toLinearMap - μ • (1 : Module.End 𝕜 E)) ^ k) x =
      ((S - μ • (1 : E →L[𝕜] E)) ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
    simp

/-- A vector `z` lies in the `k`-th generalized eigenspace of `T.complexify` at `(r : ℂ)` iff
both `z.re` and `z.im` lie in the `k`-th generalized eigenspace of `T` at `r` (`k : ℕ∞`). -/
theorem mem_genEigenspace_complexify_ofReal_iff (T : X →L[ℝ] X) (r : ℝ) (k : ℕ∞)
    (z : Complexification X) :
    z ∈ Module.End.genEigenspace T.complexify.toLinearMap (r : ℂ) k ↔
      z.re ∈ Module.End.genEigenspace T.toLinearMap r k ∧
        z.im ∈ Module.End.genEigenspace T.toLinearMap r k := by
  have hpow : ∀ n : ℕ,
      ((T.complexify.toLinearMap - (r : ℂ) • 1) ^ n) z = 0 ↔
        ((T.toLinearMap - r • 1) ^ n) z.re = 0 ∧
          ((T.toLinearMap - r • 1) ^ n) z.im = 0 := fun n ↦ by
    rw [linearMap_sub_smul_one_pow_apply, linearMap_sub_smul_one_pow_apply,
      linearMap_sub_smul_one_pow_apply, complexify_sub_smul_pow_apply, Complexification.ext_iff]
    rfl
  constructor
  · intro hz
    obtain ⟨n, hnk, hn⟩ := Module.End.mem_genEigenspace.mp hz
    rw [LinearMap.mem_ker, hpow n] at hn
    exact ⟨Module.End.mem_genEigenspace.mpr ⟨n, hnk, hn.1⟩,
      Module.End.mem_genEigenspace.mpr ⟨n, hnk, hn.2⟩⟩
  · rintro ⟨hre, him⟩
    obtain ⟨n₁, hn₁k, hn₁⟩ := Module.End.mem_genEigenspace.mp hre
    obtain ⟨n₂, hn₂k, hn₂⟩ := Module.End.mem_genEigenspace.mp him
    let n : ℕ := max n₁ n₂
    have hnk : (n : ℕ∞) ≤ k := by
      have hmax : (n : ℕ∞) = max (n₁ : ℕ∞) (n₂ : ℕ∞) := Nat.mono_cast.map_max
      rw [hmax]; exact max_le hn₁k hn₂k
    have hker1 : z.re ∈ Module.End.genEigenspace T.toLinearMap r n :=
      (Module.End.genEigenspace T.toLinearMap r).mono (Nat.cast_le.mpr (le_max_left n₁ n₂))
        (Module.End.mem_genEigenspace_nat.mpr hn₁)
    have hker2 : z.im ∈ Module.End.genEigenspace T.toLinearMap r n :=
      (Module.End.genEigenspace T.toLinearMap r).mono (Nat.cast_le.mpr (le_max_right n₁ n₂))
        (Module.End.mem_genEigenspace_nat.mpr hn₂)
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hker1 hker2
    exact Module.End.mem_genEigenspace.mpr
      ⟨n, hnk, LinearMap.mem_ker.mpr ((hpow n).mpr ⟨hker1, hker2⟩)⟩

/-- Component characterization of the eigenspace of `T.complexify` at a real scalar `(r : ℂ)`. -/
theorem mem_eigenspace_complexify_ofReal_iff (T : X →L[ℝ] X) (r : ℝ) (z : Complexification X) :
    z ∈ Module.End.eigenspace T.complexify.toLinearMap (r : ℂ) ↔
      z.re ∈ Module.End.eigenspace T.toLinearMap r ∧
        z.im ∈ Module.End.eigenspace T.toLinearMap r :=
  mem_genEigenspace_complexify_ofReal_iff T r 1 z

/-- Component characterization of the maximal generalized eigenspace of `T.complexify` at a real
scalar `(r : ℂ)`. -/
theorem mem_maxGenEigenspace_complexify_ofReal_iff (T : X →L[ℝ] X) (r : ℝ)
    (z : Complexification X) :
    z ∈ Module.End.maxGenEigenspace T.complexify.toLinearMap (r : ℂ) ↔
      z.re ∈ Module.End.maxGenEigenspace T.toLinearMap r ∧
        z.im ∈ Module.End.maxGenEigenspace T.toLinearMap r :=
  mem_genEigenspace_complexify_ofReal_iff T r ⊤ z

private lemma conj_sub_smul_pow (T : X →L[ℝ] X) (μ : ℂ) (n : ℕ) (z : Complexification X) :
    ((T.complexify.toLinearMap - (starRingEnd ℂ μ) • 1) ^ n) (conj X z) =
      conj X (((T.complexify.toLinearMap - μ • 1) ^ n) z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    simp [conj_complexify]

/-- Complex conjugation maps the `k`-th generalized eigenspace of `T.complexify` for `μ` onto that
for `starRingEnd ℂ μ`. -/
theorem conj_mem_genEigenspace_complexify_iff (T : X →L[ℝ] X) (μ : ℂ) (k : ℕ∞)
    (z : Complexification X) :
    conj X z ∈ Module.End.genEigenspace T.complexify.toLinearMap (starRingEnd ℂ μ) k ↔
      z ∈ Module.End.genEigenspace T.complexify.toLinearMap μ k := by
  simp only [Module.End.mem_genEigenspace, LinearMap.mem_ker, conj_sub_smul_pow]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ by simpa using congrArg (conj X) h, fun h ↦ by rw [h, map_zero]⟩

/-- Canonical `ℂ`-linear isomorphism `Complexification (genEigenspace T r k) ≃ₗ[ℂ]
genEigenspace T.complexify (r : ℂ) k`. -/
def complexificationGenEigenspaceEquiv (T : X →L[ℝ] X) (r : ℝ) (k : ℕ∞) :
    Complexification (Module.End.genEigenspace T.toLinearMap r k) ≃ₗ[ℂ]
      Module.End.genEigenspace T.complexify.toLinearMap (r : ℂ) k where
  toFun w := ⟨⟨w.re.1, w.im.1⟩,
    (mem_genEigenspace_complexify_ofReal_iff T r k ⟨w.re.1, w.im.1⟩).mpr ⟨w.re.2, w.im.2⟩⟩
  invFun z := ⟨⟨z.1.re, ((mem_genEigenspace_complexify_ofReal_iff T r k z.1).mp z.2).1⟩,
    ⟨z.1.im, ((mem_genEigenspace_complexify_ofReal_iff T r k z.1).mp z.2).2⟩⟩
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> simp
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

@[simp]
theorem complexificationGenEigenspaceEquiv_apply_val (T : X →L[ℝ] X) (r : ℝ) (k : ℕ∞)
    (w : Complexification (Module.End.genEigenspace T.toLinearMap r k)) :
    (complexificationGenEigenspaceEquiv T r k w : Complexification X) = ⟨w.re.1, w.im.1⟩ :=
  (rfl)

@[simp]
theorem complexificationGenEigenspaceEquiv_symm_apply_re (T : X →L[ℝ] X) (r : ℝ) (k : ℕ∞)
    (z : Module.End.genEigenspace T.complexify.toLinearMap (r : ℂ) k) :
    (((complexificationGenEigenspaceEquiv T r k).symm z).re : X) = z.1.re :=
  (rfl)

@[simp]
theorem complexificationGenEigenspaceEquiv_symm_apply_im (T : X →L[ℝ] X) (r : ℝ) (k : ℕ∞)
    (z : Module.End.genEigenspace T.complexify.toLinearMap (r : ℂ) k) :
    (((complexificationGenEigenspaceEquiv T r k).symm z).im : X) = z.1.im :=
  (rfl)

/-- Complexification preserves `Module.finrank` of every generalized eigenspace at `r : ℝ`. -/
theorem finrank_genEigenspace_complexify_ofReal (T : X →L[ℝ] X) (r : ℝ) (k : ℕ∞) :
    Module.finrank ℂ (Module.End.genEigenspace T.complexify.toLinearMap (r : ℂ) k) =
      Module.finrank ℝ (Module.End.genEigenspace T.toLinearMap r k) := by
  rw [← (complexificationGenEigenspaceEquiv T r k).finrank_eq, Complexification.finrank_eq]

/-- Complexification preserves geometric multiplicity (`Module.finrank` of the eigenspace)
at `r : ℝ`. -/
theorem finrank_eigenspace_complexify_ofReal (T : X →L[ℝ] X) (r : ℝ) :
    Module.finrank ℂ (Module.End.eigenspace T.complexify.toLinearMap (r : ℂ)) =
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap r) :=
  finrank_genEigenspace_complexify_ofReal T r 1

/-- Complexification preserves algebraic multiplicity (`Module.finrank` of `maxGenEigenspace`). -/
theorem finrank_maxGenEigenspace_complexify_ofReal (T : X →L[ℝ] X) (r : ℝ) :
    Module.finrank ℂ (Module.End.maxGenEigenspace T.complexify.toLinearMap (r : ℂ)) =
      Module.finrank ℝ (Module.End.maxGenEigenspace T.toLinearMap r) :=
  finrank_genEigenspace_complexify_ofReal T r ⊤

/-- Finite-dimensionality of generalized eigenspaces at real scalars transfers verbatim. -/
theorem finiteDimensional_genEigenspace_complexify_ofReal_iff (T : X →L[ℝ] X) (r : ℝ) (k : ℕ∞) :
    FiniteDimensional ℂ (Module.End.genEigenspace T.complexify.toLinearMap (r : ℂ) k) ↔
      FiniteDimensional ℝ (Module.End.genEigenspace T.toLinearMap r k) := by
  let e := complexificationGenEigenspaceEquiv T r k
  rw [← Complexification.finiteDimensional_iff]
  exact ⟨fun _ ↦ Module.Finite.equiv e.symm, fun _ ↦ Module.Finite.equiv e⟩

end SpectrumAndEigenspaces

section SpectralModulusBounds

/-- Every complex eigenvalue `μ` of `T.complexify` on a real normed space satisfies
`‖μ‖ ≤ gelfandRadius T`. -/
theorem norm_le_gelfandRadius_of_eigenvalue_complexify {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : X →L[ℝ] X} {μ : ℂ} {z : Complexification X} (hz : z ≠ 0)
    (hμ : T.complexify z = μ • z) :
    ‖μ‖ ≤ gelfandRadius T := by
  have hpow : ∀ n : ℕ, (T.complexify ^ n) z = μ ^ n • z := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hμ, smul_smul, ← pow_succ]
  refine ge_of_tendsto' (tendsto_gelfandRadius' T) fun n ↦ ?_
  have hnorm : ‖μ‖ ^ (n : ℕ) * ‖z‖ ≤ ‖T ^ (n : ℕ)‖ * ‖z‖ := by
    calc
      ‖μ‖ ^ (n : ℕ) * ‖z‖ = ‖(T.complexify ^ (n : ℕ)) z‖ := by rw [hpow, norm_smul, norm_pow]
      _ ≤ ‖T.complexify ^ (n : ℕ)‖ * ‖z‖ := (T.complexify ^ (n : ℕ)).le_opNorm z
      _ = ‖T ^ (n : ℕ)‖ * ‖z‖ := by rw [← complexify_pow, norm_complexify]
  have hrpow := Real.rpow_le_rpow (pow_nonneg (norm_nonneg μ) (n : ℕ))
    (le_of_mul_le_mul_right hnorm (norm_pos_iff.mpr hz)) (inv_nonneg.mpr (Nat.cast_nonneg (n : ℕ)))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg μ),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.ne_zero), Real.rpow_one] at hrpow

/-- On a real Banach space `X`, every `μ ∈ spectrum ℂ T.complexify` satisfies
`‖μ‖ ≤ gelfandRadius T`. -/
theorem norm_le_gelfandRadius_of_mem_spectrum_complexify {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T : X →L[ℝ] X} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ T.complexify) :
    ‖μ‖ ≤ gelfandRadius T := by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ T.complexify := by
    rw [spectralRadius_eq_of_unital]; exact le_iSup₂_of_le μ hμ le_rfl
  rw [spectralRadius_complexify_eq_gelfandRadius, ← ENNReal.ofReal_coe_nnreal] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg T)).mp hle

end SpectralModulusBounds

end ContinuousLinearMap

/-! ### Concrete non-vacuity witnesses -/

namespace TauCeti.Complexification

/-- Concrete cone witness on `ℝ`: `Ici 0 + i Ici 0` is closed, convex, pointed, salient, with
nonempty interior `prodSet (Ioi 0) (Ioi 0)`. -/
theorem nonnegCone_prodSet_witness :
    let C : ConvexCone ℝ ℝ := ConvexCone.positive ℝ ℝ
    IsClosed (prodSet (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ))) ∧
      Convex ℝ (prodSet (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ))) ∧
      (prodConvexCone C C).Pointed ∧ (prodConvexCone C C).Salient ∧
      interior (prodSet (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ))) =
        prodSet (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) ∧
      (interior (prodSet (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)))).Nonempty := by
  intro C
  refine ⟨isClosed_prodSet isClosed_Ici isClosed_Ici, convex_prodSet (convex_Ici 0) (convex_Ici 0),
    pointed_prodConvexCone_iff.mpr ⟨ConvexCone.pointed_positive, ConvexCone.pointed_positive⟩,
    salient_prodConvexCone ConvexCone.salient_positive ConvexCone.salient_positive,
    by rw [interior_prodSet, interior_Ici],
    by rw [nonempty_interior_prodSet_iff, interior_Ici]; exact ⟨⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩⟩⟩

end TauCeti.Complexification

namespace ContinuousLinearMap

open TauCeti TauCeti.Complexification

/-- Concrete rotation witness on `Fin 2 → ℝ`: `J (x₀, x₁) = (-x₁, x₀)` has empty real spectrum,
conjugate eigenvalues `± i ∈ spectrum ℂ J.complexify`, `gelfandRadius = 1`, and essential norm
`0`. -/
theorem rotationFinTwo_complexify_witness :
    ∃ J : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      spectrum ℝ J = ∅ ∧ Complex.I ∈ spectrum ℂ J.complexify ∧
      (-Complex.I) ∈ spectrum ℂ J.complexify ∧
      gelfandRadius J.complexify = 1 ∧ gelfandRadius J = 1 ∧
      J.complexify.essentialNorm = 0 := by
  let J : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ![-(v 1), v 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
  have hJ_sq : J ^ 2 = -1 := by
    ext v i; rw [sq, mul_apply_eq_comp]; fin_cases i <;> simp [J]
  have hspec_real : spectrum ℝ J = ∅ := by
    ext r
    simp only [Set.mem_empty_iff_false, iff_false, spectrum.mem_iff, not_not]
    have hpos : r ^ 2 + 1 ≠ 0 := by positivity
    have hsq : J * J = -1 := by simpa [sq] using hJ_sq
    let invOp : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (r ^ 2 + 1)⁻¹ • (r • (1 : _ →L[ℝ] _) + J)
    have h1 : (r • (1 : (Fin 2 → ℝ) →L[ℝ] _) - J) * (r • 1 + J) = (r ^ 2 + 1) • 1 := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsq]
      module
    have h2 : (r • (1 : (Fin 2 → ℝ) →L[ℝ] _) + J) * (r • 1 - J) = (r ^ 2 + 1) • 1 := by
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsq]
      module
    refine ⟨⟨algebraMap ℝ _ r - J, invOp, ?_, ?_⟩, rfl⟩
    · rw [Algebra.algebraMap_eq_smul_one]
      change (r • 1 - J) * ((r ^ 2 + 1)⁻¹ • (r • 1 + J)) = 1
      rw [mul_smul_comm, h1, smul_smul, inv_mul_cancel₀ hpos, one_smul]
    · rw [Algebra.algebraMap_eq_smul_one]
      change ((r ^ 2 + 1)⁻¹ • (r • 1 + J)) * (r • 1 - J) = 1
      rw [smul_mul_assoc, h2, smul_smul, inv_mul_cancel₀ hpos, one_smul]
  have hI_mem : Complex.I ∈ spectrum ℂ J.complexify := by
    rw [spectrum.mem_iff]; rintro ⟨u, hu⟩
    let z : Complexification (Fin 2 → ℝ) := ⟨![1, 0], ![0, -1]⟩
    have hz_ne : z ≠ 0 := fun h0 ↦ by simpa [z] using congrArg (fun w ↦ w.re 0) h0
    have hz_ker : (algebraMap ℂ _ Complex.I - J.complexify) z = 0 := by
      ext i <;> fin_cases i <;> simp [Algebra.algebraMap_eq_smul_one, z, J]
    exact hz_ne <| by
      simpa [hu, hz_ker, mul_apply_eq_comp] using
        (congrArg (fun f : Complexification (Fin 2 → ℝ) →L[ℂ] _ ↦ f z) u.inv_mul).symm
  have hJ_gr : gelfandRadius J = 1 := by
    have hpow := gelfandRadius_pow_of_ne_zero J (by decide : (2 : ℕ) ≠ 0)
    rw [hJ_sq, gelfandRadius_neg, gelfandRadius_one] at hpow
    nlinarith [gelfandRadius_nonneg J]
  exact ⟨J, hspec_real, hI_mem,
    by simpa using (conj_mem_spectrum_complexify_iff J Complex.I).mpr hI_mem,
    by rw [gelfandRadius_complexify, hJ_gr], hJ_gr,
    by rw [essentialNorm_complexify,
      essentialNorm_eq_zero_of_isCompactOperator (isCompactOperator_of_locallyCompactSpace_dom J)]⟩

/-- Concrete Jordan-shear witness on `Fin 2 → ℝ`: `A (x₀, x₁) = (2 x₀ + x₁, 2 x₁)` separates
geometric (`1`) and algebraic (`2`) multiplicities at `2`, both preserved by `A.complexify`, with
`gelfandRadius A.complexify = 2`. -/
theorem jordanShearFinTwo_complexify_witness :
    ∃ A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      (2 : ℝ) ∈ spectrum ℝ A ∧ (2 : ℂ) ∈ spectrum ℂ A.complexify ∧
      Module.finrank ℂ (Module.End.eigenspace A.complexify.toLinearMap (2 : ℂ)) = 1 ∧
      Module.finrank ℂ (Module.End.maxGenEigenspace A.complexify.toLinearMap (2 : ℂ)) = 2 ∧
      gelfandRadius A.complexify = 2 := by
  let N : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ![v 1, 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
  let A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (2 : ℝ) • (1 : _ →L[ℝ] _) + N
  have hN_sq : N ^ 2 = 0 := by
    ext v i; rw [sq, mul_apply_eq_comp]; fin_cases i <;> simp [N]
  have h2_mem : (2 : ℝ) ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff]; rintro ⟨u, hu⟩
    let v : Fin 2 → ℝ := ![1, 0]
    have hv_ne : v ≠ 0 := fun h0 ↦ by simpa [v] using congrArg (fun f ↦ f 0) h0
    have hv_ker : (algebraMap ℝ _ (2 : ℝ) - A) v = 0 := by
      ext i; fin_cases i <;> simp [Algebra.algebraMap_eq_smul_one, A, N, v]
    exact hv_ne <| by
      simpa [hu, hv_ker, mul_apply_eq_comp] using
        (congrArg (fun f : (Fin 2 → ℝ) →L[ℝ] _ ↦ f v) u.inv_mul).symm
  have heig : Module.End.eigenspace A.toLinearMap (2 : ℝ) = Submodule.span ℝ {![1, 0]} := by
    ext v; rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
    refine ⟨fun hv ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ by ext i; fin_cases i <;> simp [A, N]⟩
    have h0 : v 1 = 0 := by simpa [A, N] using congrArg (fun f : Fin 2 → ℝ ↦ f 0) hv
    exact ⟨v 0, by ext i; fin_cases i <;> simp [h0]⟩
  have hfin_eig : Module.finrank ℝ (Module.End.eigenspace A.toLinearMap (2 : ℝ)) = 1 := by
    rw [heig, finrank_span_singleton]
    exact fun h0 ↦ by simpa using congrArg (fun f : Fin 2 → ℝ ↦ f 0) h0
  have hfin_max : Module.finrank ℝ (Module.End.maxGenEigenspace A.toLinearMap (2 : ℝ)) = 2 := by
    have hmax : Module.End.maxGenEigenspace A.toLinearMap (2 : ℝ) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨2, ?_⟩
      rw [linearMap_sub_smul_one_pow_apply, show A - (2 : ℝ) • 1 = N by simp [A], hN_sq]
      rfl
    rw [hmax, finrank_top, Module.finrank_fin_fun]
  have hgr : gelfandRadius A = 2 := by
    have hge : 2 ≤ gelfandRadius A := by
      simpa using norm_le_gelfandRadius_of_mem_spectrum_complexify
        ((ofReal_mem_spectrum_complexify_iff A 2).mpr h2_mem)
    have hN_gr : gelfandRadius N = 0 := by
      have hpow := gelfandRadius_pow_of_ne_zero N (by decide : (2 : ℕ) ≠ 0)
      rw [hN_sq, gelfandRadius_zero] at hpow
      nlinarith [gelfandRadius_nonneg N]
    have hle : gelfandRadius A ≤ 2 := by
      calc
        gelfandRadius A ≤ gelfandRadius ((2 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] _)) + gelfandRadius N :=
          ((Commute.one_left N).smul_left (2 : ℝ)).gelfandRadius_add_le
        _ = ‖(2 : ℝ)‖ * gelfandRadius (1 : (Fin 2 → ℝ) →L[ℝ] _) + 0 := by
          rw [gelfandRadius_smul, hN_gr]
        _ = 2 := by rw [gelfandRadius_one]; norm_num
    exact le_antisymm hle hge
  exact ⟨A, h2_mem, (ofReal_mem_spectrum_complexify_iff A 2).mpr h2_mem,
    by simpa using (finrank_eigenspace_complexify_ofReal A 2).trans hfin_eig,
    by simpa using (finrank_maxGenEigenspace_complexify_ofReal A 2).trans hfin_max,
    by rw [gelfandRadius_complexify, hgr]⟩

/-- Concrete infinite-dimensional witness on `lp (fun _ : ℕ ↦ ℝ) 2`: `(id ℝ _).complexify` is
non-compact with essential norm `1` and essential Gelfand spectral radius `1`. -/
theorem l2Real_id_complexify_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    ¬ IsCompactOperator (ContinuousLinearMap.id ℝ E).complexify ∧
      (ContinuousLinearMap.id ℝ E).complexify.essentialNorm = 1 ∧
      gelfandRadius
        (calkinMk ℂ (Complexification E) (ContinuousLinearMap.id ℝ E).complexify) = 1 := by
  intro E
  have hnot_fin : ¬ FiniteDimensional ℝ E := fun _ ↦
    Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℝ)).finite
  have hnot_cpt : ¬ IsCompactOperator (ContinuousLinearMap.id ℝ E) := by
    rw [coe_id', isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := E)]
    exact hnot_fin
  have hgr_calkin : gelfandRadius (calkinMk ℝ E (ContinuousLinearMap.id ℝ E)) = 1 := by
    have hnorm1 : ‖(1 : CalkinAlgebra ℝ E)‖ = 1 := norm_one_calkinAlgebra hnot_fin
    refine tendsto_nhds_unique (tendsto_gelfandRadius (calkinMk ℝ E (ContinuousLinearMap.id ℝ E)))
      (tendsto_const_nhds.congr fun k ↦ ?_)
    have hpow : ‖(calkinMk ℝ E (ContinuousLinearMap.id ℝ E)) ^ k‖ = 1 := by
      change ‖(calkinMk ℝ E 1) ^ k‖ = 1
      rw [map_one, one_pow, hnorm1]
    rw [hpow, Real.one_rpow]
  exact ⟨by rwa [isCompactOperator_complexify_iff],
    by rw [essentialNorm_complexify, essentialNorm_id hnot_fin],
    by rw [gelfandRadius_calkinMk_complexify, hgr_calkin]⟩

end ContinuousLinearMap

end
