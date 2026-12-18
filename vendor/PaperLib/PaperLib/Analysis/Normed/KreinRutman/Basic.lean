/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone
public import PaperLib.Analysis.Normed.BanachLattice.ConeSpan
public import PaperLib.Analysis.Normed.ComplexificationSpectrum
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import TauCeti.Analysis.Normed.Operator.Compact.Decomposition

/-!
# Spectral Invariance of Compact Operators and Ordered Cone Geometry

This module develops the foundational ingredients for the Krein–Rutman theorem:

1. **Spectral invariance on dense Banach subspaces**: if `ι : F →ₗ[𝕜] E` is an injective linear
   map with dense range between real or complex Banach spaces intertwining compact operators `T_F`
   and `T_E`, then `T_E` and `T_F` share the same nonzero spectrum, complexified nonzero spectrum,
   complex spectral radius, and Gelfand spectral radius.
2. **Ordered cone geometry and duality**: total cones (`IsTotalCone`), solid cones (`IsSolidCone`),
   dual cones (`dualCone`), Hahn–Banach separation on cones, strict positivity of nonzero dual-cone
   functionals on cone interiors, strongly positive operators (`IsStronglyPositiveOp`), and the
   canonical solid cone `{f : C(X, ℝ) | ∀ x, 0 ≤ f x}` on compact spaces.

## Main declarations

* Spectral invariance on dense Banach subspaces:
  - `ContinuousLinearMap.isClosed_range_sub_smul_of_isCompact`
  - `ContinuousLinearMap.notMem_spectrum_of_surjective_sub_smul`
  - `ContinuousLinearMap.mem_spectrum_iff_of_intertwine_denseRange`
  - `ContinuousLinearMap.spectrum_sdiff_zero_eq_of_intertwine_denseRange`
  - `ContinuousLinearMap.spectrum_complexify_sdiff_zero_eq_of_intertwine_denseRange`
  - `ContinuousLinearMap.spectralRadius_complexify_eq_of_intertwine_denseRange`
  - `ContinuousLinearMap.gelfandRadius_eq_of_intertwine_denseRange`
  - `ContinuousLinearMap.hasEigenvalue_complexify_of_mem_spectrum_ne_zero`
  - `ContinuousLinearMap.hasEigenvalue_of_ofReal_mem_spectrum_complexify_ne_zero`
* Total cones, solid cones, dual cones, and strongly positive operators:
  - `IsTotalCone`, `isTotalCone_def`, `isTotalCone_iff`, `IsTotalCone.isProperConvexCone`,
    `IsTotalCone.dense_sub`, `isTotalCone_nonneg_of_hasDenseConeSpan`
  - `IsSolidCone`, `isSolidCone_def`, `isSolidCone_iff`, `IsSolidCone.isProperConvexCone`,
    `IsSolidCone.nonempty_interior`, `exists_pos_smul_sub_mem_of_mem_interior`,
    `IsSolidCone.isTotalCone`, `IsSolidCone.add_mem_interior`, `IsSolidCone.smul_mem_interior`,
    `IsProperConvexCone.zero_notMem_interior`
  - `dualCone`, `dualCone_def`, `mem_dualCone_iff`, `isClosed_dualCone`, `convex_dualCone`,
    `zero_mem_dualCone`, `smul_mem_dualCone`, `add_mem_dualCone`,
    `IsTotalCone.isProperConvexCone_dualCone`, `IsProperConvexCone.exists_dualCone_apply_neg`,
    `IsProperConvexCone.exists_dualCone_apply_pos`, `dualCone_apply_pos_of_mem_interior`,
    `mapsTo_precomp_dualCone`
  - `IsStronglyPositiveOp`, `isStronglyPositiveOp_def`, `isStronglyPositiveOp_iff`,
    `IsStronglyPositiveOp.mapsTo`
  - `nonnegCone_continuousMap_isSolidCone`, `not_isTotalCone_singleton_zero`,
    `not_isSolidCone_singleton_zero`
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### Part 1: Spectral invariance of compact operators on dense Banach subspaces -/

namespace ContinuousLinearMap

section SpectralInvariance

/-- For a compact operator `T` on a real or complex Banach space and a nonzero scalar `μ`,
the operator `T - μ • 1` has closed range. -/
theorem isClosed_range_sub_smul_of_isCompact {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {T : E →L[𝕜] E} (hT : IsCompactOperator T)
    {μ : 𝕜} (hμ : μ ≠ 0) :
    IsClosed (LinearMap.range ((T - μ • (1 : E →L[𝕜] E)).toLinearMap) : Set E) := by
  have hscale : (T - μ • (1 : E →L[𝕜] E)) = (-μ) • (1 - μ⁻¹ • T) := by
    simp [smul_smul, hμ, sub_eq_add_neg, add_comm]
  have hrange : LinearMap.range ((T - μ • (1 : E →L[𝕜] E)).toLinearMap) =
      LinearMap.range (((1 - μ⁻¹ • T : E →L[𝕜] E) : E →ₗ[𝕜] E) ^ 1) := by
    rw [pow_one, hscale, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.range_smul _ _ (neg_ne_zero.mpr hμ)]
  rw [hrange]
  exact (hT.smul μ⁻¹).isClosed_range_pow_one_sub 1

/-- For a compact operator `T` on a real or complex Banach space and a nonzero scalar `μ`,
if `T - μ • 1` is surjective then `μ ∉ spectrum 𝕜 T`. -/
theorem notMem_spectrum_of_surjective_sub_smul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {T : E →L[𝕜] E} (hT : IsCompactOperator T) {μ : 𝕜} (hμ : μ ≠ 0)
    (hsurj : Function.Surjective (T - μ • (1 : E →L[𝕜] E))) :
    μ ∉ spectrum 𝕜 T := by
  let A : E →L[𝕜] E := T - μ • (1 : E →L[𝕜] E)
  let f : E →ₗ[𝕜] E := A.toLinearMap
  have hpow_surj : ∀ n : ℕ, Function.Surjective (f ^ n) := by
    intro n
    induction n with
    | zero => simpa using Function.surjective_id
    | succ n ih =>
      rw [pow_succ, Module.End.mul_eq_comp]
      exact ih.comp hsurj
  let := IsRCLikeNormedField.rclike 𝕜
  obtain ⟨p, hp_stable, hp_compl⟩ := hT.exists_stable_ker_range_pow_sub_smul hμ
  change ∀ n, p ≤ n →
    LinearMap.ker (f ^ n) = LinearMap.ker (f ^ p) ∧
    LinearMap.range (f ^ n) = LinearMap.range (f ^ p) at hp_stable
  change (LinearMap.ker (f ^ p)).IsTopCompl (LinearMap.range (f ^ p)) at hp_compl
  have hrange_top : LinearMap.range (f ^ p) = ⊤ := LinearMap.range_eq_top.mpr (hpow_surj p)
  have hker_p : LinearMap.ker (f ^ p) = ⊥ := by
    have hdisj := hp_compl.isCompl.disjoint
    rw [hrange_top, disjoint_top] at hdisj
    exact hdisj
  have hker_one : LinearMap.ker f = ⊥ := by
    let n : ℕ := max p 1
    have h1n : 1 ≤ n := le_max_right p 1
    have hle : LinearMap.ker (f ^ 1) ≤ LinearMap.ker (f ^ n) := f.iterateKer.monotone h1n
    rw [pow_one, (hp_stable n (le_max_left p 1)).1, hker_p] at hle
    exact le_bot_iff.mp hle
  have hinj : Function.Injective A := LinearMap.ker_eq_bot.mp hker_one
  have hunit : IsUnit A := ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, hsurj⟩
  have hneg : IsUnit (algebraMap 𝕜 (E →L[𝕜] E) μ - T) := by
    rw [Algebra.algebraMap_eq_smul_one]
    simpa [A, neg_sub] using hunit.neg
  exact spectrum.mem_iff.not.mpr (not_not.mpr hneg)

/-- **Spectral invariance of compact operators on dense Banach subspaces**: if `ι : F →ₗ[𝕜] E`
is an injective linear map with dense range between real or complex Banach spaces intertwining
compact operators `T_F : F →L[𝕜] F` and `T_E : E →L[𝕜] E`, then `T_E` and `T_F` have identical
nonzero spectra. -/
theorem mem_spectrum_iff_of_intertwine_denseRange {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {ι : F →ₗ[𝕜] E} (hinj : Function.Injective ι) (hdense : Dense (Set.range ι))
    {T_E : E →L[𝕜] E} {T_F : F →L[𝕜] F} (hTE : IsCompactOperator T_E)
    (hTF : IsCompactOperator T_F) (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x))
    {μ : 𝕜} (hμ : μ ≠ 0) :
    μ ∈ spectrum 𝕜 T_E ↔ μ ∈ spectrum 𝕜 T_F := by
  constructor
  · contrapose
    intro hnotF
    have hunitF : IsUnit (algebraMap 𝕜 (F →L[𝕜] F) μ - T_F) :=
      not_not.mp (spectrum.mem_iff.not.mp hnotF)
    have hsurjF : Function.Surjective (T_F - μ • (1 : F →L[𝕜] F)) := by
      have hunit' : IsUnit (T_F - μ • (1 : F →L[𝕜] F)) := by
        rw [Algebra.algebraMap_eq_smul_one] at hunitF
        simpa [neg_sub] using hunitF.neg
      exact (ContinuousLinearMap.isUnit_iff_bijective.mp hunit').2
    have hsub : Set.range ι ⊆
        (LinearMap.range ((T_E - μ • (1 : E →L[𝕜] E)).toLinearMap) : Set E) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hsurjF x
      refine ⟨ι y, ?_⟩
      change (T_E - μ • (1 : E →L[𝕜] E)) (ι y) = ι x
      simp only [sub_apply, smul_apply, one_apply_eq_self, hcomm y, ← map_smul, ← map_sub]
      exact congrArg ι hy
    have hclosed := isClosed_range_sub_smul_of_isCompact hTE hμ
    have huniv :
        (LinearMap.range ((T_E - μ • (1 : E →L[𝕜] E)).toLinearMap) : Set E) = Set.univ :=
      Set.eq_univ_of_subset (closure_minimal hsub hclosed) hdense.closure_eq
    have hsurjE : Function.Surjective (T_E - μ • (1 : E →L[𝕜] E)) := by
      intro z
      have hz : z ∈ (LinearMap.range ((T_E - μ • (1 : E →L[𝕜] E)).toLinearMap) : Set E) :=
        huniv.symm ▸ Set.mem_univ z
      exact hz
    exact notMem_spectrum_of_surjective_sub_smul hTE hμ hsurjE
  · intro hmemF
    have heigF : Module.End.HasEigenvalue (T_F : Module.End 𝕜 F) μ :=
      (hTF.hasEigenvalue_iff_mem_spectrum hμ).mpr hmemF
    obtain ⟨v, hv⟩ := heigF.exists_hasEigenvector
    have hιv_ne : ι v ≠ 0 := fun h0 ↦ hv.2 (hinj (h0.trans (map_zero ι).symm))
    have hv_eq : T_F v = μ • v := hv.apply_eq_smul
    have hιv_eq : T_E (ι v) = μ • ι v := by
      rw [hcomm v, hv_eq, map_smul]
    have heigE : Module.End.HasEigenvalue (T_E : Module.End 𝕜 E) μ :=
      Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hιv_eq, hιv_ne⟩)
    exact (hTE.hasEigenvalue_iff_mem_spectrum hμ).mp heigE

/-- Nonzero spectra coincide for compact operators intertwined by an injective linear map with
dense range between real or complex Banach spaces. -/
theorem spectrum_sdiff_zero_eq_of_intertwine_denseRange {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {ι : F →ₗ[𝕜] E} (hinj : Function.Injective ι) (hdense : Dense (Set.range ι))
    {T_E : E →L[𝕜] E} {T_F : F →L[𝕜] F} (hTE : IsCompactOperator T_E)
    (hTF : IsCompactOperator T_F) (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) :
    spectrum 𝕜 T_E \ {0} = spectrum 𝕜 T_F \ {0} := by
  ext μ
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  exact and_congr_left fun hμ ↦
    mem_spectrum_iff_of_intertwine_denseRange hinj hdense hTE hTF hcomm hμ

/-- Complexified nonzero spectra coincide for compact real operators intertwined by an injective
`ℝ`-linear map with dense range between real Banach spaces. -/
theorem spectrum_complexify_sdiff_zero_eq_of_intertwine_denseRange {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ι : F →ₗ[ℝ] E} (hinj : Function.Injective ι) (hdense : Dense (Set.range ι))
    {T_E : E →L[ℝ] E} {T_F : F →L[ℝ] F} (hTE : IsCompactOperator T_E)
    (hTF : IsCompactOperator T_F) (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) :
    spectrum ℂ T_E.complexify \ {0} = spectrum ℂ T_F.complexify \ {0} := by
  let ιC : TauCeti.Complexification F →ₗ[ℂ] TauCeti.Complexification E :=
    { toFun := fun z ↦ ⟨ι z.re, ι z.im⟩
      map_add' := fun z w ↦ by ext <;> simp
      map_smul' := fun c z ↦ by ext <;> simp [sub_eq_add_neg] }
  have hinjC : Function.Injective ιC := fun z w hzw ↦ by
    have hre := congrArg TauCeti.Complexification.re hzw
    have him := congrArg TauCeti.Complexification.im hzw
    exact TauCeti.Complexification.ext (hinj hre) (hinj him)
  have hdenseC : Dense (Set.range ιC) := by
    have hsub : TauCeti.Complexification.prodSet (Set.range ι) (Set.range ι) ⊆ Set.range ιC := by
      intro z hz
      rw [TauCeti.Complexification.mem_prodSet_iff] at hz
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hz
      exact ⟨⟨x, y⟩, TauCeti.Complexification.ext hx hy⟩
    rw [dense_iff_closure_eq]
    refine Set.eq_univ_of_subset (closure_mono hsub) ?_
    rw [TauCeti.Complexification.closure_prodSet, hdense.closure_eq]
    ext z; simp
  have hcommC : ∀ z : TauCeti.Complexification F, T_E.complexify (ιC z) = ιC (T_F.complexify z) :=
    fun z ↦ TauCeti.Complexification.ext (by simp [ιC, hcomm]) (by simp [ιC, hcomm])
  exact spectrum_sdiff_zero_eq_of_intertwine_denseRange hinjC hdenseC hTE.complexify
    hTF.complexify hcommC

/-- The complex spectral radii coincide for compact real operators intertwined by an injective
`ℝ`-linear map with dense range between real Banach spaces. -/
theorem spectralRadius_complexify_eq_of_intertwine_denseRange {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ι : F →ₗ[ℝ] E} (hinj : Function.Injective ι) (hdense : Dense (Set.range ι))
    {T_E : E →L[ℝ] E} {T_F : F →L[ℝ] F} (hTE : IsCompactOperator T_E)
    (hTF : IsCompactOperator T_F) (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) :
    spectralRadius ℂ T_E.complexify = spectralRadius ℂ T_F.complexify := by
  have hspec :=
    spectrum_complexify_sdiff_zero_eq_of_intertwine_denseRange hinj hdense hTE hTF hcomm
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun μ hμ ↦ ?_
    by_cases h0 : μ = 0
    · simp [h0]
    · have hmemF : μ ∈ spectrum ℂ T_F.complexify := by
        have h : μ ∈ spectrum ℂ T_E.complexify \ {0} := ⟨hμ, h0⟩
        rw [hspec] at h
        exact h.1
      exact le_iSup₂_of_le μ hmemF le_rfl
  · refine iSup₂_le fun μ hμ ↦ ?_
    by_cases h0 : μ = 0
    · simp [h0]
    · have hmemE : μ ∈ spectrum ℂ T_E.complexify := by
        have h : μ ∈ spectrum ℂ T_F.complexify \ {0} := ⟨hμ, h0⟩
        rw [← hspec] at h
        exact h.1
      exact le_iSup₂_of_le μ hmemE le_rfl

/-- The Gelfand spectral radii coincide for compact real operators intertwined by an injective
`ℝ`-linear map with dense range between real Banach spaces. -/
theorem gelfandRadius_eq_of_intertwine_denseRange {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ι : F →ₗ[ℝ] E} (hinj : Function.Injective ι) (hdense : Dense (Set.range ι))
    {T_E : E →L[ℝ] E} {T_F : F →L[ℝ] F} (hTE : IsCompactOperator T_E)
    (hTF : IsCompactOperator T_F) (hcomm : ∀ x : F, T_E (ι x) = ι (T_F x)) :
    gelfandRadius T_E = gelfandRadius T_F := by
  have h := spectralRadius_complexify_eq_of_intertwine_denseRange hinj hdense hTE hTF hcomm
  rw [spectralRadius_complexify_eq_gelfandRadius,
    spectralRadius_complexify_eq_gelfandRadius] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (gelfandRadius_nonneg T_E)
    (gelfandRadius_nonneg T_F)).mp h

/-- Every nonzero element of the complexified spectrum of a compact real operator on a real Banach
space is an eigenvalue of its complexification. -/
theorem hasEigenvalue_complexify_of_mem_spectrum_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsCompactOperator T)
    {μ : ℂ} (hμ : μ ≠ 0) (hmem : μ ∈ spectrum ℂ T.complexify) :
    Module.End.HasEigenvalue T.complexify.toLinearMap μ :=
  (hT.complexify.hasEigenvalue_iff_mem_spectrum hμ).mpr hmem

/-- Every nonzero real scalar belonging to the complexified spectrum of a compact real operator
on a real Banach space is a real eigenvalue of `T`. -/
theorem hasEigenvalue_of_ofReal_mem_spectrum_complexify_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsCompactOperator T)
    {r : ℝ} (hr : r ≠ 0) (hmem : (r : ℂ) ∈ spectrum ℂ T.complexify) :
    Module.End.HasEigenvalue T.toLinearMap r :=
  (hT.hasEigenvalue_iff_mem_spectrum hr).mpr ((ofReal_mem_spectrum_complexify_iff T r).mp hmem)

end SpectralInvariance

end ContinuousLinearMap

/-! ### Part 2: Total cones, solid cones, dual cones, and strongly positive operators -/

section ConeGeometry

/-- A subset `K` of a real normed space `E` is a *total cone* if it is a proper closed convex cone
whose difference set `K - K` is dense in `E`. -/
def IsTotalCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) : Prop :=
  IsProperConvexCone K ∧ Dense {z : E | ∃ x ∈ K, ∃ y ∈ K, z = x - y}

/-- Definitional unfolding of `IsTotalCone K`. -/
theorem isTotalCone_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) :
    IsTotalCone K = (IsProperConvexCone K ∧ Dense {z : E | ∃ x ∈ K, ∃ y ∈ K, z = x - y}) := rfl

@[simp, grind =]
theorem isTotalCone_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} :
    IsTotalCone K ↔ IsProperConvexCone K ∧ Dense {z : E | ∃ x ∈ K, ∃ y ∈ K, z = x - y} := Iff.rfl

namespace IsTotalCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- Every total cone is a proper closed convex cone. -/
theorem isProperConvexCone (hK : IsTotalCone K) : IsProperConvexCone K := hK.1

/-- The difference set `K - K` of a total cone `K` is dense in `E`. -/
theorem dense_sub (hK : IsTotalCone K) : Dense {z : E | ∃ x ∈ K, ∃ y ∈ K, z = x - y} := hK.2

end IsTotalCone

/-- In a partially ordered real normed space with an order-closed topology and dense cone span,
the nonnegative cone `{x : E | 0 ≤ x}` is a total cone. -/
theorem isTotalCone_nonneg_of_hasDenseConeSpan (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [OrderClosedTopology E] [HasDenseConeSpan E] :
    IsTotalCone {x : E | 0 ≤ x} := by
  refine ⟨⟨isClosed_Ici, ?_, le_rfl, fun _ hc _ hx ↦ smul_nonneg hc hx,
    fun _ hx hnx ↦ le_antisymm (neg_nonneg.mp hnx) hx⟩, ?_⟩
  · intro x hx y hy a b ha hb _
    exact add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy)
  · convert HasDenseConeSpan.dense_coneSpan (X := E) using 1
    ext z
    simp

/-- A subset `K` of a real normed space `E` is a *solid cone* if it is a proper closed convex cone
with nonempty interior. -/
def IsSolidCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) : Prop :=
  IsProperConvexCone K ∧ (interior K).Nonempty

/-- Definitional unfolding of `IsSolidCone K`. -/
theorem isSolidCone_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) :
    IsSolidCone K = (IsProperConvexCone K ∧ (interior K).Nonempty) := rfl

@[simp, grind =]
theorem isSolidCone_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} :
    IsSolidCone K ↔ IsProperConvexCone K ∧ (interior K).Nonempty := Iff.rfl

/-- In a nontrivial real normed space, the origin never lies in the interior of a proper closed
convex cone. -/
theorem IsProperConvexCone.zero_notMem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {K : Set E} (hK : IsProperConvexCone K) :
    (0 : E) ∉ interior K := by
  intro h0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  obtain ⟨w, hw0⟩ := exists_ne (0 : E)
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let v : E := (δ / (2 * ‖w‖)) • w
  have hv_norm : ‖v‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (δ / (2 * ‖w‖)) * ‖w‖ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have hvK : v ∈ K := interior_subset (hball (by simpa [mem_ball_zero_iff] using hv_norm))
  have hnvK : -v ∈ K := interior_subset (hball (by simpa [mem_ball_zero_iff] using hv_norm))
  have hv0 : v = 0 := hK.eq_zero_of_neg_mem hvK hnvK
  have hc : (δ / (2 * ‖w‖)) ≠ 0 := by positivity
  exact hw0 ((smul_eq_zero.mp hv0).resolve_left hc)

/-- If `u ∈ interior K` in a real normed space, then for every `x : E` there exists `t > 0`
such that `u - t • x ∈ K`. -/
theorem exists_pos_smul_sub_mem_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {u : E} (hu : u ∈ interior K) (x : E) :
    ∃ t : ℝ, 0 < t ∧ u - t • x ∈ K := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  let t : ℝ := r / (2 * (‖x‖ + 1))
  have ht : 0 < t := by positivity
  refine ⟨t, ht, interior_subset (hball ?_)⟩
  rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht]
  have hden : 0 < 2 * (‖x‖ + 1) := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
  nlinarith [norm_nonneg x]

namespace IsSolidCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- Every solid cone is a proper closed convex cone. -/
theorem isProperConvexCone (hK : IsSolidCone K) : IsProperConvexCone K := hK.1

/-- Every solid cone has nonempty interior. -/
theorem nonempty_interior (hK : IsSolidCone K) : (interior K).Nonempty := hK.2

/-- Every solid cone is total (in fact generating: `K - K = Set.univ`). -/
theorem isTotalCone (hK : IsSolidCone K) : IsTotalCone K := by
  refine ⟨hK.1, ?_⟩
  obtain ⟨u, hu⟩ := hK.2
  have huniv : {z : E | ∃ x ∈ K, ∃ y ∈ K, z = x - y} = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ ?_
    obtain ⟨t, ht, hmem⟩ := exists_pos_smul_sub_mem_of_mem_interior hu (-z)
    rw [smul_neg, sub_neg_eq_add] at hmem
    refine ⟨t⁻¹ • (u + t • z), hK.1.smul_mem (inv_nonneg.mpr ht.le) hmem,
      t⁻¹ • u, hK.1.smul_mem (inv_nonneg.mpr ht.le) (interior_subset hu), ?_⟩
    rw [smul_add, inv_smul_smul₀ ht.ne', add_sub_cancel_left]
  rw [huniv]
  exact dense_univ

/-- Adding an element of `K` to an interior point of `K` remains in `interior K`. -/
theorem add_mem_interior (hK : IsSolidCone K) {x u : E} (hx : x ∈ K) (hu : u ∈ interior K) :
    x + u ∈ interior K := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r, hr, fun y hy ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hy
  have hy' : y - x ∈ ball u r := by
    rw [mem_ball, dist_eq_norm, show y - x - u = y - (x + u) by abel]
    exact hy
  have hmem : y - x ∈ K := interior_subset (hball hy')
  simpa [add_sub_cancel] using hK.1.add_mem hx hmem

/-- Positive scalar multiples of interior points of `K` lie in `interior K`. -/
theorem smul_mem_interior (hK : IsSolidCone K) {c : ℝ} (hc : 0 < c) {u : E}
    (hu : u ∈ interior K) : c • u ∈ interior K := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨c * r, mul_pos hc hr, fun y hy ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hy
  have hy' : c⁻¹ • y ∈ ball u r := by
    rw [mem_ball, dist_eq_norm, show c⁻¹ • y - u = c⁻¹ • (y - c • u) by
      rw [smul_sub, inv_smul_smul₀ hc.ne'], norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc), inv_mul_lt_iff₀ hc]
    exact hy
  have hmem : c⁻¹ • y ∈ K := interior_subset (hball hy')
  simpa [smul_inv_smul₀ hc.ne'] using hK.1.smul_mem hc.le hmem

end IsSolidCone

/-- The dual cone of a subset `K ⊆ E`: all continuous linear functionals nonnegative on `K`. -/
def dualCone {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) :
    Set (StrongDual ℝ E) :=
  {φ : StrongDual ℝ E | ∀ x ∈ K, 0 ≤ φ x}

/-- Definitional unfolding of `dualCone K`. -/
theorem dualCone_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) :
    dualCone K = {φ : StrongDual ℝ E | ∀ x ∈ K, 0 ≤ φ x} := rfl

@[simp, grind =]
theorem mem_dualCone_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {φ : StrongDual ℝ E} : φ ∈ dualCone K ↔ ∀ x ∈ K, 0 ≤ φ x := Iff.rfl

section DualConeAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dual cone of any subset `K ⊆ E` is norm-closed in `StrongDual ℝ E`. -/
theorem isClosed_dualCone (K : Set E) : IsClosed (dualCone K) := by
  have heq : dualCone K = ⋂ x ∈ K, {φ : StrongDual ℝ E | 0 ≤ φ x} := by
    ext φ; simp [mem_dualCone_iff]
  rw [heq]
  exact isClosed_biInter fun x _ ↦
    isClosed_le continuous_const (ContinuousLinearMap.apply ℝ ℝ x).continuous

/-- The dual cone of any subset `K ⊆ E` is convex over `ℝ`. -/
theorem convex_dualCone (K : Set E) : Convex ℝ (dualCone K) := by
  intro φ hφ ψ hψ a b ha hb _ x hx
  simp only [add_apply, smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hφ x hx)) (mul_nonneg hb (hψ x hx))

/-- The zero functional belongs to `dualCone K`. -/
theorem zero_mem_dualCone (K : Set E) : (0 : StrongDual ℝ E) ∈ dualCone K :=
  fun _ _ ↦ le_rfl

/-- Nonnegative scalar multiplication preserves `dualCone K`. -/
theorem smul_mem_dualCone {K : Set E} {c : ℝ} (hc : 0 ≤ c) {φ : StrongDual ℝ E}
    (hφ : φ ∈ dualCone K) : c • φ ∈ dualCone K :=
  fun x hx ↦ mul_nonneg hc (hφ x hx)

/-- Addition preserves `dualCone K`. -/
theorem add_mem_dualCone {K : Set E} {φ ψ : StrongDual ℝ E} (hφ : φ ∈ dualCone K)
    (hψ : ψ ∈ dualCone K) : φ + ψ ∈ dualCone K :=
  fun x hx ↦ add_nonneg (hφ x hx) (hψ x hx)

/-- If `K` is a total cone, then `dualCone K` is a proper closed convex cone in `StrongDual ℝ E`. -/
theorem IsTotalCone.isProperConvexCone_dualCone {K : Set E} (hK : IsTotalCone K) :
    IsProperConvexCone (dualCone K) := by
  refine ⟨isClosed_dualCone K, convex_dualCone K, zero_mem_dualCone K,
    fun _ hc _ hφ ↦ smul_mem_dualCone hc hφ, fun φ hφ hnφ ↦ ?_⟩
  have hvanish : ∀ x ∈ K, φ x = 0 := fun x hx ↦
    le_antisymm (neg_nonneg.mp (hnφ x hx)) (hφ x hx)
  have hsub : ∀ z ∈ {z : E | ∃ x ∈ K, ∃ y ∈ K, z = x - y}, φ z = 0 := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    rw [map_sub, hvanish x hx, hvanish y hy, sub_self]
  ext z
  have hclosed : IsClosed {w : E | φ w = 0} := isClosed_eq φ.continuous continuous_const
  have huniv : {w : E | φ w = 0} = Set.univ :=
    Set.eq_univ_of_subset (closure_minimal hsub hclosed) hK.dense_sub.closure_eq
  have hz : z ∈ {w : E | φ w = 0} := huniv.symm ▸ Set.mem_univ z
  exact hz

/-- **Dual cone separation**: if `K` is a proper closed convex cone and `x ∉ K`, then there exists
`φ ∈ dualCone K` with `φ x < 0`. -/
theorem IsProperConvexCone.exists_dualCone_apply_neg {K : Set E} (hK : IsProperConvexCone K)
    {x : E} (hx : x ∉ K) : ∃ φ ∈ dualCone K, φ x < 0 := by
  obtain ⟨φ, u, hfx, hKgt⟩ := geometric_hahn_banach_point_closed hK.convex hK.isClosed hx
  have hu_neg : u < 0 := by simpa using hKgt 0 hK.zero_mem
  refine ⟨φ, fun y hy ↦ ?_, hfx.trans hu_neg⟩
  by_contra hlt
  push Not at hlt
  have hneg : 0 < -φ y := neg_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt ((-u) / (-φ y))
  have ht_pos : 0 < ((n : ℝ) + 1) := by positivity
  have hmem := hKgt (((n : ℝ) + 1) • y) (hK.smul_mem ht_pos.le hy)
  rw [map_smul, smul_eq_mul] at hmem
  have h1 : (-u) < (n : ℝ) * (-φ y) := (div_lt_iff₀ hneg).mp hn
  nlinarith

/-- For any nonzero element `x` of a proper closed convex cone `K`, there exists `φ ∈ dualCone K`
with `0 < φ x`. -/
theorem IsProperConvexCone.exists_dualCone_apply_pos {K : Set E} (hK : IsProperConvexCone K)
    {x : E} (hx : x ∈ K) (hx0 : x ≠ 0) : ∃ φ ∈ dualCone K, 0 < φ x := by
  have hnx : -x ∉ K := fun hmem ↦ hx0 (hK.eq_zero_of_neg_mem hx hmem)
  obtain ⟨φ, hφ, hneg⟩ := hK.exists_dualCone_apply_neg hnx
  rw [map_neg] at hneg
  exact ⟨φ, hφ, neg_lt_zero.mp hneg⟩

/-- Every nonzero functional in the dual cone of a set `K` is strictly positive on `interior K`. -/
theorem dualCone_apply_pos_of_mem_interior {K : Set E}
    {u : E} (hu : u ∈ interior K) {φ : StrongDual ℝ E} (hφ : φ ∈ dualCone K) (hφ0 : φ ≠ 0) :
    0 < φ u := by
  have hex : ∃ w : E, 0 < φ w := by
    by_contra h
    push Not at h
    apply hφ0
    ext w
    simp only [zero_apply]
    have h1 := h w
    have h2 := h (-w)
    rw [map_neg] at h2
    linarith
  obtain ⟨w, hw⟩ := hex
  obtain ⟨t, ht, hmem⟩ := exists_pos_smul_sub_mem_of_mem_interior hu w
  have h0 : 0 ≤ φ (u - t • w) := hφ _ hmem
  rw [map_sub, map_smul, smul_eq_mul] at h0
  nlinarith

/-- If `T` maps `K` into `K`, then its dual adjoint `precomp ℝ T` maps `dualCone K` into
`dualCone K`. -/
theorem mapsTo_precomp_dualCone {K : Set E} {T : E →L[ℝ] E} (hpos : MapsTo T K K) :
    MapsTo (ContinuousLinearMap.precomp ℝ T : StrongDual ℝ E →L[ℝ] StrongDual ℝ E)
      (dualCone K) (dualCone K) :=
  fun _ hφ x hx ↦ hφ (T x) (hpos hx)

end DualConeAPI

/-- A bounded linear operator `T : E →L[ℝ] E` is *strongly positive* with respect to a cone `K`
if it maps every nonzero vector in `K` into `interior K`. -/
def IsStronglyPositiveOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E)
    (T : E →L[ℝ] E) : Prop :=
  ∀ x ∈ K, x ≠ 0 → T x ∈ interior K

/-- Definitional unfolding of `IsStronglyPositiveOp K T`. -/
theorem isStronglyPositiveOp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E)
    (T : E →L[ℝ] E) :
    IsStronglyPositiveOp K T = (∀ x ∈ K, x ≠ 0 → T x ∈ interior K) := rfl

@[simp, grind =]
theorem isStronglyPositiveOp_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {T : E →L[ℝ] E} :
    IsStronglyPositiveOp K T ↔ ∀ x ∈ K, x ≠ 0 → T x ∈ interior K := Iff.rfl

/-- Every strongly positive operator with respect to a cone containing `0` preserves the cone. -/
theorem IsStronglyPositiveOp.mapsTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {T : E →L[ℝ] E} (hsp : IsStronglyPositiveOp K T) (h0 : (0 : E) ∈ K) :
    MapsTo T K K := by
  intro x hx
  by_cases hx0 : x = 0
  · simpa [hx0] using h0
  · exact interior_subset (hsp x hx hx0)

/-- The nonnegative cone `{f : C(X, ℝ) | ∀ x, 0 ≤ f x}` on a compact topological space `X` is a
solid cone, with the constant function `1` in its interior. -/
theorem nonnegCone_continuousMap_isSolidCone (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    IsSolidCone {f : C(X, ℝ) | ∀ x, 0 ≤ f x} := by
  refine ⟨⟨?_, ?_, fun _ ↦ le_rfl, fun _ hc _ hf x ↦ mul_nonneg hc (hf x),
    fun f hf hnf ↦ ?_⟩, ⟨1, ?_⟩⟩
  · have heq : {f : C(X, ℝ) | ∀ x, 0 ≤ f x} = ⋂ x : X, {f : C(X, ℝ) | 0 ≤ f x} := by
      ext f; simp
    rw [heq]
    refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ ?_).continuous
    simpa [dist_eq_norm] using (f - g).norm_coe_le_norm x
  · intro f hf g hg a b ha hb _ x
    exact add_nonneg (mul_nonneg ha (hf x)) (mul_nonneg hb (hg x))
  · ext x
    exact le_antisymm (neg_nonneg.mp (hnf x)) (hf x)
  · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1, zero_lt_one, fun g hg x ↦ ?_⟩
    rw [mem_ball, dist_eq_norm] at hg
    have hle : |g x - 1| ≤ ‖g - 1‖ := by
      simpa [Real.norm_eq_abs] using (g - 1).norm_coe_le_norm x
    have hsub : |g x - 1| < 1 := hle.trans_lt hg
    linarith [(abs_lt.mp hsub).1]

/-- Non-tautology witness on the nontrivial space `ℝ`: `{0}` is a proper closed convex cone that
is not total. -/
theorem not_isTotalCone_singleton_zero : ¬ IsTotalCone ({(0 : ℝ)} : Set ℝ) := by
  intro h
  have hsub : {z : ℝ | ∃ x ∈ ({(0 : ℝ)} : Set ℝ), ∃ y ∈ ({(0 : ℝ)} : Set ℝ), z = x - y} =
      {(0 : ℝ)} := by
    ext z
    simp
  have hcl : closure ({(0 : ℝ)} : Set ℝ) = Set.univ := by
    simpa [hsub] using h.dense_sub.closure_eq
  rw [isClosed_singleton.closure_eq] at hcl
  have h1 : (1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := hcl.symm ▸ Set.mem_univ 1
  exact one_ne_zero h1

/-- Non-tautology witness on the nontrivial space `ℝ`: `{0}` is a proper closed convex cone that
is not solid. -/
theorem not_isSolidCone_singleton_zero : ¬ IsSolidCone ({(0 : ℝ)} : Set ℝ) :=
  fun h ↦ not_isTotalCone_singleton_zero h.isTotalCone

end ConeGeometry

end
