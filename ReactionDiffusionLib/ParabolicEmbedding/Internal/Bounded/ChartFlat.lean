/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.ChartBounds
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# One boundary chart: cut-off and flattening (internal)

A boundary chart of an open set `Ω ⊆ ℝⁿ` (`BdryChart Ω k`) is a pair of mutually inverse `C²`
maps `Φ : U → V`, `Ψ : V → U` between open sets with `x ∈ Ω ↔ 0 < (Φ x)_k` on `U`, as in the
definition of a `C²` domain (`EllipticPDE.IsC2Domain`). For a smooth cut-off `φ` with compact
support in `U`, a function `u ∈ W^{2,1}_p(Ω × ℝ)` is cut off, flattened by `(y, t) ↦ (Ψ y, t)`
and extended by zero to the half-space `{y_k > 0}` (`BdryChart.flat`). The result has the weak
derivatives of the class on the half-space (`BdryChart.isWeak_flat`) and its `L^q` norms are
bounded by those of `u` with a constant depending only on the chart and on `φ`
(`BdryChart.exists_fnorm_flat_le`).

## References

* See also L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.
* See also R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.Bounded

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ContDiff

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### Generic facts -/

/-- A finite family of functions continuous on a compact set is uniformly bounded there. -/
theorem exists_bound_of_isCompact {ι : Type*} [Finite ι] {S : Set 𝔼} (hS : IsCompact S)
    {a : ι → 𝔼 → ℝ} (ha : ∀ i, ContinuousOn (a i) S) :
    ∃ M : ℝ≥0, ∀ i, ∀ x ∈ S, |a i x| ≤ M := by
  have := Fintype.ofFinite ι
  have h := fun i => hS.exists_bound_of_continuousOn (ha i)
  choose B hB using h
  refine ⟨∑ i, Real.toNNReal (B i), fun i x hx => ?_⟩
  refine (Real.norm_eq_abs _ ▸ hB i x hx).trans ?_
  refine (Real.le_coe_toNNReal (B i)).trans ?_
  exact_mod_cast Finset.single_le_sum (f := fun i => Real.toNNReal (B i)) (fun _ _ => zero_le)
    (Finset.mem_univ i)

/-- The derivative of a map with a left inverse on open sets is invertible. -/
theorem det_fderiv_ne_zero_of_leftInvOn {A B : Set 𝔼} (hA : IsOpen A) (hB : IsOpen B)
    {F G : 𝔼 → 𝔼} (hF : DifferentiableOn ℝ F A) (hG : DifferentiableOn ℝ G B)
    (hmaps : MapsTo F A B) (hinv : LeftInvOn G F A) {x : 𝔼} (hx : x ∈ A) :
    (fderiv ℝ F x).det ≠ 0 := by
  have hFx := ((hF x hx).differentiableAt (hA.mem_nhds hx)).hasFDerivAt
  have hGx := ((hG _ (hmaps hx)).differentiableAt (hB.mem_nhds (hmaps hx))).hasFDerivAt
  have hid : HasFDerivAt (G ∘ F) (ContinuousLinearMap.id ℝ 𝔼) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hA.mem_nhds hx) fun y hy => hinv hy)
  have huniq := (hGx.comp x hFx).unique hid
  intro h0
  have hdet := congrArg (fun L : 𝔼 →L[ℝ] 𝔼 => LinearMap.det (L : 𝔼 →ₗ[ℝ] 𝔼)) huniq
  have hc : LinearMap.det (((fderiv ℝ G (F x)).comp (fderiv ℝ F x) : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼) =
      LinearMap.det (fderiv ℝ G (F x) : 𝔼 →ₗ[ℝ] 𝔼) * LinearMap.det (fderiv ℝ F x : 𝔼 →ₗ[ℝ] 𝔼) := by
    exact LinearMap.det_comp _ _
  have h1 : LinearMap.det ((ContinuousLinearMap.id ℝ 𝔼 : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼) = 1 := by
    rw [ContinuousLinearMap.coe_id, LinearMap.det_id]
  simp only at hdet
  rw [hc, h1, show LinearMap.det (fderiv ℝ F x : 𝔼 →ₗ[ℝ] 𝔼) = 0 from h0, mul_zero] at hdet
  exact zero_ne_one hdet

theorem sd_eq_zero_of_notMem_tsupport {ψ : 𝔼 → ℝ} {x : 𝔼} (hx : x ∉ tsupport ψ) (i : Fin n) :
    sd ψ i x = 0 := by
  simp [sd, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]

theorem sd_sd_eq_zero_of_notMem_tsupport {ψ : 𝔼 → ℝ} {x : 𝔼} (hx : x ∉ tsupport ψ)
    (i j : Fin n) : sd (sd ψ i) j x = 0 := by
  have hev : sd ψ i =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hx) fun y hy =>
      sd_eq_zero_of_notMem_tsupport hy i
  simp [sd, hev.fderiv_eq]

/-- Bounds for a compactly supported `C²` cut-off and its first two derivatives. -/
theorem exists_bound_cutoff {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    ∃ M : ℝ≥0, (∀ x, |ψ x| ≤ M) ∧ (∀ i x, |sd ψ i x| ≤ M) ∧
      ∀ i j x, |sd (sd ψ i) j x| ≤ M := by
  have hsd : ∀ i, ContDiff ℝ 1 (sd ψ i) := fun i =>
    (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  obtain ⟨M, hM⟩ := exists_bound_of_isCompact (ι := Unit ⊕ Fin n ⊕ (Fin n × Fin n)) hψc
    (a := fun s => match s with
      | Sum.inl _ => ψ
      | Sum.inr (Sum.inl i) => sd ψ i
      | Sum.inr (Sum.inr ij) => sd (sd ψ ij.1) ij.2)
    (fun s => match s with
      | Sum.inl _ => hψ.continuous.continuousOn
      | Sum.inr (Sum.inl i) => (hsd i).continuous.continuousOn
      | Sum.inr (Sum.inr ij) =>
        (((hsd ij.1).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn)
  refine ⟨M, fun x => ?_, fun i x => ?_, fun i j x => ?_⟩
  · by_cases hx : x ∈ tsupport ψ
    · exact hM (Sum.inl ()) x hx
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · by_cases hx : x ∈ tsupport ψ
    · exact hM (Sum.inr (Sum.inl i)) x hx
    · simp [sd_eq_zero_of_notMem_tsupport hx]
  · by_cases hx : x ∈ tsupport ψ
    · exact hM (Sum.inr (Sum.inr (i, j))) x hx
    · simp [sd_sd_eq_zero_of_notMem_tsupport hx]

namespace W21Fam

theorem aemeas_of_fnorm_ne_top {q : ℝ≥0∞} {μ : Measure 𝕏} {f : W21Fam n}
    (h : f.fnorm q μ ≠ ⊤) : f.AEMeas μ :=
  ⟨aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top h (eLpNorm_u_le_fnorm q μ f)),
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top h (eLpNorm_ut_le_fnorm q μ f)),
    fun i => aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_top_of_le_ne_top h (eLpNorm_ux_le_fnorm q μ f i)),
    fun i j => aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_top_of_le_ne_top h (eLpNorm_uxx_le_fnorm q μ f i j))⟩

theorem AEMeas.mono {μ ν : Measure 𝕏} {f : W21Fam n} (h : f.AEMeas μ) (hνμ : ν ≤ μ) :
    f.AEMeas ν :=
  ⟨h.1.mono_measure hνμ, h.2.1.mono_measure hνμ, fun i => (h.2.2.1 i).mono_measure hνμ,
    fun i j => (h.2.2.2 i j).mono_measure hνμ⟩

theorem fnorm_mono_measure {μ ν : Measure 𝕏} (f : W21Fam n) (q : ℝ≥0∞) (hνμ : ν ≤ μ) :
    f.fnorm q ν ≤ f.fnorm q μ := by
  unfold fnorm
  gcongr

theorem AEMeas.smulSpace {μ : Measure 𝕏} {f : W21Fam n} (h : f.AEMeas μ) {ψ : 𝔼 → ℝ}
    (hψ : ContDiff ℝ 2 ψ) : (f.smulSpace ψ).AEMeas μ := by
  obtain ⟨hu, hut, hux, huxx⟩ := h
  have hsd : ∀ i, ContDiff ℝ 1 (sd ψ i) := fun i =>
    (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have m0 : AEStronglyMeasurable (fun z : 𝕏 => ψ z.1) μ :=
    (hψ.continuous.comp continuous_fst).aestronglyMeasurable
  have m1 : ∀ i, AEStronglyMeasurable (fun z : 𝕏 => sd ψ i z.1) μ := fun i =>
    ((hsd i).continuous.comp continuous_fst).aestronglyMeasurable
  have m2 : ∀ i j, AEStronglyMeasurable (fun z : 𝕏 => sd (sd ψ i) j z.1) μ := fun i j =>
    ((((hsd i).continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      continuous_fst).aestronglyMeasurable
  exact ⟨m0.smul hu, m0.smul hut, fun i => (m0.smul (hux i)).add ((m1 i).smul hu),
    fun i j => ((m0.smul (huxx i j)).add ((m1 j).smul (hux i))).add
      (((m1 i).smul (hux j)).add ((m2 i j).smul hu))⟩

end W21Fam

/-! ### Charts -/

/-- A `C²` boundary chart of `Ω`, flattening onto `{y_k > 0}`. -/
structure BdryChart (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : Fin n) where
  /-- the neighbourhood in `ℝⁿ` -/
  U : Set (EuclideanSpace ℝ (Fin n))
  /-- the flattened neighbourhood -/
  V : Set (EuclideanSpace ℝ (Fin n))
  /-- the flattening map -/
  Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- its inverse -/
  Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  isOpen_U : IsOpen U
  isOpen_V : IsOpen V
  mapsTo_Φ : MapsTo Φ U V
  mapsTo_Ψ : MapsTo Ψ V U
  left_inv : LeftInvOn Ψ Φ U
  right_inv : RightInvOn Ψ Φ V
  contDiffOn_Φ : ContDiffOn ℝ 2 Φ U
  contDiffOn_Ψ : ContDiffOn ℝ 2 Ψ V
  mem_iff : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x k

namespace BdryChart

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : Fin n} (C : BdryChart Ω k)

theorem injOn_Φ : InjOn C.Φ C.U := C.left_inv.injOn

theorem injOn_Ψ : InjOn C.Ψ C.V := LeftInvOn.injOn C.right_inv

theorem det_Φ_ne_zero {x : 𝔼} (hx : x ∈ C.U) : (fderiv ℝ C.Φ x).det ≠ 0 :=
  det_fderiv_ne_zero_of_leftInvOn C.isOpen_U C.isOpen_V
    (C.contDiffOn_Φ.differentiableOn (by norm_num))
    (C.contDiffOn_Ψ.differentiableOn (by norm_num)) C.mapsTo_Φ C.left_inv hx

theorem det_Ψ_ne_zero {y : 𝔼} (hy : y ∈ C.V) : (fderiv ℝ C.Ψ y).det ≠ 0 :=
  det_fderiv_ne_zero_of_leftInvOn C.isOpen_V C.isOpen_U
    (C.contDiffOn_Ψ.differentiableOn (by norm_num))
    (C.contDiffOn_Φ.differentiableOn (by norm_num)) C.mapsTo_Ψ C.right_inv hy

/-- The upper part `V ∩ {y_k > 0}` of the flattened neighbourhood. -/
def posPart : Set 𝔼 := C.V ∩ {y | 0 < y k}

theorem isOpen_posPart : IsOpen C.posPart :=
  C.isOpen_V.inter (isOpen_lt continuous_const (EuclideanSpace.proj k).continuous)

theorem mapsTo_Ψ_posPart : MapsTo C.Ψ C.posPart Ω := fun y hy => by
  have hU := C.mapsTo_Ψ hy.1
  rw [C.mem_iff _ hU, C.right_inv hy.1]
  exact hy.2

/-- The flattened support `Φ (tsupport φ) ∩ {y_k > 0}`. -/
def flatSupp (φ : 𝔼 → ℝ) : Set 𝔼 := C.Φ '' tsupport φ ∩ C.posPart

/-- Cut off by `φ`, flatten by `Ψ`, extend by zero. -/
def flat (φ : 𝔼 → ℝ) (f : W21Fam n) : W21Fam n :=
  ((f.smulSpace φ).comp C.Ψ).indicator (C.flatSupp φ ×ˢ (univ : Set ℝ))

variable {C}

theorem isCompact_image_tsupport {φ : 𝔼 → ℝ} (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ C.U) : IsCompact (C.Φ '' tsupport φ) :=
  hφc.isCompact.image_of_continuousOn (C.contDiffOn_Φ.continuousOn.mono hφU)

theorem measurableSet_flatSupp {φ : 𝔼 → ℝ} (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ C.U) : MeasurableSet (C.flatSupp φ) :=
  (isCompact_image_tsupport hφc hφU).isClosed.measurableSet.inter
    C.isOpen_posPart.measurableSet

theorem flatSupp_subset_posPart (φ : 𝔼 → ℝ) : C.flatSupp φ ⊆ C.posPart := inter_subset_right

theorem image_flatSupp_subset (φ : 𝔼 → ℝ) : C.Ψ '' C.flatSupp φ ⊆ Ω :=
  image_subset_iff.2 fun _ hy => C.mapsTo_Ψ_posPart hy.2

/-- Off the image of the support, the cut-off flattened family vanishes. -/
theorem smulSpace_comp_eq_zero {φ : 𝔼 → ℝ} (f : W21Fam n) {z : 𝕏}
    (hV : z.1 ∈ C.V) (hz : z.1 ∉ C.Φ '' tsupport φ) :
    ((f.smulSpace φ).comp C.Ψ).u z = 0 ∧ ((f.smulSpace φ).comp C.Ψ).ut z = 0 ∧
      (∀ i, ((f.smulSpace φ).comp C.Ψ).ux i z = 0) ∧
      ∀ i j, ((f.smulSpace φ).comp C.Ψ).uxx i j z = 0 := by
  have hx : C.Ψ z.1 ∉ tsupport φ := fun hm => hz ⟨_, hm, C.right_inv hV⟩
  have h0 : φ (C.Ψ z.1) = 0 := image_eq_zero_of_notMem_tsupport hx
  have h1 : ∀ i, sd φ i (C.Ψ z.1) = 0 := sd_eq_zero_of_notMem_tsupport hx
  have h2 : ∀ i j, sd (sd φ i) j (C.Ψ z.1) = 0 := sd_sd_eq_zero_of_notMem_tsupport hx
  simp [W21Fam.comp, W21Fam.smulSpace, spaceMap, h0, h1, h2]

/-- **The flattened family has the weak derivatives on the half-space.** -/
theorem isWeak_flat (hΩ : IsOpen Ω) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ C.U) {f : W21Fam n}
    (hf : f.IsWeak ⟨Ω ×ˢ (univ : Set ℝ), hΩ.prod isOpen_univ⟩) :
    (C.flat φ f).IsWeak ⟨spaceHalf k, isOpen_spaceHalf k⟩ := by
  have hg := hf.smulSpace hΩ (fun z hz => hz.1) hφ.contDiffOn
  have hh0 := hg.comp C.isOpen_posPart hΩ (C.contDiffOn_Ψ.mono inter_subset_left)
    (C.injOn_Ψ.mono inter_subset_left) (fun y hy => C.det_Ψ_ne_zero hy.1) C.mapsTo_Ψ_posPart
  set K := C.Φ '' tsupport φ
  have hKc : IsClosed K := (isCompact_image_tsupport hφc hφU).isClosed
  set O₁ : Opens 𝕏 := ⟨C.posPart ×ˢ (univ : Set ℝ), C.isOpen_posPart.prod isOpen_univ⟩
  set O₂ : Opens 𝕏 := ⟨spaceHalf k ∩ Kᶜ ×ˢ (univ : Set ℝ),
    (isOpen_spaceHalf k).inter (hKc.isOpen_compl.prod isOpen_univ)⟩
  have hzero : ∀ z, z.1 ∈ C.posPart → z.1 ∉ K →
      ((f.smulSpace φ).comp C.Ψ).u z = 0 ∧ ((f.smulSpace φ).comp C.Ψ).ut z = 0 ∧
      (∀ i, ((f.smulSpace φ).comp C.Ψ).ux i z = 0) ∧
      ∀ i j, ((f.smulSpace φ).comp C.Ψ).uxx i j z = 0 := fun z hz hzK =>
    smulSpace_comp_eq_zero f hz.1 hzK
  -- on `O₁` the family is the flattened one
  have h1 : (C.flat φ f).IsWeak O₁ := by
    have heq : ∀ (a : 𝕏 → ℂ), (∀ z, z.1 ∈ C.posPart → z.1 ∉ K → a z = 0) →
        ∀ z ∈ (O₁ : Set 𝕏), a z = (C.flatSupp φ ×ˢ (univ : Set ℝ)).indicator a z :=
      fun a ha z hz => by
        by_cases hK : z.1 ∈ K
        · rw [indicator_of_mem (show z ∈ C.flatSupp φ ×ˢ (univ : Set ℝ) from
            ⟨⟨hK, hz.1⟩, trivial⟩)]
        · rw [indicator_of_notMem (fun hm : z ∈ C.flatSupp φ ×ˢ (univ : Set ℝ) => hK hm.1.1),
            ha z hz.1 hK]
    exact hh0.congr (heq _ fun z hz hK => (hzero z hz hK).1)
      (heq _ fun z hz hK => (hzero z hz hK).2.1)
      (fun i => heq _ fun z hz hK => (hzero z hz hK).2.2.1 i)
      (fun i j => heq _ fun z hz hK => (hzero z hz hK).2.2.2 i j)
  -- on `O₂` it vanishes
  have h2 : (C.flat φ f).IsWeak O₂ := by
    have hz : ∀ (a : 𝕏 → ℂ), ∀ z ∈ (O₂ : Set 𝕏),
        (C.flatSupp φ ×ˢ (univ : Set ℝ)).indicator a z = 0 := fun a z hz =>
      indicator_of_notMem (fun hm : z ∈ C.flatSupp φ ×ˢ (univ : Set ℝ) => hz.2.1 hm.1.1) a
    exact W21Fam.isWeak_of_eq_zero (hz _) (hz _) (fun i => hz _) (fun i j => hz _)
  have hO : (⟨spaceHalf k, isOpen_spaceHalf k⟩ : Opens 𝕏) = O₁ ⊔ O₂ := by
    ext z
    simp only [Opens.mem_mk, Opens.mem_sup, SetLike.mem_coe, O₁, O₂, Opens.mem_mk, mem_prod,
      mem_inter_iff, mem_compl_iff, mem_univ, and_true]
    constructor
    · intro hz
      by_cases hK : z.1 ∈ K
      · obtain ⟨x, hx, hxz⟩ := hK
        refine Or.inl ⟨hxz ▸ C.mapsTo_Φ (hφU hx), ?_⟩
        have : 0 < sL k z := hz
        simpa [sL_apply] using this
      · exact Or.inr ⟨hz, hK⟩
    · rintro (hz | hz)
      · change 0 < sL k z
        simpa [sL_apply] using hz.2
      · exact hz.1
  rw [hO]
  exact h1.sup h2

/-- **`L^q` bound for the flattened family**, with a constant depending only on the chart, on
`φ` and on `q`. -/
theorem exists_fnorm_flat_le {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ C.U) :
    ∃ K : ℝ≥0∞ → ℝ≥0∞, (∀ q, K q ≠ ⊤) ∧ ∀ q, 1 ≤ q → ∀ f : W21Fam n,
      f.AEMeas (volume.restrict (Ω ×ˢ (univ : Set ℝ))) →
      (C.flat φ f).fnorm q (volume.restrict (spaceHalf k)) ≤
        K q * f.fnorm q (volume.restrict (Ω ×ˢ (univ : Set ℝ))) := by
  obtain ⟨Mφ, h0, h1, h2⟩ := exists_bound_cutoff hφ hφc
  set Kc := C.Φ '' tsupport φ
  have hKc : IsCompact Kc := isCompact_image_tsupport hφc hφU
  have hKcV : Kc ⊆ C.V := image_subset_iff.2 fun x hx => C.mapsTo_Φ (hφU hx)
  have hjac : ∀ a i, ContDiffOn ℝ 1 (jac C.Ψ a i) C.V := fun a i =>
    contDiffOn_sd C.isOpen_V (contDiffOn_component C.contDiffOn_Ψ i) a
  obtain ⟨MΨ, hMΨ⟩ := exists_bound_of_isCompact
    (ι := (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n)) hKc
    (a := fun s => match s with
      | Sum.inl ai => jac C.Ψ ai.1 ai.2
      | Sum.inr ail => sd (jac C.Ψ ail.1 ail.2.1) ail.2.2)
    (fun s => match s with
      | Sum.inl ai => (hjac ai.1 ai.2).continuousOn.mono hKcV
      | Sum.inr ail => ((((hjac ail.1 ail.2.1).continuousOn_fderiv_of_isOpen C.isOpen_V
          le_rfl).clm_apply continuousOn_const)).mono hKcV)
  obtain ⟨c, -, hc, hcK, -⟩ := exists_det_bounds_of_isCompact C.isOpen_V
    (C.contDiffOn_Ψ.of_le (by norm_num)) hKc hKcV fun y hy => C.det_Ψ_ne_zero (hKcV hy)
  set KΨ : ℝ≥0∞ := 1 + n * MΨ + n * (n * (MΨ * MΨ) + MΨ)
  refine ⟨fun q => W21Fam.ncomp n * (KΨ * ((ENNReal.ofReal c)⁻¹ ^ (1 / q).toReal *
    (W21Fam.ncomp n * (4 * Mφ)))), fun q => ?_, fun q hq f hf => ?_⟩
  · have := W21Fam.ncomp_ne_top n
    have hc' : (ENNReal.ofReal c)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne'
    have hr : (ENNReal.ofReal c)⁻¹ ^ (1 / q).toReal ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc'
    have hK : KΨ ≠ ⊤ := by simp only [KΨ]; finiteness
    exact ENNReal.mul_ne_top this (ENNReal.mul_ne_top hK (ENNReal.mul_ne_top hr
      (ENNReal.mul_ne_top this (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top))))
  set S := C.flatSupp φ
  have hS : MeasurableSet S := measurableSet_flatSupp hφc hφU
  have hSK : S ⊆ Kc := inter_subset_left
  have hSh : S ×ˢ (univ : Set ℝ) ⊆ spaceHalf k := fun z hz => by
    change 0 < sL k z
    simpa [sL_apply] using hz.1.2.2
  have hg := (hf.smulSpace hφ).mono (Measure.restrict_mono
    (prod_mono (image_flatSupp_subset (C := C) φ) le_rfl) le_rfl)
  have hcomp := W21Fam.fnorm_comp_le C.isOpen_posPart hS (flatSupp_subset_posPart (C := C) φ)
    (C.contDiffOn_Ψ.mono inter_subset_left) (C.injOn_Ψ.mono inter_subset_left) hc
    (fun x hx => hcK x (hSK hx)) (M := MΨ) (fun x hx a i => hMΨ (Sum.inl (a, i)) x (hSK hx))
    (fun x hx a i l => hMΨ (Sum.inr (a, i, l)) x (hSK hx)) hq hg
  have hsm := W21Fam.fnorm_smulSpace_le hq hf hφ h0 h1 h2
  calc (C.flat φ f).fnorm q (volume.restrict (spaceHalf k))
      = ((f.smulSpace φ).comp C.Ψ).fnorm q
          ((volume.restrict (spaceHalf k)).restrict (S ×ˢ (univ : Set ℝ))) :=
        W21Fam.fnorm_indicator (hS.prod MeasurableSet.univ) q _
    _ ≤ ((f.smulSpace φ).comp C.Ψ).fnorm q (volume.restrict (S ×ˢ (univ : Set ℝ))) := by
        refine W21Fam.fnorm_mono_measure _ q ?_
        rw [Measure.restrict_restrict (hS.prod MeasurableSet.univ)]
        exact Measure.restrict_mono inter_subset_left le_rfl
    _ ≤ W21Fam.ncomp n * (KΨ * ((ENNReal.ofReal c)⁻¹ ^ (1 / q).toReal *
          (f.smulSpace φ).fnorm q (volume.restrict ((C.Ψ '' S) ×ˢ (univ : Set ℝ))))) := hcomp
    _ ≤ W21Fam.ncomp n * (KΨ * ((ENNReal.ofReal c)⁻¹ ^ (1 / q).toReal *
          (W21Fam.ncomp n * (4 * (Mφ * f.fnorm q (volume.restrict (Ω ×ˢ (univ : Set ℝ)))))))) := by
        gcongr
        exact (W21Fam.fnorm_mono_measure _ q (Measure.restrict_mono
          (prod_mono (image_flatSupp_subset (C := C) φ) le_rfl) le_rfl)).trans hsm
    _ = _ := by ring

end BdryChart

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end

end
