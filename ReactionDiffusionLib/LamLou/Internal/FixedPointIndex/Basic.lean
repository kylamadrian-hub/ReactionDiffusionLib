/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Dynamics.FixedPoints.ANRIndex

/-!
# The fixed point index of Lam–Lou, Appendix A, on convex sets

Lam–Lou, Appendix A.2, define the fixed point index `i(f, U, K)` of an admissible triple: `K` is
a retract of a Banach space `X`, `U` is open relative to `K`, and `f : Ū → K` is a compact,
continuous mapping with `f(x) ≠ x` on the relative boundary `∂_K(U)` (Definition A.2.3). The
index has the normalization, additivity, homotopy invariance, permanence and excision properties
(Theorem A.2.4), and it is given by the formula
`i(f, U, K) = deg(I − f ∘ r, r⁻¹(U), 0)` for a retraction `r : X → K` (formula (A.1)).

This file reads the book's index on a convex set `K` of a real normed space `X` as the fixed
point index of PaperLib on metrizable absolute neighbourhood retracts,
`Dynamics.anrFixedPointIndex`, applied to the self-map of the subtype `↥K` induced by `f` and to
the open subset `↑⁻¹' U` of `↥K`. A convex subset of a normed space is such a retract
(`TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_of_convex`; no closedness is
needed). The agreement with formula (A.1) for a closed convex `K` and a retraction `r` is
`index_eq_leraySchauderIndex`.

Readings used here (all for the convex sets of the applications in Appendices B, D and E):
* `U` open relative to `K` means `U = K ∩ V` for an open `V ⊆ X` (`IsRelOpen`);
* the relative closure of `U` is `K ∩ closure U`, and its relative boundary is
  `K ∩ closure U \ U`; this set is contained in `∂V ∩ K` for every `V` as above, so the
  boundary condition used here is implied by the printed one;
* "compact mapping" means that the image of the relative closure lies in a compact subset of `K`;
* homotopy invariance is stated for homotopies whose joint image `h([0, 1] × Ū)` lies in a
  compact subset of `K` (`AdmissibleHomotopy`), the standard form. The printed clause asks for
  compactness of each map `h(τ, ·)` separately; every homotopy used later in the book (proofs of
  Theorem B.4.1, Lemma D.1.3 and Lemma E.1.5) is affine between two compact maps, and such
  homotopies satisfy the joint condition (`admissibleHomotopy_affine`).

## Main declarations

* `ReactionDiffusionLib.LamLou.FixedPointIndex.index`: the index `i(f, U, K)`.
* `ReactionDiffusionLib.LamLou.FixedPointIndex.Admissible`,
  `ReactionDiffusionLib.LamLou.FixedPointIndex.AdmissibleHomotopy`.
* Properties: `index_const_of_mem` (normalization), `index_additivity`, `index_eq_sum`
  (additivity), `index_homotopy`, `index_eq_of_affine` (homotopy invariance), `index_excision`,
  `index_diff` (excision), `index_eq_zero_of_no_fixedPoint`,
  `exists_fixedPoint_of_index_ne_zero` (solution property, Corollary A.2.5),
  `index_self_eq_one` (index `1` of a compact self-map of a convex set),
  `index_eq_one_of_affine_const`, `index_eq_zero_of_affine_const`,
  `index_eq_leraySchauderIndex` (formula (A.1)).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix A.
* H. Amann, *Fixed point equations and nonlinear eigenvalue problems in ordered Banach spaces*,
  SIAM Rev. 18 (1976), Section 11.
* A. Granas and J. Dugundji, *Fixed Point Theory*, Springer 2003, Chapter IV.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou.FixedPointIndex

open Set Topology Dynamics TopologicalSpace

variable {X : Type*}

/-! ### The induced self-map of `↥K` and the index -/

/-- The self-map of the subtype `↥K` induced by `f : X → X`: the value `f z` when it lies in `K`
(the case of interest), and `z` otherwise. -/
noncomputable def restrictMap (K : Set X) (f : X → X) : K → K := by
  classical
  exact fun z ↦ if h : f z ∈ K then ⟨f z, h⟩ else z

theorem restrictMap_of_mem {K : Set X} {f : X → X} {z : K} (h : f z ∈ K) :
    restrictMap K f z = ⟨f z, h⟩ := by
  simp [restrictMap, h]

theorem coe_restrictMap_of_mem {K : Set X} {f : X → X} {z : K} (h : f z ∈ K) :
    (restrictMap K f z : X) = f z := by
  rw [restrictMap_of_mem h]

theorem restrictMap_eq_self_iff {K : Set X} {f : X → X} {z : K} (h : f z ∈ K) :
    restrictMap K f z = z ↔ f z = z := by
  rw [restrictMap_of_mem h, Subtype.ext_iff]

variable [NormedAddCommGroup X]

/-- The fixed point index `i(f, U, K)` of Lam–Lou, Theorem A.2.4, on a convex set `K`: the
PaperLib index `Dynamics.anrFixedPointIndex` of the self-map of `↥K` induced by `f`, over the
subset `↑⁻¹' U` of `↥K`. Its values are meaningful for admissible triples (`Admissible`); the
argument order follows the book. -/
noncomputable def index (f : X → X) (U K : Set X) : ℤ :=
  anrFixedPointIndex (restrictMap K f) ((↑) ⁻¹' U : Set K)

/-! ### Relatively open sets and admissible triples -/

/-- `U` is open relative to `K` (Lam–Lou, Definition A.2.3): `U = K ∩ V` for an open `V ⊆ X`. -/
def IsRelOpen (U K : Set X) : Prop :=
  ∃ V : Set X, IsOpen V ∧ U = K ∩ V

theorem IsRelOpen.subset {U K : Set X} (hU : IsRelOpen U K) : U ⊆ K := by
  obtain ⟨V, -, rfl⟩ := hU
  exact inter_subset_left

theorem IsRelOpen.isOpen_preimage {U K : Set X} (hU : IsRelOpen U K) :
    IsOpen ((↑) ⁻¹' U : Set K) := by
  obtain ⟨V, hV, rfl⟩ := hU
  have h : ((↑) ⁻¹' (K ∩ V) : Set K) = (↑) ⁻¹' V := by ext z; simp
  rw [h]
  exact hV.preimage continuous_subtype_val

theorem isRelOpen_inter {K V : Set X} (hV : IsOpen V) : IsRelOpen (K ∩ V) K := ⟨V, hV, rfl⟩

theorem isRelOpen_self (K : Set X) : IsRelOpen K K := ⟨univ, isOpen_univ, by simp⟩

theorem IsRelOpen.inter {U₁ U₂ K : Set X} (h₁ : IsRelOpen U₁ K) (h₂ : IsRelOpen U₂ K) :
    IsRelOpen (U₁ ∩ U₂) K := by
  obtain ⟨V₁, hV₁, rfl⟩ := h₁
  obtain ⟨V₂, hV₂, rfl⟩ := h₂
  exact ⟨V₁ ∩ V₂, hV₁.inter hV₂, by ext; simp [and_assoc, and_left_comm]⟩

/-- Admissible homotopy (Lam–Lou, Theorem A.2.4, homotopy invariance, read in the jointly compact
form; see the module docstring): `U` is open relative to `K`, `(τ, x) ↦ h τ x` is continuous on
`[0, 1] × Ū`, where `Ū = K ∩ closure U` is the relative closure, the joint image of
`[0, 1] × Ū` lies in a compact subset of `K`, and `h τ x ≠ x` on `[0, 1] × ∂_K(U)`. -/
structure AdmissibleHomotopy (h : ℝ → X → X) (U K : Set X) : Prop where
  isRelOpen : IsRelOpen U K
  continuousOn : ContinuousOn (fun p : ℝ × X ↦ h p.1 p.2) (Icc 0 1 ×ˢ (K ∩ closure U))
  relCompact : ∃ L : Set X, IsCompact L ∧ L ⊆ K ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    MapsTo (h t) (K ∩ closure U) L
  ne_of_mem_relBoundary : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K ∩ closure U, x ∉ U → h t x ≠ x

/-- Admissible triple `(f, U, K)` (Lam–Lou, Definition A.2.3, for a convex `K`): `U` is open
relative to `K`, `f` is continuous on the relative closure `Ū = K ∩ closure U`, `f(Ū)` lies in a
compact subset of `K`, and `f x ≠ x` on the relative boundary `∂_K(U) = Ū \ U`. -/
structure Admissible (f : X → X) (U K : Set X) : Prop where
  isRelOpen : IsRelOpen U K
  continuousOn : ContinuousOn f (K ∩ closure U)
  relCompact : ∃ L : Set X, IsCompact L ∧ L ⊆ K ∧ MapsTo f (K ∩ closure U) L
  ne_of_mem_relBoundary : ∀ x ∈ K ∩ closure U, x ∉ U → f x ≠ x

theorem subset_relClosure {U K : Set X} (hU : IsRelOpen U K) : U ⊆ K ∩ closure U :=
  subset_inter hU.subset subset_closure

theorem Admissible.mapsTo {f : X → X} {U K : Set X} (hf : Admissible f U K) :
    MapsTo f (K ∩ closure U) K := by
  obtain ⟨L, -, hLK, hfL⟩ := hf.relCompact
  exact hfL.mono_right hLK

theorem Admissible.mapsTo_of_mem {f : X → X} {U K : Set X} (hf : Admissible f U K) {x : X}
    (hx : x ∈ U) : f x ∈ K :=
  hf.mapsTo (subset_relClosure hf.isRelOpen hx)

theorem AdmissibleHomotopy.mapsTo {h : ℝ → X → X} {U K : Set X} (hh : AdmissibleHomotopy h U K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : MapsTo (h t) (K ∩ closure U) K := by
  obtain ⟨L, -, hLK, hL⟩ := hh.relCompact
  exact (hL t ht).mono_right hLK

/-- Each map `h t`, `t ∈ [0, 1]`, of an admissible homotopy is admissible. -/
theorem AdmissibleHomotopy.admissible {h : ℝ → X → X} {U K : Set X}
    (hh : AdmissibleHomotopy h U K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Admissible (h t) U K := by
  obtain ⟨L, hL, hLK, hhL⟩ := hh.relCompact
  refine ⟨hh.isRelOpen, ?_, ⟨L, hL, hLK, hhL t ht⟩, hh.ne_of_mem_relBoundary t ht⟩
  exact hh.continuousOn.comp (Continuous.prodMk_right t).continuousOn fun x hx ↦ ⟨ht, hx⟩

/-- The constant homotopy of an admissible map is admissible. -/
theorem Admissible.admissibleHomotopy_const {f : X → X} {U K : Set X} (hf : Admissible f U K) :
    AdmissibleHomotopy (fun _ ↦ f) U K := by
  obtain ⟨L, hL, hLK, hfL⟩ := hf.relCompact
  refine ⟨hf.isRelOpen, ?_, ⟨L, hL, hLK, fun _ _ ↦ hfL⟩,
    fun _ _ x hx hxU ↦ hf.ne_of_mem_relBoundary x hx hxU⟩
  exact hf.continuousOn.comp continuous_snd.continuousOn fun p hp ↦ hp.2

/-- An admissible homotopy on `(U, K)` induces a compact-admissible homotopy of PaperLib on the
subtype `↥K`. -/
theorem AdmissibleHomotopy.isCompactAdmissibleMapHomotopyOn {h : ℝ → X → X} {U K : Set X}
    (hh : AdmissibleHomotopy h U K) :
    IsCompactAdmissibleMapHomotopyOn (fun t ↦ restrictMap K (h t)) ((↑) ⁻¹' U : Set K) := by
  obtain ⟨L, hL, hLK, hhL⟩ := hh.relCompact
  have hU := hh.isRelOpen
  -- the compact set `L` seen in `↥K`
  have hL' : IsCompact ((↑) ⁻¹' L : Set K) := by
    rw [IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.mpr hLK]
    exact hL
  -- the values of the homotopy on `[0, 1] × Ū`
  have hval : ∀ p : ℝ × K, ∀ (ht : p.1 ∈ Icc (0 : ℝ) 1) (hx : (p.2 : X) ∈ closure U),
      restrictMap K (h p.1) p.2 = ⟨h p.1 p.2, hLK (hhL p.1 ht ⟨p.2.2, hx⟩)⟩ :=
    fun _ _ _ ↦ restrictMap_of_mem _
  have hcont : ContinuousOn (fun p : ℝ × K ↦ h p.1 p.2)
      (Icc 0 1 ×ˢ ((↑) ⁻¹' closure U : Set K)) :=
    hh.continuousOn.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
      ).continuousOn fun p hp ↦ ⟨hp.1, p.2.2, hp.2⟩
  refine ⟨hU.isOpen_preimage, ?_, ?_, ?_⟩
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    refine (hcont.mono (prod_mono_right (preimage_mono subset_closure))).congr fun p hp ↦ ?_
    simp only [Function.comp_apply]
    rw [hval p hp.1 (subset_closure hp.2)]
  · refine hL'.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ hL'.isClosed)
    rintro _ ⟨p, hp, rfl⟩
    simp only [mem_preimage]
    rw [hval p hp.1 (subset_closure hp.2)]
    exact hhL p.1 hp.1 ⟨p.2.2, subset_closure hp.2⟩
  · let P : Set (ℝ × K) := (Icc 0 1 ×ˢ ((↑) ⁻¹' closure U : Set K)) ∩
      (fun p : ℝ × K ↦ (h p.1 p.2, (p.2 : X))) ⁻¹' diagonal X
    have hPc : IsClosed P :=
      (hcont.prodMk (continuous_subtype_val.comp continuous_snd).continuousOn
        ).preimage_isClosed_of_isClosed
        (isClosed_Icc.prod (isClosed_closure.preimage continuous_subtype_val)) isClosed_diagonal
    have hPsub : P ⊆ Icc 0 1 ×ˢ ((↑) ⁻¹' L : Set K) := fun p hp ↦ by
      refine ⟨hp.1.1, ?_⟩
      have hfix : h p.1 p.2 = p.2 := hp.2
      simp only [mem_preimage]
      rw [← hfix]
      exact hhL p.1 hp.1.1 ⟨p.2.2, hp.1.2⟩
    have hP : IsCompact P := (isCompact_Icc.prod hL').of_isClosed_subset hPc hPsub
    have hEq : {z ∈ ((↑) ⁻¹' U : Set K) | ∃ t ∈ Icc (0 : ℝ) 1, restrictMap K (h t) z = z} =
        Prod.snd '' P := by
      ext z
      constructor
      · rintro ⟨hzU, t, ht, hfix⟩
        refine ⟨(t, z), ⟨⟨ht, subset_closure hzU⟩, ?_⟩, rfl⟩
        rw [hval (t, z) ht (subset_closure hzU)] at hfix
        exact congrArg Subtype.val hfix
      · rintro ⟨⟨t, z⟩, ⟨⟨ht, hzc⟩, hfix⟩, rfl⟩
        have hfix' : h t z = z := hfix
        have hzU : (z : X) ∈ U := by
          by_contra hzU
          exact hh.ne_of_mem_relBoundary t ht z ⟨z.2, hzc⟩ hzU hfix'
        exact ⟨hzU, t, ht, by rw [hval (t, z) ht hzc]; exact Subtype.ext hfix'⟩
    rw [hEq]
    exact hP.image continuous_snd

/-- An admissible triple induces a compact-admissible pair of PaperLib on the subtype `↥K`. -/
theorem Admissible.isCompactAdmissibleMapOn {f : X → X} {U K : Set X} (hf : Admissible f U K) :
    IsCompactAdmissibleMapOn (restrictMap K f) ((↑) ⁻¹' U : Set K) :=
  hf.admissibleHomotopy_const.isCompactAdmissibleMapHomotopyOn.at_mem
    ⟨le_rfl, zero_le_one⟩

/-- A continuous map of `K` into a compact subset of `K` is admissible on every relatively open
`U` without fixed points on `∂_K(U)`. -/
theorem Admissible.of_selfMap {f : X → X} {U K : Set X} (hU : IsRelOpen U K)
    (hfc : ContinuousOn f K) {L : Set X} (hL : IsCompact L) (hLK : L ⊆ K) (hfL : MapsTo f K L)
    (hb : ∀ x ∈ K ∩ closure U, x ∉ U → f x ≠ x) : Admissible f U K :=
  ⟨hU, hfc.mono inter_subset_left, ⟨L, hL, hLK, hfL.mono_left inter_subset_left⟩, hb⟩

/-! ### Properties of the index -/

/-- The index depends only on the values of `f` on `U`. -/
theorem index_congr {f g : X → X} {U K : Set X} (h : EqOn f g U) :
    index f U K = index g U K :=
  anrFixedPointIndex_congr_eqOn fun z hz ↦ by
    by_cases hm : f z ∈ K
    · rw [restrictMap_of_mem hm, restrictMap_of_mem (h hz ▸ hm)]
      exact Subtype.ext (h hz)
    · have hm' : g z ∉ K := h hz ▸ hm
      simp [restrictMap, hm, hm']

/-- Lam–Lou, Corollary A.2.5(1): `i(f, ∅, K) = 0`. -/
@[simp]
theorem index_empty (f : X → X) (K : Set X) : index f ∅ K = 0 := by
  simp [index]

/-- Lam–Lou, Corollary A.2.5(2), contrapositive: if `f` maps `U` into `K` and has no fixed point
in `U`, the index vanishes. -/
theorem index_eq_zero_of_no_fixedPoint {f : X → X} {U K : Set X} (hf : MapsTo f U K)
    (hno : ∀ x ∈ U, f x ≠ x) : index f U K = 0 :=
  anrFixedPointIndex_eq_zero_of_no_fixedPoint fun z hz hfix ↦
    hno z hz ((restrictMap_eq_self_iff (hf hz)).mp hfix)

/-- Lam–Lou, Corollary A.2.5(2): if `i(f, U, K) ≠ 0`, then `f` has a fixed point in `U`. -/
theorem exists_fixedPoint_of_index_ne_zero {f : X → X} {U K : Set X} (hf : MapsTo f U K)
    (hne : index f U K ≠ 0) : ∃ x ∈ U, f x = x := by
  by_contra hno
  push Not at hno
  exact hne (index_eq_zero_of_no_fixedPoint hf hno)

/-- A constant map with value in `K \ U` has index `0`. -/
theorem index_const_of_notMem {U K : Set X} {c : X} (hcK : c ∈ K) (hc : c ∉ U) :
    index (fun _ ↦ c) U K = 0 :=
  index_eq_zero_of_no_fixedPoint (fun _ _ ↦ hcK) fun _ hx hcx ↦ hc (hcx ▸ hx)

variable [NormedSpace ℝ X]

/-- A convex subset of a real normed space is a metrizable absolute neighbourhood retract. -/
theorem anr_of_convex {K : Set X} (hK : Convex ℝ K) :
    IsAbsoluteNeighborhoodRetractForMetrizable K :=
  isAbsoluteNeighborhoodRetractForMetrizable_of_convex hK

/-- Normalization (Lam–Lou, Theorem A.2.4): a constant map with value in `U` has index `1`. -/
theorem index_const_of_mem {U K : Set X} (hK : Convex ℝ K) (hU : IsRelOpen U K) {c : X}
    (hc : c ∈ U) : index (fun _ ↦ c) U K = 1 := by
  have h : restrictMap K (fun _ ↦ c) = fun _ ↦ ⟨c, hU.subset hc⟩ :=
    funext fun _ ↦ restrictMap_of_mem _
  rw [index, h]
  exact anrFixedPointIndex_const_of_mem (anr_of_convex hK) hU.isOpen_preimage hc

/-- Excision (Lam–Lou, Theorem A.2.4), in the form of PaperLib: if `V ⊆ U` is open relative to
`K` and contains every fixed point of `f` in `U`, then `i(f, U, K) = i(f, V, K)`. -/
theorem index_excision {f : X → X} {U V K : Set X} (hK : Convex ℝ K) (hf : Admissible f U K)
    (hV : IsRelOpen V K) (hVU : V ⊆ U) (hfix : ∀ x ∈ U, f x = x → x ∈ V) :
    index f U K = index f V K :=
  anrFixedPointIndex_excision (anr_of_convex hK) hf.isCompactAdmissibleMapOn
    hV.isOpen_preimage (preimage_mono hVU) fun z hz ↦
      hfix z hz.1 ((restrictMap_eq_self_iff (hf.mapsTo_of_mem hz.1)).mp hz.2)

/-- Excision (Lam–Lou, Theorem A.2.4), printed form: if `A` is closed and `f` has no fixed point
in `A ∩ U`, then `i(f, U, K) = i(f, U \ A, K)`. (A set closed relative to `K` is `K ∩ A` with `A`
closed, and `U \ (K ∩ A) = U \ A`.) -/
theorem index_diff {f : X → X} {U K A : Set X} (hK : Convex ℝ K) (hf : Admissible f U K)
    (hA : IsClosed A) (hfix : ∀ x ∈ U ∩ A, f x ≠ x) :
    index f U K = index f (U \ A) K := by
  refine index_excision hK hf ?_ sdiff_subset fun x hx hfx ↦ ⟨hx, fun hxA ↦ hfix x ⟨hx, hxA⟩ hfx⟩
  obtain ⟨V, hV, rfl⟩ := hf.isRelOpen
  exact ⟨V \ A, hV.sdiff hA, by ext; simp [and_assoc]⟩

/-- Additivity (Lam–Lou, Theorem A.2.4): if `U₁, U₂ ⊆ U` are disjoint, open relative to `K`, and
`f(x) ≠ x` in `U \ (U₁ ∪ U₂)`, then `i(f, U, K) = i(f, U₁, K) + i(f, U₂, K)`. -/
theorem index_additivity {f : X → X} {U U₁ U₂ K : Set X} (hK : Convex ℝ K)
    (hf : Admissible f U K) (hU₁ : IsRelOpen U₁ K) (hU₂ : IsRelOpen U₂ K) (h₁ : U₁ ⊆ U)
    (h₂ : U₂ ⊆ U) (hdisj : Disjoint U₁ U₂) (hfix : ∀ x ∈ U, f x = x → x ∈ U₁ ∪ U₂) :
    index f U K = index f U₁ K + index f U₂ K :=
  anrFixedPointIndex_additivity (anr_of_convex hK) hf.isCompactAdmissibleMapOn
    hU₁.isOpen_preimage hU₂.isOpen_preimage (preimage_mono h₁) (preimage_mono h₂)
    (hdisj.preimage _) fun z hz ↦
      hfix z hz.1 ((restrictMap_eq_self_iff (hf.mapsTo_of_mem hz.1)).mp hz.2)

open Function in
/-- Additivity over a finite family of pairwise disjoint relatively open subsets of `U` that
contain all fixed points of `f` in `U`. -/
theorem index_eq_sum {ι : Type*} (s : Finset ι) {f : X → X} {U K : Set X} {V : ι → Set X}
    (hK : Convex ℝ K) (hf : Admissible f U K) (hV : ∀ i ∈ s, IsRelOpen (V i) K)
    (hVU : ∀ i ∈ s, V i ⊆ U) (hdisj : (s : Set ι).Pairwise (Disjoint on V))
    (hfix : ∀ x ∈ U, f x = x → ∃ i ∈ s, x ∈ V i) :
    index f U K = ∑ i ∈ s, index f (V i) K := by
  refine anrFixedPointIndex_eq_sum s (anr_of_convex hK) hf.isCompactAdmissibleMapOn
    (fun i hi ↦ (hV i hi).isOpen_preimage) (fun i hi ↦ preimage_mono (hVU i hi))
    (fun i hi j hj hij ↦ (hdisj hi hj hij).preimage _) fun z hz ↦ ?_
  obtain ⟨i, hi, hzi⟩ :=
    hfix z hz.1 ((restrictMap_eq_self_iff (hf.mapsTo_of_mem hz.1)).mp hz.2)
  exact mem_biUnion hi hzi

/-- Homotopy invariance (Lam–Lou, Theorem A.2.4), jointly compact form: for an admissible
homotopy `h`, `i(h(0, ·), U, K) = i(h(1, ·), U, K)`. -/
theorem index_homotopy {h : ℝ → X → X} {U K : Set X} (hK : Convex ℝ K)
    (hh : AdmissibleHomotopy h U K) : index (h 0) U K = index (h 1) U K :=
  anrFixedPointIndex_homotopy (anr_of_convex hK) hh.isCompactAdmissibleMapHomotopyOn

/-- The affine homotopy `τ f + (1 − τ) g` between two admissible maps on a convex `K` is
admissible, provided it has no fixed points on `[0, 1] × ∂_K(U)`. -/
theorem admissibleHomotopy_affine {f g : X → X} {U K : Set X} (hK : Convex ℝ K)
    (hf : Admissible f U K) (hg : Admissible g U K)
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ K ∩ closure U, x ∉ U → τ • f x + (1 - τ) • g x ≠ x) :
    AdmissibleHomotopy (fun τ x ↦ τ • f x + (1 - τ) • g x) U K := by
  obtain ⟨Lf, hLf, hLfK, hfL⟩ := hf.relCompact
  obtain ⟨Lg, hLg, hLgK, hgL⟩ := hg.relCompact
  let φ : ℝ × X × X → X := fun q ↦ q.1 • q.2.1 + (1 - q.1) • q.2.2
  have hφ : Continuous φ :=
    (continuous_fst.smul (continuous_fst.comp continuous_snd)).add
      ((continuous_const.sub continuous_fst).smul (continuous_snd.comp continuous_snd))
  refine ⟨hf.isRelOpen, ?_, ⟨φ '' (Icc 0 1 ×ˢ (Lf ×ˢ Lg)),
    (isCompact_Icc.prod (hLf.prod hLg)).image hφ, ?_, fun τ hτ x hx ↦
      ⟨(τ, f x, g x), ⟨hτ, hfL hx, hgL hx⟩, rfl⟩⟩, hb⟩
  · have hfc : ContinuousOn (fun p : ℝ × X ↦ f p.2) (Icc 0 1 ×ˢ (K ∩ closure U)) :=
      hf.continuousOn.comp continuousOn_snd fun p hp ↦ hp.2
    have hgc : ContinuousOn (fun p : ℝ × X ↦ g p.2) (Icc 0 1 ×ˢ (K ∩ closure U)) :=
      hg.continuousOn.comp continuousOn_snd fun p hp ↦ hp.2
    have h1 : ContinuousOn (fun p : ℝ × X ↦ (1 : ℝ) - p.1) (Icc 0 1 ×ˢ (K ∩ closure U)) :=
      continuousOn_const.sub continuousOn_fst
    exact (continuousOn_fst.smul hfc).add (h1.smul hgc)
  · rintro _ ⟨⟨τ, a, b⟩, ⟨hτ, ha, hb⟩, rfl⟩
    exact hK (hLfK ha) (hLgK hb) hτ.1 (sub_nonneg.mpr hτ.2) (add_sub_cancel _ _)

/-- Homotopy invariance along the affine homotopy `τ f + (1 − τ) g`:
`i(f, U, K) = i(g, U, K)`. -/
theorem index_eq_of_affine {f g : X → X} {U K : Set X} (hK : Convex ℝ K)
    (hf : Admissible f U K) (hg : Admissible g U K)
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ K ∩ closure U, x ∉ U → τ • f x + (1 - τ) • g x ≠ x) :
    index f U K = index g U K := by
  have h := index_homotopy hK (admissibleHomotopy_affine hK hf hg hb)
  have h0 : index (fun x ↦ (0 : ℝ) • f x + ((1 : ℝ) - 0) • g x) U K = index g U K :=
    index_congr fun _ _ ↦ by simp
  have h1 : index (fun x ↦ (1 : ℝ) • f x + ((1 : ℝ) - 1) • g x) U K = index f U K :=
    index_congr fun _ _ ↦ by simp
  rw [← h0, ← h1]
  exact h.symm

omit [NormedSpace ℝ X] in
/-- The constant map with value `c ∈ U` is admissible. -/
theorem admissible_const {U K : Set X} (hU : IsRelOpen U K) {c : X} (hc : c ∈ U) :
    Admissible (fun _ ↦ c) U K :=
  ⟨hU, continuousOn_const, ⟨{c}, isCompact_singleton, singleton_subset_iff.mpr (hU.subset hc),
    fun _ _ ↦ rfl⟩, fun _ _ hxU hcx ↦ hxU (hcx ▸ hc)⟩

omit [NormedSpace ℝ X] in
/-- The constant map with value `c ∈ K` is admissible as soon as `c` is not on `∂_K(U)`. -/
theorem admissible_const_of_mem {U K : Set X} (hU : IsRelOpen U K) {c : X} (hcK : c ∈ K)
    (hc : c ∈ closure U → c ∈ U) : Admissible (fun _ ↦ c) U K :=
  ⟨hU, continuousOn_const, ⟨{c}, isCompact_singleton, singleton_subset_iff.mpr hcK,
    fun _ _ ↦ rfl⟩, fun x hx hxU hcx ↦ by
      have hcx' : c = x := hcx
      subst hcx'
      exact hxU (hc hx.2)⟩

/-- The pattern of the proofs of Theorem B.4.1 (Step 2) and Lemma D.1.3 (Step 2): if `c ∈ U`
and `τ f(x) + (1 − τ) c ≠ x` on `[0, 1] × ∂_K(U)`, then `i(f, U, K) = 1`. -/
theorem index_eq_one_of_affine_const {f : X → X} {U K : Set X} (hK : Convex ℝ K)
    (hf : Admissible f U K) {c : X} (hc : c ∈ U)
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ K ∩ closure U, x ∉ U → τ • f x + (1 - τ) • c ≠ x) :
    index f U K = 1 := by
  rw [index_eq_of_affine hK hf (admissible_const hf.isRelOpen hc) hb,
    index_const_of_mem hK hf.isRelOpen hc]

/-- The pattern of the proofs of Theorem B.4.1 (Step 1) and Lemma E.1.5: if `c ∈ K \ U` and
`τ f(x) + (1 − τ) c ≠ x` on `[0, 1] × ∂_K(U)`, then `i(f, U, K) = 0`. -/
theorem index_eq_zero_of_affine_const {f : X → X} {U K : Set X} (hK : Convex ℝ K)
    (hf : Admissible f U K) {c : X} (hcK : c ∈ K) (hc : c ∉ U)
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ K ∩ closure U, x ∉ U → τ • f x + (1 - τ) • c ≠ x) :
    index f U K = 0 := by
  have hcb : c ∈ closure U → c ∈ U := fun h ↦ by
    by_contra hcU
    have := hb 0 ⟨le_rfl, zero_le_one⟩ c ⟨hcK, h⟩ hcU
    simp at this
  rw [index_eq_of_affine hK hf (admissible_const_of_mem hf.isRelOpen hcK hcb) hb,
    index_const_of_notMem hcK hc]

/-- A continuous map of a nonempty convex set `K` into a compact subset of `K` has index
`i(f, K, K) = 1` (used in the proof of Lemma D.1.3, Step 2). -/
theorem index_self_eq_one {f : X → X} {K : Set X} (hK : Convex ℝ K) (hne : K.Nonempty)
    (hfc : ContinuousOn f K) {L : Set X} (hL : IsCompact L) (hLK : L ⊆ K) (hfL : MapsTo f K L) :
    index f K K = 1 := by
  obtain ⟨c, hc⟩ := hne
  have hf : Admissible f K K :=
    Admissible.of_selfMap (isRelOpen_self K) hfc hL hLK hfL fun x hx hxK ↦ (hxK hx.1).elim
  exact index_eq_one_of_affine_const hK hf hc fun _ _ x hx hxK ↦ (hxK hx.1).elim

/-- Formula (A.1) of Lam–Lou: for a closed convex `K` and a retraction `r : X → K`,
`i(f, U, K) = deg(I − f ∘ r, r⁻¹(U), 0)`, the Leray–Schauder index of PaperLib. -/
theorem index_eq_leraySchauderIndex {f : X → X} {U K : Set X} (hK : Convex ℝ K)
    (hKc : IsClosed K) {r : X → X} (hr : Continuous r) (hrK : ∀ x, r x ∈ K)
    (hrid : ∀ x ∈ K, r x = x) (hf : Admissible f U K) :
    index f U K = leraySchauderIndex (f ∘ r) (r ⁻¹' U) := by
  let r' : X → K := fun x ↦ ⟨r x, hrK x⟩
  have h := anrFixedPointIndex_eq_leraySchauderIndex_of_continuousOn (anr_of_convex hK)
    isOpen_univ hKc.isClosedEmbedding_subtypeVal (subset_univ _)
    (r := r') (hr.subtype_mk _).continuousOn (fun a ↦ Subtype.ext (hrid a a.2))
    hf.isCompactAdmissibleMapOn
  have hdom : univ ∩ r' ⁻¹' ((↑) ⁻¹' U : Set K) = r ⁻¹' U := by ext; simp [r']
  rw [index, h, hdom]
  exact leraySchauderIndex_congr_eqOn fun x hx ↦
    coe_restrictMap_of_mem (z := r' x) (hf.mapsTo_of_mem hx)

/-! ### Non-vacuity witnesses -/

/-- The map `x ↦ x / 2` of `[0, 1]` has index `1` on `[0, 1]`. -/
theorem index_half_Icc : index (fun x : ℝ ↦ x / 2) (Icc 0 1) (Icc 0 1) = 1 :=
  index_self_eq_one (convex_Icc 0 1) (nonempty_Icc.mpr zero_le_one)
    (continuous_id.div_const 2).continuousOn isCompact_Icc subset_rfl
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The constant map `1` has index `0` on the relatively open set `[0, 1/2)` of `[0, 1]`. -/
theorem index_const_one_Ico :
    index (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1 ∩ Iio (1 / 2)) (Icc 0 1) = 0 :=
  index_const_of_notMem ⟨zero_le_one, le_rfl⟩ fun h ↦ absurd h.2 (by norm_num)

end ReactionDiffusionLib.LamLou.FixedPointIndex
