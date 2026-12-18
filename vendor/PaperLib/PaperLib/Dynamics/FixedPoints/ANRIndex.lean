module

public import PaperLib.Dynamics.FixedPoints.LeraySchauderIndex
public import PaperLib.Topology.InfiniteDimensionalManifolds.NeighborhoodRetract

import Mathlib.Analysis.Convex.Contractible

/-!
# Granas–Leray–Schauder Local Fixed-Point Index on Metrizable ANRs

Compact and local-compact admissibility for locally defined maps and homotopies on arbitrary
topological spaces, the presentation-independent Granas–Leray–Schauder local fixed-point index
`Dynamics.anrFixedPointIndex` on metrizable ANRs ($\mathrm{ANR}(\mathfrak{M})$), its full axiomatic
suite (normalization, additivity, homotopy invariance, existence, excision, exact Granas
single-factor compact commutativity without extra composition-compactness hypotheses, and
local-inverse / homeomorphism conjugation), agreement with `Dynamics.leraySchauderIndex` on normed
spaces and open normed subsets, retraction invariance across metrizable ANRs, and global index-$1$
normalization on compact contractible ANRs and nonempty compact convex metrizable subsets.

## Main declarations

- `Dynamics.IsCompactAdmissibleMapOn`, `Dynamics.IsLocallyCompactAdmissibleMapOn`,
  `Dynamics.IsCompactAdmissibleMapHomotopyOn`,
  `Dynamics.isCompactAdmissibleMapOn_iff_isCompactAdmissibleOn`
- `Dynamics.anrFixedPointIndex`, `Dynamics.anrFixedPointIndex_eq_leraySchauderIndex`,
  `Dynamics.anrFixedPointIndex_eq_leraySchauderIndex_of_continuousOn`,
  `Dynamics.anrFixedPointIndex_eq_leraySchauderIndex_of_normedSpace`,
  `Dynamics.anrFixedPointIndex_open_normed`
- `Dynamics.anrFixedPointIndex_const_of_mem`, `Dynamics.anrFixedPointIndex_const_of_notMem`,
  `Dynamics.anrFixedPointIndex_empty`, `Dynamics.anrFixedPointIndex_congr_eqOn`,
  `Dynamics.anrFixedPointIndex_additivity`, `Dynamics.anrFixedPointIndex_eq_sum`,
  `Dynamics.anrFixedPointIndex_homotopy`,
  `Dynamics.exists_fixedPoint_of_anrFixedPointIndex_ne_zero`,
  `Dynamics.anrFixedPointIndex_eq_zero_of_no_fixedPoint`, `Dynamics.anrFixedPointIndex_excision`,
  `Dynamics.anrFixedPointIndex_excision_of_locallyCompact`,
  `Dynamics.anrFixedPointIndex_comp_eq`, `Dynamics.anrFixedPointIndex_comp_eq_of_closure_subset`,
  `Dynamics.anrFixedPointIndex_comp_eq_of_left_compact`,
  `Dynamics.anrFixedPointIndex_conj_of_local_inv`,
  `Dynamics.anrFixedPointIndex_conj_of_continuous_inv`,
  `Dynamics.anrFixedPointIndex_conj_homeomorph`
- `Dynamics.anrFixedPointIndex_retract_eq`,
  `Dynamics.anrFixedPointIndex_univ_eq_one_of_contractible`,
  `Dynamics.anrFixedPointIndex_univ_eq_one_of_convex`
-/

@[expose] public section

namespace Dynamics

open Function Set Filter Topology Metric TopologicalSpace

universe u v

/-! ### 1. Compact Admissibility on Arbitrary Topological Spaces -/

section CompactAdmissibleMapDefs

variable {A : Type*} [TopologicalSpace A]

/-- Compact admissibility of a locally defined self-map `f : A → A` on an open subset `U ⊆ A`
in an arbitrary topological space: `U` is open, `f` is continuous on `U`, `closure (f '' U)` is
compact in `A`, and `{x ∈ U | f x = x}` is compact in `A`. -/
def IsCompactAdmissibleMapOn (f : A → A) (U : Set A) : Prop :=
  IsOpen U ∧ ContinuousOn f U ∧ IsCompact (closure (f '' U)) ∧ IsCompact {x ∈ U | f x = x}

theorem isCompactAdmissibleMapOn_def (f : A → A) (U : Set A) :
    IsCompactAdmissibleMapOn f U = (IsOpen U ∧ ContinuousOn f U ∧
      IsCompact (closure (f '' U)) ∧ IsCompact {x ∈ U | f x = x}) := rfl

@[simp, grind =]
theorem isCompactAdmissibleMapOn_iff (f : A → A) (U : Set A) :
    IsCompactAdmissibleMapOn f U ↔ IsOpen U ∧ ContinuousOn f U ∧
      IsCompact (closure (f '' U)) ∧ IsCompact {x ∈ U | f x = x} := Iff.rfl

/-- `IsCompactAdmissibleMapOn` depends only on the values of `f` on `U`. -/
theorem IsCompactAdmissibleMapOn.congr_eqOn {f₁ f₂ : A → A} {U : Set A}
    (hf₁ : IsCompactAdmissibleMapOn f₁ U) (h : EqOn f₁ f₂ U) : IsCompactAdmissibleMapOn f₂ U :=
  ⟨hf₁.1, hf₁.2.1.congr fun _ hx ↦ (h hx).symm, (image_congr fun _ hx ↦ (h hx).symm) ▸ hf₁.2.2.1,
    (Set.ext fun _ ↦ ⟨fun ⟨hx, hfx⟩ ↦ ⟨hx, (h hx).trans hfx⟩,
      fun ⟨hx, hfx⟩ ↦ ⟨hx, (h hx).symm.trans hfx⟩⟩ :
      {x ∈ U | f₂ x = x} = {x ∈ U | f₁ x = x}) ▸ hf₁.2.2.2⟩

/-- Every constant map `fun _ ↦ c` on an open subset `U` of a $T_1$ space is compact-admissible. -/
theorem isCompactAdmissibleMapOn_const [T1Space A] {U : Set A} (hU : IsOpen U) (c : A) :
    IsCompactAdmissibleMapOn (fun _ ↦ c) U := by
  refine ⟨hU, continuousOn_const, isCompact_singleton.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ ⟨_, _, h⟩ ↦ h.symm) isClosed_singleton), ?_⟩
  by_cases hc : c ∈ U
  · exact (Set.ext fun x ↦ ⟨fun ⟨_, h⟩ ↦ h.symm, fun (h : x = c) ↦ ⟨h ▸ hc, h.symm⟩⟩ :
      {x ∈ U | c = x} = {c}) ▸ isCompact_singleton
  · exact (eq_empty_iff_forall_notMem.mpr fun _ ⟨hxU, h⟩ ↦ hc (h.symm ▸ hxU) :
      {x ∈ U | c = x} = ∅) ▸ isCompact_empty

/-- Excision preserves `IsCompactAdmissibleMapOn`. -/
theorem IsCompactAdmissibleMapOn.excision {f : A → A} {U V : Set A}
    (hf : IsCompactAdmissibleMapOn f U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hfix : {x ∈ U | f x = x} ⊆ V) : IsCompactAdmissibleMapOn f V :=
  ⟨hV, hf.2.1.mono hVU,
    hf.2.2.1.of_isClosed_subset isClosed_closure (closure_mono (image_mono hVU)),
    (Set.ext fun _ ↦ ⟨fun ⟨hxV, hfx⟩ ↦ ⟨hVU hxV, hfx⟩, fun hx ↦ ⟨hfix hx, hx.2⟩⟩ :
      {x ∈ V | f x = x} = {x ∈ U | f x = x}) ▸ hf.2.2.2⟩

/-- Splitting a compact-admissible map across two disjoint open subsets covering its fixed-point
locus preserves `IsCompactAdmissibleMapOn` on the left component. -/
theorem IsCompactAdmissibleMapOn.of_subset_union_disjoint_left {f : A → A} {U U₁ U₂ : Set A}
    (hf : IsCompactAdmissibleMapOn f U) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hsub₁ : U₁ ⊆ U)
    (hdisj : Disjoint U₁ U₂) (hcov : {x ∈ U | f x = x} ⊆ U₁ ∪ U₂) :
    IsCompactAdmissibleMapOn f U₁ :=
  ⟨hU₁, hf.2.1.mono hsub₁,
    hf.2.2.1.of_isClosed_subset isClosed_closure (closure_mono (image_mono hsub₁)),
    (Set.ext fun _ ↦ ⟨fun ⟨hx₁, hfx⟩ ↦ ⟨⟨hsub₁ hx₁, hfx⟩, fun hx₂ ↦ hdisj.le_bot ⟨hx₁, hx₂⟩⟩,
      fun ⟨hx, hx₂⟩ ↦ ⟨(hcov hx).resolve_right hx₂, hx.2⟩⟩ :
      {x ∈ U₁ | f x = x} = {x ∈ U | f x = x} \ U₂) ▸ hf.2.2.2.diff hU₂⟩

/-- Local-compact admissibility (Granas admissibility) of a locally defined self-map `f : A → A`
on an open subset `U ⊆ A`: `U` is open, `f` is continuous on `U`, `{x ∈ U | f x = x}` is compact in
`A`, and there exists an open neighborhood `W ⊆ U` of `{x ∈ U | f x = x}` such that
`closure (f '' W)` is compact in `A`. Every `IsCompactAdmissibleMapOn` map is locally-compact
admissible (taking `W = U`), and every composition of continuous maps with one compact factor and
compact fixed-point set is locally-compact admissible on regular/metrizable spaces. -/
def IsLocallyCompactAdmissibleMapOn (f : A → A) (U : Set A) : Prop :=
  IsOpen U ∧ ContinuousOn f U ∧ IsCompact {x ∈ U | f x = x} ∧
    ∃ W, IsOpen W ∧ W ⊆ U ∧ {x ∈ U | f x = x} ⊆ W ∧ IsCompact (closure (f '' W))

theorem isLocallyCompactAdmissibleMapOn_def (f : A → A) (U : Set A) :
    IsLocallyCompactAdmissibleMapOn f U = (IsOpen U ∧ ContinuousOn f U ∧
      IsCompact {x ∈ U | f x = x} ∧
      ∃ W, IsOpen W ∧ W ⊆ U ∧ {x ∈ U | f x = x} ⊆ W ∧ IsCompact (closure (f '' W))) := rfl

@[simp, grind =]
theorem isLocallyCompactAdmissibleMapOn_iff (f : A → A) (U : Set A) :
    IsLocallyCompactAdmissibleMapOn f U ↔ IsOpen U ∧ ContinuousOn f U ∧
      IsCompact {x ∈ U | f x = x} ∧
      ∃ W, IsOpen W ∧ W ⊆ U ∧ {x ∈ U | f x = x} ⊆ W ∧ IsCompact (closure (f '' W)) := Iff.rfl

/-- Every globally compact-admissible map on `U` is locally-compact admissible on `U`. -/
theorem IsCompactAdmissibleMapOn.isLocallyCompactAdmissibleMapOn {f : A → A} {U : Set A}
    (hf : IsCompactAdmissibleMapOn f U) : IsLocallyCompactAdmissibleMapOn f U :=
  ⟨hf.1, hf.2.1, hf.2.2.2, U, hf.1, Subset.rfl, fun _ hx ↦ hx.1, hf.2.2.1⟩

/-- `IsLocallyCompactAdmissibleMapOn` depends only on the values of `f` on `U`. -/
theorem IsLocallyCompactAdmissibleMapOn.congr_eqOn {f₁ f₂ : A → A} {U : Set A}
    (hf₁ : IsLocallyCompactAdmissibleMapOn f₁ U) (h : EqOn f₁ f₂ U) :
    IsLocallyCompactAdmissibleMapOn f₂ U := by
  have hfix : {x ∈ U | f₂ x = x} = {x ∈ U | f₁ x = x} :=
    Set.ext fun _ ↦ ⟨fun ⟨hx, hfx⟩ ↦ ⟨hx, (h hx).trans hfx⟩,
      fun ⟨hx, hfx⟩ ↦ ⟨hx, (h hx).symm.trans hfx⟩⟩
  obtain ⟨W, hWo, hWU, hFW, hWcomp⟩ := hf₁.2.2.2
  exact ⟨hf₁.1, hf₁.2.1.congr fun _ hx ↦ (h hx).symm, hfix ▸ hf₁.2.2.1, W, hWo, hWU, hfix ▸ hFW,
    (image_congr fun _ hx ↦ (h (hWU hx)).symm) ▸ hWcomp⟩

/-- Excision preserves `IsLocallyCompactAdmissibleMapOn`. -/
theorem IsLocallyCompactAdmissibleMapOn.excision {f : A → A} {U V : Set A}
    (hf : IsLocallyCompactAdmissibleMapOn f U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hfix : {x ∈ U | f x = x} ⊆ V) : IsLocallyCompactAdmissibleMapOn f V := by
  have hFV : {x ∈ V | f x = x} = {x ∈ U | f x = x} :=
    Set.ext fun _ ↦ ⟨fun ⟨hxV, hfx⟩ ↦ ⟨hVU hxV, hfx⟩, fun hx ↦ ⟨hfix hx, hx.2⟩⟩
  obtain ⟨W, hWo, hWU, hFW, hWcomp⟩ := hf.2.2.2
  exact ⟨hV, hf.2.1.mono hVU, hFV ▸ hf.2.2.1, W ∩ V, hWo.inter hV, inter_subset_right,
    hFV ▸ subset_inter hFW hfix,
    hWcomp.of_isClosed_subset isClosed_closure (closure_mono (image_mono inter_subset_left))⟩

/-- Compact admissibility of a homotopy `H : ℝ → A → A` on an open subset `U ⊆ A`. -/
def IsCompactAdmissibleMapHomotopyOn (H : ℝ → A → A) (U : Set A) : Prop :=
  IsOpen U ∧ ContinuousOn (fun p : ℝ × A ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ U) ∧
    IsCompact (closure ((fun p : ℝ × A ↦ H p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ U))) ∧
    IsCompact {x ∈ U | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x}

theorem isCompactAdmissibleMapHomotopyOn_def (H : ℝ → A → A) (U : Set A) :
    IsCompactAdmissibleMapHomotopyOn H U = (IsOpen U ∧
      ContinuousOn (fun p : ℝ × A ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ U) ∧
      IsCompact (closure ((fun p : ℝ × A ↦ H p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ U))) ∧
      IsCompact {x ∈ U | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x}) := rfl

@[simp, grind =]
theorem isCompactAdmissibleMapHomotopyOn_iff (H : ℝ → A → A) (U : Set A) :
    IsCompactAdmissibleMapHomotopyOn H U ↔ IsOpen U ∧
      ContinuousOn (fun p : ℝ × A ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ U) ∧
      IsCompact (closure ((fun p : ℝ × A ↦ H p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ U))) ∧
      IsCompact {x ∈ U | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x} := Iff.rfl

/-- Every time slice `t ∈ [0, 1]` of a compact-admissible homotopy is compact-admissible. -/
theorem IsCompactAdmissibleMapHomotopyOn.at_mem [T2Space A] {H : ℝ → A → A} {U : Set A}
    (hH : IsCompactAdmissibleMapHomotopyOn H U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsCompactAdmissibleMapOn (H t) U := by
  have hc := hH.2.1.comp (Continuous.prodMk_right t).continuousOn fun _ hx ↦ ⟨ht, hx⟩
  refine ⟨hH.1, hc, hH.2.2.1.of_isClosed_subset isClosed_closure
    (closure_mono fun _ ⟨x, hxU, h⟩ ↦ ⟨(t, x), ⟨ht, hxU⟩, h⟩), ?_⟩
  let F : Set A := {x ∈ U | ∃ s ∈ Icc (0 : ℝ) 1, H s x = x}
  have hEq : {x ∈ U | H t x = x} = F ∩ (fun x ↦ (H t x, x)) ⁻¹' diagonal A := by
    ext x; exact ⟨fun ⟨hxU, hfx⟩ ↦ ⟨⟨hxU, t, ht, hfx⟩, hfx⟩, fun ⟨⟨hxU, _⟩, hfx⟩ ↦ ⟨hxU, hfx⟩⟩
  exact hEq ▸ hH.2.2.2.of_isClosed_subset
    (((hc.mono fun _ (hx : _ ∈ F) ↦ hx.1).prodMk continuousOn_id).preimage_isClosed_of_isClosed
      hH.2.2.2.isClosed isClosed_diagonal) inter_subset_left

/-- On a normed group, `IsCompactAdmissibleMapOn` coincides with `IsCompactAdmissibleOn`. -/
@[grind =]
theorem isCompactAdmissibleMapOn_iff_isCompactAdmissibleOn {E : Type*} [NormedAddCommGroup E]
    (f : E → E) (U : Set E) : IsCompactAdmissibleMapOn f U ↔ IsCompactAdmissibleOn f U := Iff.rfl

/-- On a normed group, `IsCompactAdmissibleMapHomotopyOn` coincides with
`IsCompactAdmissibleHomotopyOn`. -/
@[grind =]
theorem isCompactAdmissibleMapHomotopyOn_iff_isCompactAdmissibleHomotopyOn {E : Type*}
    [NormedAddCommGroup E] (H : ℝ → E → E) (U : Set E) :
    IsCompactAdmissibleMapHomotopyOn H U ↔ IsCompactAdmissibleHomotopyOn H U := Iff.rfl

end CompactAdmissibleMapDefs

/-! ### 2. Lifting to Normed Neighborhood Retracts and Presentation Independence -/

section ANRDefinition

private noncomputable def liftBetween {A B E₁ E₂ : Type*} [TopologicalSpace A] [TopologicalSpace E₁]
    [Zero E₂] {N₁ : Set E₁} (ι₂ : B → E₂) (r₁ : C(N₁, A)) (f : A → B) (e : E₁) : E₂ := by
  classical exact if he : e ∈ N₁ then ι₂ (f (r₁ ⟨e, he⟩)) else 0

private def liftDom {A E : Type*} [TopologicalSpace A] [TopologicalSpace E]
    {N : Set E} (r : C(N, A)) (U : Set A) : Set E :=
  {e : E | ∃ he : e ∈ N, r ⟨e, he⟩ ∈ U}

private lemma liftBetween_of_mem {A B E₁ E₂ : Type*} [TopologicalSpace A] [TopologicalSpace E₁]
    [Zero E₂] {N₁ : Set E₁} (ι₂ : B → E₂) (r₁ : C(N₁, A)) (f : A → B) {e : E₁} (he : e ∈ N₁) :
    liftBetween ι₂ r₁ f e = ι₂ (f (r₁ ⟨e, he⟩)) := by classical simp [liftBetween, he]

private lemma isOpen_liftDom {A E : Type*} [TopologicalSpace A] [TopologicalSpace E]
    {N : Set E} (hN : IsOpen N) (r : C(N, A)) {U : Set A} (hU : IsOpen U) :
    IsOpen (liftDom r U) := by
  have hEq : liftDom r U = Subtype.val '' (r ⁻¹' U) := by
    ext e; exact ⟨fun ⟨he, hru⟩ ↦ ⟨⟨e, he⟩, hru, rfl⟩, fun ⟨⟨_, he⟩, hru, hEq⟩ ↦ hEq ▸ ⟨he, hru⟩⟩
  exact hEq ▸ hN.isOpenMap_subtype_val _ (hU.preimage r.continuous)

private lemma continuousOn_liftBetween {A B E₁ E₂ : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace E₁] [TopologicalSpace E₂] [Zero E₂] {N₁ : Set E₁} {ι₂ : B → E₂}
    (hι₂ : Continuous ι₂) (r₁ : C(N₁, A)) {f : A → B} {U : Set A} (hf : ContinuousOn f U) :
    ContinuousOn (liftBetween ι₂ r₁ f) (liftDom r₁ U) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (hι₂.comp (hf.comp_continuous (r₁.continuous.comp (continuous_subtype_val.subtype_mk _))
    fun x ↦ x.2.2)).congr fun x ↦ (liftBetween_of_mem ι₂ r₁ f x.2.1).symm

private lemma isCompact_closure_of_image_subset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {φ : X → Y} {K : Set X} {S : Set Y} (hφ : Continuous φ)
    (hK : IsCompact K) (hS : S ⊆ φ '' K) : IsCompact (closure S) :=
  (hK.image hφ).of_isClosed_subset isClosed_closure (closure_minimal hS (hK.image hφ).isClosed)

private lemma isCompact_closure_liftBetween {A B E₁ E₂ : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace E₁] [TopologicalSpace E₂] [T2Space E₂] [Zero E₂]
    {N₁ : Set E₁} {ι₂ : B → E₂} (hι₂ : Continuous ι₂) (r₁ : C(N₁, A)) {f : A → B} {U : Set A}
    (hf : IsCompact (closure (f '' U))) :
    IsCompact (closure (liftBetween ι₂ r₁ f '' liftDom r₁ U)) :=
  isCompact_closure_of_image_subset hι₂ hf fun _ ⟨e, ⟨he, hru⟩, hEq⟩ ↦
    ⟨f (r₁ ⟨e, he⟩), subset_closure ⟨r₁ ⟨e, he⟩, hru, rfl⟩,
      (liftBetween_of_mem ι₂ r₁ f he).symm.trans hEq⟩

private lemma liftDom_inter_preimage {A B E₁ E₂ : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace E₁] [TopologicalSpace E₂] [Zero E₂] {N₁ : Set E₁} {N₂ : Set E₂}
    {ι₂ : B → E₂} (hrange₂ : Set.range ι₂ ⊆ N₂) (r₁ : C(N₁, A)) (r₂ : C(N₂, B))
    (hr₂ : ∀ b : B, r₂ ⟨ι₂ b, hrange₂ ⟨b, rfl⟩⟩ = b) (f : A → B) (U : Set A) (U' : Set B) :
    liftDom r₁ U ∩ liftBetween ι₂ r₁ f ⁻¹' liftDom r₂ U' = liftDom r₁ (U ∩ f ⁻¹' U') := by
  ext e; constructor
  · rintro ⟨⟨he₁, hru⟩, he₂, hrα⟩; refine ⟨he₁, hru, ?_⟩
    have hsub : (⟨liftBetween ι₂ r₁ f e, he₂⟩ : ↥N₂) = ⟨ι₂ (f (r₁ ⟨e, he₁⟩)), hrange₂ ⟨_, rfl⟩⟩ :=
      Subtype.ext (liftBetween_of_mem ι₂ r₁ f he₁)
    rwa [hsub, hr₂] at hrα
  · rintro ⟨he₁, hru, hfu⟩; refine ⟨⟨he₁, hru⟩, ?_⟩
    have hfe := liftBetween_of_mem ι₂ r₁ f he₁
    refine ⟨hfe ▸ hrange₂ ⟨_, rfl⟩, ?_⟩
    have hsub : (⟨liftBetween ι₂ r₁ f e, hfe ▸ hrange₂ ⟨_, rfl⟩⟩ : ↥N₂) =
        ⟨ι₂ (f (r₁ ⟨e, he₁⟩)), hrange₂ ⟨_, rfl⟩⟩ := Subtype.ext hfe
    rwa [hsub, hr₂]

private lemma fixedPoint_retract_of_liftBetween {A E : Type*} [TopologicalSpace A]
    [TopologicalSpace E] [Zero E] {N : Set E} {ι : A → E} (hrange : Set.range ι ⊆ N) (r : C(N, A))
    (hr : ∀ a : A, r ⟨ι a, hrange ⟨a, rfl⟩⟩ = a) {f : A → A} {e : E} (he : e ∈ N)
    (hfix : liftBetween ι r f e = e) : f (r ⟨e, he⟩) = r ⟨e, he⟩ := by
  classical
  rw [liftBetween_of_mem ι r f he] at hfix
  have h1 := congrArg (fun z : E ↦ if hz : z ∈ N then r ⟨z, hz⟩ else r ⟨e, he⟩) hfix
  simp only [he, hrange ⟨f (r ⟨e, he⟩), rfl⟩, ↓reduceDIte, hr] at h1; exact h1

private lemma isCompactAdmissibleOn_liftBetween {A E : Type*} [TopologicalSpace A]
    [NormedAddCommGroup E] {N : Set E} (hN : IsOpen N) {ι : A → E}
    (hι : Topology.IsClosedEmbedding ι) (hrange : Set.range ι ⊆ N) (r : C(N, A))
    (hr : ∀ a : A, r ⟨ι a, hrange ⟨a, rfl⟩⟩ = a) {f : A → A} {U : Set A}
    (hf : IsCompactAdmissibleMapOn f U) :
    IsCompactAdmissibleOn (liftBetween ι r f) (liftDom r U) := by
  have hfix_eq : {e ∈ liftDom r U | liftBetween ι r f e = e} = ι '' {x ∈ U | f x = x} := by
    ext e; constructor
    · rintro ⟨⟨he, hru⟩, hfix⟩
      have hfx := fixedPoint_retract_of_liftBetween hrange r hr he hfix
      rw [liftBetween_of_mem ι r f he] at hfix; exact ⟨r ⟨e, he⟩, ⟨hru, hfx⟩, by rwa [hfx] at hfix⟩
    · rintro ⟨x, ⟨hxU, hfx⟩, rfl⟩
      have hixN : ι x ∈ N := hrange ⟨x, rfl⟩
      exact ⟨⟨hixN, by simpa [hr x] using hxU⟩, by rw [liftBetween_of_mem ι r f hixN, hr x, hfx]⟩
  exact ⟨isOpen_liftDom hN r hf.1, continuousOn_liftBetween hι.continuous r hf.2.1,
    isCompact_closure_liftBetween hι.continuous r hf.2.2.1, hfix_eq ▸ hf.2.2.2.image hι.continuous⟩

private lemma leraySchauderIndex_liftBetween_comp_eq {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {N₁ : Set E₁} (hN₁ : IsOpen N₁) {ι₁ : A → E₁} (hι₁ : Continuous ι₁)
    (hrange₁ : Set.range ι₁ ⊆ N₁) (r₁ : C(N₁, A)) (hr₁ : ∀ a, r₁ ⟨ι₁ a, hrange₁ ⟨a, rfl⟩⟩ = a)
    {N₂ : Set E₂} (hN₂ : IsOpen N₂) {ι₂ : B → E₂} (hι₂ : Continuous ι₂)
    (hrange₂ : Set.range ι₂ ⊆ N₂) (r₂ : C(N₂, B)) (hr₂ : ∀ b, r₂ ⟨ι₂ b, hrange₂ ⟨b, rfl⟩⟩ = b)
    {U : Set A} {U' : Set B} {α : A → B} {β : B → A}
    (hU : IsOpen U) (hU' : IsOpen U') (hα : ContinuousOn α U) (hβ : ContinuousOn β U')
    (hα_comp : IsCompact (closure (α '' (U ∩ α ⁻¹' U'))))
    (hadm₁ : IsCompactAdmissibleOn (liftBetween ι₁ r₁ (β ∘ α)) (liftDom r₁ (U ∩ α ⁻¹' U')))
    (hadm₂ : IsCompactAdmissibleOn (liftBetween ι₂ r₂ (α ∘ β)) (liftDom r₂ (U' ∩ β ⁻¹' U))) :
    leraySchauderIndex (liftBetween ι₁ r₁ (β ∘ α)) (liftDom r₁ (U ∩ α ⁻¹' U')) =
      leraySchauderIndex (liftBetween ι₂ r₂ (α ∘ β)) (liftDom r₂ (U' ∩ β ⁻¹' U)) := by
  let αE : E₁ → E₂ := liftBetween ι₂ r₁ α; let βE : E₂ → E₁ := liftBetween ι₁ r₂ β
  have hdom₁ := liftDom_inter_preimage hrange₂ r₁ r₂ hr₂ α U U'
  have hdom₂ := liftDom_inter_preimage hrange₁ r₂ r₁ hr₁ β U' U
  have hβαE : EqOn (βE ∘ αE) (liftBetween ι₁ r₁ (β ∘ α)) (liftDom r₁ (U ∩ α ⁻¹' U')) :=
    fun e ⟨he₁, _⟩ ↦ by
      change liftBetween ι₁ r₂ β (liftBetween ι₂ r₁ α e) = liftBetween ι₁ r₁ (β ∘ α) e
      rw [liftBetween_of_mem ι₂ r₁ α he₁, liftBetween_of_mem ι₁ r₂ β (hrange₂ ⟨_, rfl⟩),
        hr₂, liftBetween_of_mem ι₁ r₁ (β ∘ α) he₁]; rfl
  have hαβE : EqOn (αE ∘ βE) (liftBetween ι₂ r₂ (α ∘ β)) (liftDom r₂ (U' ∩ β ⁻¹' U)) :=
    fun e ⟨he₂, _⟩ ↦ by
      change liftBetween ι₂ r₁ α (liftBetween ι₁ r₂ β e) = liftBetween ι₂ r₂ (α ∘ β) e
      rw [liftBetween_of_mem ι₁ r₂ β he₂, liftBetween_of_mem ι₂ r₁ α (hrange₁ ⟨_, rfl⟩),
        hr₁, liftBetween_of_mem ι₂ r₂ (α ∘ β) he₂]; rfl
  have hcomp := leraySchauderIndex_comp_eq (isOpen_liftDom hN₁ r₁ hU) (isOpen_liftDom hN₂ r₂ hU')
    (continuousOn_liftBetween hι₂ r₁ hα) (continuousOn_liftBetween hι₁ r₂ hβ)
    (hdom₁.symm ▸ hadm₁.congr_eqOn hβαE.symm) (hdom₂.symm ▸ hadm₂.congr_eqOn hαβE.symm)
    (hdom₁.symm ▸ isCompact_closure_liftBetween hι₂ r₁ hα_comp)
  rw [hdom₁, hdom₂] at hcomp
  exact (leraySchauderIndex_congr_eqOn hβαE).symm.trans
    (hcomp.trans (leraySchauderIndex_congr_eqOn hαβE))

private lemma leraySchauderIndex_liftBetween_eq {A : Type u} [TopologicalSpace A]
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {N₁ : Set E₁} (hN₁ : IsOpen N₁) {ι₁ : A → E₁} (hι₁ : Topology.IsClosedEmbedding ι₁)
    (hrange₁ : Set.range ι₁ ⊆ N₁) (r₁ : C(N₁, A)) (hr₁ : ∀ a, r₁ ⟨ι₁ a, hrange₁ ⟨a, rfl⟩⟩ = a)
    {N₂ : Set E₂} (hN₂ : IsOpen N₂) {ι₂ : A → E₂} (hι₂ : Topology.IsClosedEmbedding ι₂)
    (hrange₂ : Set.range ι₂ ⊆ N₂) (r₂ : C(N₂, A)) (hr₂ : ∀ a, r₂ ⟨ι₂ a, hrange₂ ⟨a, rfl⟩⟩ = a)
    {f : A → A} {U : Set A} (hf : IsCompactAdmissibleMapOn f U) :
    leraySchauderIndex (liftBetween ι₁ r₁ f) (liftDom r₁ U) =
      leraySchauderIndex (liftBetween ι₂ r₂ f) (liftDom r₂ U) := by
  simpa using leraySchauderIndex_liftBetween_comp_eq hN₁ hι₁.continuous hrange₁ r₁ hr₁ hN₂
    hι₂.continuous hrange₂ r₂ hr₂ hf.1 isOpen_univ hf.2.1 continuousOn_id (by simpa using hf.2.2.1)
    (by simpa using isCompactAdmissibleOn_liftBetween hN₁ hι₁ hrange₁ r₁ hr₁ hf)
    (by simpa using isCompactAdmissibleOn_liftBetween hN₂ hι₂ hrange₂ r₂ hr₂ hf)

private structure ANRRetractData (A : Type u) [TopologicalSpace A] : Type (u + 1) where
  E : Type u
  [instNormedGroup : NormedAddCommGroup E]
  [instNormedSpace : NormedSpace ℝ E]
  N : Set E
  isOpen_N : IsOpen N
  ι : A → E
  isClosedEmbedding_ι : Topology.IsClosedEmbedding ι
  range_sub : Set.range ι ⊆ N
  r : C(N, A)
  retract_apply : ∀ a : A, r ⟨ι a, range_sub ⟨a, rfl⟩⟩ = a

attribute [instance] ANRRetractData.instNormedGroup ANRRetractData.instNormedSpace

private lemma nonempty_anrRetractData {A : Type u} [TopologicalSpace A]
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A) : Nonempty (ANRRetractData A) := by
  obtain ⟨E, h1, h2, N, hN, ι, hι, hrange, r, hr⟩ :=
    (isAbsoluteNeighborhoodRetractForMetrizable_iff_exists_cMap_retract A).mp hA
  exact ⟨@ANRRetractData.mk A _ E h1 h2 N hN ι hι hrange r hr⟩

private noncomputable def anrFixedPointIndexImpl {A : Type u} [TopologicalSpace A]
    (f : A → A) (U : Set A) : ℤ := by
  classical
  exact if h : IsAbsoluteNeighborhoodRetractForMetrizable A ∧
      IsLocallyCompactAdmissibleMapOn f U then
    let P := (nonempty_anrRetractData h.1).some
    leraySchauderIndex (liftBetween P.ι P.r f) (liftDom P.r h.2.2.2.2.choose)
  else 0

/-- The **Granas–Leray–Schauder local fixed-point index** on metrizable absolute neighborhood
retracts (`TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable A`). Defined for any
locally-compact admissible pair (`IsLocallyCompactAdmissibleMapOn f U`) by shrinking `U` to an
open neighborhood `W ⊆ U` of `{x ∈ U | f x = x}` with `IsCompact (closure (f '' W))` and
evaluating the normed neighborhood-retract `leraySchauderIndex` on `W`; returns `0` outside the
domain where `A` is a metrizable ANR and `(f, U)` is locally-compact admissible. -/
@[no_expose] noncomputable def anrFixedPointIndex {A : Type u} [TopologicalSpace A]
    (f : A → A) (U : Set A) : ℤ :=
  anrFixedPointIndexImpl f U

private lemma anrFixedPointIndex_eq_impl {A : Type u} [TopologicalSpace A]
    (f : A → A) (U : Set A) : anrFixedPointIndex f U = anrFixedPointIndexImpl f U := rfl

/-- `anrFixedPointIndex f U` vanishes when `A` is not a metrizable ANR. -/
theorem anrFixedPointIndex_of_not_anr {A : Type u} [TopologicalSpace A]
    (hA : ¬ IsAbsoluteNeighborhoodRetractForMetrizable A) (f : A → A) (U : Set A) :
    anrFixedPointIndex f U = 0 := by
  classical rw [anrFixedPointIndex_eq_impl, anrFixedPointIndexImpl, dite_eq_right fun h ↦ hA h.1]

/-- `anrFixedPointIndex f U` vanishes when `(f, U)` is not locally-compact admissible. -/
theorem anrFixedPointIndex_of_not_locallyCompactAdmissible {A : Type u} [TopologicalSpace A]
    {f : A → A} {U : Set A} (hf : ¬ IsLocallyCompactAdmissibleMapOn f U) :
    anrFixedPointIndex f U = 0 := by
  classical rw [anrFixedPointIndex_eq_impl, anrFixedPointIndexImpl, dite_eq_right fun h ↦ hf h.2]

/-- If `closure (f '' U)` is compact (e.g. on compact spaces or globally compact maps) and `(f, U)`
is not compact-admissible, `anrFixedPointIndex f U = 0`. -/
theorem anrFixedPointIndex_of_not_admissible_of_compact_closure {A : Type u} [TopologicalSpace A]
    {f : A → A} {U : Set A} (hcl : IsCompact (closure (f '' U)))
    (hf : ¬ IsCompactAdmissibleMapOn f U) : anrFixedPointIndex f U = 0 :=
  anrFixedPointIndex_of_not_locallyCompactAdmissible fun hloc ↦
    hf ⟨hloc.1, hloc.2.1, hcl, hloc.2.2.1⟩

private lemma leraySchauderIndex_liftBetween_excision {A E : Type*} [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Set E} (hN : IsOpen N) {ι : A → E}
    (hι : Topology.IsClosedEmbedding ι) (hrange : Set.range ι ⊆ N) (r : C(N, A))
    (hr : ∀ a : A, r ⟨ι a, hrange ⟨a, rfl⟩⟩ = a) {f : A → A} {W V : Set A}
    (hW : IsCompactAdmissibleMapOn f W) (hV : IsOpen V) (hVW : V ⊆ W)
    (hfix : {x ∈ W | f x = x} ⊆ V) :
    leraySchauderIndex (liftBetween ι r f) (liftDom r W) =
      leraySchauderIndex (liftBetween ι r f) (liftDom r V) :=
  leraySchauderIndex_excision (isCompactAdmissibleOn_liftBetween hN hι hrange r hr hW)
    (isOpen_liftDom hN r hV) (fun _ ⟨he, hrv⟩ ↦ ⟨he, hVW hrv⟩) fun _ ⟨⟨he, hrw⟩, hfe⟩ ↦
      ⟨he, hfix ⟨hrw, fixedPoint_retract_of_liftBetween hrange r hr he hfe⟩⟩

/-- **Presentation- and neighborhood-independent evaluation formula**: for any closed embedding
`ι : A → E` into an open neighborhood `N ⊆ E` of any real normed space `E` (in any universe
`Type v`) with a continuous retraction `r : C(N, A)`, any locally-compact admissible `(f, U)`, any
compact-admissible restriction `(f, W)` on `W ⊆ U` containing `{x ∈ U | f x = x}`, and any total
extension `F : E → E` agreeing with `ι ∘ f ∘ r` on `{e ∈ N | r e ∈ W}`, we have
`anrFixedPointIndex f U = leraySchauderIndex F {e ∈ N | r e ∈ W}`. -/
theorem anrFixedPointIndex_eq_leraySchauderIndex_of_neighborhood {A : Type u} [TopologicalSpace A]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    {N : Set E} (hN : IsOpen N) {ι : A → E} (hι : Topology.IsClosedEmbedding ι)
    (hrange : Set.range ι ⊆ N) (r : C(N, A)) (hr : ∀ a : A, r ⟨ι a, hrange ⟨a, rfl⟩⟩ = a)
    {f : A → A} {U W : Set A} (hf : IsLocallyCompactAdmissibleMapOn f U)
    (hWU : W ⊆ U) (hFW : {x ∈ U | f x = x} ⊆ W) (hW : IsCompactAdmissibleMapOn f W)
    {F : E → E} (hF : ∀ e (he : e ∈ N), r ⟨e, he⟩ ∈ W → F e = ι (f (r ⟨e, he⟩))) :
    anrFixedPointIndex f U = leraySchauderIndex F {e : E | ∃ he : e ∈ N, r ⟨e, he⟩ ∈ W} := by
  classical
  rw [anrFixedPointIndex_eq_impl, anrFixedPointIndexImpl, dite_eq_left ⟨hA, hf⟩]
  set P := (nonempty_anrRetractData hA).some
  set W₀ := hf.2.2.2.choose
  obtain ⟨hW₀_o, hW₀_sub, hW₀_fix, hW₀_comp⟩ := hf.2.2.2.choose_spec
  have hW₀_adm : IsCompactAdmissibleMapOn f W₀ :=
    ⟨hW₀_o, hf.2.1.mono hW₀_sub, hW₀_comp,
      (Set.ext fun _ ↦ ⟨fun ⟨hx, hfx⟩ ↦ ⟨hW₀_sub hx, hfx⟩, fun hx ↦ ⟨hW₀_fix hx, hx.2⟩⟩ :
        {x ∈ W₀ | f x = x} = {x ∈ U | f x = x}) ▸ hf.2.2.1⟩
  have hexc₀ := leraySchauderIndex_liftBetween_excision P.isOpen_N P.isClosedEmbedding_ι
    P.range_sub P.r P.retract_apply hW₀_adm (hW₀_o.inter hW.1) inter_subset_left
    fun x ⟨hx₀, hfx⟩ ↦ ⟨hx₀, hFW ⟨hW₀_sub hx₀, hfx⟩⟩
  have hexc₁ := leraySchauderIndex_liftBetween_excision P.isOpen_N P.isClosedEmbedding_ι
    P.range_sub P.r P.retract_apply hW (hW₀_o.inter hW.1) inter_subset_right
    fun x ⟨hxW, hfx⟩ ↦ ⟨hW₀_fix ⟨hWU hxW, hfx⟩, hxW⟩
  exact (hexc₀.trans hexc₁.symm).trans
    ((leraySchauderIndex_liftBetween_eq P.isOpen_N P.isClosedEmbedding_ι P.range_sub P.r
      P.retract_apply hN hι hrange r hr hW).trans
    (leraySchauderIndex_congr_eqOn fun e ⟨he, hru⟩ ↦
      (liftBetween_of_mem ι r f he).trans (hF e he hru).symm))

/-- **Presentation-independent evaluation formula**: for any closed embedding `ι : A → E` into an
open neighborhood `N ⊆ E` of any real normed space `E` (in any universe `Type v`) with a continuous
retraction `r : C(N, A)`, and any total extension `F : E → E` agreeing with `ι ∘ f ∘ r` on
`V := {e ∈ N | r e ∈ U}`, we have `anrFixedPointIndex f U = leraySchauderIndex F V`. -/
theorem anrFixedPointIndex_eq_leraySchauderIndex {A : Type u} [TopologicalSpace A]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    {N : Set E} (hN : IsOpen N) {ι : A → E} (hι : Topology.IsClosedEmbedding ι)
    (hrange : Set.range ι ⊆ N) (r : C(N, A)) (hr : ∀ a : A, r ⟨ι a, hrange ⟨a, rfl⟩⟩ = a)
    {f : A → A} {U : Set A} (hf : IsCompactAdmissibleMapOn f U)
    {F : E → E} (hF : ∀ e (he : e ∈ N), r ⟨e, he⟩ ∈ U → F e = ι (f (r ⟨e, he⟩))) :
    anrFixedPointIndex f U = leraySchauderIndex F {e : E | ∃ he : e ∈ N, r ⟨e, he⟩ ∈ U} :=
  anrFixedPointIndex_eq_leraySchauderIndex_of_neighborhood hA hN hι hrange r hr
    hf.isLocallyCompactAdmissibleMapOn Subset.rfl (fun _ hx ↦ hx.1) hf hF

private lemma anrFixedPointIndex_eq_liftBetween {A : Type u} [TopologicalSpace A]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    {N : Set E} (hN : IsOpen N) {ι : A → E} (hι : Topology.IsClosedEmbedding ι)
    (hrange : Set.range ι ⊆ N) (r : C(N, A)) (hr : ∀ a : A, r ⟨ι a, hrange ⟨a, rfl⟩⟩ = a)
    {f : A → A} {U : Set A} (hf : IsCompactAdmissibleMapOn f U) :
    anrFixedPointIndex f U = leraySchauderIndex (liftBetween ι r f) (liftDom r U) :=
  anrFixedPointIndex_eq_leraySchauderIndex hA hN hι hrange r hr hf
    fun _ he _ ↦ liftBetween_of_mem ι r f he

/-- Same-ambient specialization of `anrFixedPointIndex_eq_leraySchauderIndex` for an ambient
retraction `r : E → A` with `ContinuousOn r N`. -/
theorem anrFixedPointIndex_eq_leraySchauderIndex_of_continuousOn {A : Type u} [TopologicalSpace A]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    {N : Set E} (hN : IsOpen N) {ι : A → E} (hι : Topology.IsClosedEmbedding ι)
    (hrange : Set.range ι ⊆ N) {r : E → A} (hr_cont : ContinuousOn r N)
    (hr : ∀ a : A, r (ι a) = a) {f : A → A} {U : Set A} (hf : IsCompactAdmissibleMapOn f U) :
    anrFixedPointIndex f U = leraySchauderIndex (ι ∘ f ∘ r) (N ∩ r ⁻¹' U) := by
  let rC : C(N, A) := ⟨N.domRestrict r, continuousOn_iff_continuous_domRestrict.mp hr_cont⟩
  have hdom : {e : E | ∃ he : e ∈ N, rC ⟨e, he⟩ ∈ U} = N ∩ r ⁻¹' U := by
    ext e; exact ⟨fun ⟨he, hru⟩ ↦ ⟨he, hru⟩, fun ⟨he, hru⟩ ↦ ⟨he, hru⟩⟩
  exact hdom ▸ anrFixedPointIndex_eq_leraySchauderIndex hA hN hι hrange rC hr hf fun _ _ _ ↦ rfl

/-- On any real normed space `E`, `anrFixedPointIndex` agrees with `leraySchauderIndex` whenever
`(f, U)` is compact-admissible. -/
theorem anrFixedPointIndex_eq_leraySchauderIndex_of_normedSpace {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {U : Set E}
    (hf : IsCompactAdmissibleMapOn f U) :
    anrFixedPointIndex f U = leraySchauderIndex f U := by
  simpa using anrFixedPointIndex_eq_leraySchauderIndex_of_continuousOn
    (isAbsoluteRetractForMetrizable_of_normedSpace E).isAbsoluteNeighborhoodRetractForMetrizable
    isOpen_univ Topology.IsClosedEmbedding.id (subset_univ _) continuousOn_id (fun _ ↦ rfl) hf

private lemma exists_anr_presentation {A : Type u} [TopologicalSpace A]
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (N : Set E) (_ : IsOpen N)
      (ι : A → E) (_ : Topology.IsClosedEmbedding ι) (hrange : Set.range ι ⊆ N) (r : C(N, A)),
      ∀ a : A, r ⟨ι a, hrange ⟨a, rfl⟩⟩ = a :=
  (isAbsoluteNeighborhoodRetractForMetrizable_iff_exists_cMap_retract A).mp hA

/-- On any open subset `N` of a real normed space `E`, `anrFixedPointIndex` on `↥N` agrees with
`leraySchauderIndex` on `E` for any map `F : E → E` extending `Subtype.val ∘ f` on
`Subtype.val '' U`. -/
theorem anrFixedPointIndex_open_normed {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Set E} (hN : IsOpen N) {f : ↥N → ↥N} {U : Set ↥N} (hf : IsCompactAdmissibleMapOn f U)
    {F : E → E} (hF : ∀ x : ↥N, x ∈ U → F x.1 = (f x).1) :
    anrFixedPointIndex f U = leraySchauderIndex F (Subtype.val '' U) := by
  have hANR : IsAbsoluteNeighborhoodRetractForMetrizable ↥N :=
    hN.isAbsoluteNeighborhoodRetractForMetrizable
      (isAbsoluteRetractForMetrizable_of_normedSpace E).isAbsoluteNeighborhoodRetractForMetrizable
  obtain ⟨E₀, _, _, N₀, hN₀, ι₀, hι₀, hrange₀, r₀, hr₀⟩ := exists_anr_presentation hANR
  rw [anrFixedPointIndex_eq_liftBetween hANR hN₀ hι₀ hrange₀ r₀ hr₀ hf]
  let rN : C(N, ↥N) := ⟨id, continuous_id⟩
  have hV_dom : liftDom rN U = Subtype.val '' U := by
    ext e; exact ⟨fun ⟨he, hru⟩ ↦ ⟨⟨e, he⟩, hru, rfl⟩, fun ⟨⟨_, he⟩, hru, hEq⟩ ↦ hEq ▸ ⟨he, hru⟩⟩
  have hEqF : EqOn (liftBetween Subtype.val rN f) F (liftDom rN U) := fun e ⟨he, hru⟩ ↦
    (liftBetween_of_mem Subtype.val rN f he).trans (hF ⟨e, he⟩ hru).symm
  have hfix_eq : {e ∈ liftDom rN U | liftBetween Subtype.val rN f e = e} =
      Subtype.val '' {x ∈ U | f x = x} := by
    ext e; constructor
    · rintro ⟨⟨he, hru⟩, hfx⟩; rw [liftBetween_of_mem Subtype.val rN f he] at hfx
      exact ⟨⟨e, he⟩, ⟨hru, Subtype.ext hfx⟩, rfl⟩
    · rintro ⟨x, ⟨hxU, hfx⟩, rfl⟩
      exact ⟨⟨x.2, hxU⟩, (liftBetween_of_mem Subtype.val rN f x.2).trans (congrArg Subtype.val hfx)⟩
  have hadmN : IsCompactAdmissibleOn (liftBetween Subtype.val rN f) (liftDom rN U) :=
    ⟨isOpen_liftDom hN rN hf.1, continuousOn_liftBetween continuous_subtype_val rN hf.2.1,
      isCompact_closure_liftBetween continuous_subtype_val rN hf.2.2.1,
      hfix_eq ▸ hf.2.2.2.image continuous_subtype_val⟩
  have hcomp : leraySchauderIndex (liftBetween ι₀ r₀ f) (liftDom r₀ U) =
      leraySchauderIndex (liftBetween Subtype.val rN f) (liftDom rN U) := by
    simpa using leraySchauderIndex_liftBetween_comp_eq hN₀ hι₀.continuous hrange₀ r₀ hr₀ hN
      continuous_subtype_val (fun _ ⟨x, hx⟩ ↦ hx ▸ x.2) rN (fun _ ↦ rfl) hf.1 isOpen_univ hf.2.1
      continuousOn_id (by simpa using hf.2.2.1)
      (by simpa using isCompactAdmissibleOn_liftBetween hN₀ hι₀ hrange₀ r₀ hr₀ hf)
      (by simpa using hadmN)
  exact hcomp.trans (hV_dom ▸ leraySchauderIndex_congr_eqOn hEqF)

end ANRDefinition

/-! ### 3. Axiomatic Properties of the Local Fixed-Point Index on Metrizable ANRs -/

section ANRProperties

variable {A : Type u} [TopologicalSpace A]

/-- Local congruence: `anrFixedPointIndex` depends only on the values of `f` on `U`. -/
theorem anrFixedPointIndex_congr_eqOn {f₁ f₂ : A → A} {U : Set A} (h : EqOn f₁ f₂ U) :
    anrFixedPointIndex f₁ U = anrFixedPointIndex f₂ U := by
  by_cases hA : IsAbsoluteNeighborhoodRetractForMetrizable A
  · by_cases hf₁ : IsLocallyCompactAdmissibleMapOn f₁ U
    · obtain ⟨E, _, _, N, hN, ι, hι, hrange, r, hr⟩ := exists_anr_presentation hA
      obtain ⟨W, hWo, hWU, hFW, hWcomp⟩ := hf₁.2.2.2
      have hW₁ : IsCompactAdmissibleMapOn f₁ W :=
        ⟨hWo, hf₁.2.1.mono hWU, hWcomp,
          (Set.ext fun _ ↦ ⟨fun ⟨hx, hfx⟩ ↦ ⟨hWU hx, hfx⟩, fun hx ↦ ⟨hFW hx, hx.2⟩⟩ :
            {x ∈ W | f₁ x = x} = {x ∈ U | f₁ x = x}) ▸ hf₁.2.2.1⟩
      have hF₂W : {x ∈ U | f₂ x = x} ⊆ W := fun x ⟨hxU, hfx⟩ ↦ hFW ⟨hxU, (h hxU).trans hfx⟩
      rw [anrFixedPointIndex_eq_leraySchauderIndex_of_neighborhood hA hN hι hrange r hr hf₁ hWU
          hFW hW₁ (fun _ he _ ↦ liftBetween_of_mem ι r f₁ he),
        anrFixedPointIndex_eq_leraySchauderIndex_of_neighborhood hA hN hι hrange r hr
          (hf₁.congr_eqOn h) hWU hF₂W (hW₁.congr_eqOn (h.mono hWU))
          (fun _ he _ ↦ liftBetween_of_mem ι r f₂ he)]
      exact leraySchauderIndex_congr_eqOn fun e ⟨he, hrw⟩ ↦ by
        rw [liftBetween_of_mem ι r f₁ he, liftBetween_of_mem ι r f₂ he, h (hWU hrw)]
    · rw [anrFixedPointIndex_of_not_locallyCompactAdmissible hf₁,
        anrFixedPointIndex_of_not_locallyCompactAdmissible fun h2 ↦ hf₁ (h2.congr_eqOn h.symm)]
  · rw [anrFixedPointIndex_of_not_anr hA, anrFixedPointIndex_of_not_anr hA]

/-- Empty-set vanishing for `anrFixedPointIndex`. -/
@[simp, grind =]
theorem anrFixedPointIndex_empty (f : A → A) : anrFixedPointIndex f (∅ : Set A) = 0 := by
  by_cases hA : IsAbsoluteNeighborhoodRetractForMetrizable A
  · obtain ⟨E, _, _, N, hN, ι, hι, hrange, r, hr⟩ := exists_anr_presentation hA
    rw [anrFixedPointIndex_eq_leraySchauderIndex hA hN hι hrange r hr
      (by simp : IsCompactAdmissibleMapOn f ∅) (F := fun _ ↦ 0) fun _ _ hru ↦ False.elim hru]
    have hdom : {e : E | ∃ he : e ∈ N, r ⟨e, he⟩ ∈ (∅ : Set A)} = ∅ := by ext; simp
    rw [hdom, leraySchauderIndex_empty]
  · exact anrFixedPointIndex_of_not_anr hA f ∅

/-- **Normalization (in)**: for a metrizable ANR `A`, open `U ⊆ A`, and `u₀ ∈ U`, the constant map
`fun _ ↦ u₀` has fixed-point index `1`. -/
theorem anrFixedPointIndex_const_of_mem (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    {U : Set A} (hU : IsOpen U) {u₀ : A} (hu₀ : u₀ ∈ U) :
    anrFixedPointIndex (fun _ ↦ u₀) U = 1 := by
  have : MetrizableSpace A := hA.metrizableSpace
  obtain ⟨E, _, _, N, hN, ι, hι, hrange, r, hr⟩ := exists_anr_presentation hA
  rw [anrFixedPointIndex_eq_leraySchauderIndex hA hN hι hrange r hr
    (isCompactAdmissibleMapOn_const hU u₀) (F := fun _ ↦ ι u₀) fun _ _ _ ↦ rfl]
  exact leraySchauderIndex_const_of_mem (isOpen_liftDom hN r hU) ⟨hrange ⟨u₀, rfl⟩, by rwa [hr u₀]⟩

/-- **Normalization (out)**: for a metrizable ANR `A`, open `U ⊆ A`, and `u₀ ∉ U`, the constant
map `fun _ ↦ u₀` has fixed-point index `0`. -/
theorem anrFixedPointIndex_const_of_notMem (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    {U : Set A} (hU : IsOpen U) {u₀ : A} (hu₀ : u₀ ∉ U) :
    anrFixedPointIndex (fun _ ↦ u₀) U = 0 := by
  have : MetrizableSpace A := hA.metrizableSpace
  obtain ⟨E, _, _, N, hN, ι, hι, hrange, r, hr⟩ := exists_anr_presentation hA
  rw [anrFixedPointIndex_eq_leraySchauderIndex hA hN hι hrange r hr
    (isCompactAdmissibleMapOn_const hU u₀) (F := fun _ ↦ ι u₀) fun _ _ _ ↦ rfl]
  refine leraySchauderIndex_const_of_notMem (isOpen_liftDom hN r hU) fun ⟨he, hru⟩ ↦ hu₀ ?_
  have hsub : (⟨ι u₀, he⟩ : ↥N) = ⟨ι u₀, hrange ⟨u₀, rfl⟩⟩ := rfl
  rwa [hsub, hr u₀] at hru

/-- **Excision (locally-compact admissible)**: if `V ⊆ U` is open and contains
`{x ∈ U | f x = x}`, then `anrFixedPointIndex f U = anrFixedPointIndex f V`. -/
theorem anrFixedPointIndex_excision_of_locallyCompact
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    {f : A → A} {U V : Set A} (hf : IsLocallyCompactAdmissibleMapOn f U) (hV : IsOpen V)
    (hVU : V ⊆ U) (hfix : {x ∈ U | f x = x} ⊆ V) :
    anrFixedPointIndex f U = anrFixedPointIndex f V := by
  obtain ⟨E, _, _, N, hN, ι, hι, hrange, r, hr⟩ := exists_anr_presentation hA
  obtain ⟨W, hWo, hWU, hFW, hWcomp⟩ := hf.2.2.2
  have hWV_adm : IsCompactAdmissibleMapOn f (W ∩ V) :=
    ⟨hWo.inter hV, hf.2.1.mono (inter_subset_left.trans hWU),
      hWcomp.of_isClosed_subset isClosed_closure (closure_mono (image_mono inter_subset_left)),
      (Set.ext fun _ ↦ ⟨fun ⟨⟨hxW, _⟩, hfx⟩ ↦ ⟨hWU hxW, hfx⟩,
        fun hx ↦ ⟨⟨hFW hx, hfix hx⟩, hx.2⟩⟩ :
        {x ∈ W ∩ V | f x = x} = {x ∈ U | f x = x}) ▸ hf.2.2.1⟩
  rw [anrFixedPointIndex_eq_leraySchauderIndex_of_neighborhood hA hN hι hrange r hr hf
      (inter_subset_left.trans hWU) (subset_inter hFW hfix) hWV_adm
      (fun _ he _ ↦ liftBetween_of_mem ι r f he),
    anrFixedPointIndex_eq_leraySchauderIndex_of_neighborhood hA hN hι hrange r hr
      (hf.excision hV hVU hfix) inter_subset_right
      (fun x ⟨hxV, hfx⟩ ↦ ⟨hFW ⟨hVU hxV, hfx⟩, hxV⟩) hWV_adm
      (fun _ he _ ↦ liftBetween_of_mem ι r f he)]

/-- **Excision**: if `V ⊆ U` is open and contains `{x ∈ U | f x = x}`, then
`anrFixedPointIndex f U = anrFixedPointIndex f V`. -/
theorem anrFixedPointIndex_excision (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    {f : A → A} {U V : Set A} (hf : IsCompactAdmissibleMapOn f U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hfix : {x ∈ U | f x = x} ⊆ V) :
    anrFixedPointIndex f U = anrFixedPointIndex f V :=
  anrFixedPointIndex_excision_of_locallyCompact hA hf.isLocallyCompactAdmissibleMapOn hV hVU hfix

/-- **Existence**: if `anrFixedPointIndex f U ≠ 0`, then `f` has a fixed point in `U`. -/
theorem exists_fixedPoint_of_anrFixedPointIndex_ne_zero {f : A → A} {U : Set A}
    (hne : anrFixedPointIndex f U ≠ 0) : ∃ x ∈ U, f x = x := by
  by_cases hA : IsAbsoluteNeighborhoodRetractForMetrizable A
  · by_cases hf : IsLocallyCompactAdmissibleMapOn f U
    · by_contra hno; push Not at hno
      have h0 := anrFixedPointIndex_excision_of_locallyCompact hA hf isOpen_empty (empty_subset U)
        fun x ⟨hxU, hfx⟩ ↦ hno x hxU hfx
      rw [anrFixedPointIndex_empty] at h0; exact hne h0
    · exact absurd (anrFixedPointIndex_of_not_locallyCompactAdmissible hf) hne
  · exact absurd (anrFixedPointIndex_of_not_anr hA f U) hne

/-- Contrapositive of existence: if `f` has no fixed point in `U`, then its index vanishes. -/
theorem anrFixedPointIndex_eq_zero_of_no_fixedPoint {f : A → A} {U : Set A}
    (hno : ∀ x ∈ U, f x ≠ x) : anrFixedPointIndex f U = 0 := by
  by_contra hne
  obtain ⟨x, hxU, hfx⟩ := exists_fixedPoint_of_anrFixedPointIndex_ne_zero hne; exact hno x hxU hfx

/-- **Binary additivity**: if `U₁, U₂ ⊆ U` are disjoint open subsets covering `{x ∈ U | f x = x}`,
then `anrFixedPointIndex f U = anrFixedPointIndex f U₁ + anrFixedPointIndex f U₂`. -/
theorem anrFixedPointIndex_additivity (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    {f : A → A} {U U₁ U₂ : Set A} (hf : IsCompactAdmissibleMapOn f U)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hsub₁ : U₁ ⊆ U) (hsub₂ : U₂ ⊆ U)
    (hdisj : Disjoint U₁ U₂) (hcov : {x ∈ U | f x = x} ⊆ U₁ ∪ U₂) :
    anrFixedPointIndex f U = anrFixedPointIndex f U₁ + anrFixedPointIndex f U₂ := by
  obtain ⟨E, _, _, N, hN, ι, hι, hrange, r, hr⟩ := exists_anr_presentation hA
  rw [anrFixedPointIndex_eq_liftBetween hA hN hι hrange r hr hf,
    anrFixedPointIndex_eq_liftBetween hA hN hι hrange r hr
      (hf.of_subset_union_disjoint_left hU₁ hU₂ hsub₁ hdisj hcov),
    anrFixedPointIndex_eq_liftBetween hA hN hι hrange r hr
      (hf.of_subset_union_disjoint_left hU₂ hU₁ hsub₂ hdisj.symm (by rwa [union_comm]))]
  exact leraySchauderIndex_additivity (isCompactAdmissibleOn_liftBetween hN hι hrange r hr hf)
    (isOpen_liftDom hN r hU₁) (isOpen_liftDom hN r hU₂)
    (fun _ ⟨he, hr1⟩ ↦ ⟨he, hsub₁ hr1⟩) (fun _ ⟨he, hr2⟩ ↦ ⟨he, hsub₂ hr2⟩)
    (disjoint_left.mpr fun _ ⟨_, hr1⟩ ⟨_, hr2⟩ ↦ disjoint_left.mp hdisj hr1 hr2)
    fun _ ⟨⟨he, hru⟩, hfe⟩ ↦ (hcov ⟨hru, fixedPoint_retract_of_liftBetween hrange r hr he hfe⟩).imp
      (fun h1 ↦ ⟨he, h1⟩) (fun h2 ↦ ⟨he, h2⟩)

/-- **Finite `Finset` additivity** of `anrFixedPointIndex`. -/
theorem anrFixedPointIndex_eq_sum {ι : Type*} (s : Finset ι)
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A) {f : A → A} {U : Set A}
    {U_fam : ι → Set A} (hf : IsCompactAdmissibleMapOn f U)
    (hopen : ∀ i ∈ s, IsOpen (U_fam i)) (hsub : ∀ i ∈ s, U_fam i ⊆ U)
    (hdisj : (s : Set ι).Pairwise (Disjoint on U_fam))
    (hcov : {x ∈ U | f x = x} ⊆ ⋃ i ∈ s, U_fam i) :
    anrFixedPointIndex f U = ∑ i ∈ s, anrFixedPointIndex f (U_fam i) := by
  induction s using Finset.cons_induction generalizing U with
  | empty =>
    rw [Finset.sum_empty, anrFixedPointIndex_excision hA hf isOpen_empty (empty_subset U)
      (by simpa using hcov), anrFixedPointIndex_empty]
  | cons a s has ih =>
    let W := ⋃ i ∈ s, U_fam i
    have ha : a ∈ Finset.cons a s has := Finset.mem_cons_self a s
    have hs : ∀ i ∈ s, i ∈ Finset.cons a s has := fun _ hi ↦ Finset.mem_cons_of_mem hi
    have hVo := hopen a ha; have hWo : IsOpen W := isOpen_biUnion fun i hi ↦ hopen i (hs i hi)
    have hWs : W ⊆ U := iUnion₂_subset fun i hi ↦ hsub i (hs i hi)
    have hVWd : Disjoint (U_fam a) W := disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj ha (hs i hi) (ne_of_mem_of_not_mem hi has).symm
    have hcov_VW : {x ∈ U | f x = x} ⊆ U_fam a ∪ W := hcov.trans fun x hx ↦ by
      rcases mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
      exact (Finset.mem_cons.mp hi).elim (fun h ↦ Or.inl (h ▸ hxi))
        (fun his ↦ Or.inr (mem_iUnion₂.mpr ⟨i, his, hxi⟩))
    rw [Finset.sum_cons, anrFixedPointIndex_additivity hA hf hVo hWo (hsub a ha) hWs hVWd hcov_VW,
      ih (hf.of_subset_union_disjoint_left hWo hVo hWs hVWd.symm (by rwa [union_comm]))
        (fun i hi ↦ hopen i (hs i hi)) (fun _ hi ↦ subset_biUnion_of_mem hi)
        (hdisj.mono (Finset.coe_subset.mpr (Finset.subset_cons has))) fun _ hx ↦ hx.1]

/-- **Homotopy invariance** of `anrFixedPointIndex` along a compact-admissible homotopy. -/
theorem anrFixedPointIndex_homotopy (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    {H : ℝ → A → A} {U : Set A} (hH : IsCompactAdmissibleMapHomotopyOn H U) :
    anrFixedPointIndex (H 0) U = anrFixedPointIndex (H 1) U := by
  have : MetrizableSpace A := hA.metrizableSpace
  obtain ⟨E, _, _, N, hN, ι, hι, hrange, r, hr⟩ := exists_anr_presentation hA
  let H_E : ℝ → E → E := fun t e ↦ liftBetween ι r (H t) e
  rw [anrFixedPointIndex_eq_liftBetween hA hN hι hrange r hr (hH.at_mem ⟨le_rfl, zero_le_one⟩),
    anrFixedPointIndex_eq_liftBetween hA hN hι hrange r hr (hH.at_mem ⟨zero_le_one, le_rfl⟩)]
  refine leraySchauderIndex_homotopy (H := H_E) (U := liftDom r U)
    ⟨isOpen_liftDom hN r hH.1, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hι.continuous.comp (hH.2.1.comp_continuous
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (r.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
      fun p ↦ ⟨p.2.1, p.2.2.2⟩)).congr fun p ↦ (liftBetween_of_mem ι r (H p.1.1) p.2.2.1).symm
  · exact isCompact_closure_of_image_subset hι.continuous hH.2.2.1
      fun _ ⟨⟨t, e⟩, ⟨ht, he, hru⟩, hEq⟩ ↦
        ⟨H t (r ⟨e, he⟩), subset_closure ⟨(t, r ⟨e, he⟩), ⟨ht, hru⟩, rfl⟩,
          (liftBetween_of_mem ι r (H t) he).symm.trans hEq⟩
  · have hfix_eq : {e ∈ liftDom r U | ∃ t ∈ Icc (0 : ℝ) 1, H_E t e = e} =
        ι '' {x ∈ U | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x} := by
      ext e; constructor
      · rintro ⟨⟨he, hru⟩, t, ht, hfe⟩
        have hfx := fixedPoint_retract_of_liftBetween hrange r hr he hfe
        change liftBetween ι r (H t) e = e at hfe; rw [liftBetween_of_mem ι r (H t) he] at hfe
        exact ⟨r ⟨e, he⟩, ⟨hru, t, ht, hfx⟩, by rwa [hfx] at hfe⟩
      · rintro ⟨x, ⟨hxU, t, ht, hfx⟩, rfl⟩
        have hixN : ι x ∈ N := hrange ⟨x, rfl⟩
        exact ⟨⟨hixN, by simpa [hr x] using hxU⟩, t, ht,
          by change liftBetween ι r (H t) (ι x) = ι x
             rw [liftBetween_of_mem ι r (H t) hixN, hr x, hfx]⟩
    exact hfix_eq ▸ hH.2.2.2.image hι.continuous

end ANRProperties

/-! ### 4. Commutativity, Conjugation, Retraction Invariance, and Convex Normalization -/

section CommutativityAndTransfers

private lemma fixedPoints_comp_image {A : Type u} {A' : Type v} {U : Set A} {U' : Set A'}
    {α : A → A'} {β : A' → A} :
    α '' {x ∈ U ∩ α ⁻¹' U' | β (α x) = x} = {y ∈ U' ∩ β ⁻¹' U | α (β y) = y} := by
  ext y; constructor
  · rintro ⟨x, ⟨⟨hxU, hαx⟩, hfix⟩, rfl⟩
    exact ⟨⟨hαx, by change β (α x) ∈ U; rwa [hfix]⟩, congrArg α hfix⟩
  · rintro ⟨⟨hyU', hβy⟩, hfix⟩
    exact ⟨β y, ⟨⟨hβy, by change α (β y) ∈ U'; rwa [hfix]⟩, congrArg β hfix⟩, hfix⟩

/-- **Single-factor compact commutativity (left factor compact)** for `anrFixedPointIndex`:
given continuous `α : U → A'` and `β : U' → A` between metrizable ANRs with `α` compact on
`V := U ∩ α ⁻¹' U'` and `(β ∘ α, V)` and `(α ∘ β, V')` compact-admissible,
`anrFixedPointIndex (β ∘ α) V = anrFixedPointIndex (α ∘ β) V'`. -/
theorem anrFixedPointIndex_comp_eq_of_left_compact {A : Type u} {A' : Type v}
    [TopologicalSpace A] [TopologicalSpace A']
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    (hA' : IsAbsoluteNeighborhoodRetractForMetrizable A')
    {U : Set A} {U' : Set A'} {α : A → A'} {β : A' → A}
    (hU : IsOpen U) (hU' : IsOpen U') (hα : ContinuousOn α U) (hβ : ContinuousOn β U')
    (hα_comp : IsCompact (closure (α '' (U ∩ α ⁻¹' U'))))
    (hβα_adm : IsCompactAdmissibleMapOn (β ∘ α) (U ∩ α ⁻¹' U'))
    (hαβ_adm : IsCompactAdmissibleMapOn (α ∘ β) (U' ∩ β ⁻¹' U)) :
    anrFixedPointIndex (β ∘ α) (U ∩ α ⁻¹' U') = anrFixedPointIndex (α ∘ β) (U' ∩ β ⁻¹' U) := by
  obtain ⟨E₁, _, _, N₁, hN₁, ι₁, hι₁, hrange₁, r₁, hr₁⟩ := exists_anr_presentation hA
  obtain ⟨E₂, _, _, N₂, hN₂, ι₂, hι₂, hrange₂, r₂, hr₂⟩ := exists_anr_presentation hA'
  rw [anrFixedPointIndex_eq_liftBetween hA hN₁ hι₁ hrange₁ r₁ hr₁ hβα_adm,
    anrFixedPointIndex_eq_liftBetween hA' hN₂ hι₂ hrange₂ r₂ hr₂ hαβ_adm]
  exact leraySchauderIndex_liftBetween_comp_eq hN₁ hι₁.continuous hrange₁ r₁ hr₁ hN₂ hι₂.continuous
    hrange₂ r₂ hr₂ hU hU' hα hβ hα_comp
    (isCompactAdmissibleOn_liftBetween hN₁ hι₁ hrange₁ r₁ hr₁ hβα_adm)
    (isCompactAdmissibleOn_liftBetween hN₂ hι₂ hrange₂ r₂ hr₂ hαβ_adm)

private lemma comp_locallyCompact_and_eq_of_left_compact {A : Type u} {A' : Type v}
    [TopologicalSpace A] [TopologicalSpace A']
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    (hA' : IsAbsoluteNeighborhoodRetractForMetrizable A')
    {U : Set A} {U' : Set A'} {α : A → A'} {β : A' → A}
    (hU : IsOpen U) (hU' : IsOpen U') (hα : ContinuousOn α U) (hβ : ContinuousOn β U')
    (hα_comp : IsCompact (closure (α '' (U ∩ α ⁻¹' U'))))
    (hfix : IsCompact {x ∈ U ∩ α ⁻¹' U' | β (α x) = x} ∨
      IsCompact {y ∈ U' ∩ β ⁻¹' U | α (β y) = y}) :
    IsLocallyCompactAdmissibleMapOn (β ∘ α) (U ∩ α ⁻¹' U') ∧
      IsLocallyCompactAdmissibleMapOn (α ∘ β) (U' ∩ β ⁻¹' U) ∧
      anrFixedPointIndex (β ∘ α) (U ∩ α ⁻¹' U') =
        anrFixedPointIndex (α ∘ β) (U' ∩ β ⁻¹' U) := by
  have : MetrizableSpace A := hA.metrizableSpace
  have : MetrizableSpace A' := hA'.metrizableSpace
  let V : Set A := U ∩ α ⁻¹' U'; let V' : Set A' := U' ∩ β ⁻¹' U
  have hV_o : IsOpen V := hα.isOpen_inter_preimage hU hU'
  have hV'_o : IsOpen V' := hβ.isOpen_inter_preimage hU' hU
  have hαV := hα.mono (inter_subset_left (t := α ⁻¹' U'))
  have hβV' := hβ.mono (inter_subset_left (t := β ⁻¹' U))
  have hβα_c : ContinuousOn (β ∘ α) V := hβ.comp hαV inter_subset_right
  have hαβ_c : ContinuousOn (α ∘ β) V' := hα.comp hβV' inter_subset_right
  have hfix_pair : IsCompact {x ∈ V | β (α x) = x} ∧ IsCompact {y ∈ V' | α (β y) = y} :=
    hfix.elim
      (fun h1 ↦ ⟨h1, fixedPoints_comp_image ▸ h1.image_of_continuousOn (hαV.mono fun _ hx ↦ hx.1)⟩)
      (fun h2 ↦ ⟨fixedPoints_comp_image ▸ h2.image_of_continuousOn (hβV'.mono fun _ hy ↦ hy.1), h2⟩)
  obtain ⟨O', hO'_o, hF'_O', hclO'⟩ := hfix_pair.2.exists_isOpen_closure_subset
    (hV'_o.mem_nhdsSet.mpr fun _ hy ↦ hy.1)
  have hclO'_U' : closure O' ⊆ U' := hclO'.trans inter_subset_left
  let W : Set A := U ∩ α ⁻¹' O'
  have hW_o : IsOpen W := hα.isOpen_inter_preimage hU hO'_o
  have hWV : W ⊆ V := inter_subset_inter_right U (preimage_mono (subset_closure.trans hclO'_U'))
  have hFW : {x ∈ V | β (α x) = x} ⊆ W := fun x ⟨hxV, hfx⟩ ↦
    ⟨hxV.1, hF'_O' (fixedPoints_comp_image ▸ ⟨x, ⟨hxV, hfx⟩, rfl⟩)⟩
  have hK' : IsCompact (closure (α '' W)) := hα_comp.of_isClosed_subset isClosed_closure
    (closure_mono (image_mono hWV))
  have hK'_sub : closure (α '' W) ⊆ U' :=
    (closure_mono (image_subset_iff.mpr inter_subset_right)).trans hclO'_U'
  have hβα_W_comp : IsCompact (closure ((β ∘ α) '' W)) :=
    (hK'.image_of_continuousOn (hβ.mono hK'_sub)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ ⟨x, hxW, hEq⟩ ↦ ⟨α x, subset_closure ⟨x, hxW, rfl⟩, hEq⟩)
        (hK'.image_of_continuousOn (hβ.mono hK'_sub)).isClosed)
  let W₂ : Set A' := O' ∩ β ⁻¹' W
  have hW₂_o : IsOpen W₂ :=
    (hβ.mono (subset_closure.trans hclO'_U')).isOpen_inter_preimage hO'_o hW_o
  have hW₂_V' : W₂ ⊆ V' := fun _ ⟨hyO', hβy⟩ ↦ ⟨hclO'_U' (subset_closure hyO'), hβy.1⟩
  have hF'_W₂ : {y ∈ V' | α (β y) = y} ⊆ W₂ := fun y ⟨hyV', hfy⟩ ↦
    ⟨hF'_O' ⟨hyV', hfy⟩, hyV'.2, by change α (β y) ∈ O'; rw [hfy]; exact hF'_O' ⟨hyV', hfy⟩⟩
  have hαβ_W₂_comp : IsCompact (closure ((α ∘ β) '' W₂)) :=
    hK'.of_isClosed_subset isClosed_closure
      (closure_mono fun _ ⟨y, ⟨_, hβy⟩, hEq⟩ ↦ ⟨β y, hβy, hEq⟩)
  have hloc₁ : IsLocallyCompactAdmissibleMapOn (β ∘ α) V :=
    ⟨hV_o, hβα_c, hfix_pair.1, W, hW_o, hWV, hFW, hβα_W_comp⟩
  have hloc₂ : IsLocallyCompactAdmissibleMapOn (α ∘ β) V' :=
    ⟨hV'_o, hαβ_c, hfix_pair.2, W₂, hW₂_o, hW₂_V', hF'_W₂, hαβ_W₂_comp⟩
  have hdom_W : W ∩ α ⁻¹' O' = W := inter_eq_left.mpr inter_subset_right
  have hW_adm : IsCompactAdmissibleMapOn (β ∘ α) W :=
    ⟨hW_o, hβα_c.mono hWV, hβα_W_comp,
      (Set.ext fun _ ↦ ⟨fun ⟨hxW, hfx⟩ ↦ ⟨hWV hxW, hfx⟩, fun hx ↦ ⟨hFW hx, hx.2⟩⟩ :
        {x ∈ W | β (α x) = x} = {x ∈ V | β (α x) = x}) ▸ hfix_pair.1⟩
  have hW₂_adm : IsCompactAdmissibleMapOn (α ∘ β) W₂ :=
    ⟨hW₂_o, hαβ_c.mono hW₂_V', hαβ_W₂_comp,
      (Set.ext fun _ ↦ ⟨fun ⟨hyW, hfy⟩ ↦ ⟨hW₂_V' hyW, hfy⟩, fun hy ↦ ⟨hF'_W₂ hy, hy.2⟩⟩ :
        {y ∈ W₂ | α (β y) = y} = {y ∈ V' | α (β y) = y}) ▸ hfix_pair.2⟩
  have hcomp := anrFixedPointIndex_comp_eq_of_left_compact hA hA' hW_o hO'_o
    (hα.mono inter_subset_left) (hβ.mono (subset_closure.trans hclO'_U'))
    (hdom_W.symm ▸ hK') (hdom_W.symm ▸ hW_adm) hW₂_adm
  rw [hdom_W] at hcomp
  exact ⟨hloc₁, hloc₂, (anrFixedPointIndex_excision_of_locallyCompact hA hloc₁ hW_o hWV hFW).trans
    (hcomp.trans (anrFixedPointIndex_excision_of_locallyCompact hA' hloc₂ hW₂_o hW₂_V'
      hF'_W₂).symm)⟩

/-- **Symmetric commutativity (Granas–Leray–Schauder, exact hypotheses)**: for metrizable ANRs
`A, A'`, open `U ⊆ A`, `U' ⊆ A'`, and continuous `α : U → A'`, `β : U' → A` such that at least one
of `α` or `β` is compact on the overlap (`V := U ∩ α ⁻¹' U'` or `V' := U' ∩ β ⁻¹' U`) and at least
one of `β ∘ α` or `α ∘ β` has compact fixed-point set on `V` or `V'`, both compositions are
locally-compact admissible and `anrFixedPointIndex (β ∘ α) V = anrFixedPointIndex (α ∘ β) V'`. -/
theorem anrFixedPointIndex_comp_eq {A : Type u} {A' : Type v}
    [TopologicalSpace A] [TopologicalSpace A']
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    (hA' : IsAbsoluteNeighborhoodRetractForMetrizable A')
    {U : Set A} {U' : Set A'} {α : A → A'} {β : A' → A}
    (hU : IsOpen U) (hU' : IsOpen U') (hα : ContinuousOn α U) (hβ : ContinuousOn β U')
    (hcomp : IsCompact (closure (α '' (U ∩ α ⁻¹' U'))) ∨
      IsCompact (closure (β '' (U' ∩ β ⁻¹' U))))
    (hfix : IsCompact {x ∈ U ∩ α ⁻¹' U' | β (α x) = x} ∨
      IsCompact {y ∈ U' ∩ β ⁻¹' U | α (β y) = y}) :
    IsLocallyCompactAdmissibleMapOn (β ∘ α) (U ∩ α ⁻¹' U') ∧
      IsLocallyCompactAdmissibleMapOn (α ∘ β) (U' ∩ β ⁻¹' U) ∧
      anrFixedPointIndex (β ∘ α) (U ∩ α ⁻¹' U') =
        anrFixedPointIndex (α ∘ β) (U' ∩ β ⁻¹' U) := by
  rcases hcomp with hα_comp | hβ_comp
  · exact comp_locallyCompact_and_eq_of_left_compact hA hA' hU hU' hα hβ hα_comp hfix
  · obtain ⟨hloc₂, hloc₁, heq⟩ :=
      comp_locallyCompact_and_eq_of_left_compact hA' hA hU' hU hβ hα hβ_comp hfix.symm
    exact ⟨hloc₁, hloc₂, heq.symm⟩

/-- **Symmetric commutativity with target-closure containment**: if either `closure (α '' U)` is a
compact subset of `U'` or `closure (β '' U')` is a compact subset of `U`, and either composition
has compact fixed-point locus, then both compositions are globally compact-admissible and
`anrFixedPointIndex (β ∘ α) V = anrFixedPointIndex (α ∘ β) V'`. -/
theorem anrFixedPointIndex_comp_eq_of_closure_subset {A : Type u} {A' : Type v}
    [TopologicalSpace A] [TopologicalSpace A']
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    (hA' : IsAbsoluteNeighborhoodRetractForMetrizable A')
    {U : Set A} {U' : Set A'} {α : A → A'} {β : A' → A}
    (hU : IsOpen U) (hU' : IsOpen U') (hα : ContinuousOn α U) (hβ : ContinuousOn β U')
    (hcomp : (IsCompact (closure (α '' U)) ∧ closure (α '' U) ⊆ U') ∨
      (IsCompact (closure (β '' U')) ∧ closure (β '' U') ⊆ U))
    (hfix : IsCompact {x ∈ U ∩ α ⁻¹' U' | β (α x) = x} ∨
      IsCompact {y ∈ U' ∩ β ⁻¹' U | α (β y) = y}) :
    IsCompactAdmissibleMapOn (β ∘ α) (U ∩ α ⁻¹' U') ∧
      IsCompactAdmissibleMapOn (α ∘ β) (U' ∩ β ⁻¹' U) ∧
      anrFixedPointIndex (β ∘ α) (U ∩ α ⁻¹' U') =
        anrFixedPointIndex (α ∘ β) (U' ∩ β ⁻¹' U) := by
  have : MetrizableSpace A := hA.metrizableSpace
  have : MetrizableSpace A' := hA'.metrizableSpace
  rcases hcomp with ⟨hαc, hαsub⟩ | ⟨hβc, hβsub⟩
  · have hK := hαc.image_of_continuousOn (hβ.mono hαsub)
    obtain ⟨hloc₁, hloc₂, heq⟩ := anrFixedPointIndex_comp_eq hA hA' hU hU' hα hβ
      (Or.inl (hαc.of_isClosed_subset isClosed_closure
        (closure_mono (image_mono inter_subset_left)))) hfix
    exact ⟨⟨hloc₁.1, hloc₁.2.1, hK.of_isClosed_subset isClosed_closure (closure_minimal
        (fun _ ⟨x, ⟨hxU, _⟩, hEq⟩ ↦ ⟨α x, subset_closure ⟨x, hxU, rfl⟩, hEq⟩) hK.isClosed),
        hloc₁.2.2.1⟩,
      ⟨hloc₂.1, hloc₂.2.1, hαc.of_isClosed_subset isClosed_closure
        (closure_mono fun _ ⟨y, ⟨_, hy⟩, hEq⟩ ↦ ⟨β y, hy, hEq⟩), hloc₂.2.2.1⟩, heq⟩
  · have hK := hβc.image_of_continuousOn (hα.mono hβsub)
    obtain ⟨hloc₁, hloc₂, heq⟩ := anrFixedPointIndex_comp_eq hA hA' hU hU' hα hβ
      (Or.inr (hβc.of_isClosed_subset isClosed_closure
        (closure_mono (image_mono inter_subset_left)))) hfix
    exact ⟨⟨hloc₁.1, hloc₁.2.1, hβc.of_isClosed_subset isClosed_closure
        (closure_mono fun _ ⟨x, ⟨_, hx⟩, hEq⟩ ↦ ⟨α x, hx, hEq⟩), hloc₁.2.2.1⟩,
      ⟨hloc₂.1, hloc₂.2.1, hK.of_isClosed_subset isClosed_closure (closure_minimal
        (fun _ ⟨y, ⟨hyU', _⟩, hEq⟩ ↦ ⟨β y, subset_closure ⟨y, hyU', rfl⟩, hEq⟩) hK.isClosed),
        hloc₂.2.2.1⟩, heq⟩

/-- **Local-inverse conjugation (exact Granas hypotheses)**: if `β : U' → U` has continuous inverse
`β_inv : U → U'` between open subsets of metrizable ANRs `A, A'`, and `f : A → A` is
compact-admissible on `U`, then `f` is compact-admissible on `V := U ∩ f ⁻¹' U`, `β_inv ∘ f ∘ β` is
locally-compact admissible on `V' := U' ∩ (f ∘ β) ⁻¹' U` (with zero extra compactness hypotheses on
`β_inv ∘ f ∘ β`), and `anrFixedPointIndex (β_inv ∘ f ∘ β) V' = anrFixedPointIndex f V =
anrFixedPointIndex f U`. -/
theorem anrFixedPointIndex_conj_of_local_inv {A : Type u} {A' : Type v}
    [TopologicalSpace A] [TopologicalSpace A']
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    (hA' : IsAbsoluteNeighborhoodRetractForMetrizable A')
    {U : Set A} {U' : Set A'} {f : A → A} {β : A' → A} {β_inv : A → A'}
    (hU : IsOpen U) (hU' : IsOpen U') (hf : IsCompactAdmissibleMapOn f U)
    (hβ_cont : ContinuousOn β U') (hβ_inv_cont : ContinuousOn β_inv U)
    (hβ_maps : MapsTo β U' U) (hβ_inv_maps : MapsTo β_inv U U')
    (hright : ∀ x ∈ U, β (β_inv x) = x) :
    IsCompactAdmissibleMapOn f (U ∩ f ⁻¹' U) ∧
      IsLocallyCompactAdmissibleMapOn (β_inv ∘ f ∘ β) (U' ∩ (f ∘ β) ⁻¹' U) ∧
      anrFixedPointIndex (β_inv ∘ f ∘ β) (U' ∩ (f ∘ β) ⁻¹' U) =
        anrFixedPointIndex f (U ∩ f ⁻¹' U) ∧
      anrFixedPointIndex (β_inv ∘ f ∘ β) (U' ∩ (f ∘ β) ⁻¹' U) = anrFixedPointIndex f U := by
  let V : Set A := U ∩ f ⁻¹' U; let V' : Set A' := U' ∩ (f ∘ β) ⁻¹' U
  have hV_o : IsOpen V := hf.2.1.isOpen_inter_preimage hU hU
  have hfix_sub : {x ∈ U | f x = x} ⊆ V := fun _ ⟨hxU, hfx⟩ ↦ ⟨hxU, by rwa [mem_preimage, hfx]⟩
  have hdom_U : U ∩ β_inv ⁻¹' U' = U := inter_eq_left.mpr hβ_inv_maps
  have hα_cont : ContinuousOn (f ∘ β) U' := hf.2.1.comp hβ_cont hβ_maps
  have hα_comp : IsCompact (closure ((f ∘ β) '' V')) := hf.2.2.1.of_isClosed_subset isClosed_closure
    (closure_mono fun _ ⟨y, ⟨hyU', _⟩, hEq⟩ ↦ ⟨β y, hβ_maps hyU', hEq⟩)
  have hf_eq : EqOn ((f ∘ β) ∘ β_inv) f U := fun x hxU ↦ by
    change f (β (β_inv x)) = f x; rw [hright x hxU]
  have hfix_Eq : {x ∈ U | (f ∘ β) (β_inv x) = x} = {x ∈ U | f x = x} :=
    Set.ext fun x ↦ ⟨fun ⟨hxU, hfx⟩ ↦ ⟨hxU, (hf_eq hxU).symm.trans hfx⟩,
      fun ⟨hxU, hfx⟩ ↦ ⟨hxU, (hf_eq hxU).trans hfx⟩⟩
  obtain ⟨hconj_loc, -, hcomp⟩ := anrFixedPointIndex_comp_eq hA' hA hU' hU hα_cont hβ_inv_cont
    (Or.inl hα_comp) (Or.inr (hdom_U.symm ▸ hfix_Eq.symm ▸ hf.2.2.2))
  rw [hdom_U] at hcomp
  have heq_U := hcomp.trans (anrFixedPointIndex_congr_eqOn hf_eq)
  exact ⟨hf.excision hV_o inter_subset_left hfix_sub, hconj_loc,
    heq_U.trans (anrFixedPointIndex_excision hA hf hV_o inter_subset_left hfix_sub), heq_U⟩

/-- **Local-inverse conjugation with globally continuous projection**: when `π : A → A'` is
globally continuous and restricts to a right-invertible map from open `U ⊆ A` onto `U' ⊆ A'` with
continuous local section `s : U' → U` (`s ∘ π = id` on `U`), any compact-admissible `(f, U)` on `A`
induces a globally compact-admissible `π ∘ f ∘ s` on `V' := U' ∩ (f ∘ s) ⁻¹' U` with equal
fixed-point index. -/
theorem anrFixedPointIndex_conj_of_continuous_inv {A : Type u} {A' : Type v}
    [TopologicalSpace A] [TopologicalSpace A']
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    (hA' : IsAbsoluteNeighborhoodRetractForMetrizable A')
    {U : Set A} {U' : Set A'} {f : A → A} {s : A' → A} {π : A → A'}
    (hU : IsOpen U) (hU' : IsOpen U') (hf : IsCompactAdmissibleMapOn f U)
    (hs_cont : ContinuousOn s U') (hπ_cont : Continuous π)
    (hs_maps : MapsTo s U' U) (hπ_maps : MapsTo π U U')
    (hright : ∀ x ∈ U, s (π x) = x) :
    IsCompactAdmissibleMapOn (π ∘ f ∘ s) (U' ∩ (f ∘ s) ⁻¹' U) ∧
      anrFixedPointIndex (π ∘ f ∘ s) (U' ∩ (f ∘ s) ⁻¹' U) = anrFixedPointIndex f U := by
  have : MetrizableSpace A' := hA'.metrizableSpace
  obtain ⟨-, hloc, -, heq⟩ := anrFixedPointIndex_conj_of_local_inv hA hA' hU hU' hf hs_cont
    hπ_cont.continuousOn hs_maps hπ_maps hright
  exact ⟨⟨hloc.1, hloc.2.1, isCompact_closure_of_image_subset hπ_cont hf.2.2.1
      fun _ ⟨y, ⟨hyU', _⟩, hEq⟩ ↦ ⟨f (s y), subset_closure ⟨s y, hs_maps hyU', rfl⟩, hEq⟩,
      hloc.2.2.1⟩, heq⟩

/-- **Retraction invariance between metrizable ANRs**: if `q : M → A` is a continuous retraction
of a metrizable ANR `M` onto a metrizable ANR `A` with continuous section `j : A → M`
(`q ∘ j = id`), then `(j ∘ f ∘ q, q ⁻¹' U)` is compact-admissible and has the same index as
`(f, U)`. -/
theorem anrFixedPointIndex_retract_eq {A : Type u} {M : Type v}
    [TopologicalSpace A] [TopologicalSpace M]
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    (hM : IsAbsoluteNeighborhoodRetractForMetrizable M)
    {j : A → M} {q : M → A} (hj : Continuous j) (hq : Continuous q) (hqj : ∀ a : A, q (j a) = a)
    {f : A → A} {U : Set A} (hf : IsCompactAdmissibleMapOn f U) :
    IsCompactAdmissibleMapOn (j ∘ f ∘ q) (q ⁻¹' U) ∧
      anrFixedPointIndex (j ∘ f ∘ q) (q ⁻¹' U) = anrFixedPointIndex f U := by
  have : MetrizableSpace M := hM.metrizableSpace
  have hfix_M : IsCompact {m ∈ q ⁻¹' U | j (f (q m)) = m} := by
    have hEq : {m ∈ q ⁻¹' U | j (f (q m)) = m} = j '' {x ∈ U | f x = x} := by
      ext m; constructor
      · rintro ⟨hm, hfix⟩
        have hfx : f (q m) = q m := by have h := congrArg q hfix; rwa [hqj] at h
        exact ⟨q m, ⟨hm, hfx⟩, by rwa [hfx] at hfix⟩
      · rintro ⟨x, ⟨hxU, hfx⟩, rfl⟩; exact ⟨by simpa [hqj] using hxU, by simp [hqj, hfx]⟩
    exact hEq ▸ hf.2.2.2.image hj
  have hadm_M : IsCompactAdmissibleMapOn (j ∘ f ∘ q) (q ⁻¹' U) :=
    ⟨hf.1.preimage hq, hj.comp_continuousOn (hf.2.1.comp hq.continuousOn (mapsTo_preimage _ _)),
      isCompact_closure_of_image_subset hj hf.2.2.1
        fun _ ⟨m, hm, hEq⟩ ↦ ⟨f (q m), subset_closure ⟨q m, hm, rfl⟩, hEq⟩, hfix_M⟩
  have hdom₁ : U ∩ (j ∘ f) ⁻¹' univ = U := by ext; simp
  have hdom₂ : univ ∩ q ⁻¹' U = q ⁻¹' U := univ_inter _
  have hqf_eq : EqOn (q ∘ (j ∘ f)) f U := fun x _ ↦ hqj (f x)
  have hcomp := anrFixedPointIndex_comp_eq_of_left_compact hA hM hf.1 isOpen_univ
    (hj.comp_continuousOn hf.2.1) hq.continuousOn
    (hdom₁.symm ▸ isCompact_closure_of_image_subset hj hf.2.2.1
      fun _ ⟨x, hx, hEq⟩ ↦ ⟨f x, subset_closure ⟨x, hx, rfl⟩, hEq⟩)
    (hdom₁.symm ▸ hf.congr_eqOn hqf_eq.symm) (hdom₂.symm ▸ hadm_M)
  rw [hdom₁, hdom₂] at hcomp
  exact ⟨hadm_M, hcomp.symm.trans (anrFixedPointIndex_congr_eqOn hqf_eq)⟩

/-- **Homeomorphism conjugation**: for a homeomorphism `e : A' ≃ₜ A` between metrizable ANRs and
compact-admissible `(f, U)` on `A`, `anrFixedPointIndex (e.symm ∘ f ∘ e) (e ⁻¹' U) =
anrFixedPointIndex f U`. -/
theorem anrFixedPointIndex_conj_homeomorph {A : Type u} {A' : Type v}
    [TopologicalSpace A] [TopologicalSpace A']
    (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    (hA' : IsAbsoluteNeighborhoodRetractForMetrizable A')
    (e : A' ≃ₜ A) {f : A → A} {U : Set A} (hf : IsCompactAdmissibleMapOn f U) :
    IsCompactAdmissibleMapOn (e.symm ∘ f ∘ e) (e ⁻¹' U) ∧
      anrFixedPointIndex (e.symm ∘ f ∘ e) (e ⁻¹' U) = anrFixedPointIndex f U :=
  anrFixedPointIndex_retract_eq hA hA' e.symm.continuous e.continuous e.apply_symm_apply hf

/-- **Global normalization on compact contractible metrizable ANRs**: every continuous self-map `T`
of a compact contractible metrizable ANR `K` has `anrFixedPointIndex T Set.univ = 1`. -/
theorem anrFixedPointIndex_univ_eq_one_of_contractible {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [ContractibleSpace K]
    (hK : IsAbsoluteNeighborhoodRetractForMetrizable K) {T : K → K} (hT : Continuous T) :
    IsCompactAdmissibleMapOn T Set.univ ∧ anrFixedPointIndex T Set.univ = 1 := by
  have : MetrizableSpace K := hK.metrizableSpace
  have hT_adm : IsCompactAdmissibleMapOn T Set.univ :=
    ⟨isOpen_univ, hT.continuousOn, isClosed_closure.isCompact,
      ((by ext x; simp : {x ∈ (univ : Set K) | T x = x} = {x : K | T x = x}) ▸
        (isClosed_eq hT continuous_id).isCompact)⟩
  obtain ⟨k₀, ⟨H_id, hH0, hH1⟩⟩ := id_nullhomotopic K
  let H : ℝ → K → K := fun t x ↦ H_id (projIcc 0 1 zero_le_one t, T x)
  have hH_cont : Continuous fun p : ℝ × K ↦ H p.1 p.2 :=
    H_id.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk (hT.comp continuous_snd))
  have hH_adm : IsCompactAdmissibleMapHomotopyOn H Set.univ := by
    refine ⟨isOpen_univ, hH_cont.continuousOn, isClosed_closure.isCompact, ?_⟩
    have hEq : {x ∈ (univ : Set K) | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x} =
        Prod.snd '' ((Icc (0 : ℝ) 1 ×ˢ univ) ∩ {p : ℝ × K | H p.1 p.2 = p.2}) := by
      ext x; exact ⟨fun ⟨_, t, ht, hfix⟩ ↦ ⟨(t, x), ⟨⟨ht, trivial⟩, hfix⟩, rfl⟩,
        fun ⟨⟨t, _⟩, ⟨⟨ht, _⟩, hfix⟩, hEq⟩ ↦ ⟨trivial, t, ht, hEq ▸ hfix⟩⟩
    exact hEq ▸ ((isCompact_Icc.prod isCompact_univ).inter_right
      (isClosed_eq hH_cont continuous_snd)).image continuous_snd
  have h0 : EqOn (H 0) T Set.univ := fun x _ ↦ by
    change H_id (projIcc 0 1 zero_le_one 0, T x) = T x
    rw [show projIcc 0 1 zero_le_one (0 : ℝ) = (0 : unitInterval) from projIcc_left zero_le_one]
    exact hH0 (T x)
  have h1 : EqOn (H 1) (fun _ ↦ k₀) Set.univ := fun x _ ↦ by
    change H_id (projIcc 0 1 zero_le_one 1, T x) = k₀
    rw [show projIcc 0 1 zero_le_one (1 : ℝ) = (1 : unitInterval) from projIcc_right zero_le_one]
    exact hH1 (T x)
  refine ⟨hT_adm, ?_⟩
  rw [← anrFixedPointIndex_congr_eqOn h0, anrFixedPointIndex_homotopy hK hH_adm,
    anrFixedPointIndex_congr_eqOn h1, anrFixedPointIndex_const_of_mem hK isOpen_univ (mem_univ k₀)]

/-- **Global normalization on nonempty compact convex metrizable subsets of locally convex spaces**:
every continuous self-map `T : K → K` has `anrFixedPointIndex T Set.univ = 1`. -/
theorem anrFixedPointIndex_univ_eq_one_of_convex {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} [MetrizableSpace ↥K] (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) {T : ↥K → ↥K} (hT : Continuous T) :
    IsCompactAdmissibleMapOn T Set.univ ∧ anrFixedPointIndex T Set.univ = 1 := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
  have : ContractibleSpace ↥K := hK_conv.contractibleSpace hK_ne
  exact anrFixedPointIndex_univ_eq_one_of_contractible
    (isAbsoluteNeighborhoodRetractForMetrizable_of_convex hK_conv) hT

end CommutativityAndTransfers

/-! ### 5. Domain-Authentic Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial positive witness on `ℝ`: constant `0` on `ball 0 1` has index `1`. -/
theorem isCompactAdmissibleMapOn_const_zero_ball :
    IsCompactAdmissibleMapOn (fun _ : ℝ ↦ (0 : ℝ)) (ball (0 : ℝ) 1) ∧
      anrFixedPointIndex (fun _ : ℝ ↦ (0 : ℝ)) (ball (0 : ℝ) 1) = 1 :=
  ⟨isCompactAdmissibleMapOn_const isOpen_ball 0,
    anrFixedPointIndex_const_of_mem
      (isAbsoluteRetractForMetrizable_of_normedSpace ℝ).isAbsoluteNeighborhoodRetractForMetrizable
      isOpen_ball (mem_ball_self zero_lt_one)⟩

/-- Nontrivial negative witness on `ℝ`: `id` is not compact-admissible on `ball 0 1`. -/
theorem not_isCompactAdmissibleMapOn_id_ball :
    ¬ IsCompactAdmissibleMapOn (id : ℝ → ℝ) (ball (0 : ℝ) 1) := not_isCompactAdmissibleOn_id_ball

/-- Nontrivial positive witness on `ℝ` for `IsLocallyCompactAdmissibleMapOn`. -/
theorem isLocallyCompactAdmissibleMapOn_const_zero_ball :
    IsLocallyCompactAdmissibleMapOn (fun _ : ℝ ↦ (0 : ℝ)) (ball (0 : ℝ) 1) :=
  isCompactAdmissibleMapOn_const_zero_ball.1.isLocallyCompactAdmissibleMapOn

/-- Nontrivial negative witness on `ℝ` for `IsLocallyCompactAdmissibleMapOn`: `id` has non-compact
fixed-point set `ball 0 1` on `ball 0 1`. -/
theorem not_isLocallyCompactAdmissibleMapOn_id_ball :
    ¬ IsLocallyCompactAdmissibleMapOn (id : ℝ → ℝ) (ball (0 : ℝ) 1) := fun h ↦
  not_isCompactAdmissibleOn_id_ball
    ⟨isOpen_ball, continuousOn_id, by simpa [closure_ball] using isCompact_closedBall (0 : ℝ) 1,
      h.2.2.1⟩

/-- Nontrivial positive witness on `ℝ` for `IsCompactAdmissibleMapHomotopyOn`. -/
theorem isCompactAdmissibleMapHomotopyOn_const_zero_ball :
    IsCompactAdmissibleMapHomotopyOn (fun _ _ : ℝ ↦ (0 : ℝ)) (ball (0 : ℝ) 1) :=
  isCompactAdmissibleHomotopyOn_const_zero_ball

/-- Nontrivial negative witness on `ℝ` for `IsCompactAdmissibleMapHomotopyOn`. -/
theorem not_isCompactAdmissibleMapHomotopyOn_id_ball :
    ¬ IsCompactAdmissibleMapHomotopyOn (fun _ : ℝ ↦ (id : ℝ → ℝ)) (ball (0 : ℝ) 1) :=
  not_isCompactAdmissibleHomotopyOn_id_ball

/-- Concrete positive witness on `[0, 1]`: `x ↦ 1 - x` has global `anrFixedPointIndex` equal to
`1`. -/
theorem anrFixedPointIndex_unitInterval_rev :
    anrFixedPointIndex (fun x : Icc (0 : ℝ) 1 ↦ (⟨1 - x.1, by
      constructor <;> linarith [x.2.1, x.2.2]⟩ : Icc (0 : ℝ) 1)) Set.univ = 1 :=
  (anrFixedPointIndex_univ_eq_one_of_convex ⟨0, left_mem_Icc.mpr zero_le_one⟩ isCompact_Icc
    (convex_Icc (0 : ℝ) 1) ((continuous_const.sub continuous_subtype_val).subtype_mk _)).2

/-- Concrete negative ANR witness: `anrFixedPointIndex` vanishes on `harmonicCompactum`. -/
theorem anrFixedPointIndex_harmonicCompactum_eq_zero (f : ↥harmonicCompactum → ↥harmonicCompactum)
    (U : Set ↥harmonicCompactum) : anrFixedPointIndex f U = 0 :=
  anrFixedPointIndex_of_not_anr not_isAbsoluteNeighborhoodRetractForMetrizable_harmonicCompactum f U

end Witnesses

end Dynamics
