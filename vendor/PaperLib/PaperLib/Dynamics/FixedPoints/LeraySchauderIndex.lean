module

public import PaperLib.Dynamics.FixedPoints.NeighborhoodRetract
public import PaperLib.Dynamics.FixedPoints.ProductDegree

import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Granas–Leray–Schauder Fixed-Point Index and Finite-Fixed-Point Approximation

Finite-dimensional normed fixed-point index via Euclidean extra-dimension compatibility and Dold
commutativity, Granas–Leray–Schauder index on open subsets of real normed spaces via Schauder
projections, and the smooth/Sard finite-fixed-point homotopy approximation theorem.

## Main declarations

- `Dynamics.finiteDimFixedPointIndex`, `Dynamics.finiteDimFixedPointIndex_eq_of_cle`,
  `Dynamics.finiteDimFixedPointIndex_comp_eq`,
  `Dynamics.finiteDimFixedPointIndex_subspace_reduction`.
- `Dynamics.IsCompactAdmissibleOn`, `Dynamics.IsCompactAdmissibleHomotopyOn`,
  `Dynamics.schauderProjection`, `Dynamics.leraySchauderIndex`,
  `Dynamics.leraySchauderIndex_comp_eq`,
  `Dynamics.exists_finite_fixedPoints_homotopy_of_isCompactAdmissibleOn`.
-/

@[expose] public section

namespace Dynamics

open Function Set Filter Topology Metric

section FiniteDimNormedIndex

private lemma isIterateAdmissiblePair_const_zero_univ (E : Type*) [Zero E] [TopologicalSpace E] :
    IsIterateAdmissiblePair 1 (fun _ : E ↦ (0 : E)) (univ : Set E) :=
  ⟨isOpen_univ, continuousOn_const, fun _ _ ↦ trivial,
    (by ext x; simp [eq_comm] : iterateFixedLocus 1 (fun _ : E ↦ (0 : E)) univ = {0}) ▸
      isCompact_singleton⟩

/-- Extra-dimension compatibility of `euclideanFixedPointIndex` via `euclideanProdEquiv`. -/
theorem isExtraDimCompatible_euclideanFixedPointIndex (d₁ d₂ : ℕ) :
    IsExtraDimCompatible (euclideanFixedPointIndex d₁) (euclideanFixedPointIndex d₂)
      (indexComapHomeomorph (euclideanProdEquiv d₁ d₂).symm.toHomeomorph
        (euclideanFixedPointIndex (d₁ + d₂))) := by
  let e := (euclideanProdEquiv d₁ d₂).symm.toHomeomorph
  refine ⟨isFixedPointIndex_euclideanFixedPointIndex d₁,
    isFixedPointIndex_euclideanFixedPointIndex d₂,
    (isFixedPointIndex_euclideanFixedPointIndex (d₁ + d₂)).comapHomeomorph e,
    fun h₁ W₁ hh₁ ↦ ?_, fun h₂ W₂ hh₂ ↦ ?_⟩
  · have hp := PaperLib.Dynamics.fixedPointIndex_euclideanProdMap hh₁
      (isIterateAdmissiblePair_const_zero_univ (EuclideanSpace ℝ (Fin d₂)))
    simp only [fixedPointIndex_euclideanSpace_apply] at hp
    rw [indexComapHomeomorph_apply, show (⇑e ∘ extraDimMap h₁ 0 ∘ ⇑e.symm) =
      euclideanProdMap h₁ (fun _ ↦ 0) by ext : 1; rfl,
      show ⇑e.symm ⁻¹' (W₁ ×ˢ univ) = euclideanProdSet W₁ univ from rfl, hp,
      (isFixedPointIndex_euclideanFixedPointIndex d₂).norm isOpen_univ (mem_univ 0), mul_one]
  · have hp := PaperLib.Dynamics.fixedPointIndex_euclideanProdMap
      (isIterateAdmissiblePair_const_zero_univ (EuclideanSpace ℝ (Fin d₁))) hh₂
    simp only [fixedPointIndex_euclideanSpace_apply] at hp
    rw [indexComapHomeomorph_apply, show (⇑e ∘ (fun p : _ × _ ↦ (0, h₂ p.2)) ∘ ⇑e.symm) =
      euclideanProdMap (fun _ ↦ 0) h₂ by ext : 1; rfl,
      show ⇑e.symm ⁻¹' (univ ×ˢ W₂) = euclideanProdSet univ W₂ from rfl, hp,
      (isFixedPointIndex_euclideanFixedPointIndex d₁).norm isOpen_univ (mem_univ 0), one_mul]

private lemma isExtraDimCompatible_of_cle {V₁ V₂ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {d₁ d₂ : ℕ}
    (e₁ : V₁ ≃L[ℝ] EuclideanSpace ℝ (Fin d₁)) (e₂ : V₂ ≃L[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    IsExtraDimCompatible (indexComapHomeomorph e₁.toHomeomorph (euclideanFixedPointIndex d₁))
      (indexComapHomeomorph e₂.toHomeomorph (euclideanFixedPointIndex d₂))
      (indexComapHomeomorph ((e₁.toHomeomorph.prodCongr e₂.toHomeomorph).trans
        (euclideanProdEquiv d₁ d₂).symm.toHomeomorph) (euclideanFixedPointIndex (d₁ + d₂))) := by
  have hb := isExtraDimCompatible_euclideanFixedPointIndex d₁ d₂
  let p := e₁.toHomeomorph.prodCongr e₂.toHomeomorph
  refine ⟨hb.isFixedPointIndex_left.comapHomeomorph _, hb.isFixedPointIndex_right.comapHomeomorph _,
    (isFixedPointIndex_euclideanFixedPointIndex (d₁ + d₂)).comapHomeomorph _,
    fun h₁ W₁ hh₁ ↦ ?_, fun h₂ W₂ hh₂ ↦ ?_⟩
  · rw [indexComapHomeomorph_trans, indexComapHomeomorph_apply, indexComapHomeomorph_apply,
      show (⇑p ∘ extraDimMap h₁ 0 ∘ ⇑p.symm) =
        extraDimMap (⇑e₁.toHomeomorph ∘ h₁ ∘ ⇑e₁.toHomeomorph.symm) 0 by
        ext ⟨_, _⟩ : 1; simp [p, extraDimMap_apply],
      show ⇑p.symm ⁻¹' (W₁ ×ˢ (univ : Set V₂)) = (⇑e₁.toHomeomorph.symm ⁻¹' W₁) ×ˢ univ by
        ext ⟨_, _⟩; simp [p]]
    exact hb.2.2.2.1 _ _ (hh₁.comapHomeomorph e₁.toHomeomorph)
  · rw [indexComapHomeomorph_trans, indexComapHomeomorph_apply, indexComapHomeomorph_apply,
      show (⇑p ∘ (fun z : V₁ × V₂ ↦ (0, h₂ z.2)) ∘ ⇑p.symm) =
        fun z : _ × _ ↦ (0, (⇑e₂.toHomeomorph ∘ h₂ ∘ ⇑e₂.toHomeomorph.symm) z.2) by
        ext ⟨_, _⟩ : 1; simp [p],
      show ⇑p.symm ⁻¹' ((univ : Set V₁) ×ˢ W₂) = univ ×ˢ (⇑e₂.toHomeomorph.symm ⁻¹' W₂) by
        ext ⟨_, _⟩; simp [p]]
    exact hb.2.2.2.2 _ _ (hh₂.comapHomeomorph e₂.toHomeomorph)

/-- Canonical CLE from a finite-dimensional real normed space `V` to `ℝ^(finrank ℝ V)`. -/
noncomputable def finiteDimEuclideanEquiv (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
  (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm).trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ V)) ℝ).symm

theorem finiteDimEuclideanEquiv_def (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    finiteDimEuclideanEquiv V =
      (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm).trans
        (EuclideanSpace.equiv (Fin (Module.finrank ℝ V)) ℝ).symm := rfl

/-- Fixed-point index on a finite-dimensional real normed space `V`. -/
noncomputable def finiteDimFixedPointIndex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V → V) (U : Set V) : ℤ :=
  indexComapHomeomorph (finiteDimEuclideanEquiv V).toHomeomorph
    (euclideanFixedPointIndex (Module.finrank ℝ V)) f U

theorem finiteDimFixedPointIndex_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V → V) (U : Set V) :
    finiteDimFixedPointIndex f U = indexComapHomeomorph (finiteDimEuclideanEquiv V).toHomeomorph
      (euclideanFixedPointIndex (Module.finrank ℝ V)) f U := rfl

/-- `finiteDimFixedPointIndex` satisfies `IsFixedPointIndex`. -/
theorem isFixedPointIndex_finiteDimFixedPointIndex (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    IsFixedPointIndex (finiteDimFixedPointIndex (V := V)) :=
  (isFixedPointIndex_euclideanFixedPointIndex (Module.finrank ℝ V)).comapHomeomorph _

section FiniteDimSingleSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Independence of `finiteDimFixedPointIndex` from the chosen CLE `V ≃L[ℝ] ℝ^d`. -/
theorem finiteDimFixedPointIndex_eq_of_cle {d : ℕ} (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {f : V → V} {U : Set V} (hf : IsIterateAdmissiblePair 1 f U) :
    finiteDimFixedPointIndex f U = euclideanFixedPointIndex d (e ∘ f ∘ e.symm) (e.symm ⁻¹' U) :=
  (isExtraDimCompatible_of_cle (finiteDimEuclideanEquiv V) e).apply_comp_eq (f := id) (g := f)
    hf hf continuousOn_id (by simpa using hf.continuousOn) (fun _ hx ↦ hf.subset hx)
    fun x hx ↦ (show f x = x from hx.1).symm ▸ hf.subset hx

/-- Pointwise congruence of `finiteDimFixedPointIndex` on `U`. -/
theorem finiteDimFixedPointIndex_congr_eqOn {f g : V → V} {U : Set V} (hfg : EqOn f g U) :
    finiteDimFixedPointIndex f U = finiteDimFixedPointIndex g U :=
  euclideanFixedPointIndex_congr_eqOn fun _ hx ↦ congrArg _ (hfg hx)

@[simp, grind =]
theorem finiteDimFixedPointIndex_empty (f : V → V) : finiteDimFixedPointIndex f (∅ : Set V) = 0 :=
  (isFixedPointIndex_finiteDimFixedPointIndex V).apply_empty f

/-- Existence of a fixed point when `finiteDimFixedPointIndex f U ≠ 0`. -/
theorem exists_fixedPoint_of_finiteDimFixedPointIndex_ne_zero {f : V → V} {U : Set V}
    (hf : IsIterateAdmissiblePair 1 f U) (hne : finiteDimFixedPointIndex f U ≠ 0) :
    ∃ x ∈ U, f x = x := by
  by_contra hno; push Not at hno
  exact hne ((isFixedPointIndex_finiteDimFixedPointIndex V).apply_eq_zero_of_disjoint hf
    (eq_empty_iff_forall_notMem.mpr fun x ⟨hfx, hxU⟩ ↦ hno x hxU hfx))

end FiniteDimSingleSpace

/-- Dold commutativity for `finiteDimFixedPointIndex` between any two finite-dimensional real
normed vector spaces `V₁` and `V₂`. -/
theorem finiteDimFixedPointIndex_comp_eq {V₁ V₂ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [FiniteDimensional ℝ V₂] {f : V₁ → V₂} {g : V₂ → V₁} {W₁ : Set V₁} {W₂ : Set V₂}
    (hgf : IsIterateAdmissiblePair 1 (g ∘ f) W₁) (hfg : IsIterateAdmissiblePair 1 (f ∘ g) W₂)
    (hf : ContinuousOn f (closure W₁)) (hg : ContinuousOn g (closure W₂))
    (hmaps₁ : MapsTo f (iterateFixedLocus 1 (g ∘ f) W₁) W₂)
    (hmaps₂ : MapsTo g (iterateFixedLocus 1 (f ∘ g) W₂) W₁) :
    finiteDimFixedPointIndex (g ∘ f) W₁ = finiteDimFixedPointIndex (f ∘ g) W₂ :=
  (isExtraDimCompatible_of_cle (finiteDimEuclideanEquiv V₁)
    (finiteDimEuclideanEquiv V₂)).apply_comp_eq hgf hfg hf hg hmaps₁ hmaps₂

/-- Subspace reduction for `finiteDimFixedPointIndex` along a submodule inclusion `V₀ ≤ V₁`. -/
theorem finiteDimFixedPointIndex_subspace_reduction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V₀ V₁ : Submodule ℝ E} [FiniteDimensional ℝ V₀] [FiniteDimensional ℝ V₁]
    (hle : V₀ ≤ V₁) {W₁ : Set V₁} {f : V₁ → V₀} (hf : ContinuousOn f (closure W₁))
    (hadm : IsIterateAdmissiblePair 1 (Submodule.inclusion hle ∘ f) W₁) :
    IsIterateAdmissiblePair 1 (f ∘ Submodule.inclusion hle) (Submodule.inclusion hle ⁻¹' W₁) ∧
      finiteDimFixedPointIndex (Submodule.inclusion hle ∘ f) W₁ =
        finiteDimFixedPointIndex (f ∘ Submodule.inclusion hle)
          (Submodule.inclusion hle ⁻¹' W₁) := by
  let ι : V₀ → V₁ := Submodule.inclusion hle
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hcl := hι.closure_preimage_subset W₁
  have hm₁ : MapsTo f (iterateFixedLocus 1 (ι ∘ f) W₁) (ι ⁻¹' W₁) := fun x hx ↦ by
    change ι (f x) ∈ W₁
    rw [show ι (f x) = x from hx.1]
    exact hadm.subset hx
  have hloc : iterateFixedLocus 1 (f ∘ ι) (ι ⁻¹' W₁) = f '' iterateFixedLocus 1 (ι ∘ f) W₁ :=
    Set.ext fun y ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨ι y, ⟨congrArg ι h1, hcl h2⟩, h1⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨congrArg f hx.1, subset_closure (hm₁ hx)⟩⟩
  have hadm₀ : IsIterateAdmissiblePair 1 (f ∘ ι) (ι ⁻¹' W₁) :=
    ⟨hadm.isOpen.preimage hι, by rw [iterate_one]; exact hf.comp hι.continuousOn hcl,
      hloc ▸ image_subset_iff.mpr hm₁,
      hloc ▸ hadm.isCompact.image_of_continuousOn (hf.mono fun _ hx ↦ hx.2)⟩
  exact ⟨hadm₀, finiteDimFixedPointIndex_comp_eq hadm hadm₀ hf hι.continuousOn hm₁
    fun y hy ↦ hadm.subset ⟨congrArg ι hy.1, hcl hy.2⟩⟩

end FiniteDimNormedIndex

section CompactAdmissibilityDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Compact admissibility of a locally defined map `f : E → E` on an open subset `U ⊆ E`. -/
def IsCompactAdmissibleOn (f : E → E) (U : Set E) : Prop :=
  IsOpen U ∧ ContinuousOn f U ∧ IsCompact (closure (f '' U)) ∧ IsCompact {x ∈ U | f x = x}

theorem isCompactAdmissibleOn_def (f : E → E) (U : Set E) :
    IsCompactAdmissibleOn f U = (IsOpen U ∧ ContinuousOn f U ∧ IsCompact (closure (f '' U)) ∧
      IsCompact {x ∈ U | f x = x}) := rfl

@[simp, grind =]
theorem isCompactAdmissibleOn_iff (f : E → E) (U : Set E) :
    IsCompactAdmissibleOn f U ↔ IsOpen U ∧ ContinuousOn f U ∧ IsCompact (closure (f '' U)) ∧
      IsCompact {x ∈ U | f x = x} := Iff.rfl

/-- `IsCompactAdmissibleOn` depends only on the values of `f` on `U`. -/
theorem IsCompactAdmissibleOn.congr_eqOn {f₁ f₂ : E → E} {U : Set E}
    (hf₁ : IsCompactAdmissibleOn f₁ U) (h : EqOn f₁ f₂ U) : IsCompactAdmissibleOn f₂ U :=
  ⟨hf₁.1, hf₁.2.1.congr fun _ hx ↦ (h hx).symm, (image_congr fun _ hx ↦ (h hx).symm) ▸ hf₁.2.2.1,
    (Set.ext fun _ ↦ ⟨fun ⟨hx, hfx⟩ ↦ ⟨hx, (h hx).trans hfx⟩,
      fun ⟨hx, hfx⟩ ↦ ⟨hx, (h hx).symm.trans hfx⟩⟩ :
      {x ∈ U | f₂ x = x} = {x ∈ U | f₁ x = x}) ▸ hf₁.2.2.2⟩

/-- Compact admissibility of a homotopy `H : ℝ → E → E` on an open subset `U ⊆ E`. -/
def IsCompactAdmissibleHomotopyOn (H : ℝ → E → E) (U : Set E) : Prop :=
  IsOpen U ∧ ContinuousOn (fun p : ℝ × E ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ U) ∧
    IsCompact (closure ((fun p : ℝ × E ↦ H p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ U))) ∧
    IsCompact {x ∈ U | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x}

theorem isCompactAdmissibleHomotopyOn_def (H : ℝ → E → E) (U : Set E) :
    IsCompactAdmissibleHomotopyOn H U = (IsOpen U ∧
      ContinuousOn (fun p : ℝ × E ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ U) ∧
      IsCompact (closure ((fun p : ℝ × E ↦ H p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ U))) ∧
      IsCompact {x ∈ U | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x}) := rfl

@[simp, grind =]
theorem isCompactAdmissibleHomotopyOn_iff (H : ℝ → E → E) (U : Set E) :
    IsCompactAdmissibleHomotopyOn H U ↔ IsOpen U ∧
      ContinuousOn (fun p : ℝ × E ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ U) ∧
      IsCompact (closure ((fun p : ℝ × E ↦ H p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ U))) ∧
      IsCompact {x ∈ U | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x} := Iff.rfl

/-- Every time slice `t ∈ [0, 1]` of a compact-admissible homotopy is compact-admissible. -/
theorem IsCompactAdmissibleHomotopyOn.at_mem {H : ℝ → E → E} {U : Set E}
    (hH : IsCompactAdmissibleHomotopyOn H U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsCompactAdmissibleOn (H t) U := by
  have hc := hH.2.1.comp (Continuous.prodMk_right t).continuousOn fun _ hx ↦ ⟨ht, hx⟩
  exact ⟨hH.1, hc, hH.2.2.1.of_isClosed_subset isClosed_closure
    (closure_mono fun _ ⟨x, hxU, h⟩ ↦ ⟨(t, x), ⟨ht, hxU⟩, h⟩),
    (Set.ext fun _ ↦ ⟨fun ⟨hxU, hfx⟩ ↦ ⟨hfx, hxU, t, ht, hfx⟩, fun ⟨hfx, hxU, _⟩ ↦ ⟨hxU, hfx⟩⟩ :
      {x ∈ U | H t x = x} = fixedPoints (H t) ∩ {x ∈ U | ∃ s ∈ Icc (0 : ℝ) 1, H s x = x}) ▸
      hH.2.2.2.inter_fixedPoints_of_continuousOn (hc.mono fun _ hx ↦ hx.1)⟩

private lemma exists_shrunk_bounded_open {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ W : Set E, IsOpen W ∧ Bornology.IsBounded W ∧ K ⊆ W ∧ closure W ⊆ U := by
  have hpt (x : K) : ∃ r > 0, closedBall x.1 r ⊆ U := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hU x.1 (hKU x.2)
    exact ⟨min (δ / 2) 1, lt_min (half_pos hδ) zero_lt_one,
      (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ))).trans hb⟩
  choose r hr_pos hr_sub using hpt
  obtain ⟨s, hsK⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (r x))
    (fun _ ↦ isOpen_ball) fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr_pos ⟨y, hy⟩)⟩
  exact ⟨⋃ x ∈ s, ball x.1 (r x), isOpen_biUnion fun _ _ ↦ isOpen_ball,
    (Bornology.isBounded_biUnion_finset s).mpr fun _ _ ↦ isBounded_ball, hsK,
    (closure_minimal (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall)
      (isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall)).trans
      (iUnion₂_subset fun x _ ↦ hr_sub x)⟩

/-- Uniform displacement lower bound for a compact homotopy without fixed points on closed `S`. -/
theorem exists_displacement_lower_bound_of_homotopy {H : ℝ → E → E} {U S : Set E}
    (hcont : ContinuousOn (fun p : ℝ × E ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ U))
    (hcomp : IsCompact (closure ((fun p : ℝ × E ↦ H p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ U))))
    (hS_closed : IsClosed S) (hSU : S ⊆ U) (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, H t x ≠ x) :
    ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, ε ≤ ‖x - H t x‖ := by
  by_contra hno; push Not at hno
  choose t ht x hx hp_lt using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨⟨t₀, y₀⟩, ⟨ht₀, _⟩, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_Icc.prod hcomp).tendsto_subseq (x := fun n ↦ (t n, H (t n) (x n))) fun n ↦
      ⟨ht n, subset_closure ⟨(t n, x n), ⟨ht n, hSU (hx n)⟩, rfl⟩⟩
  have ht_lim : Tendsto (t ∘ φ) atTop (𝓝 t₀) := (continuous_fst.tendsto _).comp hφ_lim
  have hH_lim : Tendsto (fun k ↦ H (t (φ k)) (x (φ k))) atTop (𝓝 y₀) :=
    (continuous_snd.tendsto _).comp hφ_lim
  have hx_lim : Tendsto (x ∘ φ) atTop (𝓝 y₀) := by
    simpa only [Function.comp_def, zero_add, sub_add_cancel] using
      (tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hp_lt (φ k)).le)
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            hφ_mono.tendsto_atTop))).add hH_lim
  have hy₀_S := hS_closed.mem_of_tendsto hx_lim (Eventually.of_forall fun k ↦ hx (φ k))
  exact hne t₀ ht₀ y₀ hy₀_S (tendsto_nhds_unique ((hcont (t₀, y₀) ⟨ht₀, hSU hy₀_S⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht_lim.prodMk_nhds hx_lim)
      (Eventually.of_forall fun k ↦ ⟨ht (φ k), hSU (hx (φ k))⟩))) hH_lim)

/-- Uniform displacement lower bound for a compact-admissible map on any closed `S ⊆ U` disjoint
from `{x ∈ U | f x = x}`. -/
theorem exists_displacement_lower_bound {f : E → E} {U S : Set E}
    (hf : IsCompactAdmissibleOn f U) (hS_closed : IsClosed S) (hSU : S ⊆ U)
    (hne : ∀ x ∈ S, f x ≠ x) : ∃ ε > 0, ∀ x ∈ S, ε ≤ ‖x - f x‖ := by
  obtain ⟨ε, hε, hle⟩ := exists_displacement_lower_bound_of_homotopy
    (hf.2.1.comp continuousOn_snd mapsTo_snd_prod)
    (hf.2.2.1.of_isClosed_subset isClosed_closure
      (closure_mono fun _ ⟨p, hp, hpeq⟩ ↦ ⟨p.2, hp.2, hpeq⟩)) hS_closed hSU fun _ _ ↦ hne
  exact ⟨ε, hε, hle 0 ⟨le_rfl, zero_le_one⟩⟩

private lemma schauderWeight_sum_pos {s : Finset E} {δ : ℝ} {y : E}
    (hy : y ∈ ⋃ a ∈ s, ball a δ) : 0 < ∑ a ∈ s, max (0 : ℝ) (δ - dist y a) := by
  rcases mem_iUnion₂.mp hy with ⟨a₀, ha₀, hy₀⟩
  exact Finset.sum_pos' (fun _ _ ↦ le_max_left _ _)
    ⟨a₀, ha₀, lt_max_of_lt_right (sub_pos.mpr (mem_ball.mp hy₀))⟩

private lemma isCompact_homotopy_fixed_in_subset {H : ℝ → E → E} {V C K : Set E}
    (hH_cont : ContinuousOn (fun p : ℝ × E ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ V))
    (hC_closed : IsClosed C) (hCV : C ⊆ V) (hK_comp : IsCompact K)
    (hH_img : (fun p : ℝ × E ↦ H p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ V) ⊆ K)
    (hfix_sub : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, H t x = x → x ∈ C) :
    IsCompact {x ∈ V | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x} := by
  let Z : Set (ℝ × E) := (Icc (0 : ℝ) 1 ×ˢ (C ∩ K)) ∩
    (fun p : ℝ × E ↦ (H p.1 p.2, p.2)) ⁻¹' diagonal E
  have hZ_comp : IsCompact Z :=
    (isCompact_Icc.prod (hK_comp.inter_left hC_closed)).of_isClosed_subset
      (((hH_cont.mono (prod_mono Subset.rfl (inter_subset_left.trans hCV))).prodMk
        continuousOn_snd).preimage_isClosed_of_isClosed
        (isClosed_Icc.prod (hC_closed.inter hK_comp.isClosed)) isClosed_diagonal) inter_subset_left
  have hEq : {x ∈ V | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x} = Prod.snd '' Z := by
    ext x
    refine ⟨fun ⟨hxV, t, ht, hfix⟩ ↦ ⟨(t, x), ⟨⟨ht, hfix_sub t ht x hxV hfix,
      hH_img ⟨(t, x), ⟨ht, hxV⟩, hfix⟩⟩, hfix⟩, rfl⟩, ?_⟩
    rintro ⟨⟨t, y⟩, ⟨⟨ht, hyC, _⟩, hyfix⟩, rfl⟩
    exact ⟨hCV hyC, t, ht, hyfix⟩
  exact hEq ▸ hZ_comp.image continuous_snd

end CompactAdmissibilityDefs

section SchauderAndLeraySchauderIndex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Schauder projection associated to a finite net `s : Finset E` and radius `δ : ℝ`. -/
noncomputable def schauderProjection (s : Finset E) (δ : ℝ) (y : E) : E :=
  (∑ a ∈ s, max (0 : ℝ) (δ - dist y a))⁻¹ • ∑ a ∈ s, max (0 : ℝ) (δ - dist y a) • a

theorem schauderProjection_def (s : Finset E) (δ : ℝ) (y : E) :
    schauderProjection s δ y = (∑ a ∈ s, max (0 : ℝ) (δ - dist y a))⁻¹ •
      ∑ a ∈ s, max (0 : ℝ) (δ - dist y a) • a := rfl

/-- Every value of `schauderProjection s δ` lies in `Submodule.span ℝ (s : Set E)`. -/
theorem schauderProjection_mem_span (s : Finset E) (δ : ℝ) (y : E) :
    schauderProjection s δ y ∈ Submodule.span ℝ (s : Set E) :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ ha ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ha))

/-- `schauderProjection s δ` is continuous on `⋃ a ∈ s, ball a δ`. -/
theorem continuousOn_schauderProjection (s : Finset E) (δ : ℝ) :
    ContinuousOn (schauderProjection s δ) (⋃ a ∈ s, ball a δ) :=
  ((by fun_prop : Continuous fun y : E ↦ ∑ a ∈ s, max (0 : ℝ) (δ - dist y a)).continuousOn.inv₀
    fun _ hy ↦ (schauderWeight_sum_pos hy).ne').smul
    (by fun_prop : Continuous fun y : E ↦ ∑ a ∈ s, max (0 : ℝ) (δ - dist y a) • a).continuousOn

/-- Pointwise approximation bound `‖schauderProjection s δ y - y‖ < δ` on `⋃ a ∈ s, ball a δ`. -/
theorem norm_schauderProjection_sub_lt {s : Finset E} {δ : ℝ} {y : E}
    (hy : y ∈ ⋃ a ∈ s, ball a δ) : ‖schauderProjection s δ y - y‖ < δ := by
  set S : ℝ := ∑ a ∈ s, max (0 : ℝ) (δ - dist y a)
  have hS : 0 < S := schauderWeight_sum_pos hy
  rw [show schauderProjection s δ y - y = S⁻¹ • ∑ a ∈ s, max (0 : ℝ) (δ - dist y a) • (a - y) by
    rw [schauderProjection_def, show ∑ a ∈ s, max (0 : ℝ) (δ - dist y a) • (a - y) =
      (∑ a ∈ s, max (0 : ℝ) (δ - dist y a) • a) - S • y by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, S],
      smul_sub, inv_smul_smul₀ hS.ne'], norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS.le)]
  rcases mem_iUnion₂.mp hy with ⟨a₀, ha₀, hy₀⟩
  have hlt : ‖∑ a ∈ s, max (0 : ℝ) (δ - dist y a) • (a - y)‖ < S * δ :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)])).trans_lt (by
      rw [Finset.sum_mul]
      refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨a₀, ha₀, ?_⟩
      · rcases le_or_gt (δ - dist y a) 0 with hp | hp
        · rw [max_eq_left hp]; simp
        · rw [max_eq_right hp.le]
          exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm, dist_comm]; linarith) hp.le
      · have hp : 0 < δ - dist y a₀ := sub_pos.mpr (mem_ball.mp hy₀)
        rw [max_eq_right hp.le]
        exact mul_lt_mul_of_pos_left (by rw [← dist_eq_norm, dist_comm]; exact mem_ball.mp hy₀) hp)
  exact (mul_lt_mul_of_pos_left hlt (inv_pos.mpr hS)).trans_eq (inv_mul_cancel_left₀ hS.ne' δ)

/-- Existence of a Schauder finite-dimensional projection near any compact `K ⊆ E`. -/
theorem exists_schauderProjection_of_isCompact {K : Set E} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V₀ : Submodule ℝ E) (_ : FiniteDimensional ℝ V₀) (O : Set E) (P : E → E),
      IsOpen O ∧ K ⊆ O ∧ ContinuousOn P O ∧ (∀ y, P y ∈ V₀) ∧ ∀ y ∈ O, ‖P y - y‖ < δ := by
  obtain ⟨s, hsK⟩ := hK.elim_finite_subcover (fun a : E ↦ ball a δ) (fun _ ↦ isOpen_ball)
    fun y _ ↦ mem_iUnion.mpr ⟨y, mem_ball_self hδ⟩
  exact ⟨Submodule.span ℝ (s : Set E), FiniteDimensional.span_of_finite ℝ s.finite_toSet,
    ⋃ a ∈ s, ball a δ, schauderProjection s δ, isOpen_biUnion fun _ _ ↦ isOpen_ball, hsK,
    continuousOn_schauderProjection s δ, schauderProjection_mem_span s δ,
    fun _ ↦ norm_schauderProjection_sub_lt⟩

/-- Restriction of `g : E → E` to a submodule `V₀ ≤ E`, returning `0` outside `g ⁻¹' V₀`. -/
noncomputable def restrictToSubmodule (V₀ : Submodule ℝ E) (g : E → E) (x : V₀) : V₀ := by
  classical exact if h : g x.1 ∈ V₀ then ⟨g x.1, h⟩ else 0

theorem restrictToSubmodule_def (V₀ : Submodule ℝ E) (g : E → E) (x : V₀) :
    restrictToSubmodule V₀ g x =
      (by classical exact if h : g x.1 ∈ V₀ then ⟨g x.1, h⟩ else 0) := rfl

@[simp, grind =]
theorem restrictToSubmodule_coe {V₀ : Submodule ℝ E} {g : E → E} {x : V₀}
    (h : g x.1 ∈ V₀) : (restrictToSubmodule V₀ g x : E) = g x.1 := by
  classical simp [restrictToSubmodule, h]

private lemma continuousOn_toSubmodule {α : Type*} [TopologicalSpace α] {V₀ : Submodule ℝ E}
    {s : Set α} {h : α → V₀} {φ : α → E} (hφ : ContinuousOn φ s)
    (heq : ∀ x ∈ s, (h x : E) = φ x) : ContinuousOn h s :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (hφ.congr heq)

private lemma isCompact_closure_preimage_of_bounded {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] (V₀ : Submodule ℝ E₀) [FiniteDimensional ℝ V₀] {W : Set E₀}
    (hWb : Bornology.IsBounded W) : IsCompact (closure ((Subtype.val : V₀ → E₀) ⁻¹' W)) := by
  have hbdd : Bornology.IsBounded ((Subtype.val : V₀ → E₀) ⁻¹' W) := by
    rw [Metric.isBounded_iff] at hWb ⊢; obtain ⟨C, hC⟩ := hWb; exact ⟨C, fun _ hx _ hy ↦ hC hx hy⟩
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure

private lemma isCompact_homotopyFixed_of_bounded {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] {V₀ : Submodule ℝ E₀} [FiniteDimensional ℝ V₀] {W : Set E₀}
    (hWb : Bornology.IsBounded W) {H : ℝ → V₀ → V₀}
    (hcont : ContinuousOn (fun p : ℝ × V₀ ↦ H p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ closure ((Subtype.val : V₀ → E₀) ⁻¹' W))) :
    IsCompact (homotopyIterateFixedLocus 1 H ((Subtype.val : V₀ → E₀) ⁻¹' W)) :=
  (isCompact_Icc.prod (isCompact_closure_preimage_of_bounded V₀ hWb)).of_isClosed_subset
    ((Set.ext fun ⟨_, _⟩ ↦ by
      simp only [mem_homotopyIterateFixedLocus, iterate_one, mem_inter_iff, mem_prod,
        mem_preimage, mem_diagonal_iff, and_assoc] :
      homotopyIterateFixedLocus 1 H ((Subtype.val : V₀ → E₀) ⁻¹' W) =
        (Icc (0 : ℝ) 1 ×ˢ closure ((Subtype.val : V₀ → E₀) ⁻¹' W)) ∩
          (fun p : ℝ × V₀ ↦ (H p.1 p.2, p.2)) ⁻¹' diagonal V₀) ▸
      (hcont.prodMk continuousOn_snd).preimage_isClosed_of_isClosed
        (isClosed_Icc.prod isClosed_closure) isClosed_diagonal) fun _ hp ↦ ⟨hp.1, hp.2.1⟩

private lemma isIterateAdmissibleHomotopy_of_bounded {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] {V₀ : Submodule ℝ E₀} [FiniteDimensional ℝ V₀] {W : Set E₀}
    (hWo : IsOpen W) (hWb : Bornology.IsBounded W) {H : ℝ → V₀ → V₀}
    (hcont : ContinuousOn (fun p : ℝ × V₀ ↦ H p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ closure ((Subtype.val : V₀ → E₀) ⁻¹' W)))
    (hfr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure ((Subtype.val : V₀ → E₀) ⁻¹' W),
      x.1 ∈ frontier W → H t x ≠ x) :
    IsIterateAdmissibleHomotopy 1 H ((Subtype.val : V₀ → E₀) ⁻¹' W) := by
  have hcl := (continuous_subtype_val (p := (· ∈ V₀))).closure_preimage_subset W
  exact ⟨hWo.preimage continuous_subtype_val, by simpa using hcont,
    fun ⟨t, x⟩ ⟨ht, hx_cl, hx_fix⟩ ↦ ⟨ht, by
      by_contra hxW; exact hfr t ht x hx_cl ⟨hcl hx_cl, by rwa [hWo.interior_eq]⟩ hx_fix⟩,
    isCompact_homotopyFixed_of_bounded hWb hcont⟩

/-- Finite-dimensional Leray–Schauder approximation data `(W, V₀, g)` for `(f, U)`. -/
def IsLeraySchauderApprox (f : E → E) (U W : Set E) (V₀ : Submodule ℝ E) (g : E → E) : Prop :=
  IsOpen W ∧ Bornology.IsBounded W ∧ {x ∈ U | f x = x} ⊆ W ∧ closure W ⊆ U ∧
    FiniteDimensional ℝ V₀ ∧ ContinuousOn g (closure W) ∧ (∀ x ∈ closure W, g x ∈ V₀) ∧
    ∀ x ∈ frontier W, ‖g x - f x‖ < ‖x - f x‖

theorem isLeraySchauderApprox_def (f : E → E) (U W : Set E) (V₀ : Submodule ℝ E) (g : E → E) :
    IsLeraySchauderApprox f U W V₀ g = (IsOpen W ∧ Bornology.IsBounded W ∧ {x ∈ U | f x = x} ⊆ W ∧
      closure W ⊆ U ∧ FiniteDimensional ℝ V₀ ∧ ContinuousOn g (closure W) ∧
      (∀ x ∈ closure W, g x ∈ V₀) ∧ ∀ x ∈ frontier W, ‖g x - f x‖ < ‖x - f x‖) := rfl

@[simp, grind =]
theorem isLeraySchauderApprox_iff (f : E → E) (U W : Set E) (V₀ : Submodule ℝ E) (g : E → E) :
    IsLeraySchauderApprox f U W V₀ g ↔ IsOpen W ∧ Bornology.IsBounded W ∧ {x ∈ U | f x = x} ⊆ W ∧
      closure W ⊆ U ∧ FiniteDimensional ℝ V₀ ∧ ContinuousOn g (closure W) ∧
      (∀ x ∈ closure W, g x ∈ V₀) ∧ ∀ x ∈ frontier W, ‖g x - f x‖ < ‖x - f x‖ := Iff.rfl

private lemma isIterateAdmissiblePair_of_approx {f : E → E} {U W : Set E} {V₀ : Submodule ℝ E}
    [FiniteDimensional ℝ V₀] {g : E → E} (hA : IsLeraySchauderApprox f U W V₀ g) :
    IsIterateAdmissiblePair 1 (restrictToSubmodule V₀ g) ((Subtype.val : V₀ → E) ⁻¹' W) := by
  have hcl := (continuous_subtype_val (p := (· ∈ V₀))).closure_preimage_subset W
  refine (isIterateAdmissibleHomotopy_of_bounded (H := fun _ ↦ restrictToSubmodule V₀ g) hA.1
    hA.2.1 ((continuousOn_toSubmodule (hA.2.2.2.2.2.1.comp continuous_subtype_val.continuousOn hcl)
      fun x hx ↦ restrictToSubmodule_coe (hA.2.2.2.2.2.2.1 x.1 (hcl hx))).comp
        continuousOn_snd mapsTo_snd_prod) fun _ _ x hx_cl hx_fr hfix ↦ ?_).at_zero
  have hlt := hA.2.2.2.2.2.2.2 x.1 hx_fr
  rw [← restrictToSubmodule_coe (hA.2.2.2.2.2.2.1 x.1 (hcl hx_cl)),
    congrArg Subtype.val hfix] at hlt
  exact lt_irrefl _ hlt

private lemma isLeraySchauderApprox_of_schauder {f : E → E} {U W O : Set E} {V₀ : Submodule ℝ E}
    {P : E → E} {ε : ℝ} (hWo : IsOpen W) (hWb : Bornology.IsBounded W) (hFW : {x ∈ U | f x = x} ⊆ W)
    (hWcl : closure W ⊆ U) (hV₀ : FiniteDimensional ℝ V₀) (hf_cont : ContinuousOn f U)
    (hP_cont : ContinuousOn P O) (hP_mem : ∀ y, P y ∈ V₀)
    (hfO : ∀ x ∈ closure W, f x ∈ O) (hP_est : ∀ y ∈ O, ‖P y - y‖ < ε)
    (hlow : ∀ x ∈ frontier W, ε ≤ ‖x - f x‖) : IsLeraySchauderApprox f U W V₀ (P ∘ f) :=
  ⟨hWo, hWb, hFW, hWcl, hV₀, hP_cont.comp (hf_cont.mono hWcl) hfO, fun x _ ↦ hP_mem (f x),
    fun x hx ↦ (hP_est (f x) (hfO x hx.1)).trans_le (hlow x hx)⟩

/-- Every compact-admissible `(f, U)` admits a Leray–Schauder approximation `(W, V₀, P ∘ f)`. -/
theorem exists_isLeraySchauderApprox {f : E → E} {U : Set E} (hf : IsCompactAdmissibleOn f U) :
    ∃ (W : Set E) (V₀ : Submodule ℝ E) (_ : FiniteDimensional ℝ V₀) (g : E → E),
      IsLeraySchauderApprox f U W V₀ g := by
  obtain ⟨W, hWo, hWb, hFW, hWcl⟩ := exists_shrunk_bounded_open hf.2.2.2 hf.1 fun _ hx ↦ hx.1
  obtain ⟨ε, hε, hlow⟩ := exists_displacement_lower_bound hf isClosed_frontier
    (frontier_subset_closure.trans hWcl) fun x hx hfx ↦
      hx.2 (hWo.interior_eq.symm ▸ hFW ⟨hWcl hx.1, hfx⟩)
  obtain ⟨V₀, hV₀, O, P, _, hKO, hP_cont, hP_mem, hP_approx⟩ :=
    exists_schauderProjection_of_isCompact hf.2.2.1 hε
  exact ⟨W, V₀, hV₀, P ∘ f, isLeraySchauderApprox_of_schauder hWo hWb hFW hWcl hV₀ hf.2.1 hP_cont
    hP_mem (fun x hx ↦ hKO (subset_closure ⟨x, hWcl hx, rfl⟩)) hP_approx hlow⟩

private lemma finiteDimIndex_subspace_le {f : E → E} {U W : Set E} {V₀ V : Submodule ℝ E}
    [FiniteDimensional ℝ V₀] [FiniteDimensional ℝ V] (hle : V₀ ≤ V) {g : E → E}
    (hA : IsLeraySchauderApprox f U W V₀ g) :
    finiteDimFixedPointIndex (restrictToSubmodule V₀ g) ((Subtype.val : V₀ → E) ⁻¹' W) =
      finiteDimFixedPointIndex (restrictToSubmodule V g) ((Subtype.val : V → E) ⁻¹' W) := by
  have hadmV := isIterateAdmissiblePair_of_approx (V₀ := V) ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1,
    inferInstance, hA.2.2.2.2.2.1, fun x hx ↦ hle (hA.2.2.2.2.2.2.1 x hx), hA.2.2.2.2.2.2.2⟩
  let f₁ : V → V₀ := fun x ↦ by classical exact if h : g x.1 ∈ V₀ then ⟨g x.1, h⟩ else 0
  have hclV := (continuous_subtype_val (p := (· ∈ V))).closure_preimage_subset W
  have heq : EqOn (Submodule.inclusion hle ∘ f₁) (restrictToSubmodule V g)
      (closure ((Subtype.val : V → E) ⁻¹' W)) := fun x hx ↦ by
    classical
    have hV₀ := hA.2.2.2.2.2.2.1 x.1 (hclV hx)
    exact Subtype.ext (by simp [f₁, hV₀, restrictToSubmodule_coe (hle hV₀)])
  have hloc : iterateFixedLocus 1 (Submodule.inclusion hle ∘ f₁) ((Subtype.val : V → E) ⁻¹' W) =
      iterateFixedLocus 1 (restrictToSubmodule V g) ((Subtype.val : V → E) ⁻¹' W) := Set.ext fun _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨(heq h2).symm.trans h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨(heq h2).trans h1, h2⟩⟩
  have hsr := (finiteDimFixedPointIndex_subspace_reduction hle
    (continuousOn_toSubmodule (hA.2.2.2.2.2.1.comp continuous_subtype_val.continuousOn hclV)
      fun x hx ↦ by classical simp [f₁, hA.2.2.2.2.2.2.1 x.1 (hclV hx)])
    ⟨hadmV.isOpen, hadmV.continuousOn.congr heq, hloc ▸ hadmV.subset, hloc ▸ hadmV.isCompact⟩).2
  exact (finiteDimFixedPointIndex_congr_eqOn (fun _ _ ↦ rfl : EqOn (f₁ ∘ Submodule.inclusion hle)
    (restrictToSubmodule V₀ g) _)).symm.trans (((show Submodule.inclusion hle ⁻¹'
      ((Subtype.val : V → E) ⁻¹' W) = (Subtype.val : V₀ → E) ⁻¹' W from rfl) ▸ hsr).symm.trans
    (finiteDimFixedPointIndex_congr_eqOn (heq.mono subset_closure)))

private lemma finiteDimIndex_eq_same_domain {f : E → E} {U W : Set E}
    {V₁ V₂ : Submodule ℝ E} [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
    {g₁ g₂ : E → E} (h₁ : IsLeraySchauderApprox f U W V₁ g₁)
    (h₂ : IsLeraySchauderApprox f U W V₂ g₂) :
    finiteDimFixedPointIndex (restrictToSubmodule V₁ g₁) ((Subtype.val : V₁ → E) ⁻¹' W) =
      finiteDimFixedPointIndex (restrictToSubmodule V₂ g₂) ((Subtype.val : V₂ → E) ⁻¹' W) := by
  let V : Submodule ℝ E := V₁ ⊔ V₂
  have hle₁ : V₁ ≤ V := le_sup_left; have hle₂ : V₂ ≤ V := le_sup_right
  rw [finiteDimIndex_subspace_le hle₁ h₁, finiteDimIndex_subspace_le hle₂ h₂]
  let H : ℝ → V → V := fun s x ↦
    (1 - s) • restrictToSubmodule V g₁ x + s • restrictToSubmodule V g₂ x
  have hclV := (continuous_subtype_val (p := (· ∈ V))).closure_preimage_subset W
  have hc (g : E → E) (hg : ContinuousOn g (closure W)) (hm : ∀ x ∈ closure W, g x ∈ V) :
      ContinuousOn (fun p : ℝ × V ↦ restrictToSubmodule V g p.2)
        (Icc (0 : ℝ) 1 ×ˢ closure ((Subtype.val : V → E) ⁻¹' W)) :=
    (continuousOn_toSubmodule (V₀ := V) (h := restrictToSubmodule V g)
      (hg.comp continuous_subtype_val.continuousOn hclV)
      fun x hx ↦ restrictToSubmodule_coe (hm x.1 (hclV hx))).comp continuousOn_snd mapsTo_snd_prod
  have hhom := (isFixedPointIndex_finiteDimFixedPointIndex V).homotopy
    (isIterateAdmissibleHomotopy_of_bounded (H := H) h₁.1 h₁.2.1
      (((continuousOn_const.sub continuousOn_fst).smul
        (hc g₁ h₁.2.2.2.2.2.1 fun x hx ↦ hle₁ (h₁.2.2.2.2.2.2.1 x hx))).add
        (continuousOn_fst.smul (hc g₂ h₂.2.2.2.2.2.1 fun x hx ↦ hle₂ (h₂.2.2.2.2.2.2.1 x hx))))
      fun s hs x hx_cl hx_fr hx_fix ↦ by
        have hx_eq : (1 - s) • g₁ x.1 + s • g₂ x.1 = x.1 := by
          have h := congrArg Subtype.val hx_fix; dsimp only [H] at h
          rwa [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
            restrictToSubmodule_coe (hle₁ (h₁.2.2.2.2.2.2.1 x.1 (hclV hx_cl))),
            restrictToSubmodule_coe (hle₂ (h₂.2.2.2.2.2.2.1 x.1 (hclV hx_cl)))] at h
        have hcomb : x.1 - f x.1 = (1 - s) • (g₁ x.1 - f x.1) + s • (g₂ x.1 - f x.1) := by
          have h0 : ((1 - s) • g₁ x.1 + s • g₂ x.1) - ((1 - s) + s) • f x.1 =
              (1 - s) • (g₁ x.1 - f x.1) + s • (g₂ x.1 - f x.1) := by
            rw [smul_sub, smul_sub, add_smul]; abel
          rwa [hx_eq, sub_add_cancel, one_smul] at h0
        have hnorm : ‖x.1 - f x.1‖ ≤ (1 - s) * ‖g₁ x.1 - f x.1‖ + s * ‖g₂ x.1 - f x.1‖ := by
          rw [hcomb]; exact (norm_add_le _ _).trans (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
              Real.norm_of_nonneg hs.1])
        have hlt₁ := h₁.2.2.2.2.2.2.2 x.1 hx_fr; have hlt₂ := h₂.2.2.2.2.2.2.2 x.1 hx_fr
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · linarith
        · nlinarith [sub_nonneg.mpr hs.2])
  rwa [show H 0 = restrictToSubmodule V g₁ by ext : 1; simp [H],
    show H 1 = restrictToSubmodule V g₂ by ext : 1; simp [H]] at hhom

private lemma finiteDimIndex_eq_of_approx {f : E → E} {U W₁ W₂ : Set E}
    {V₁ V₂ : Submodule ℝ E} [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
    {g₁ g₂ : E → E} (hf : IsCompactAdmissibleOn f U)
    (h₁ : IsLeraySchauderApprox f U W₁ V₁ g₁) (h₂ : IsLeraySchauderApprox f U W₂ V₂ g₂) :
    finiteDimFixedPointIndex (restrictToSubmodule V₁ g₁) ((Subtype.val : V₁ → E) ⁻¹' W₁) =
      finiteDimFixedPointIndex (restrictToSubmodule V₂ g₂) ((Subtype.val : V₂ → E) ⁻¹' W₂) := by
  let W₀ : Set E := W₁ ∩ W₂; have hW₀o : IsOpen W₀ := h₁.1.inter h₂.1
  obtain ⟨ε₁, hε₁, hlow₁⟩ := exists_displacement_lower_bound hf (isClosed_closure.sdiff hW₀o)
    (sdiff_subset.trans h₁.2.2.2.1) fun x ⟨hxcl, hx0⟩ hfx ↦
      hx0 ⟨h₁.2.2.1 ⟨h₁.2.2.2.1 hxcl, hfx⟩, h₂.2.2.1 ⟨h₁.2.2.2.1 hxcl, hfx⟩⟩
  obtain ⟨ε₂, hε₂, hlow₂⟩ := exists_displacement_lower_bound hf (isClosed_closure.sdiff hW₀o)
    (sdiff_subset.trans h₂.2.2.2.1) fun x ⟨hxcl, hx0⟩ hfx ↦
      hx0 ⟨h₁.2.2.1 ⟨h₂.2.2.2.1 hxcl, hfx⟩, h₂.2.2.1 ⟨h₂.2.2.2.1 hxcl, hfx⟩⟩
  obtain ⟨V₃, hV₃, O, P, _, hKO, hP_cont, hP_mem, hP_approx⟩ :=
    exists_schauderProjection_of_isCompact hf.2.2.1 (lt_min hε₁ hε₂)
  have hmk {W : Set E} (hW : IsOpen W) (hWb : Bornology.IsBounded W) (hFW : {x ∈ U | f x = x} ⊆ W)
      (hcl : closure W ⊆ U) (hsub : W₀ ⊆ W) (hbd : ∀ x ∈ closure W \ W₀, min ε₁ ε₂ ≤ ‖x - f x‖) :
      IsLeraySchauderApprox f U W V₃ (P ∘ f) ∧
        finiteDimFixedPointIndex (restrictToSubmodule V₃ (P ∘ f)) ((Subtype.val : V₃ → E) ⁻¹' W) =
          finiteDimFixedPointIndex (restrictToSubmodule V₃ (P ∘ f))
            ((Subtype.val : V₃ → E) ⁻¹' W₀) := by
    have hAW := isLeraySchauderApprox_of_schauder hW hWb hFW hcl hV₃ hf.2.1 hP_cont hP_mem
      (fun x hx ↦ hKO (subset_closure ⟨x, hcl hx, rfl⟩)) hP_approx
      fun x hx ↦ hbd x ⟨hx.1, fun h0 ↦ hx.2 (hW.interior_eq.symm ▸ hsub h0)⟩
    refine ⟨hAW, (isFixedPointIndex_finiteDimFixedPointIndex V₃).excision
      (isIterateAdmissiblePair_of_approx hAW) (hW₀o.preimage continuous_subtype_val)
      (preimage_mono hsub) fun x ⟨hx_fix, hx_cl⟩ ↦ ?_⟩
    by_contra hx0
    have hx_clW := continuous_subtype_val.closure_preimage_subset W hx_cl
    have hlt := (hP_approx (f x.1) (hKO (subset_closure ⟨x.1, hcl hx_clW, rfl⟩))).trans_le
      (hbd x.1 ⟨hx_clW, hx0⟩)
    have hPx : P (f x.1) = x.1 := by
      have h := congrArg Subtype.val (show restrictToSubmodule V₃ (P ∘ f) x = x from hx_fix)
      rwa [restrictToSubmodule_coe (g := P ∘ f) (hP_mem (f x.1))] at h
    rw [hPx] at hlt
    exact lt_irrefl _ hlt
  have ⟨hA₁₃, hexc₁⟩ := hmk h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2.1 inter_subset_left fun x hx ↦
    (min_le_left _ _).trans (hlow₁ x hx)
  have ⟨hA₂₃, hexc₂⟩ := hmk h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2.1 inter_subset_right fun x hx ↦
    (min_le_right _ _).trans (hlow₂ x hx)
  exact (finiteDimIndex_eq_same_domain h₁ hA₁₃).trans
    (hexc₁.trans (hexc₂.symm.trans (finiteDimIndex_eq_same_domain h₂ hA₂₃).symm))

/-- The Granas–Leray–Schauder fixed-point index on open subsets of a real normed space `E`
(returning `0` when `¬ IsCompactAdmissibleOn f U`). -/
noncomputable def leraySchauderIndex (f : E → E) (U : Set E) : ℤ := by
  classical
  exact if h : IsCompactAdmissibleOn f U then
    have hex := exists_isLeraySchauderApprox h
    have : FiniteDimensional ℝ hex.choose_spec.choose := hex.choose_spec.choose_spec.choose
    finiteDimFixedPointIndex
      (restrictToSubmodule hex.choose_spec.choose hex.choose_spec.choose_spec.choose_spec.choose)
      ((Subtype.val : hex.choose_spec.choose → E) ⁻¹' hex.choose)
  else 0

theorem leraySchauderIndex_def (f : E → E) (U : Set E) :
    leraySchauderIndex f U = (by
      classical
      exact if h : IsCompactAdmissibleOn f U then
        have hex := exists_isLeraySchauderApprox h
        have : FiniteDimensional ℝ hex.choose_spec.choose := hex.choose_spec.choose_spec.choose
        finiteDimFixedPointIndex
          (restrictToSubmodule hex.choose_spec.choose
            hex.choose_spec.choose_spec.choose_spec.choose)
          ((Subtype.val : hex.choose_spec.choose → E) ⁻¹' hex.choose)
      else 0) := rfl

/-- Evaluation of `leraySchauderIndex f U` via any `IsLeraySchauderApprox f U W V₀ g`. -/
theorem leraySchauderIndex_eq_of_approx {f : E → E} {U W : Set E} {V₀ : Submodule ℝ E}
    [FiniteDimensional ℝ V₀] {g : E → E} (hf : IsCompactAdmissibleOn f U)
    (hA : IsLeraySchauderApprox f U W V₀ g) :
    leraySchauderIndex f U =
      finiteDimFixedPointIndex (restrictToSubmodule V₀ g) ((Subtype.val : V₀ → E) ⁻¹' W) := by
  classical
  rw [leraySchauderIndex, dite_eq_left hf]
  have hex := exists_isLeraySchauderApprox hf
  have : FiniteDimensional ℝ hex.choose_spec.choose := hex.choose_spec.choose_spec.choose
  exact finiteDimIndex_eq_of_approx hf hex.choose_spec.choose_spec.choose_spec.choose_spec hA

/-- `leraySchauderIndex f U` equals `0` whenever `(f, U)` is not compact-admissible. -/
theorem leraySchauderIndex_of_not_isCompactAdmissibleOn {f : E → E} {U : Set E}
    (hf : ¬ IsCompactAdmissibleOn f U) : leraySchauderIndex f U = 0 := by
  classical rw [leraySchauderIndex, dite_eq_right hf]

end SchauderAndLeraySchauderIndex

section LeraySchauderProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Congruence of `leraySchauderIndex` under `Set.EqOn` on `U`. -/
theorem leraySchauderIndex_congr_eqOn {f₁ f₂ : E → E} {U : Set E} (h : EqOn f₁ f₂ U) :
    leraySchauderIndex f₁ U = leraySchauderIndex f₂ U := by
  by_cases hf₁ : IsCompactAdmissibleOn f₁ U
  · obtain ⟨W, V₀, hV₀, g, hA⟩ := exists_isLeraySchauderApprox hf₁
    rw [leraySchauderIndex_eq_of_approx hf₁ hA, leraySchauderIndex_eq_of_approx (hf₁.congr_eqOn h)
      ⟨hA.1, hA.2.1, fun x ⟨hxU, hfx⟩ ↦ hA.2.2.1 ⟨hxU, (h hxU).trans hfx⟩, hA.2.2.2.1, hV₀,
        hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1, fun x hx ↦ by
          rw [← h (hA.2.2.2.1 hx.1)]; exact hA.2.2.2.2.2.2.2 x hx⟩]
  · rw [leraySchauderIndex_of_not_isCompactAdmissibleOn hf₁,
      leraySchauderIndex_of_not_isCompactAdmissibleOn fun h2 ↦ hf₁ (h2.congr_eqOn h.symm)]

/-- Empty-set vanishing for `leraySchauderIndex`. -/
@[simp, grind =]
theorem leraySchauderIndex_empty (f : E → E) : leraySchauderIndex f (∅ : Set E) = 0 := by
  have hA : IsLeraySchauderApprox f ∅ ∅ (⊥ : Submodule ℝ E) (fun _ ↦ 0) :=
    ⟨isOpen_empty, Bornology.isBounded_empty, fun _ hx ↦ hx.1, by simp, inferInstance,
      continuousOn_const, fun _ _ ↦ Submodule.zero_mem _, fun _ hx ↦ by simp at hx⟩
  rw [leraySchauderIndex_eq_of_approx (by simp : IsCompactAdmissibleOn f ∅) hA]; simp

/-- Every constant map `fun _ ↦ c` is compact-admissible on any open set `U`. -/
theorem isCompactAdmissibleOn_const {E₀ : Type*} [NormedAddCommGroup E₀] {U : Set E₀}
    (hU : IsOpen U) (c : E₀) : IsCompactAdmissibleOn (fun _ ↦ c) U := by
  refine ⟨hU, continuousOn_const, isCompact_singleton.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ ⟨_, _, h⟩ ↦ h.symm) isClosed_singleton), ?_⟩
  by_cases hc : c ∈ U
  · exact (Set.ext fun x ↦ ⟨fun ⟨_, h⟩ ↦ h.symm, fun (h : x = c) ↦ ⟨h ▸ hc, h.symm⟩⟩ :
      {x ∈ U | c = x} = {c}) ▸ isCompact_singleton
  · exact (eq_empty_iff_forall_notMem.mpr fun _ ⟨hxU, h⟩ ↦ hc (h.symm ▸ hxU) :
      {x ∈ U | c = x} = ∅) ▸ isCompact_empty

/-- Normalization of `leraySchauderIndex` for a constant map with value `c ∈ U`. -/
theorem leraySchauderIndex_const_of_mem {U : Set E} (hU : IsOpen U) {c : E} (hc : c ∈ U) :
    leraySchauderIndex (fun _ ↦ c) U = 1 := by
  obtain ⟨W, hWo, hWb, hcW, hWcl⟩ := exists_shrunk_bounded_open
    (isCompact_singleton (x := c)) hU (singleton_subset_iff.mpr hc)
  let V₀ : Submodule ℝ E := Submodule.span ℝ {c}
  have hV₀ : FiniteDimensional ℝ V₀ := FiniteDimensional.span_of_finite ℝ (finite_singleton c)
  have hcV₀ : c ∈ V₀ := Submodule.subset_span rfl
  have hA : IsLeraySchauderApprox (fun _ ↦ c) U W V₀ (fun _ ↦ c) :=
    ⟨hWo, hWb, fun _ ⟨_, h⟩ ↦ hcW h.symm, hWcl, hV₀, continuousOn_const, fun _ _ ↦ hcV₀,
      fun x hx ↦ by
        rw [sub_self, norm_zero, norm_pos_iff, sub_ne_zero]
        exact fun hEq ↦ hx.2 (hWo.interior_eq.symm ▸ hEq ▸ hcW rfl)⟩
  rw [leraySchauderIndex_eq_of_approx (isCompactAdmissibleOn_const hU c) hA,
    show restrictToSubmodule V₀ (fun _ ↦ c) = fun _ ↦ ⟨c, hcV₀⟩ by
      ext : 1; exact Subtype.ext (restrictToSubmodule_coe (g := fun _ ↦ c) hcV₀)]
  exact (isFixedPointIndex_finiteDimFixedPointIndex V₀).norm
    (hWo.preimage continuous_subtype_val) (hcW rfl)

/-- Normalization of `leraySchauderIndex` for a constant map with value `c ∉ U`. -/
theorem leraySchauderIndex_const_of_notMem {U : Set E} (hU : IsOpen U) {c : E} (hc : c ∉ U) :
    leraySchauderIndex (fun _ ↦ c) U = 0 := by
  have hA : IsLeraySchauderApprox (fun _ ↦ c) U ∅ (⊥ : Submodule ℝ E) (fun _ ↦ 0) :=
    ⟨isOpen_empty, Bornology.isBounded_empty, fun _ ⟨hxU, (h : c = _)⟩ ↦ absurd (h.symm ▸ hxU) hc,
      by simp, inferInstance, continuousOn_const, fun _ _ ↦ Submodule.zero_mem _,
      fun _ hx ↦ by simp at hx⟩
  rw [leraySchauderIndex_eq_of_approx (isCompactAdmissibleOn_const hU c) hA]; simp

/-- Excision preserves `IsCompactAdmissibleOn`. -/
theorem IsCompactAdmissibleOn.excision {E₀ : Type*} [NormedAddCommGroup E₀] {f : E₀ → E₀}
    {U V : Set E₀} (hf : IsCompactAdmissibleOn f U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hfix : {x ∈ U | f x = x} ⊆ V) : IsCompactAdmissibleOn f V :=
  ⟨hV, hf.2.1.mono hVU,
    hf.2.2.1.of_isClosed_subset isClosed_closure (closure_mono (image_mono hVU)),
    (Set.ext fun _ ↦ ⟨fun ⟨hxV, hfx⟩ ↦ ⟨hVU hxV, hfx⟩, fun hx ↦ ⟨hfix hx, hx.2⟩⟩ :
      {x ∈ V | f x = x} = {x ∈ U | f x = x}) ▸ hf.2.2.2⟩

/-- Excision for `leraySchauderIndex`. -/
theorem leraySchauderIndex_excision {f : E → E} {U V : Set E}
    (hf : IsCompactAdmissibleOn f U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hfix : {x ∈ U | f x = x} ⊆ V) : leraySchauderIndex f U = leraySchauderIndex f V := by
  have hfV := hf.excision hV hVU hfix
  obtain ⟨W, V₀, hV₀, g, hA⟩ := exists_isLeraySchauderApprox hfV
  rw [leraySchauderIndex_eq_of_approx hf ⟨hA.1, hA.2.1, fun x hx ↦ hA.2.2.1 ⟨hfix hx, hx.2⟩,
    hA.2.2.2.1.trans hVU, hV₀, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2⟩,
    leraySchauderIndex_eq_of_approx hfV hA]

/-- Existence property of `leraySchauderIndex`: a nonzero index forces a fixed point in `U`. -/
theorem exists_fixedPoint_of_leraySchauderIndex_ne_zero {f : E → E} {U : Set E}
    (hf : IsCompactAdmissibleOn f U) (hne : leraySchauderIndex f U ≠ 0) : ∃ x ∈ U, f x = x := by
  by_contra hno; push Not at hno
  have h0 := leraySchauderIndex_excision hf isOpen_empty (empty_subset U)
    fun x ⟨hxU, hfx⟩ ↦ hno x hxU hfx
  rw [leraySchauderIndex_empty] at h0; exact hne h0

private lemma isCompactAdmissibleOn_of_subset_union_disjoint_left {E₀ : Type*}
    [NormedAddCommGroup E₀] {f : E₀ → E₀} {U U₁ U₂ : Set E₀} (hf : IsCompactAdmissibleOn f U)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hsub₁ : U₁ ⊆ U) (hdisj : Disjoint U₁ U₂)
    (hcov : {x ∈ U | f x = x} ⊆ U₁ ∪ U₂) : IsCompactAdmissibleOn f U₁ :=
  ⟨hU₁, hf.2.1.mono hsub₁,
    hf.2.2.1.of_isClosed_subset isClosed_closure (closure_mono (image_mono hsub₁)),
    (Set.ext fun _ ↦ ⟨fun ⟨hx₁, hfx⟩ ↦ ⟨⟨hsub₁ hx₁, hfx⟩, fun hx₂ ↦ hdisj.le_bot ⟨hx₁, hx₂⟩⟩,
      fun ⟨hx, hx₂⟩ ↦ ⟨(hcov hx).resolve_right hx₂, hx.2⟩⟩ :
      {x ∈ U₁ | f x = x} = {x ∈ U | f x = x} \ U₂) ▸ hf.2.2.2.diff hU₂⟩

/-- Binary additivity of `leraySchauderIndex`. -/
theorem leraySchauderIndex_additivity {f : E → E} {U U₁ U₂ : Set E}
    (hf : IsCompactAdmissibleOn f U) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hsub₁ : U₁ ⊆ U) (hsub₂ : U₂ ⊆ U) (hdisj : Disjoint U₁ U₂)
    (hcov : {x ∈ U | f x = x} ⊆ U₁ ∪ U₂) :
    leraySchauderIndex f U = leraySchauderIndex f U₁ + leraySchauderIndex f U₂ := by
  have hf₁ := isCompactAdmissibleOn_of_subset_union_disjoint_left hf hU₁ hU₂ hsub₁ hdisj hcov
  have hf₂ := isCompactAdmissibleOn_of_subset_union_disjoint_left hf hU₂ hU₁ hsub₂ hdisj.symm
    (by rwa [union_comm])
  obtain ⟨W₁, hW₁o, hW₁b, hFW₁, hW₁cl⟩ := exists_shrunk_bounded_open hf₁.2.2.2 hU₁ fun _ hx ↦ hx.1
  obtain ⟨W₂, hW₂o, hW₂b, hFW₂, hW₂cl⟩ := exists_shrunk_bounded_open hf₂.2.2.2 hU₂ fun _ hx ↦ hx.1
  obtain ⟨ε, hε, hlow⟩ := exists_displacement_lower_bound hf
    (isClosed_frontier.union isClosed_frontier)
    (union_subset ((frontier_subset_closure.trans hW₁cl).trans hsub₁)
      ((frontier_subset_closure.trans hW₂cl).trans hsub₂))
    fun x hx hfx ↦ hx.elim (fun hx₁ ↦ hx₁.2 (hW₁o.interior_eq.symm ▸ hFW₁ ⟨hW₁cl hx₁.1, hfx⟩))
      fun hx₂ ↦ hx₂.2 (hW₂o.interior_eq.symm ▸ hFW₂ ⟨hW₂cl hx₂.1, hfx⟩)
  obtain ⟨V₀, hV₀, O, P, _, hKO, hP_cont, hP_mem, hP_approx⟩ :=
    exists_schauderProjection_of_isCompact hf.2.2.1 hε
  have hmk {U' W : Set E} (hf' : IsCompactAdmissibleOn f U') (hWo : IsOpen W)
      (hWb : Bornology.IsBounded W) (hFW : {x ∈ U' | f x = x} ⊆ W) (hcl : closure W ⊆ U')
      (hsub : U' ⊆ U) (hfr : frontier W ⊆ frontier W₁ ∪ frontier W₂) :=
    isLeraySchauderApprox_of_schauder hWo hWb hFW hcl hV₀ hf'.2.1 hP_cont hP_mem
      (fun x hx ↦ hKO (subset_closure ⟨x, hsub (hcl hx), rfl⟩)) hP_approx fun x hx ↦ hlow x (hfr hx)
  have hA₁ := hmk hf₁ hW₁o hW₁b hFW₁ hW₁cl hsub₁ subset_union_left
  have hA₂ := hmk hf₂ hW₂o hW₂b hFW₂ hW₂cl hsub₂ subset_union_right
  have hA := hmk hf (hW₁o.union hW₂o) (hW₁b.union hW₂b)
    (fun x hx ↦ (hcov hx).imp (fun h1 ↦ hFW₁ ⟨h1, hx.2⟩) (fun h2 ↦ hFW₂ ⟨h2, hx.2⟩))
    (by rw [closure_union]; exact union_subset (hW₁cl.trans hsub₁) (hW₂cl.trans hsub₂)) Subset.rfl
    ((frontier_union_subset W₁ W₂).trans (union_subset_union inter_subset_left inter_subset_right))
  rw [leraySchauderIndex_eq_of_approx hf hA, leraySchauderIndex_eq_of_approx hf₁ hA₁,
    leraySchauderIndex_eq_of_approx hf₂ hA₂]
  exact (isFixedPointIndex_finiteDimFixedPointIndex V₀).additivity
    (isIterateAdmissiblePair_of_approx hA) (hW₁o.preimage continuous_subtype_val)
    (hW₂o.preimage continuous_subtype_val) (preimage_mono subset_union_left)
    (preimage_mono subset_union_right)
    ((hdisj.mono (subset_closure.trans hW₁cl) (subset_closure.trans hW₂cl)).preimage Subtype.val)
    fun _ hx ↦ hx.2

/-- Finite `Finset` additivity of `leraySchauderIndex`. -/
theorem leraySchauderIndex_eq_sum {ι : Type*} (s : Finset ι) {f : E → E} {U : Set E}
    {U_fam : ι → Set E} (hf : IsCompactAdmissibleOn f U)
    (hopen : ∀ i ∈ s, IsOpen (U_fam i)) (hsub : ∀ i ∈ s, U_fam i ⊆ U)
    (hdisj : (s : Set ι).Pairwise (Disjoint on U_fam))
    (hcov : {x ∈ U | f x = x} ⊆ ⋃ i ∈ s, U_fam i) :
    leraySchauderIndex f U = ∑ i ∈ s, leraySchauderIndex f (U_fam i) := by
  induction s using Finset.cons_induction generalizing U with
  | empty =>
    rw [Finset.sum_empty, leraySchauderIndex_excision hf isOpen_empty (empty_subset U)
      (by simpa using hcov), leraySchauderIndex_empty]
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
    rw [Finset.sum_cons, leraySchauderIndex_additivity hf hVo hWo (hsub a ha) hWs hVWd hcov_VW,
      ih (isCompactAdmissibleOn_of_subset_union_disjoint_left hf hWo hVo hWs hVWd.symm
        (by rwa [union_comm])) (fun i hi ↦ hopen i (hs i hi)) (fun _ hi ↦ subset_biUnion_of_mem hi)
        (hdisj.mono (Finset.coe_subset.mpr (Finset.subset_cons has))) fun _ hx ↦ hx.1]

/-- Homotopy invariance of `leraySchauderIndex` along a compact-admissible homotopy. -/
theorem leraySchauderIndex_homotopy {H : ℝ → E → E} {U : Set E}
    (hH : IsCompactAdmissibleHomotopyOn H U) :
    leraySchauderIndex (H 0) U = leraySchauderIndex (H 1) U := by
  obtain ⟨W, hWo, hWb, hFW, hWcl⟩ := exists_shrunk_bounded_open hH.2.2.2 hH.1 fun _ hx ↦ hx.1
  obtain ⟨ε, hε, hlow⟩ := exists_displacement_lower_bound_of_homotopy hH.2.1 hH.2.2.1
    isClosed_frontier (frontier_subset_closure.trans hWcl) fun t ht x hx hfix ↦
      hx.2 (hWo.interior_eq.symm ▸ hFW ⟨hWcl hx.1, t, ht, hfix⟩)
  obtain ⟨V₀, hV₀, O, P, _, hKO, hP_cont, hP_mem, hP_approx⟩ :=
    exists_schauderProjection_of_isCompact hH.2.2.1 hε
  have hmemO (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ closure W) : H t x ∈ O :=
    hKO (subset_closure ⟨(t, x), ⟨ht, hWcl hx⟩, rfl⟩)
  have hG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := isLeraySchauderApprox_of_schauder hWo hWb
    (fun x ⟨hxU, hfx⟩ ↦ hFW ⟨hxU, t, ht, hfx⟩) hWcl hV₀ (hH.at_mem ht).2.1 hP_cont hP_mem
    (hmemO t ht) hP_approx (hlow t ht)
  have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [leraySchauderIndex_eq_of_approx (hH.at_mem ht0) (hG 0 ht0),
    leraySchauderIndex_eq_of_approx (hH.at_mem ht1) (hG 1 ht1)]
  let GV : ℝ → V₀ → V₀ := fun t ↦ restrictToSubmodule V₀ (P ∘ H t)
  have hclV := (continuous_subtype_val (p := (· ∈ V₀))).closure_preimage_subset W
  have hGV_cont : ContinuousOn (fun p : ℝ × V₀ ↦ GV p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ closure ((Subtype.val : V₀ → E) ⁻¹' W)) :=
    continuousOn_toSubmodule (hP_cont.comp (hH.2.1.comp (continuousOn_fst.prodMk
      (continuous_subtype_val.continuousOn.comp continuousOn_snd mapsTo_snd_prod))
      fun p hp ↦ ⟨hp.1, hWcl (hclV hp.2)⟩) fun p hp ↦ hmemO p.1 hp.1 p.2.1 (hclV hp.2))
      fun p _ ↦ restrictToSubmodule_coe (g := P ∘ H p.1) (hP_mem _)
  refine (isFixedPointIndex_finiteDimFixedPointIndex V₀).homotopy (H := GV)
    ⟨hWo.preimage continuous_subtype_val, by simpa using hGV_cont, fun ⟨t, x⟩ ⟨ht, hx_cl, hx_fix⟩ ↦
      ⟨ht, ?_⟩, isCompact_homotopyFixed_of_bounded hWb hGV_cont⟩
  by_contra hxW
  have hx_fr : x.1 ∈ frontier W := ⟨hclV hx_cl, by rwa [hWo.interior_eq]⟩
  have hGx : P (H t x.1) = x.1 := by
    have h := congrArg Subtype.val hx_fix
    rwa [iterate_one, restrictToSubmodule_coe (g := P ∘ H t) (hP_mem _)] at h
  have hlt := (hP_approx (H t x.1) (hmemO t ht x.1 hx_fr.1)).trans_le (hlow t ht x.1 hx_fr)
  rw [hGx] at hlt; exact lt_irrefl _ hlt

private lemma exists_uniform_delta_near_isCompact {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {K U : Set E₁} {φ : E₁ → E₂} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hφ : ContinuousOn φ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, thickening δ K ⊆ U ∧ ∀ y ∈ K, ∀ z : E₁, dist z y < δ → ‖φ z - φ y‖ < ε := by
  obtain ⟨δ₁, hδ₁, hth⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨δ₂, hδ₂, hunif⟩ := Metric.mem_uniformity_dist.mp (hK.uniformContinuousAt_of_continuousAt φ
    (fun x hx ↦ hφ.continuousAt (hU.mem_nhds (hKU hx))) (Metric.dist_mem_uniformity hε))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (thickening_mono (min_le_left _ _) K).trans hth,
    fun y hy z hyz ↦ ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact hunif (by rw [dist_comm]; exact hyz.trans_le (min_le_right _ _)) hy

private lemma leraySchauder_comp_homotopy_step {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {V₀ : Submodule ℝ E₂}
    [FiniteDimensional ℝ V₀] {W₁ : Set E₁} {W₂ : Set E₂} {f₁ : E₁ → E₂} {g : E₂ → E₁}
    {Q : E₁ → E₁} {ε₂ η₂ : ℝ} (hW₂o : IsOpen W₂) (hW₂b : Bornology.IsBounded W₂)
    (hf₁ : ContinuousOn f₁ (closure W₁)) (hg : ContinuousOn g (closure W₂))
    (hQ_cont : ContinuousOn Q (g '' (Subtype.val '' closure ((Subtype.val : V₀ → E₂) ⁻¹' W₂))))
    (hP_mem : ∀ x, f₁ x ∈ V₀)
    (hQ_lt : ∀ y ∈ closure ((Subtype.val : V₀ → E₂) ⁻¹' W₂), ‖Q (g y.1) - g y.1‖ < η₂)
    (hth_W₁ : thickening η₂ (g '' (Subtype.val '' closure ((Subtype.val : V₀ → E₂) ⁻¹' W₂))) ⊆ W₁)
    (hf₁_unif : ∀ y ∈ g '' (Subtype.val '' closure ((Subtype.val : V₀ → E₂) ⁻¹' W₂)),
      ∀ z : E₁, dist z y < η₂ → ‖f₁ z - f₁ y‖ < ε₂ / 2)
    (hfr_est : ∀ y ∈ frontier W₂, ε₂ / 2 ≤ ‖y - f₁ (g y)‖) :
    IsIterateAdmissiblePair 1 (restrictToSubmodule V₀ (f₁ ∘ Q ∘ g))
        ((Subtype.val : V₀ → E₂) ⁻¹' W₂) ∧
      finiteDimFixedPointIndex (restrictToSubmodule V₀ (f₁ ∘ g)) ((Subtype.val : V₀ → E₂) ⁻¹' W₂) =
        finiteDimFixedPointIndex (restrictToSubmodule V₀ (f₁ ∘ Q ∘ g))
          ((Subtype.val : V₀ → E₂) ⁻¹' W₂) ∧
      ∀ y ∈ closure ((Subtype.val : V₀ → E₂) ⁻¹' W₂), Q (g y.1) ∈ W₁ := by
  have hcl := (continuous_subtype_val (p := (· ∈ V₀))).closure_preimage_subset W₂
  let HV₀ : ℝ → V₀ → V₀ := fun t y ↦ ⟨f₁ ((1 - t) • g y.1 + t • Q (g y.1)), hP_mem _⟩
  have hdist (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : V₀)
      (hy : y ∈ closure ((Subtype.val : V₀ → E₂) ⁻¹' W₂)) :
      dist ((1 - t) • g y.1 + t • Q (g y.1)) (g y.1) < η₂ := by
    rw [dist_eq_norm, show (1 - t) • g y.1 + t • Q (g y.1) - g y.1 = t • (Q (g y.1) - g y.1) by
      rw [sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg ht.1]
    have hq := hQ_lt y hy; nlinarith [ht.1, ht.2, norm_nonneg (Q (g y.1) - g y.1)]
  have hW₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : V₀)
      (hy : y ∈ closure ((Subtype.val : V₀ → E₂) ⁻¹' W₂)) :
      (1 - t) • g y.1 + t • Q (g y.1) ∈ W₁ :=
    hth_W₁ (mem_thickening_iff.mpr ⟨g y.1, ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩, hdist t ht y hy⟩)
  have hg_cl : ContinuousOn (fun p : ℝ × V₀ ↦ g p.2.1)
      (Icc (0 : ℝ) 1 ×ˢ closure ((Subtype.val : V₀ → E₂) ⁻¹' W₂)) :=
    hg.comp (continuous_subtype_val.continuousOn.comp continuousOn_snd mapsTo_snd_prod)
      fun _ hp ↦ hcl hp.2
  have hcont : ContinuousOn (fun p : ℝ × V₀ ↦ HV₀ p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ closure ((Subtype.val : V₀ → E₂) ⁻¹' W₂)) :=
    continuousOn_toSubmodule ((hf₁.mono subset_closure).comp
      (((continuousOn_const.sub continuousOn_fst).smul hg_cl).add (continuousOn_fst.smul
        (hQ_cont.comp hg_cl fun p hp ↦ ⟨p.2.1, ⟨p.2, hp.2, rfl⟩, rfl⟩)))
      fun p hp ↦ hW₁ p.1 hp.1 p.2 hp.2) fun _ _ ↦ rfl
  have hadm : IsIterateAdmissibleHomotopy 1 HV₀ ((Subtype.val : V₀ → E₂) ⁻¹' W₂) :=
    ⟨hW₂o.preimage continuous_subtype_val, by simpa using hcont, fun ⟨t, y⟩ ⟨ht, hy_cl, hy_fix⟩ ↦ by
      refine ⟨ht, ?_⟩; by_contra hyW₂
      have hlt := hf₁_unif (g y.1) ⟨y.1, ⟨y, hy_cl, rfl⟩, rfl⟩ _ (hdist t ht y hy_cl)
      rw [show f₁ ((1 - t) • g y.1 + t • Q (g y.1)) = y.1 from congrArg Subtype.val hy_fix] at hlt
      linarith [hfr_est y.1 ⟨hcl hy_cl, by rwa [hW₂o.interior_eq]⟩],
      isCompact_homotopyFixed_of_bounded hW₂b hcont⟩
  have h0 : HV₀ 0 = restrictToSubmodule V₀ (f₁ ∘ g) := funext fun y ↦ Subtype.ext (by
    simp [HV₀, restrictToSubmodule_coe (g := f₁ ∘ g) (hP_mem _)])
  have h1 : HV₀ 1 = restrictToSubmodule V₀ (f₁ ∘ Q ∘ g) := funext fun y ↦ Subtype.ext (by
    simp [HV₀, restrictToSubmodule_coe (g := f₁ ∘ Q ∘ g) (hP_mem _)])
  exact ⟨h1 ▸ hadm.at_one, h0 ▸ h1 ▸ (isFixedPointIndex_finiteDimFixedPointIndex V₀).homotopy hadm,
    fun y hy ↦ by simpa using hW₁ 1 ⟨zero_le_one, le_rfl⟩ y hy⟩

/-- Normed-space commutativity of `leraySchauderIndex` requiring compactness on only one factor. -/
theorem leraySchauderIndex_comp_eq {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {U₁ : Set E₁} {U₂ : Set E₂} {f : E₁ → E₂}
    {g : E₂ → E₁} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hf : ContinuousOn f U₁)
    (hg : ContinuousOn g U₂) (hgf : IsCompactAdmissibleOn (g ∘ f) (U₁ ∩ f ⁻¹' U₂))
    (hfg : IsCompactAdmissibleOn (f ∘ g) (U₂ ∩ g ⁻¹' U₁))
    (hf_comp : IsCompact (closure (f '' (U₁ ∩ f ⁻¹' U₂)))) :
    leraySchauderIndex (g ∘ f) (U₁ ∩ f ⁻¹' U₂) = leraySchauderIndex (f ∘ g) (U₂ ∩ g ⁻¹' U₁) := by
  let V₁ : Set E₁ := U₁ ∩ f ⁻¹' U₂; let V₂ : Set E₂ := U₂ ∩ g ⁻¹' U₁
  have hfV₁ := hf.mono (inter_subset_left (s := U₁) (t := f ⁻¹' U₂))
  have hgV₂ := hg.mono (inter_subset_left (s := U₂) (t := g ⁻¹' U₁))
  have hfF₁ : f '' {x ∈ V₁ | g (f x) = x} ⊆ {y ∈ V₂ | f (g y) = y} := by
    rintro _ ⟨x, ⟨⟨hxU₁, hfxU₂⟩, (h : g (f x) = x)⟩, rfl⟩
    exact ⟨⟨hfxU₂, by change g (f x) ∈ U₁; rwa [h]⟩, congrArg f h⟩
  have hgF₂ : g '' {y ∈ V₂ | f (g y) = y} ⊆ {x ∈ V₁ | g (f x) = x} := by
    rintro _ ⟨y, ⟨⟨hyU₂, hgyU₁⟩, (h : f (g y) = y)⟩, rfl⟩
    exact ⟨⟨hgyU₁, by change f (g y) ∈ U₂; rwa [h]⟩, congrArg g h⟩
  obtain ⟨N₂, hN₂o, _, hF₁N₂, hN₂cl⟩ := exists_shrunk_bounded_open
    (hgf.2.2.2.image_of_continuousOn (hfV₁.mono fun _ hx ↦ hx.1)) hU₂ (hfF₁.trans fun _ hy ↦ hy.1.1)
  obtain ⟨W₁, hW₁o, hW₁b, hFW₁, hW₁cl⟩ := exists_shrunk_bounded_open hgf.2.2.2
    (hfV₁.isOpen_inter_preimage (hf.isOpen_inter_preimage hU₁ hU₂) hN₂o)
    fun x hx ↦ ⟨hx.1, hF₁N₂ ⟨x, hx, rfl⟩⟩
  have hW₁clV₁ : closure W₁ ⊆ V₁ := hW₁cl.trans inter_subset_left
  have hK₁_comp : IsCompact (closure (f '' W₁)) := hf_comp.of_isClosed_subset isClosed_closure
    (closure_mono (image_mono (subset_closure.trans hW₁clV₁)))
  have hK₁_U₂ : closure (f '' W₁) ⊆ U₂ :=
    (closure_mono (image_subset_iff.mpr fun _ hx ↦ (hW₁cl (subset_closure hx)).2)).trans hN₂cl
  have hf_clW₁ : f '' closure W₁ ⊆ closure (f '' W₁) := (hfV₁.mono hW₁clV₁).image_closure
  obtain ⟨W₂, hW₂o, hW₂b, hFW₂, hW₂cl⟩ := exists_shrunk_bounded_open hfg.2.2.2
    (hgV₂.isOpen_inter_preimage (hg.isOpen_inter_preimage hU₂ hU₁) hW₁o)
    fun y hy ↦ ⟨hy.1, hFW₁ (hgF₂ ⟨y, hy, rfl⟩)⟩
  have hW₂clV₂ : closure W₂ ⊆ V₂ := hW₂cl.trans inter_subset_left
  obtain ⟨W₂', hW₂'o, _, hFW₂', hW₂'cl⟩ := exists_shrunk_bounded_open hfg.2.2.2 hW₂o hFW₂
  obtain ⟨ε₁, hε₁, hlow₁⟩ := exists_displacement_lower_bound hgf (isClosed_frontier.union
    ((hfV₁.mono hW₁clV₁).preimage_isClosed_of_isClosed isClosed_closure hW₂'o.isClosed_compl))
    (union_subset (frontier_subset_closure.trans hW₁clV₁) (inter_subset_left.trans hW₁clV₁))
    fun x hx hfix ↦ hx.elim
      (fun hxfr ↦ hxfr.2 (hW₁o.interior_eq.symm ▸ hFW₁ ⟨hW₁clV₁ hxfr.1, hfix⟩))
      fun ⟨hxcl, hfx⟩ ↦ hfx (hFW₂' (hfF₁ ⟨x, ⟨hW₁clV₁ hxcl, hfix⟩, rfl⟩))
  obtain ⟨ε₂, hε₂, hlow₂⟩ := exists_displacement_lower_bound hfg isClosed_frontier
    (frontier_subset_closure.trans hW₂clV₂)
    fun y hy hfix ↦ hy.2 (hW₂o.interior_eq.symm ▸ hFW₂ ⟨hW₂clV₂ hy.1, hfix⟩)
  obtain ⟨δ_W₂, hδ_W₂, hth_W₂⟩ :=
    (hK₁_comp.inter_left isClosed_closure).exists_thickening_subset_open hW₂o
      (inter_subset_left.trans hW₂'cl)
  obtain ⟨δ_g, hδ_g, hth_U₂, hg_unif⟩ := exists_uniform_delta_near_isCompact hK₁_comp hU₂ hK₁_U₂ hg
    (half_pos hε₁)
  obtain ⟨V₀, hV₀, O, P, _, hKO, hP_cont, hP_mem, hP_approx⟩ :=
    exists_schauderProjection_of_isCompact hK₁_comp (lt_min (lt_min hδ_g hδ_W₂) (half_pos hε₂))
  let f₁ : E₁ → E₂ := P ∘ f
  have hf₁_cont : ContinuousOn f₁ (closure W₁) :=
    hP_cont.comp (hfV₁.mono hW₁clV₁) fun x hx ↦ hKO (hf_clW₁ ⟨x, hx, rfl⟩)
  have hP_lt (z : E₂) (hz : z ∈ closure (f '' W₁)) := hP_approx z (hKO hz)
  have hA₂ : IsLeraySchauderApprox (f ∘ g) V₂ W₂ V₀ (f₁ ∘ g) :=
    isLeraySchauderApprox_of_schauder hW₂o hW₂b hFW₂ hW₂clV₂ hV₀ hfg.2.1 hP_cont hP_mem
      (fun y hy ↦ hKO (subset_closure ⟨g y, (hW₂cl hy).2, rfl⟩))
      (fun y hy ↦ (hP_approx y hy).trans_le (min_le_right _ _))
      fun y hy ↦ by linarith [hlow₂ y hy]
  have hW₂V₀_cl := (continuous_subtype_val (p := (· ∈ V₀))).closure_preimage_subset W₂
  have hW₂V₀_comp := isCompact_closure_preimage_of_bounded V₀ hW₂b
  let K₂a : Set E₂ := P '' closure (f '' W₁)
  let K₂b : Set E₂ := Subtype.val '' closure ((Subtype.val : V₀ → E₂) ⁻¹' W₂)
  have hK₂a_U₂ : K₂a ⊆ U₂ := fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ hth_U₂ (mem_thickening_iff.mpr ⟨y, hy, by
    rw [dist_eq_norm]; exact (hP_lt y hy).trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩)
  have hK₂b_clW₂ : K₂b ⊆ closure W₂ := fun _ ⟨_, hy, hEq⟩ ↦ hEq ▸ hW₂V₀_cl hy
  have hM_comp : IsCompact (g '' (K₂a ∪ K₂b)) :=
    ((hK₁_comp.image_of_continuousOn (hP_cont.mono hKO)).union
      (hW₂V₀_comp.image continuous_subtype_val)).image_of_continuousOn
      (hg.mono (union_subset hK₂a_U₂ (hK₂b_clW₂.trans (hW₂clV₂.trans inter_subset_left))))
  obtain ⟨η₂, hη₂, hth_W₁, hf₁_unif⟩ := exists_uniform_delta_near_isCompact
    ((hW₂V₀_comp.image continuous_subtype_val).image_of_continuousOn
      (hgV₂.mono (hK₂b_clW₂.trans hW₂clV₂))) hW₁o
    (fun _ ⟨_, hy, hEq⟩ ↦ hEq ▸ (hW₂cl (hK₂b_clW₂ hy)).2)
    (hf₁_cont.mono subset_closure) (half_pos hε₂)
  obtain ⟨V₁s, hV₁s, O', Q, _, hMO', hQ_cont, hQ_mem, hQ_approx⟩ :=
    exists_schauderProjection_of_isCompact hM_comp (lt_min (half_pos hε₁) hη₂)
  have hQgf_est (x : E₁) (hx : x ∈ closure W₁) : ‖Q (g (f₁ x)) - g (f x)‖ < ε₁ := by
    have hfxK : f x ∈ closure (f '' W₁) := hf_clW₁ ⟨x, hx, rfl⟩
    have hdg := hg_unif (f x) hfxK (f₁ x) (by
      rw [dist_eq_norm]
      exact (hP_lt (f x) hfxK).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hdq := (hQ_approx (g (f₁ x)) (hMO' ⟨f₁ x, Or.inl ⟨f x, hfxK, rfl⟩, rfl⟩)).trans_le
      (min_le_left _ _)
    have htri : ‖Q (g (f₁ x)) - g (f x)‖ ≤ ‖Q (g (f₁ x)) - g (f₁ x)‖ + ‖g (f₁ x) - g (f x)‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (Q (g (f₁ x)) - g (f₁ x)) (g (f₁ x) - g (f x))
    linarith
  have hA₁ : IsLeraySchauderApprox (g ∘ f) V₁ W₁ V₁s (Q ∘ g ∘ f₁) :=
    ⟨hW₁o, hW₁b, hFW₁, hW₁clV₁, hV₁s,
      hQ_cont.comp (hg.comp hf₁_cont fun x hx ↦ hK₂a_U₂ ⟨f x, hf_clW₁ ⟨x, hx, rfl⟩, rfl⟩)
        fun x hx ↦ hMO' ⟨f₁ x, Or.inl ⟨f x, hf_clW₁ ⟨x, hx, rfl⟩, rfl⟩, rfl⟩,
      fun _ _ ↦ hQ_mem _, fun x hx ↦ (hQgf_est x hx.1).trans_le (hlow₁ x (Or.inl hx))⟩
  have ⟨hadm₂_fin, hhom, hQ_W₁⟩ := leraySchauder_comp_homotopy_step (V₀ := V₀) hW₂o hW₂b hf₁_cont
    (hgV₂.mono hW₂clV₂) (hQ_cont.mono fun _ ⟨y, hy, hEq⟩ ↦ hMO' ⟨y, Or.inr hy, hEq⟩)
    (fun _ ↦ hP_mem _) (fun y hy ↦
      (hQ_approx (g y.1) (hMO' ⟨y.1, Or.inr ⟨y, hy, rfl⟩, rfl⟩)).trans_le (min_le_right _ _))
    hth_W₁ hf₁_unif fun y hy ↦ by
      have hP_est : ‖f₁ (g y) - f (g y)‖ < ε₂ / 2 :=
        (hP_lt (f (g y)) (subset_closure ⟨g y, (hW₂cl hy.1).2, rfl⟩)).trans_le (min_le_right _ _)
      have htri : ‖y - f (g y)‖ ≤ ‖y - f₁ (g y)‖ + ‖f₁ (g y) - f (g y)‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (y - f₁ (g y)) (f₁ (g y) - f (g y))
      have hlo : ε₂ ≤ ‖y - f (g y)‖ := hlow₂ y hy; linarith
  rw [leraySchauderIndex_eq_of_approx hgf hA₁, leraySchauderIndex_eq_of_approx hfg hA₂, hhom]
  let f_fin : V₁s → V₀ := fun x ↦ ⟨f₁ x.1, hP_mem (f x.1)⟩
  let g_fin : V₀ → V₁s := fun y ↦ ⟨Q (g y.1), hQ_mem (g y.1)⟩
  have hgf_eq : g_fin ∘ f_fin = restrictToSubmodule V₁s (Q ∘ g ∘ f₁) := funext fun _ ↦
    Subtype.ext (restrictToSubmodule_coe (g := Q ∘ g ∘ f₁) (hQ_mem _)).symm
  have hfg_eq : f_fin ∘ g_fin = restrictToSubmodule V₀ (f₁ ∘ Q ∘ g) := funext fun _ ↦
    Subtype.ext (restrictToSubmodule_coe (g := f₁ ∘ Q ∘ g) (hP_mem _)).symm
  have hW₁V₁_cl := (continuous_subtype_val (p := (· ∈ V₁s))).closure_preimage_subset W₁
  rw [← hgf_eq, ← hfg_eq]
  refine finiteDimFixedPointIndex_comp_eq (hgf_eq ▸ isIterateAdmissiblePair_of_approx hA₁)
    (hfg_eq ▸ hadm₂_fin)
    (continuousOn_toSubmodule (hf₁_cont.comp continuous_subtype_val.continuousOn hW₁V₁_cl)
      fun _ _ ↦ rfl)
    (continuousOn_toSubmodule (hQ_cont.comp ((hgV₂.mono hW₂clV₂).comp
      continuous_subtype_val.continuousOn hW₂V₀_cl)
      fun y hy ↦ hMO' ⟨y.1, Or.inr ⟨y, hy, rfl⟩, rfl⟩) fun _ _ ↦ rfl)
    (fun x ⟨hx_fix, hx_cl⟩ ↦ ?_) fun y ⟨_, hy_cl⟩ ↦ hQ_W₁ y hy_cl
  have hxcl₁ := hW₁V₁_cl hx_cl
  have hfx_W₂' : f x.1 ∈ W₂' := by
    by_contra hnot
    have hlt := hQgf_est x.1 hxcl₁
    have hlo : ε₁ ≤ ‖x.1 - g (f x.1)‖ := hlow₁ x.1 (Or.inr ⟨hxcl₁, hnot⟩)
    rw [show Q (g (f₁ x.1)) = x.1 from congrArg Subtype.val hx_fix] at hlt; linarith
  have hfx_inter : f x.1 ∈ closure W₂' ∩ closure (f '' W₁) :=
    ⟨subset_closure hfx_W₂', hf_clW₁ ⟨x.1, hxcl₁, rfl⟩⟩
  exact hth_W₂ (mem_thickening_iff.mpr ⟨f x.1, hfx_inter, by
    rw [dist_eq_norm]
    exact (hP_lt (f x.1) hfx_inter.2).trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩)

end LeraySchauderProperties

section FiniteFixedPointApproximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_contDiff_approx_on_isCompact {d : ℕ} {A : Set (Fin d → ℝ)} (hA : IsCompact A)
    {g : (Fin d → ℝ) → (Fin d → ℝ)} (hg : ContinuousOn g A) {η : ℝ} (hη : 0 < η) :
    ∃ Q : (Fin d → ℝ) → (Fin d → ℝ), ContDiff ℝ 1 Q ∧ ∀ x ∈ A, ‖Q x - g x‖ < η := by
  let C1Alg : Subalgebra ℝ C(Fin d → ℝ, ℝ) :=
    { carrier := {φ : C(Fin d → ℝ, ℝ) | ContDiff ℝ 1 φ}
      mul_mem' := fun {f₁ f₂} hf₁ hf₂ ↦ by
        change ContDiff ℝ 1 fun x ↦ f₁ x * f₂ x; exact hf₁.mul hf₂
      one_mem' := by change ContDiff ℝ 1 fun _ : Fin d → ℝ ↦ (1 : ℝ); exact contDiff_const
      add_mem' := fun {f₁ f₂} hf₁ hf₂ ↦ by
        change ContDiff ℝ 1 fun x ↦ f₁ x + f₂ x; exact hf₁.add hf₂
      zero_mem' := by change ContDiff ℝ 1 fun _ : Fin d → ℝ ↦ (0 : ℝ); exact contDiff_const
      algebraMap_mem' := fun c ↦ by
        change ContDiff ℝ 1 fun _ : Fin d → ℝ ↦ c; exact contDiff_const }
  let res : C(Fin d → ℝ, ℝ) →⋆ₐ[ℝ] C(A, ℝ) :=
    ContinuousMap.compStarAlgHom' ℝ ℝ ⟨Subtype.val, continuous_subtype_val⟩
  let AK : Subalgebra ℝ C(A, ℝ) := Subalgebra.map res C1Alg
  have hsep : AK.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hxy)
    let proj : C(Fin d → ℝ, ℝ) := ⟨fun z ↦ z i, continuous_apply i⟩
    have hp : proj ∈ C1Alg := contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i (n := 1)
    exact ⟨res proj, ⟨res proj, Subalgebra.mem_map.mpr ⟨proj, hp, rfl⟩, rfl⟩, hi⟩
  have hcoord (i : Fin d) :
      ∃ q : C(Fin d → ℝ, ℝ), ContDiff ℝ 1 q ∧ ∀ x ∈ A, ‖q x - g x i‖ < η := by
    have : CompactSpace A := isCompact_iff_compactSpace.mp hA
    obtain ⟨⟨qA, hqA⟩, happrox⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints AK hsep
        (fun x : A ↦ g x.1 i) ((continuous_apply i).comp_continuousOn hg).domRestrict η hη
    obtain ⟨q, hqC1, hqeq⟩ := Subalgebra.mem_map.mp hqA
    exact ⟨q, hqC1, fun x hx ↦ by
      simpa [show qA ⟨x, hx⟩ = q x from DFunLike.congr_fun hqeq.symm ⟨x, hx⟩]
        using happrox ⟨x, hx⟩⟩
  choose q hq_cd hq_est using hcoord
  exact ⟨fun x i ↦ q i x, contDiff_pi.mpr hq_cd,
    fun x hx ↦ (pi_norm_lt_iff hη).mpr fun i ↦ hq_est i x hx⟩

private lemma exists_regular_value_finite_preimage {d : ℕ} {A U_w : Set (Fin d → ℝ)}
    (hA : IsCompact A) (hUw_open : IsOpen U_w) (hUw_ne : U_w.Nonempty)
    {Φ : (Fin d → ℝ) → (Fin d → ℝ)} (hΦ : ContDiff ℝ 1 Φ) :
    ∃ w ∈ U_w, {x ∈ A | Φ x = w}.Finite := by
  let Crit : Set (Fin d → ℝ) := {x ∈ A | (fderiv ℝ Φ x).det = 0}
  have hCrit_closed : IsClosed Crit := hA.isClosed.inter (isClosed_eq
    (ContinuousLinearMap.continuous_det.comp (hΦ.continuous_fderiv one_ne_zero)) continuous_const)
  have hvol_zero : MeasureTheory.volume (Φ '' Crit) = 0 :=
    nonpos_iff_eq_zero.mp ((MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv
      MeasureTheory.volume hCrit_closed.measurableSet (f' := fderiv ℝ Φ)
      fun x _ ↦ (hΦ.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt).trans_eq
      (MeasureTheory.setLIntegral_eq_zero hCrit_closed.measurableSet fun _ hx ↦ by simp [hx.2]))
  have hex : ∃ w ∈ U_w, w ∉ Φ '' Crit := by
    by_contra hsub; push Not at hsub
    exact (hUw_open.measure_pos MeasureTheory.volume hUw_ne).ne'
      (nonpos_iff_eq_zero.mp ((MeasureTheory.measure_mono hsub).trans_eq hvol_zero))
  obtain ⟨w, hw, hw_reg⟩ := hex
  let Z : Set (Fin d → ℝ) := {x ∈ A | Φ x = w}
  have hiso (x : Z) : ∃ U : Set (Fin d → ℝ), IsOpen U ∧ x.1 ∈ U ∧ U ∩ Z = {x.1} := by
    let L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
      (LinearMap.equivOfDetNeZero (fderiv ℝ Φ x.1).toLinearMap
        fun h0 ↦ hw_reg ⟨x.1, ⟨x.2.1, h0⟩, x.2.2⟩).toContinuousLinearEquiv
    have hs : HasStrictFDerivAt Φ (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) x.1 :=
      (show (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = fderiv ℝ Φ x.1 by ext : 1; rfl) ▸
        hΦ.hasStrictFDerivAt one_ne_zero
    let φ := hs.toOpenPartialHomeomorph Φ
    refine ⟨φ.source, φ.open_source, hs.mem_toOpenPartialHomeomorph_source, Set.ext fun y ↦
      ⟨fun ⟨hyS, hyZ⟩ ↦ φ.injOn hyS hs.mem_toOpenPartialHomeomorph_source (hyZ.2.trans x.2.2.symm),
      fun (hy : y = x.1) ↦ hy ▸ ⟨hs.mem_toOpenPartialHomeomorph_source, x.2⟩⟩⟩
  choose U hUo hxU hUZ using hiso
  obtain ⟨s, hsZ⟩ := (hA.of_isClosed_subset (hA.isClosed.inter
    (isClosed_eq hΦ.continuous continuous_const)) fun _ hx ↦ hx.1).elim_finite_subcover U hUo
      fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hxU ⟨y, hy⟩⟩
  refine ⟨w, hw, (s.finite_toSet.image Subtype.val).subset fun y hy ↦ ?_⟩
  rcases mem_iUnion₂.mp (hsZ hy) with ⟨x, hxs, hyU⟩
  exact ⟨x, hxs, (mem_singleton_iff.mp (hUZ x ▸ ⟨hyU, hy⟩ : y ∈ ({x.1} : Set _))).symm⟩

private lemma exists_sard_regular_perturbation_on_submodule {V₀ : Submodule ℝ E}
    [FiniteDimensional ℝ V₀] {K₀ : Set V₀} (hK₀_comp : IsCompact K₀) {g_V₀ : V₀ → V₀}
    (hgV₀_cont : ContinuousOn g_V₀ K₀) {r : ℝ} (hr : 0 < r) :
    ∃ (ψ : E → E) (w : V₀), Continuous ψ ∧ (∀ z, ψ z ∈ V₀) ∧ (∀ z, ‖ψ z‖ ≤ r) ∧ ‖(w : E)‖ < r ∧
      {x ∈ K₀ | (g_V₀ x : E) + ψ x.1 + (w : E) = (x : E)}.Finite := by
  let d : ℕ := Module.finrank ℝ V₀
  let e : V₀ ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let A : Set (Fin d → ℝ) := e '' K₀
  have hA_comp : IsCompact A := hK₀_comp.image e.continuous
  let C_e : ℝ := ‖(e.symm : (Fin d → ℝ) →L[ℝ] V₀)‖ + 1
  have hCe : 0 < C_e := by positivity
  obtain ⟨Q_e, hQe_cd, hQe_est⟩ := exists_contDiff_approx_on_isCompact hA_comp
    (e.continuous.comp_continuousOn (hgV₀_cont.comp e.symm.continuous.continuousOn
      fun _ ⟨x, hx, h⟩ ↦ h ▸ by simpa using hx)) (show 0 < r / C_e by positivity)
  let Q_V₀ : V₀ → V₀ := e.symm ∘ Q_e ∘ e
  have hQV₀_est (x : V₀) (hx : x ∈ K₀) : ‖Q_V₀ x - g_V₀ x‖ < r := by
    rw [show Q_V₀ x - g_V₀ x = e.symm (Q_e (e x) - (e ∘ g_V₀ ∘ e.symm) (e x)) by
      simp [Q_V₀, map_sub]]
    exact ((e.symm : (Fin d → ℝ) →L[ℝ] V₀).le_opNorm _).trans_lt
      (((mul_le_mul_of_nonneg_right (by linarith : _ ≤ C_e) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left (hQe_est (e x) ⟨x, hx, rfl⟩) hCe)).trans_eq
        (mul_div_cancel₀ _ hCe.ne'))
  let K₀E : Set E := Subtype.val '' K₀
  let toV₀ (z : K₀E) : V₀ := ⟨z.1, let ⟨y₀, _, hy₀⟩ := z.2; hy₀ ▸ y₀.2⟩
  have htoV₀_mem (z : K₀E) : toV₀ z ∈ K₀ := by
    rcases z.2 with ⟨y₀, hy₀, hyeq⟩; exact (Subtype.ext hyeq.symm : toV₀ z = y₀) ▸ hy₀
  let D : V₀ → V₀ := Q_V₀ - g_V₀
  have hD_cont : ContinuousOn D K₀ :=
    (e.symm.continuous.comp (hQe_cd.continuous.comp e.continuous)).continuousOn.sub hgV₀_cont
  let d_fun : K₀E → closedBall (0 : V₀) r := fun z ↦
    ⟨D (toV₀ z), mem_closedBall_zero_iff.mpr (hQV₀_est _ (htoV₀_mem z)).le⟩
  obtain ⟨Ψ, hΨ_ext, _⟩ := TopologicalSpace.dugundji_extension_of_convex
    (hK₀_comp.image continuous_subtype_val).isClosed ⟨0, mem_closedBall_self hr.le⟩
    (convex_closedBall (0 : V₀) r)
    ⟨d_fun, (hD_cont.comp_continuous (continuous_subtype_val.subtype_mk _) htoV₀_mem).subtype_mk _⟩
  obtain ⟨_, ⟨w, hw_ball, rfl⟩, hfin_Z⟩ := exists_regular_value_finite_preimage hA_comp
    (e.toHomeomorph.isOpenMap _ (isOpen_ball (x := (0 : V₀)) (ε := r)))
    ⟨e 0, 0, mem_ball_self hr, rfl⟩ (contDiff_id.sub hQe_cd)
  refine ⟨fun z ↦ ((Ψ z : V₀) : E), w,
    continuous_subtype_val.comp (continuous_subtype_val.comp Ψ.continuous),
    fun z ↦ (Ψ z).1.2, fun z ↦ mem_closedBall_zero_iff.mp (Ψ z).2,
    by simpa using mem_ball_zero_iff.mp hw_ball,
    (hfin_Z.image e.symm).subset fun y ⟨hyK₀, hy_eq⟩ ↦ ?_⟩
  have hD : ((Ψ y.1 : V₀) : E) = (Q_V₀ y : E) - (g_V₀ y : E) := by
    let zy : K₀E := ⟨y.1, y, hyK₀, rfl⟩
    have h1 := congrArg (Subtype.val : closedBall (0 : V₀) r → V₀) (DFunLike.congr_fun hΨ_ext zy)
    have h2 : toV₀ zy = y := Subtype.ext rfl
    exact congrArg (Subtype.val : V₀ → E) (by simpa [d_fun, h2, zy, D] using h1)
  dsimp only at hy_eq; rw [hD] at hy_eq
  refine ⟨e y, ⟨⟨y, hyK₀, rfl⟩, ?_⟩, e.symm_apply_apply y⟩
  have hsub : y - Q_V₀ y = w :=
    Subtype.ext (eq_of_sub_eq_zero (by rw [Submodule.coe_sub, ← hy_eq]; abel))
  simpa [Q_V₀, map_sub] using congrArg e hsub

/-- **Finite-fixed-point compact homotopy approximation theorem**: if `S : E → E` is
compact-admissible on open `V ⊆ N` (`N` open) with `closure (S '' V) ⊆ N`, then `S` is
compact-admissibly homotopic on `V` inside `N` to a map with finitely many fixed points in `V`. -/
theorem exists_finite_fixedPoints_homotopy_of_isCompactAdmissibleOn
    {N V : Set E} {S : E → E} (hN : IsOpen N) (hVN : V ⊆ N)
    (hS : IsCompactAdmissibleOn S V) (hSN : closure (S '' V) ⊆ N) :
    ∃ H : ℝ → E → E, IsCompactAdmissibleHomotopyOn H V ∧ (∀ x ∈ V, H 0 x = S x) ∧
      closure ((fun p : ℝ × E ↦ H p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ V)) ⊆ N ∧
      {x ∈ V | H 1 x = x}.Finite := by
  by_cases hFne : {x ∈ V | S x = x}.Nonempty
  · obtain ⟨W₁, hW₁o, _, hFW₁, hW₁cl⟩ := exists_shrunk_bounded_open
      hS.2.2.2 (hS.1.inter hN) fun x hx ↦ ⟨hx.1, hVN hx.1⟩
    have hW₁clV : closure W₁ ⊆ V := hW₁cl.trans inter_subset_left
    obtain ⟨W₀, hW₀o, hW₀b, hFW₀, hW₀cl⟩ := exists_shrunk_bounded_open hS.2.2.2 hW₁o hFW₁
    obtain ⟨χ, hχ0, hχ1, hχ01⟩ := exists_continuous_zero_one_of_isClosed hW₁o.isClosed_compl
      isClosed_closure (disjoint_compl_left_iff_subset.mpr hW₀cl)
    let K : Set E := closure (S '' V)
    obtain ⟨δ_N, hδ_N, hth_N⟩ := hS.2.2.1.exists_thickening_subset_open hN hSN
    obtain ⟨ε, hε, hlow⟩ := exists_displacement_lower_bound hS (isClosed_closure.sdiff hW₀o)
      (sdiff_subset.trans hW₁clV) fun x ⟨hxcl, hx0⟩ hfx ↦ hx0 (hFW₀ ⟨hW₁clV hxcl, hfx⟩)
    let δ : ℝ := min ε δ_N; have hδ : 0 < δ := lt_min hε hδ_N
    obtain ⟨V₀, hV₀, O, P, _, hKO, hP_cont, hP_mem, hP_approx⟩ :=
      exists_schauderProjection_of_isCompact hS.2.2.1 (show 0 < δ / 3 by positivity)
    let K₀ : Set V₀ := closure ((Subtype.val : V₀ → E) ⁻¹' W₀)
    have hK₀_cl := (continuous_subtype_val (p := (· ∈ V₀))).closure_preimage_subset W₀
    let g_V₀ : V₀ → V₀ := restrictToSubmodule V₀ (P ∘ S)
    have hgV₀_cont : ContinuousOn g_V₀ K₀ :=
      continuousOn_toSubmodule (hP_cont.comp ((hS.2.1.mono (hW₀cl.trans (subset_closure.trans
        hW₁clV))).comp continuous_subtype_val.continuousOn hK₀_cl) fun x hx ↦
          hKO (subset_closure ⟨x.1, hW₁clV (subset_closure (hW₀cl (hK₀_cl hx))), rfl⟩))
        fun _ _ ↦ restrictToSubmodule_coe (g := P ∘ S) (hP_mem _)
    obtain ⟨ψ, w, hψ_cont, hψ_mem, hψ_norm, hw_norm, hfin_V₀⟩ :=
      exists_sard_regular_perturbation_on_submodule (isCompact_closure_preimage_of_bounded V₀ hW₀b)
        hgV₀_cont (show 0 < δ / 3 by positivity)
    let H : ℝ → E → E := fun t x ↦ S x + (t * χ x) • (P (S x) - S x + ψ x + (w : E))
    have hsum_lt (y : E) (hyK : y ∈ K) (v : E) (hv : ‖v‖ ≤ δ / 3) :
        ‖P y - y + v + (w : E)‖ < δ := by
      have hPy : ‖P y - y‖ < δ / 3 := hP_approx y (hKO hyK)
      exact (norm_add_le _ _).trans_lt
        ((add_le_add_left (norm_add_le _ _) _).trans_lt (by linarith))
    let B₀ : Set V₀ := closedBall (0 : V₀) (δ / 3)
    let Φ_img : K × Icc (0 : ℝ) 1 × B₀ → E := fun q ↦
      q.1.1 + q.2.1.1 • (P q.1.1 - q.1.1 + (q.2.2.1 : E) + (w : E))
    have hΦ_cont : Continuous Φ_img := (continuous_subtype_val.comp continuous_fst).add
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).smul
        ((((hP_cont.comp_continuous (continuous_subtype_val.comp continuous_fst)
          fun q ↦ hKO q.1.2).sub (continuous_subtype_val.comp continuous_fst)).add
          (continuous_subtype_val.comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_snd)))).add continuous_const))
    have : CompactSpace K := isCompact_iff_compactSpace.mp hS.2.2.1
    have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    have : CompactSpace B₀ := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let K_H : Set E := range Φ_img
    have hKH_comp : IsCompact K_H := isCompact_range hΦ_cont
    have hKH_N : K_H ⊆ N := by
      rintro _ ⟨⟨⟨y, hyK⟩, ⟨s, hs⟩, ⟨v, hv⟩⟩, rfl⟩
      refine hth_N (mem_thickening_iff.mpr ⟨y, hyK, ?_⟩)
      rw [dist_eq_norm, show Φ_img (⟨y, hyK⟩, ⟨s, hs⟩, ⟨v, hv⟩) - y =
        s • (P y - y + (v : E) + (w : E)) by simp [Φ_img], norm_smul, Real.norm_of_nonneg hs.1]
      have hsum := hsum_lt y hyK (v : E) (mem_closedBall_zero_iff.mp hv)
      exact (show s * ‖P y - y + (v : E) + (w : E)‖ < δ by
        nlinarith [hs.1, hs.2, norm_nonneg (P y - y + (v : E) + (w : E))]).trans_le
        (min_le_right _ _)
    have hH_img : (fun p : ℝ × E ↦ H p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ V) ⊆ K_H := by
      rintro _ ⟨⟨t, x⟩, ⟨ht, hxV⟩, rfl⟩
      exact ⟨(⟨S x, subset_closure ⟨x, hxV, rfl⟩⟩, ⟨t * χ x, ⟨mul_nonneg ht.1 (hχ01 x).1,
        by nlinarith [ht.1, ht.2, (hχ01 x).1, (hχ01 x).2]⟩⟩,
        ⟨⟨ψ x, hψ_mem x⟩, mem_closedBall_zero_iff.mpr (hψ_norm x)⟩), rfl⟩
    have hH_cl_KH := closure_minimal hH_img hKH_comp.isClosed
    have hSV : ContinuousOn (fun p : ℝ × E ↦ S p.2) (Icc (0 : ℝ) 1 ×ˢ V) :=
      hS.2.1.comp continuousOn_snd mapsTo_snd_prod
    have hH_cont : ContinuousOn (fun p : ℝ × E ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ V) :=
      hSV.add ((continuousOn_fst.mul (χ.continuous.comp continuous_snd).continuousOn).smul
        ((((hP_cont.comp hSV fun p hp ↦ hKO (subset_closure ⟨p.2, hp.2, rfl⟩)).sub hSV).add
          (hψ_cont.comp continuous_snd).continuousOn).add continuousOn_const))
    have hH_fix_W₀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hxV : x ∈ V) (hfix : H t x = x) :
        x ∈ W₀ := by
      by_cases hxW₁ : x ∈ W₁
      · by_contra hxW₀
        have htχ : 0 ≤ t * χ x ∧ t * χ x ≤ 1 :=
          ⟨mul_nonneg ht.1 (hχ01 x).1, by nlinarith [ht.1, ht.2, (hχ01 x).1, (hχ01 x).2]⟩
        have hsum := hsum_lt (S x) (subset_closure ⟨x, hxV, rfl⟩) (ψ x) (hψ_norm x)
        have hlt : ‖H t x - S x‖ < δ := by
          rw [show H t x - S x = (t * χ x) • (P (S x) - S x + ψ x + (w : E)) by simp [H],
            norm_smul, Real.norm_of_nonneg htχ.1]
          nlinarith [htχ.1, htχ.2, norm_nonneg (P (S x) - S x + ψ x + (w : E))]
        rw [hfix] at hlt; linarith [hlow x ⟨subset_closure hxW₁, hxW₀⟩, min_le_left ε δ_N]
      · exact hFW₀ ⟨hxV, by simpa [H, hχ0 hxW₁] using hfix⟩
    have hfin : {x ∈ V | H 1 x = x}.Finite := by
      refine (hfin_V₀.image Subtype.val).subset fun x ⟨hxV, hfix⟩ ↦ ?_
      have hxW₀ := hH_fix_W₀ 1 ⟨zero_le_one, le_rfl⟩ x hxV hfix
      have hx_eq : P (S x) + ψ x + (w : E) = x :=
        (by abel : P (S x) + ψ x + (w : E) = S x + (P (S x) - S x + ψ x + (w : E))).trans
          (by simpa [H, hχ1 (subset_closure hxW₀)] using hfix)
      let y : V₀ := ⟨x, hx_eq ▸ V₀.add_mem (V₀.add_mem (hP_mem (S x)) (hψ_mem x)) w.2⟩
      exact ⟨y, ⟨subset_closure hxW₀, by
        rwa [show (g_V₀ y : E) = P (S x) from
          restrictToSubmodule_coe (g := P ∘ S) (hP_mem _)]⟩, rfl⟩
    exact ⟨H, ⟨hS.1, hH_cont, hKH_comp.of_isClosed_subset isClosed_closure hH_cl_KH,
      isCompact_homotopy_fixed_in_subset hH_cont isClosed_closure
        (hW₀cl.trans (subset_closure.trans hW₁clV)) hKH_comp hH_img
        fun t ht x hxV hfix ↦ subset_closure (hH_fix_W₀ t ht x hxV hfix)⟩,
      fun _ _ ↦ by simp [H], hH_cl_KH.trans hKH_N, hfin⟩
  · have hsub_img : (fun p : ℝ × E ↦ S p.2) '' (Icc (0 : ℝ) 1 ×ˢ V) ⊆ S '' V :=
      fun _ ⟨p, hp, h⟩ ↦ ⟨p.2, hp.2, h⟩
    refine ⟨fun _ ↦ S, ⟨hS.1, hS.2.1.comp continuousOn_snd mapsTo_snd_prod,
      hS.2.2.1.of_isClosed_subset isClosed_closure (closure_mono hsub_img),
      (eq_empty_iff_forall_notMem.mpr fun x ⟨hxV, _, _, hfx⟩ ↦ hFne ⟨x, hxV, hfx⟩ :
        {x ∈ V | ∃ t ∈ Icc (0 : ℝ) 1, S x = x} = ∅) ▸ isCompact_empty⟩,
      fun _ _ ↦ rfl, (closure_mono hsub_img).trans hSN,
      (not_nonempty_iff_eq_empty.mp hFne) ▸ finite_empty⟩

end FiniteFixedPointApproximation

section Witnesses

/-- Nontrivial positive witness on `ℝ`: constant `0` on `ball 0 1` has Leray–Schauder index `1`. -/
theorem isCompactAdmissibleOn_const_zero_ball :
    IsCompactAdmissibleOn (fun _ : ℝ ↦ (0 : ℝ)) (ball (0 : ℝ) 1) ∧
      leraySchauderIndex (fun _ : ℝ ↦ (0 : ℝ)) (ball (0 : ℝ) 1) = 1 :=
  ⟨isCompactAdmissibleOn_const isOpen_ball 0,
    leraySchauderIndex_const_of_mem isOpen_ball (mem_ball_self zero_lt_one)⟩

/-- Nontrivial negative witness on `ℝ`: `id` is not compact-admissible on `ball 0 1`. -/
theorem not_isCompactAdmissibleOn_id_ball :
    ¬ IsCompactAdmissibleOn (id : ℝ → ℝ) (ball (0 : ℝ) 1) := fun h ↦ by
  have hcl : IsClosed (ball (0 : ℝ) 1) :=
    ((by ext x; simp : {x ∈ ball (0 : ℝ) 1 | id x = x} = ball (0 : ℝ) 1) ▸ h.2.2.2).isClosed
  have h1 : (1 : ℝ) ∈ closure (ball (0 : ℝ) 1) := by
    rw [Real.ball_eq_Ioo, closure_Ioo (by norm_num : (0 : ℝ) - 1 ≠ 0 + 1)]; norm_num
  rw [hcl.closure_eq, mem_ball_zero_iff] at h1; norm_num at h1

/-- Nontrivial positive witness on `ℝ`: the constant homotopy `0` on `ball 0 1`. -/
theorem isCompactAdmissibleHomotopyOn_const_zero_ball :
    IsCompactAdmissibleHomotopyOn (fun _ _ : ℝ ↦ (0 : ℝ)) (ball (0 : ℝ) 1) :=
  ⟨isOpen_ball, continuousOn_const, isCompact_singleton.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ ⟨_, _, h⟩ ↦ h.symm) isClosed_singleton),
    (Set.ext fun x ↦ ⟨fun ⟨_, _, _, h⟩ ↦ h.symm, fun (h : x = 0) ↦ by
      subst h; exact ⟨mem_ball_self zero_lt_one, 0, left_mem_Icc.mpr zero_le_one, rfl⟩⟩ :
      {x ∈ ball (0 : ℝ) 1 | ∃ t ∈ Icc (0 : ℝ) 1, (0 : ℝ) = x} = {0}) ▸ isCompact_singleton⟩

/-- Nontrivial negative witness on `ℝ`: stationary `id` homotopy is not compact-admissible. -/
theorem not_isCompactAdmissibleHomotopyOn_id_ball :
    ¬ IsCompactAdmissibleHomotopyOn (fun _ : ℝ ↦ (id : ℝ → ℝ)) (ball (0 : ℝ) 1) := fun h ↦
  not_isCompactAdmissibleOn_id_ball (h.at_mem ⟨le_rfl, zero_le_one⟩)

/-- Nontrivial positive witness on `ℝ` for `IsLeraySchauderApprox`. -/
theorem isLeraySchauderApprox_const_zero_ball :
    IsLeraySchauderApprox (fun _ : ℝ ↦ (0 : ℝ)) (ball (0 : ℝ) 2) (ball (0 : ℝ) 1)
      (⊥ : Submodule ℝ ℝ) (fun _ : ℝ ↦ (0 : ℝ)) := by
  refine ⟨isOpen_ball, isBounded_ball, fun x ⟨_, h⟩ ↦ by simp [h.symm],
    (closure_ball (0 : ℝ) one_ne_zero).symm ▸ closedBall_subset_ball (by norm_num : (1 : ℝ) < 2),
    inferInstance, continuousOn_const, fun _ _ ↦ Submodule.zero_mem _, fun x hx ↦ ?_⟩
  rw [frontier_ball (0 : ℝ) one_ne_zero, mem_sphere_zero_iff_norm] at hx
  simp [hx]

/-- Nontrivial negative witness on `ℝ` for `IsLeraySchauderApprox`. -/
theorem not_isLeraySchauderApprox_id_ball :
    ¬ IsLeraySchauderApprox (id : ℝ → ℝ) (ball (0 : ℝ) 2) (ball (0 : ℝ) 1)
      (⊥ : Submodule ℝ ℝ) (fun _ : ℝ ↦ (0 : ℝ)) := fun h ↦ by
  have hlt := h.2.2.2.2.2.2.2 1 (by rw [frontier_ball (0 : ℝ) one_ne_zero]; simp)
  norm_num at hlt

end Witnesses

end Dynamics
