module

public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Topology.Covering.Degree
public import TauCeti.Topology.Covering.IsFiniteCover

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Topology.Homotopy.Monodromy.Basic

/-!
# Sections, Sheet Splitting, Monodromy Fixed Points, and Global Triviality of Covering Maps

This module develops the theory of globally trivial covering maps, product projections with
discrete fibers, clopen sheet splitting along continuous sections of arbitrary covering maps, the
bijection between continuous global sections and monodromy-invariant basepoint lifts, global
triviality criteria via trivial monodromy and universal sections, and concrete positive and
negative witnesses on the unit circle `AddCircle (1 : ℝ)`.

## Main declarations

* `IsGloballyTrivial`, `isGloballyTrivial_def`, `isGloballyTrivial_iff`,
  `isGloballyTrivial_iff_fiber`, `IsGloballyTrivial.isCoveringMap`,
  `IsGloballyTrivial.comp_homeomorph`, `IsGloballyTrivial.comp_homeomorph_iff`,
  `IsGloballyTrivial.homeomorph_comp`, `IsGloballyTrivial.homeomorph_comp_iff`: predicate for maps
  `p : E → X` isomorphic over `X` to a product projection `X × F → X` with discrete fiber `F`,
  concrete basepoint-fiber characterization, covering-map bridge, and invariance under total-space
  and base homeomorphisms.
* `IsEvenlyCovered.prod_fst`, `isCoveringMap_prod_fst`, `isCoveringMap_prod_snd`,
  `isGloballyTrivial_prod_fst`, `prodFstFiberEquiv`, `degree_isCoveringMap_prod_fst`,
  `isFiniteCover_prod_fst`, `isFiniteCover_prod_fst_iff`, `prodFstDeckMulEquiv`: covering-map
  structure, fiber equivalence, `TauCeti.IsCoveringMap.degree` evaluation, `TauCeti.IsFiniteCover`
  characterization, and deck-transformation group isomorphism `Equiv.Perm F ≃* deck Prod.fst` for
  product projections with discrete fiber (allowing finite or infinite `F`).
* `IsCoveringMap.isOpenEmbedding_of_leftInverse`,
  `IsCoveringMap.isClosed_range_of_leftInverse`,
  `IsCoveringMap.isClosedEmbedding_of_leftInverse`,
  `IsCoveringMap.isClopen_range_of_leftInverse`,
  `IsCoveringMap.domRestrict_compl_range_of_leftInverse`,
  `IsCoveringMap.sectionSplitHomeomorph`,
  `IsCoveringMap.eq_of_leftInverse_of_apply_eq`: without any separation, connectedness, or
  finiteness hypotheses, every continuous section `s : X → E` of a covering map `p : E → X` is
  both an open and a closed embedding with clopen range, `p` restricts to a covering map on the
  complementary sheets `(Set.range s)ᶜ` even when fibers are infinite, `E` splits over `X` via
  `X ⊕ ↥(Set.range s)ᶜ ≃ₜ E`, and sections over a preconnected base are uniquely determined by one
  value.
* `IsCoveringMap.sectionEquivFixedPoints`,
  `IsCoveringMap.isGloballyTrivial_iff_monodromyPerm_eq_one`,
  `IsCoveringMap.isGloballyTrivial_iff_forall_existsUnique_section`,
  `IsCoveringMap.isGloballyTrivial_of_simplyConnectedSpace`: over a path-connected, locally
  path-connected base, evaluation at `x₀` identifies continuous sections of `p` with
  `π₁(X, x₀)`-fixed points in `p ⁻¹' {x₀}`, global triviality is equivalent both to trivial
  monodromy `hp.monodromyPerm x₀ = 1` and to existence and uniqueness of a continuous section
  through every total-space point, and every covering map over a simply connected locally
  path-connected space is globally trivial.
* `addCircleTrivialSectionZero`, `addCircleTrivialSectionOne`,
  `isGloballyTrivial_prod_fst_addCircle_fin_two`,
  `exists_ne_continuous_sections_addCircle_fin_two`,
  `isFiniteCover_nsmul_two_addCircle`,
  `not_exists_continuous_leftInverse_nsmul_two_addCircle`,
  `not_isGloballyTrivial_nsmul_two_addCircle`,
  `exists_isGloballyTrivial_nontrivial`,
  `exists_isFiniteCover_and_not_isGloballyTrivial`: nontrivial positive and negative circle
  covering witnesses separating `TauCeti.IsFiniteCover` from `IsGloballyTrivial`.
-/

@[expose] public section

open Function Set Topology

universe u v w

/-! ### Trivial product projections and globally trivial covering maps -/

section ProductProjection

/-- Every base point `x : X` is evenly covered by the first projection `Prod.fst : X × F → X` with
model fiber `F` whenever `F` carries the discrete topology. -/
theorem IsEvenlyCovered.prod_fst {X : Type v} {F : Type w}
    [TopologicalSpace X] [TopologicalSpace F] [DiscreteTopology F] (x : X) :
    IsEvenlyCovered (Prod.fst : X × F → X) x F :=
  ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ,
    (Homeomorph.Set.univ (X × F)).trans ((Homeomorph.Set.univ X).symm.prodCongr (.refl F)),
    fun _ ↦ rfl⟩

/-- The first projection `Prod.fst : X × F → X` from a product with a discrete space `F` is a
covering map. -/
theorem isCoveringMap_prod_fst {X : Type v} {F : Type w}
    [TopologicalSpace X] [TopologicalSpace F] [DiscreteTopology F] :
    IsCoveringMap (Prod.fst : X × F → X) :=
  fun x ↦ (IsEvenlyCovered.prod_fst x).to_isEvenlyCovered_preimage

/-- The second projection `Prod.snd : F × X → X` out of a product with a discrete space `F` is a
covering map. -/
theorem isCoveringMap_prod_snd {X : Type v} {F : Type w}
    [TopologicalSpace X] [TopologicalSpace F] [DiscreteTopology F] :
    IsCoveringMap (Prod.snd : F × X → X) :=
  isCoveringMap_prod_fst.comp_homeomorph (Homeomorph.prodComm F X)

/-- Canonical equivalence between the fiber `(Prod.fst : X × F → X) ⁻¹' {x}` over `x : X` and `F`.
No topological structure on `X` or `F` is required. -/
def prodFstFiberEquiv (X : Type v) (F : Type w) (x : X) :
    (Prod.fst : X × F → X) ⁻¹' {x} ≃ F where
  toFun e := e.1.2
  invFun f := ⟨(x, f), rfl⟩
  left_inv e := Subtype.ext (Prod.ext (e.2 : e.1.1 = x).symm rfl)
  right_inv _ := rfl

/-- Definitional formula for `prodFstFiberEquiv`. -/
lemma prodFstFiberEquiv_def (X : Type v) (F : Type w) (x : X) :
    prodFstFiberEquiv X F x =
      { toFun := fun e ↦ e.1.2
        invFun := fun f ↦ ⟨(x, f), rfl⟩
        left_inv := fun e ↦ Subtype.ext (Prod.ext (e.2 : e.1.1 = x).symm rfl)
        right_inv := fun _ ↦ rfl } :=
  rfl

/-- Evaluation of `prodFstFiberEquiv` extracts the fiber coordinate. -/
@[simp, grind =]
lemma prodFstFiberEquiv_apply (X : Type v) (F : Type w) (x : X)
    (e : (Prod.fst : X × F → X) ⁻¹' {x}) :
    prodFstFiberEquiv X F x e = e.1.2 :=
  rfl

/-- Inverse evaluation of `prodFstFiberEquiv` pairs `x` with `f`. -/
@[simp, grind =]
lemma prodFstFiberEquiv_symm_apply (X : Type v) (F : Type w) (x : X) (f : F) :
    (prodFstFiberEquiv X F x).symm f = ⟨(x, f), rfl⟩ :=
  rfl

/-- At every base point `x : X`, the locally constant sheet count `IsCoveringMap.degree` of
`Prod.fst : X × F → X` equals `Nat.card F` (which is `0` when `F` is empty or infinite). -/
@[grind =]
theorem degree_isCoveringMap_prod_fst {X : Type v} {F : Type w}
    [TopologicalSpace X] [TopologicalSpace F] [DiscreteTopology F] (x : X) :
    (isCoveringMap_prod_fst (X := X) (F := F)).degree x = Nat.card F := by
  rw [IsCoveringMap.degree_apply, Nat.card_congr (prodFstFiberEquiv X F x)]

/-- For a nonempty finite discrete space `F`, the product projection `Prod.fst : X × F → X` is a
finite cover in the sense of `TauCeti.IsFiniteCover`. -/
theorem isFiniteCover_prod_fst {X : Type v} {F : Type w}
    [TopologicalSpace X] [TopologicalSpace F] [DiscreteTopology F] [Finite F] [Nonempty F] :
    TauCeti.IsFiniteCover (Prod.fst : X × F → X) where
  isCoveringMap := isCoveringMap_prod_fst
  surjective x := ⟨(x, Classical.arbitrary F), rfl⟩
  finite_fiber x := Finite.of_equiv F (prodFstFiberEquiv X F x).symm

/-- Over a nonempty base space `X`, the product projection `Prod.fst : X × F → X` with discrete `F`
satisfies `TauCeti.IsFiniteCover` if and only if `F` is finite and nonempty. -/
theorem isFiniteCover_prod_fst_iff {X : Type v} {F : Type w}
    [TopologicalSpace X] [TopologicalSpace F] [DiscreteTopology F] [Nonempty X] :
    TauCeti.IsFiniteCover (Prod.fst : X × F → X) ↔ Finite F ∧ Nonempty F := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ isFiniteCover_prod_fst⟩
  obtain ⟨⟨_, f₀⟩, _⟩ := h.surjective x₀
  have _ := h.finite_fiber x₀
  exact ⟨Finite.of_equiv _ (prodFstFiberEquiv X F x₀), ⟨f₀⟩⟩

/-- Over a nonempty preconnected base space `X`, the group of permutations `Equiv.Perm F` of a
(finite or infinite) discrete fiber `F` is canonically isomorphic to the deck transformation group
`deck (Prod.fst : X × F → X)`, acting trivially on `X` and by permutations on `F`. -/
noncomputable def prodFstDeckMulEquiv (X : Type v) (F : Type w)
    [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    [TopologicalSpace F] [DiscreteTopology F] :
    Equiv.Perm F ≃* deck (Prod.fst : X × F → X) where
  toFun σ := ⟨(Homeomorph.refl X).prodCongr (Equiv.toHomeomorphOfDiscrete σ), rfl⟩
  invFun g :=
    let x₀ := Classical.arbitrary X
    { toFun f := ((g : X × F ≃ₜ X × F) (x₀, f)).2
      invFun f := ((g⁻¹ : deck (Prod.fst : X × F → X)).1 (x₀, f)).2
      left_inv f := by
        dsimp only
        have hx : ((g : X × F ≃ₜ X × F) (x₀, f)).1 = x₀ := congr_fun g.2 (x₀, f)
        have heq : (x₀, ((g : X × F ≃ₜ X × F) (x₀, f)).2) = (g : X × F ≃ₜ X × F) (x₀, f) :=
          Prod.ext hx.symm rfl
        rw [heq]
        exact congr_arg Prod.snd ((g : X × F ≃ₜ X × F).symm_apply_apply (x₀, f))
      right_inv f := by
        dsimp only
        have hx : ((g⁻¹ : deck (Prod.fst : X × F → X)).1 (x₀, f)).1 = x₀ :=
          congr_fun (g⁻¹ : deck (Prod.fst : X × F → X)).2 (x₀, f)
        have heq : (x₀, ((g⁻¹ : deck (Prod.fst : X × F → X)).1 (x₀, f)).2) =
            (g⁻¹ : deck (Prod.fst : X × F → X)).1 (x₀, f) :=
          Prod.ext hx.symm rfl
        rw [heq]
        exact congr_arg Prod.snd ((g : X × F ≃ₜ X × F).apply_symm_apply (x₀, f)) }
  left_inv σ := by ext f; rfl
  right_inv g := by
    ext ⟨x, f⟩
    · exact (congr_fun g.2 (x, f)).symm
    · change ((g : X × F ≃ₜ X × F) (Classical.arbitrary X, f)).2 = ((g : X × F ≃ₜ X × F) (x, f)).2
      have hcont : Continuous fun y : X ↦ ((g : X × F ≃ₜ X × F) (y, f)).2 :=
        continuous_snd.comp ((g : X × F ≃ₜ X × F).continuous.comp
          (continuous_id.prodMk continuous_const))
      exact isPreconnected_univ.constant hcont.continuousOn trivial trivial
  map_mul' _ _ := by ext ⟨x, f⟩ <;> rfl

/-- Forward evaluation of `prodFstDeckMulEquiv`: `σ` acts trivially on `X` and by `σ` on `F`. -/
@[simp, grind =]
theorem prodFstDeckMulEquiv_apply_apply (X : Type v) (F : Type w)
    [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    [TopologicalSpace F] [DiscreteTopology F]
    (σ : Equiv.Perm F) (p : X × F) :
    (prodFstDeckMulEquiv X F σ : X × F ≃ₜ X × F) p = (p.1, σ p.2) :=
  rfl

/-- Inverse evaluation of `prodFstDeckMulEquiv` at the arbitrary basepoint of `X`. -/
@[simp, grind =]
theorem prodFstDeckMulEquiv_symm_apply (X : Type v) (F : Type w)
    [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    [TopologicalSpace F] [DiscreteTopology F]
    (g : deck (Prod.fst : X × F → X)) (f : F) :
    (prodFstDeckMulEquiv X F).symm g f =
      ((g : X × F ≃ₜ X × F) (Classical.arbitrary X, f)).2 :=
  rfl

/-- Evaluating the inverse of `prodFstDeckMulEquiv` on a deck transformation `g` at `f : F` agrees
with the second coordinate of `g (x, f)` at any point `x : X`. -/
theorem prodFstDeckMulEquiv_symm_apply_eq (X : Type v) (F : Type w)
    [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    [TopologicalSpace F] [DiscreteTopology F]
    (g : deck (Prod.fst : X × F → X)) (x : X) (f : F) :
    (prodFstDeckMulEquiv X F).symm g f = ((g : X × F ≃ₜ X × F) (x, f)).2 := by
  have hr := (prodFstDeckMulEquiv X F).apply_symm_apply g
  have happ := congr_arg (fun h : deck (Prod.fst : X × F → X) ↦ ((h : X × F ≃ₜ X × F) (x, f)).2) hr
  simpa only [prodFstDeckMulEquiv_apply_apply] using happ

end ProductProjection

section GloballyTrivial

/-- A map `p : E → X` between topological spaces (with `E : Type u` and `X : Type v`) is *globally
trivial* (`IsGloballyTrivial p`) if there exist a discrete space `F : Type u` and a homeomorphism
`H : E ≃ₜ X × F` commuting with projection to `X`, i.e., `Prod.fst ∘ H = p`. -/
def IsGloballyTrivial {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) : Prop :=
  ∃ (F : Type u) (tF : TopologicalSpace F), @DiscreteTopology F tF ∧
    ∃ H : E ≃ₜ X × F, Prod.fst ∘ ⇑H = p

/-- Definitional formula for `IsGloballyTrivial`. -/
lemma isGloballyTrivial_def {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) :
    IsGloballyTrivial p =
      ∃ (F : Type u) (tF : TopologicalSpace F), @DiscreteTopology F tF ∧
        ∃ H : E ≃ₜ X × F, Prod.fst ∘ ⇑H = p :=
  rfl

/-- Characterization of `IsGloballyTrivial` by existence of a discrete fiber and trivializing
homeomorphism. -/
@[grind =]
lemma isGloballyTrivial_iff {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} :
    IsGloballyTrivial p ↔
      ∃ (F : Type u) (tF : TopologicalSpace F), @DiscreteTopology F tF ∧
        ∃ H : E ≃ₜ X × F, Prod.fst ∘ ⇑H = p :=
  Iff.rfl

/-- Given a base point `x₀ : X`, a map `p : E → X` is globally trivial if and only if its fiber
`p ⁻¹' {x₀}` is discrete and there exists a homeomorphism `H : E ≃ₜ X × (p ⁻¹' {x₀})` satisfying
`Prod.fst ∘ H = p`. -/
theorem isGloballyTrivial_iff_fiber {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (x₀ : X) :
    IsGloballyTrivial p ↔
      DiscreteTopology (p ⁻¹' {x₀}) ∧ ∃ H : E ≃ₜ X × (p ⁻¹' {x₀}), Prod.fst ∘ ⇑H = p := by
  constructor
  · rintro ⟨F, tF, hd, H, hH⟩
    let _ : TopologicalSpace F := tF
    have _ : DiscreteTopology F := hd
    have hmem (f : F) : H.symm (x₀, f) ∈ p ⁻¹' {x₀} := by
      change p (H.symm (x₀, f)) = x₀
      rw [← hH, Function.comp_apply, Homeomorph.apply_symm_apply]
    let eF : F ≃ₜ p ⁻¹' {x₀} :=
      { toFun f := ⟨H.symm (x₀, f), hmem f⟩
        invFun e := (H e.1).2
        left_inv f := by simp
        right_inv e := Subtype.ext <| by
          apply H.injective
          rw [Homeomorph.apply_symm_apply]
          refine Prod.ext ?_ rfl
          have he : p e.1 = x₀ := e.2
          exact he.symm.trans (congr_fun hH e.1).symm
        continuous_toFun :=
          (H.symm.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk hmem
        continuous_invFun := continuous_snd.comp (H.continuous.comp continuous_subtype_val) }
    refine ⟨eF.discreteTopology, H.trans ((Homeomorph.refl X).prodCongr eF), ?_⟩
    ext e
    exact congr_fun hH e
  · rintro ⟨hd, H, hH⟩
    exact ⟨p ⁻¹' {x₀}, inferInstance, hd, H, hH⟩

/-- Every globally trivial map `p : E → X` is a covering map. -/
theorem IsGloballyTrivial.isCoveringMap {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsGloballyTrivial p) :
    IsCoveringMap p := by
  obtain ⟨F, tF, hd, H, rfl⟩ := hp
  let _ : TopologicalSpace F := tF
  have _ : DiscreteTopology F := hd
  exact isCoveringMap_prod_fst.comp_homeomorph H

/-- For any topological space `X` and discrete space `F`, the first projection
`Prod.fst : X × F → X` is globally trivial (witnessed in `Type (max v w)` by `ULift.{v} F`). -/
theorem isGloballyTrivial_prod_fst {X : Type v} {F : Type w}
    [TopologicalSpace X] [TopologicalSpace F] [DiscreteTopology F] :
    IsGloballyTrivial (Prod.fst : X × F → X) :=
  ⟨ULift.{v} F, inferInstance, inferInstance,
    (Homeomorph.refl X).prodCongr Homeomorph.ulift.symm, rfl⟩

/-- Global triviality is preserved under precomposition with a homeomorphism of total spaces across
arbitrary universe levels. -/
theorem IsGloballyTrivial.comp_homeomorph {E : Type u} {E' : Type w} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
    {p : E → X} (hp : IsGloballyTrivial p) (g : E' ≃ₜ E) :
    IsGloballyTrivial (p ∘ g) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : IsEmpty E' := ⟨fun e' ↦ isEmptyElim (p (g e'))⟩
    have : IsEmpty (X × PEmpty.{w + 1}) := ⟨fun xp ↦ isEmptyElim xp.1⟩
    exact ⟨PEmpty.{w + 1}, ⊥, ⟨rfl⟩, Homeomorph.empty, funext fun e' ↦ isEmptyElim (p (g e'))⟩
  · obtain ⟨hd, H, hH⟩ := (isGloballyTrivial_iff_fiber x₀).mp hp
    have hmem (f : p ⁻¹' {x₀}) : g.symm f.1 ∈ (p ∘ g) ⁻¹' {x₀} := by
      change p (g (g.symm f.1)) = x₀; rw [g.apply_symm_apply]; exact f.2
    let eF : p ⁻¹' {x₀} ≃ₜ (p ∘ g) ⁻¹' {x₀} :=
      { toFun f := ⟨g.symm f.1, hmem f⟩, invFun e' := ⟨g e'.1, e'.2⟩
        left_inv f := Subtype.ext (g.apply_symm_apply f.1)
        right_inv e' := Subtype.ext (g.symm_apply_apply e'.1)
        continuous_toFun := (g.symm.continuous.comp continuous_subtype_val).subtype_mk hmem
        continuous_invFun := (g.continuous.comp continuous_subtype_val).subtype_mk fun e' ↦ e'.2 }
    exact (isGloballyTrivial_iff_fiber x₀).mpr ⟨eF.discreteTopology,
      g.trans (H.trans ((Homeomorph.refl X).prodCongr eF)), funext fun e' ↦ congr_fun hH (g e')⟩

/-- Precomposing with a homeomorphism `g : E' ≃ₜ E` preserves and reflects `IsGloballyTrivial`. -/
theorem IsGloballyTrivial.comp_homeomorph_iff {E : Type u} {E' : Type w} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
    {p : E → X} (g : E' ≃ₜ E) :
    IsGloballyTrivial (p ∘ g) ↔ IsGloballyTrivial p where
  mp h := by convert h.comp_homeomorph g.symm; ext e; simp
  mpr h := h.comp_homeomorph g

/-- Global triviality is preserved under postcomposition with a homeomorphism of base spaces. -/
theorem IsGloballyTrivial.homeomorph_comp {E : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    {p : E → X} (hp : IsGloballyTrivial p) (g : X ≃ₜ Y) :
    IsGloballyTrivial (g ∘ p) := by
  obtain ⟨F, tF, hd, H, rfl⟩ := hp
  let _ : TopologicalSpace F := tF
  refine ⟨F, tF, hd, H.trans (g.prodCongr (.refl F)), ?_⟩
  ext e
  rfl

/-- Postcomposing with a homeomorphism `g : X ≃ₜ Y` preserves and reflects `IsGloballyTrivial`. -/
theorem IsGloballyTrivial.homeomorph_comp_iff {E : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    {p : E → X} (g : X ≃ₜ Y) :
    IsGloballyTrivial (g ∘ p) ↔ IsGloballyTrivial p where
  mp h := by convert h.homeomorph_comp g.symm; ext e; simp
  mpr h := h.homeomorph_comp g

end GloballyTrivial

/-! ### Clopen sheet splitting along continuous sections -/

section SectionSplitting

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {s : X → E}

/-- Any continuous section `s : X → E` (`Function.LeftInverse p s`) of a covering map `p : E → X`
is an open embedding, without any separation, connectedness, or finiteness assumptions on `E` or
`X`. -/
theorem IsCoveringMap.isOpenEmbedding_of_leftInverse (hp : IsCoveringMap p)
    (hs : Continuous s) (hps : LeftInverse p s) : IsOpenEmbedding s where
  toIsEmbedding := hps.isEmbedding hp.continuous hs
  isOpen_range := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨x, rfl⟩
    obtain ⟨φ, hsx, rfl⟩ := hp.isLocalHomeomorph (s x)
    let V : Set X := φ.target ∩ s ⁻¹' φ.source
    have hVo : IsOpen V := φ.open_target.inter (φ.open_source.preimage hs)
    have hxV : x ∈ V := by
      refine ⟨?_, hsx⟩
      have hmap : φ (s x) ∈ φ.target := φ.map_source hsx
      rwa [hps x] at hmap
    let W : Set E := φ.source ∩ φ ⁻¹' V
    have hWo : IsOpen W := φ.open_source.inter (hVo.preimage hp.continuous)
    refine ⟨W, ?_, hWo, hsx, by simpa only [mem_preimage, hps x] using hxV⟩
    rintro e ⟨he_src, heV⟩
    exact ⟨φ e, φ.injOn heV.2 he_src (hps (φ e))⟩

/-- The image `Set.range s` of any continuous section `s : X → E` of a covering map `p : E → X` is
closed in `E`, using `IsCoveringMap.isSeparatedMap` with zero Hausdorff assumptions on `E` or
`X`. -/
theorem IsCoveringMap.isClosed_range_of_leftInverse (hp : IsCoveringMap p)
    (hs : Continuous s) (hps : LeftInverse p s) : IsClosed (Set.range s) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro e he
  have hne : e ≠ s (p e) := fun h ↦ he ⟨p e, h.symm⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, he₁, hs₂, hdisj⟩ := hp.isSeparatedMap e (s (p e)) (hps (p e)).symm hne
  refine ⟨U₁ ∩ (s ∘ p) ⁻¹' U₂, ?_, hU₁.inter (hU₂.preimage (hs.comp hp.continuous)), he₁, hs₂⟩
  rintro e' ⟨he'₁, he'₂⟩ ⟨x, rfl⟩
  rw [mem_preimage, Function.comp_apply, hps x] at he'₂
  exact disjoint_left.mp hdisj he'₁ he'₂

/-- Any continuous section `s : X → E` of a covering map `p : E → X` is a closed embedding. -/
theorem IsCoveringMap.isClosedEmbedding_of_leftInverse (hp : IsCoveringMap p)
    (hs : Continuous s) (hps : LeftInverse p s) : IsClosedEmbedding s where
  toIsEmbedding := hps.isEmbedding hp.continuous hs
  isClosed_range := hp.isClosed_range_of_leftInverse hs hps

/-- The image `Set.range s` of any continuous section `s : X → E` of a covering map `p : E → X` is
clopen in `E`. -/
theorem IsCoveringMap.isClopen_range_of_leftInverse (hp : IsCoveringMap p)
    (hs : Continuous s) (hps : LeftInverse p s) : IsClopen (Set.range s) :=
  ⟨hp.isClosed_range_of_leftInverse hs hps, (hp.isOpenEmbedding_of_leftInverse hs hps).isOpen_range⟩

/-- Removing the image `Set.range s` of a continuous section `s : X → E` from the total space of a
covering map `p : E → X` leaves a covering map `(Set.range s)ᶜ.domRestrict p : ↥(Set.range s)ᶜ → X`,
even when the fibers of `p` are infinite. Around each `x : X`, an evenly covered chart
`H : p ⁻¹' U ≃ₜ U × I` shrinks to the open neighborhood where the discrete sheet coordinate of `s`
is constant at `i₀`, over which `(Set.range s)ᶜ` trivializes with discrete fiber
`{i : I // i ≠ i₀}`. -/
theorem IsCoveringMap.domRestrict_compl_range_of_leftInverse (hp : IsCoveringMap p)
    (hs : Continuous s) (hps : LeftInverse p s) :
    IsCoveringMap ((Set.range s)ᶜ.domRestrict p) := by
  intro x
  obtain ⟨hd, U, hxU, hUo, _, H, hH⟩ := hp x
  let := hd
  let σ : U → p ⁻¹' U := fun u ↦ ⟨s u.1, by simpa only [mem_preimage, hps u.1] using u.2⟩
  have hσ : Continuous σ := (hs.comp continuous_subtype_val).subtype_mk _
  let i₀ : p ⁻¹' {x} := (H ⟨s x, by simpa only [mem_preimage, hps x] using hxU⟩).2
  let V_sub : Set U := (fun u ↦ (H (σ u)).2) ⁻¹' {i₀}
  have hV_sub_open : IsOpen V_sub :=
    (isOpen_discrete {i₀}).preimage (continuous_snd.comp (H.continuous.comp hσ))
  have hxV_sub : (⟨x, hxU⟩ : U) ∈ V_sub := rfl
  let V : Set X := Subtype.val '' V_sub
  have hVo : IsOpen V := hUo.isOpenMap_subtype_val V_sub hV_sub_open
  have hxV : x ∈ V := ⟨⟨x, hxU⟩, hxV_sub, rfl⟩
  have hVU : V ⊆ U := by rintro _ ⟨u, -, rfl⟩; exact u.2
  have hsnd_s {y : X} (hyV : y ∈ V) :
      (H ⟨s y, by simpa only [mem_preimage, hps y] using hVU hyV⟩).2 = i₀ := by
    obtain ⟨⟨y', hy'U⟩, hy'V, rfl⟩ := hyV
    exact hy'V
  let J := { i : p ⁻¹' {x} // i ≠ i₀ }
  let q := (Set.range s)ᶜ.domRestrict p
  have hqV : IsOpen (q ⁻¹' V) :=
    hVo.preimage (hp.continuous.comp continuous_subtype_val)
  have hmem_compl (v : V) (j : J) :
      (H.symm (⟨v.1, hVU v.2⟩, j.1)).1 ∈ (Set.range s)ᶜ := by
    rintro ⟨y, hy⟩
    have hy_eq : y = v.1 := by
      have hp_eq := hH (H.symm (⟨v.1, hVU v.2⟩, j.1))
      rw [Homeomorph.apply_symm_apply] at hp_eq
      exact (hps y).symm.trans ((congr_arg p hy).trans hp_eq.symm)
    subst hy_eq
    have h1 : H ⟨s v.1, by simpa only [mem_preimage, hps v.1] using hVU v.2⟩ =
        (⟨v.1, hVU v.2⟩, j.1) := by
      convert H.apply_symm_apply (⟨v.1, hVU v.2⟩, j.1) using 2
      exact Subtype.ext hy
    exact j.2 ((congr_arg Prod.snd h1).symm.trans (hsnd_s v.2))
  have hne_i₀ (w : q ⁻¹' V) :
      (H ⟨w.1.1, hVU w.2⟩).2 ≠ i₀ := by
    intro heq
    apply w.1.2
    refine ⟨p w.1.1, ?_⟩
    have hwV : p w.1.1 ∈ V := w.2
    have hswU : s (p w.1.1) ∈ p ⁻¹' U := by
      simpa only [mem_preimage, hps (p w.1.1)] using hVU hwV
    have hH_eq : H ⟨s (p w.1.1), hswU⟩ = H ⟨w.1.1, hVU w.2⟩ := by
      refine Prod.ext (Subtype.ext ?_) ((hsnd_s hwV).trans heq.symm)
      rw [hH, hH, hps]
    exact congr_arg Subtype.val (H.injective hH_eq)
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := J)
    ⟨inferInstance, V, hxV, hVo, hqV,
      { toFun w := (⟨q w.1, w.2⟩, ⟨(H ⟨w.1.1, hVU w.2⟩).2, hne_i₀ w⟩)
        invFun vj :=
          ⟨⟨(H.symm (⟨vj.1.1, hVU vj.1.2⟩, vj.2.1)).1, hmem_compl vj.1 vj.2⟩, by
            change p (H.symm (⟨vj.1.1, hVU vj.1.2⟩, vj.2.1)).1 ∈ V
            rw [← hH, Homeomorph.apply_symm_apply]
            exact vj.1.2⟩
        left_inv w := by
          ext1; ext1
          change (H.symm (⟨p w.1.1, hVU w.2⟩, (H ⟨w.1.1, hVU w.2⟩).2)).1 = w.1.1
          have hpair : (⟨p w.1.1, hVU w.2⟩, (H ⟨w.1.1, hVU w.2⟩).2) = H ⟨w.1.1, hVU w.2⟩ :=
            Prod.ext (Subtype.ext (hH ⟨w.1.1, hVU w.2⟩).symm) rfl
          rw [hpair, Homeomorph.symm_apply_apply]
        right_inv vj := by
          ext1
          · ext1
            change p (H.symm (⟨vj.1.1, hVU vj.1.2⟩, vj.2.1)).1 = vj.1.1
            rw [← hH, Homeomorph.apply_symm_apply]
          · ext1
            dsimp only
            exact congr_arg Prod.snd (H.apply_symm_apply (⟨vj.1.1, hVU vj.1.2⟩, vj.2.1))
        continuous_toFun := by
          refine Continuous.prodMk
            ((hp.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
            ((continuous_snd.comp (H.continuous.comp ?_)).subtype_mk _)
          exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          refine continuous_subtype_val.comp (H.symm.continuous.comp ?_)
          exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
            (continuous_subtype_val.comp continuous_snd) },
      fun _ ↦ rfl⟩

/-- Sheet-splitting homeomorphism `X ⊕ ↥(Set.range s)ᶜ ≃ₜ E` over `X` detaching the clopen sheet
`Set.range s` of a continuous section `s : X → E` from the remaining cover `↥(Set.range s)ᶜ`. -/
noncomputable def IsCoveringMap.sectionSplitHomeomorph (hp : IsCoveringMap p)
    (hs : Continuous s) (hps : LeftInverse p s) :
    X ⊕ ↥(Set.range s)ᶜ ≃ₜ E := by
  classical
  exact
    { toFun := Sum.elim s Subtype.val
      invFun := fun e ↦ if h : e ∈ Set.range s then Sum.inl (p e) else Sum.inr ⟨e, h⟩
      left_inv := by
        rintro (x | ⟨e, he⟩)
        · dsimp only [Sum.elim_inl]
          rw [dite_eq_left (mem_range_self x), hps x]
        · dsimp only [Sum.elim_inr]
          rw [dite_eq_right he]
      right_inv := fun e ↦ by
        dsimp only
        split_ifs with h
        · obtain ⟨x, rfl⟩ := h
          exact congr_arg s (hps x)
        · rfl
      continuous_toFun := hs.sumElim continuous_subtype_val
      continuous_invFun := by
        have hopen : IsOpen (Set.range s) := (hp.isOpenEmbedding_of_leftInverse hs hps).isOpen_range
        have hopen_compl : IsOpen (Set.range s)ᶜ :=
          (hp.isClosed_range_of_leftInverse hs hps).isOpen_compl
        rw [continuous_iff_continuousAt]
        intro e
        by_cases h : e ∈ Set.range s
        · refine ((continuous_inl.comp hp.continuous).continuousAt).congr_of_eventuallyEq ?_
          filter_upwards [hopen.mem_nhds h] with e' he'
          exact dite_eq_left he'
        · have hnhds := hopen_compl.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨e, h⟩
          rw [ContinuousAt, ← hnhds, Filter.tendsto_map'_iff]
          have hc : ContinuousAt (Sum.inr : ↥(Set.range s)ᶜ → X ⊕ ↥(Set.range s)ᶜ) ⟨e, h⟩ :=
            continuous_inr.continuousAt
          refine hc.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp only [Function.comp_apply]
          exact dite_eq_right w.2 }

/-- Left summand evaluation of `IsCoveringMap.sectionSplitHomeomorph`. -/
@[simp, grind =] theorem IsCoveringMap.sectionSplitHomeomorph_inl (hp : IsCoveringMap p)
    (hs : Continuous s) (hps : LeftInverse p s) (x : X) :
    hp.sectionSplitHomeomorph hs hps (Sum.inl x) = s x := rfl

/-- Right summand evaluation of `IsCoveringMap.sectionSplitHomeomorph`. -/
@[simp, grind =] theorem IsCoveringMap.sectionSplitHomeomorph_inr (hp : IsCoveringMap p)
    (hs : Continuous s) (hps : LeftInverse p s) (e : ↥(Set.range s)ᶜ) :
    hp.sectionSplitHomeomorph hs hps (Sum.inr e) = e.1 := rfl

/-- Inverse of `IsCoveringMap.sectionSplitHomeomorph` on the image of the section `s`. -/
@[simp] theorem IsCoveringMap.sectionSplitHomeomorph_symm_apply_section
    (hp : IsCoveringMap p) (hs : Continuous s) (hps : LeftInverse p s) (x : X) :
    (hp.sectionSplitHomeomorph hs hps).symm (s x) = Sum.inl x :=
  (hp.sectionSplitHomeomorph hs hps).symm_apply_eq.mpr rfl

/-- Inverse of `IsCoveringMap.sectionSplitHomeomorph` on the complementary sheets `(range s)ᶜ`. -/
@[simp, grind =] theorem IsCoveringMap.sectionSplitHomeomorph_symm_apply_coe
    (hp : IsCoveringMap p) (hs : Continuous s) (hps : LeftInverse p s) (e : ↥(Set.range s)ᶜ) :
    (hp.sectionSplitHomeomorph hs hps).symm (e : E) = Sum.inr e :=
  (hp.sectionSplitHomeomorph hs hps).symm_apply_eq.mpr rfl

/-- `IsCoveringMap.sectionSplitHomeomorph` commutes with the projections to `X`, identifying `p`
with `Sum.elim id ((Set.range s)ᶜ.domRestrict p)`. -/
@[simp]
theorem IsCoveringMap.comp_sectionSplitHomeomorph (hp : IsCoveringMap p)
    (hs : Continuous s) (hps : LeftInverse p s) :
    p ∘ ⇑(hp.sectionSplitHomeomorph hs hps) = Sum.elim id ((Set.range s)ᶜ.domRestrict p) := by
  ext (x | e) <;> [exact hps x; rfl]

/-- Over a preconnected base `X`, two continuous sections of a covering map `p : E → X` that agree
at one point coincide everywhere. -/
theorem IsCoveringMap.eq_of_leftInverse_of_apply_eq [PreconnectedSpace X] (hp : IsCoveringMap p)
    {s₁ s₂ : X → E} (hs₁ : Continuous s₁) (hs₂ : Continuous s₂)
    (hps₁ : LeftInverse p s₁) (hps₂ : LeftInverse p s₂) {x₀ : X} (hx₀ : s₁ x₀ = s₂ x₀) :
    s₁ = s₂ :=
  hp.eq_of_comp_eq hs₁ hs₂ (funext fun x ↦ (hps₁ x).trans (hps₂ x).symm) x₀ hx₀

end SectionSplitting

/-! ### Sections, monodromy fixed points, and global triviality -/

section MonodromyAndGlobalTriviality

variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Over a preconnected base `X`, every point `e : E` of a globally trivial cover `p : E → X` lies
on a unique continuous global section `s : C(X, E)` of `p`. -/
theorem IsGloballyTrivial.forall_existsUnique_section [PreconnectedSpace X]
    (hp : IsGloballyTrivial p) (e : E) :
    ∃! s : C(X, E), (∀ x, p (s x) = x) ∧ s (p e) = e := by
  obtain ⟨F, tF, hd, H, hH⟩ := hp
  let _ : TopologicalSpace F := tF
  have _ : DiscreteTopology F := hd
  have hcov : IsCoveringMap p := ⟨F, tF, hd, H, hH⟩ |> IsGloballyTrivial.isCoveringMap
  let s₀ : C(X, E) :=
    ⟨fun x ↦ H.symm (x, (H e).2),
      H.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hs₀_proj (x : X) : p (s₀ x) = x := by
    change p (H.symm (x, (H e).2)) = x
    rw [← hH, Function.comp_apply, Homeomorph.apply_symm_apply]
  have hs₀_eval : s₀ (p e) = e := by
    change H.symm (p e, (H e).2) = e
    have hpe : p e = (H e).1 := (congr_fun hH e).symm
    rw [hpe, Prod.mk.eta, Homeomorph.symm_apply_apply]
  refine ⟨s₀, ⟨hs₀_proj, hs₀_eval⟩, ?_⟩
  rintro s' ⟨hs'_proj, hs'_eval⟩
  ext x
  exact congr_fun (hcov.eq_of_leftInverse_of_apply_eq
    s'.continuous s₀.continuous hs'_proj hs₀_proj (hs'_eval.trans hs₀_eval.symm)) x

/-- Evaluating any continuous global section `s` of a covering map `p : E → X` at `x₀ : X` yields a
point of `p ⁻¹' {x₀}` fixed by the monodromy action of `FundamentalGroup X x₀`. -/
theorem IsCoveringMap.apply_mem_fixedPoints_of_leftInverse (hp : IsCoveringMap p) (x₀ : X)
    (s : C(X, E)) (hs : ∀ x, p (s x) = x) :
    (⟨s x₀, mem_singleton_iff.mpr (hs x₀)⟩ : p ⁻¹' {x₀}) ∈
      @MulAction.fixedPoints (FundamentalGroup X x₀) (p ⁻¹' {x₀}) _
        (hp.fundamentalGroupMulAction x₀) := by
  let _ := hp.fundamentalGroupMulAction x₀
  intro γ
  rw [← MulAction.mem_stabilizer_iff, hp.stabilizer_eq_range]
  have hcomp : (⟨p, hp.continuous⟩ : C(E, X)).comp s = ContinuousMap.id X := by
    ext x; exact hs x
  refine ⟨FundamentalGroup.map s x₀ γ, ?_⟩
  rw [← FundamentalGroup.mapOfEq_rfl s]
  exact FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id ⟨p, hp.continuous⟩ s rfl (hs x₀) hcomp γ

section PathConnectedLocallyPathConnected

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- Over a path-connected, locally path-connected base `X`, every `π₁(X, x₀)`-fixed point `f` in the
fiber `p ⁻¹' {x₀}` extends to a unique continuous global section `s : C(X, E)` of `p` with
`s x₀ = f`. -/
theorem IsCoveringMap.existsUnique_section_of_mem_fixedPoints (hp : IsCoveringMap p) (x₀ : X)
    (f : @MulAction.fixedPoints (FundamentalGroup X x₀) (p ⁻¹' {x₀}) _
      (hp.fundamentalGroupMulAction x₀)) :
    ∃! s : C(X, E), s x₀ = f.1.1 ∧ p ∘ ⇑s = id := by
  let _ := hp.fundamentalGroupMulAction x₀
  have hstab : MulAction.stabilizer (FundamentalGroup X x₀) f.1 = ⊤ :=
    eq_top_iff.mpr fun γ _ ↦ f.2 γ
  have hrange : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ f.1.2).range = ⊤ := by
    rw [← hp.stabilizer_eq_range f.1]
    exact hstab
  refine hp.existsUnique_continuousMap_lifts_of_range_le (f := ContinuousMap.id X)
    (a₀ := x₀) (e₀ := f.1.1) f.1.2 ?_
  change (FundamentalGroup.map (ContinuousMap.id X) x₀).range ≤
    (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ f.1.2).range
  rw [hrange]
  exact le_top

/-- Over a path-connected, locally path-connected space `X`, evaluation at a basepoint `x₀ : X`
gives a bijection between continuous global sections `{s : C(X, E) // ∀ x, p (s x) = x}` of a
covering map `p : E → X` and the fixed points of the monodromy action of `FundamentalGroup X x₀` on
the fiber `p ⁻¹' {x₀}`. -/
noncomputable def IsCoveringMap.sectionEquivFixedPoints (hp : IsCoveringMap p) (x₀ : X) :
    { s : C(X, E) // ∀ x, p (s x) = x } ≃
      @MulAction.fixedPoints (FundamentalGroup X x₀) (p ⁻¹' {x₀}) _
        (hp.fundamentalGroupMulAction x₀) where
  toFun s :=
    ⟨⟨s.1 x₀, mem_singleton_iff.mpr (s.2 x₀)⟩,
      hp.apply_mem_fixedPoints_of_leftInverse x₀ s.1 s.2⟩
  invFun f :=
    let h := hp.existsUnique_section_of_mem_fixedPoints x₀ f
    ⟨h.choose, fun x ↦ congr_fun h.choose_spec.1.2 x⟩
  left_inv s := by
    refine Subtype.ext (DFunLike.ext _ _ fun x ↦ ?_)
    let f₀ : @MulAction.fixedPoints (FundamentalGroup X x₀) (p ⁻¹' {x₀}) _
        (hp.fundamentalGroupMulAction x₀) :=
      ⟨⟨s.1 x₀, mem_singleton_iff.mpr (s.2 x₀)⟩,
        hp.apply_mem_fixedPoints_of_leftInverse x₀ s.1 s.2⟩
    have hspec := (hp.existsUnique_section_of_mem_fixedPoints x₀ f₀).choose_spec.1
    exact congr_fun (hp.eq_of_leftInverse_of_apply_eq
      (ContinuousMap.continuous _) s.1.continuous
      (fun y ↦ congr_fun hspec.2 y) s.2 hspec.1) x
  right_inv f := by
    ext1; ext1
    exact (hp.existsUnique_section_of_mem_fixedPoints x₀ f).choose_spec.1.1

/-- Total-space value of `IsCoveringMap.sectionEquivFixedPoints` on a continuous section. -/
@[simp, grind =]
theorem IsCoveringMap.coe_sectionEquivFixedPoints_apply (hp : IsCoveringMap p) (x₀ : X)
    (s : { s : C(X, E) // ∀ x, p (s x) = x }) :
    ((hp.sectionEquivFixedPoints x₀ s).1 : E) = s.1 x₀ :=
  rfl

/-- Underlying fiber-point evaluation of `IsCoveringMap.sectionEquivFixedPoints`. -/
theorem IsCoveringMap.sectionEquivFixedPoints_apply_val (hp : IsCoveringMap p) (x₀ : X)
    (s : { s : C(X, E) // ∀ x, p (s x) = x }) :
    (hp.sectionEquivFixedPoints x₀ s).1 = ⟨s.1 x₀, mem_singleton_iff.mpr (s.2 x₀)⟩ :=
  rfl

/-- Basepoint value of the continuous section produced by `(sectionEquivFixedPoints x₀).symm`. -/
@[simp, grind =]
theorem IsCoveringMap.sectionEquivFixedPoints_symm_apply_apply (hp : IsCoveringMap p) (x₀ : X)
    (f : @MulAction.fixedPoints (FundamentalGroup X x₀) (p ⁻¹' {x₀}) _
      (hp.fundamentalGroupMulAction x₀)) :
    ((hp.sectionEquivFixedPoints x₀).symm f).1 x₀ = f.1.1 :=
  (hp.existsUnique_section_of_mem_fixedPoints x₀ f).choose_spec.1.1

/-- If the monodromy representation `hp.monodromyPerm x₀` of a covering map `p : E → X` over a
path-connected, locally path-connected base `X` is trivial, then `p` is globally trivial: extending
each `f : p ⁻¹' {x₀}` to its unique continuous section `σ f` assembles into a continuous, open
bijection `(x, f) ↦ σ f x` from `X × p ⁻¹' {x₀}` onto `E`. -/
theorem IsCoveringMap.isGloballyTrivial_of_monodromyPerm_eq_one (hp : IsCoveringMap p) (x₀ : X)
    (hmono : hp.monodromyPerm x₀ = 1) : IsGloballyTrivial p := by
  let _ := hp.fundamentalGroupMulAction x₀
  have hd : DiscreteTopology (p ⁻¹' {x₀}) := (hp x₀).discreteTopology_fiber
  let σ : p ⁻¹' {x₀} → { s : C(X, E) // ∀ x, p (s x) = x } := fun f ↦
    (hp.sectionEquivFixedPoints x₀).symm ⟨f, fun γ ↦ by
      have h1 : hp.monodromyPerm x₀ γ = 1 := by rw [hmono]; rfl
      exact DFunLike.congr_fun h1 f⟩
  have hσ_base (f : p ⁻¹' {x₀}) : (σ f).1 x₀ = f.1 :=
    hp.sectionEquivFixedPoints_symm_apply_apply x₀ _
  let Φ : X × p ⁻¹' {x₀} → E := fun xf ↦ (σ xf.2).1 xf.1
  have hΦ_cont : Continuous Φ :=
    continuous_prod_of_discrete_right.mpr fun f ↦ (σ f).1.continuous
  have hΦ_open : IsOpenMap Φ := by
    rw [isOpenMap_iff_nhds_le]
    rintro ⟨x, f⟩ S hS
    have hop_f : IsOpenMap ((σ f).1 : X → E) :=
      (hp.isOpenEmbedding_of_leftInverse (σ f).1.continuous (σ f).2).isOpenMap
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (Filter.mem_map.mp hS)
    have hfV : f ∈ V := mem_of_mem_nhds hV
    refine Filter.mem_of_superset (hop_f.image_mem_nhds hU) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hUV (mk_mem_prod hy hfV)
  have hΦ_inj : Injective Φ := by
    rintro ⟨x₁, f₁⟩ ⟨x₂, f₂⟩ heq
    have hx : x₁ = x₂ := by
      have hp1 : p (Φ (x₁, f₁)) = x₁ := (σ f₁).2 x₁
      have hp2 : p (Φ (x₂, f₂)) = x₂ := (σ f₂).2 x₂
      rw [← hp1, ← hp2, heq]
    subst hx
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [← hσ_base f₁, ← hσ_base f₂]
    exact congr_fun (hp.eq_of_leftInverse_of_apply_eq
      (σ f₁).1.continuous (σ f₂).1.continuous (σ f₁).2 (σ f₂).2 heq) x₀
  have hΦ_surj : Surjective Φ := by
    intro e
    obtain ⟨⟨e', he'_path⟩, he'_proj⟩ := hp.comp_subtypeVal_pathComponent_surjective e x₀
    let f : p ⁻¹' {x₀} := ⟨e', he'_proj⟩
    refine ⟨(p e, f), ?_⟩
    dsimp only [Φ]
    rw [mem_pathComponent_iff] at he'_path
    obtain ⟨Γ⟩ := he'_path.symm
    let γ : Path x₀ (p e) := (Γ.map hp.continuous).cast he'_proj.symm rfl
    have hfn_eq : (fun t : unitInterval ↦ (σ f).1 (γ t)) = fun t ↦ Γ t := by
      refine hp.eq_of_comp_eq ((σ f).1.continuous.comp γ.continuous) Γ.continuous ?_
        (0 : unitInterval) ?_
      · ext t
        exact (σ f).2 (γ t)
      · rw [γ.source, Γ.source, hσ_base f]
    have h1 := congr_fun hfn_eq 1
    rwa [γ.target, Γ.target] at h1
  let HΦ : X × p ⁻¹' {x₀} ≃ₜ E :=
    Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩) hΦ_cont hΦ_open
  rw [isGloballyTrivial_iff_fiber x₀]
  refine ⟨hd, HΦ.symm, ?_⟩
  ext e
  change (HΦ.symm e).1 = p e
  have happeq : Φ (HΦ.symm e) = e := HΦ.apply_symm_apply e
  conv_rhs => rw [← happeq]
  exact ((σ (HΦ.symm e).2).2 (HΦ.symm e).1).symm

/-- If every point in the fiber `p ⁻¹' {x₀}` of a covering map `p : E → X` over a path-connected,
locally path-connected base `X` lies on a continuous global section, then
`hp.monodromyPerm x₀ = 1`. -/
theorem IsCoveringMap.monodromyPerm_eq_one_of_forall_exists_section (hp : IsCoveringMap p) (x₀ : X)
    (hsec : ∀ e : p ⁻¹' {x₀}, ∃ s : C(X, E), (∀ x, p (s x) = x) ∧ s x₀ = e.1) :
    hp.monodromyPerm x₀ = 1 := by
  let _ := hp.fundamentalGroupMulAction x₀
  ext γ e
  obtain ⟨s, hs, hse⟩ := hsec e
  have hfix := (hp.sectionEquivFixedPoints x₀ ⟨s, hs⟩).2 γ
  have heq : (hp.sectionEquivFixedPoints x₀ ⟨s, hs⟩).1 = e := Subtype.ext hse
  rw [heq] at hfix
  exact Subtype.ext_iff.mp hfix

/-- Over a path-connected, locally path-connected base `X`, a covering map `p : E → X` is globally
trivial if and only if its monodromy representation at `x₀ : X` is trivial. -/
theorem IsCoveringMap.isGloballyTrivial_iff_monodromyPerm_eq_one (hp : IsCoveringMap p) (x₀ : X) :
    IsGloballyTrivial p ↔ hp.monodromyPerm x₀ = 1 := by
  refine ⟨fun htriv ↦ hp.monodromyPerm_eq_one_of_forall_exists_section x₀ fun e ↦ ?_,
    hp.isGloballyTrivial_of_monodromyPerm_eq_one x₀⟩
  obtain ⟨s, ⟨hs_proj, hs_eval⟩, -⟩ := htriv.forall_existsUnique_section e.1
  have he : p e.1 = x₀ := e.2
  rw [he] at hs_eval
  exact ⟨s, hs_proj, hs_eval⟩

/-- Over a path-connected, locally path-connected base `X`, a covering map `p : E → X` is globally
trivial if and only if every point `e : E` lies on a unique continuous global section of `p`. -/
theorem IsCoveringMap.isGloballyTrivial_iff_forall_existsUnique_section (hp : IsCoveringMap p) :
    IsGloballyTrivial p ↔ ∀ e : E, ∃! s : C(X, E), (∀ x, p (s x) = x) ∧ s (p e) = e := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine ⟨fun htriv e ↦ htriv.forall_existsUnique_section e, fun hall ↦ ?_⟩
  refine hp.isGloballyTrivial_of_monodromyPerm_eq_one x₀
    (hp.monodromyPerm_eq_one_of_forall_exists_section x₀ fun e ↦ ?_)
  obtain ⟨s, ⟨hs_proj, hs_eval⟩, -⟩ := hall e.1
  have he : p e.1 = x₀ := e.2
  rw [he] at hs_eval
  exact ⟨s, hs_proj, hs_eval⟩

end PathConnectedLocallyPathConnected

/-- Every covering map `p : E → X` over a simply connected, locally path-connected space `X` is
globally trivial. -/
theorem IsCoveringMap.isGloballyTrivial_of_simplyConnectedSpace
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (hp : IsCoveringMap p) :
    IsGloballyTrivial p := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  rw [hp.isGloballyTrivial_iff_monodromyPerm_eq_one x₀]
  ext γ e
  rw [Subsingleton.elim γ 1, map_one]
  rfl

end MonodromyAndGlobalTriviality

/-! ### Positive and negative circle covering witnesses -/

section CircleWitnesses

open unitInterval

/-- First continuous section `z ↦ (z, 0)` of the trivial two-sheeted circle cover
`Prod.fst : AddCircle (1 : ℝ) × Fin 2 → AddCircle (1 : ℝ)`. -/
def addCircleTrivialSectionZero : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ) × Fin 2) :=
  ⟨fun z ↦ (z, 0), continuous_id.prodMk continuous_const⟩

/-- Definitional formula for `addCircleTrivialSectionZero`. -/
lemma addCircleTrivialSectionZero_def :
    addCircleTrivialSectionZero =
      ⟨fun z : AddCircle (1 : ℝ) ↦ (z, (0 : Fin 2)), continuous_id.prodMk continuous_const⟩ :=
  rfl

/-- Pointwise evaluation of `addCircleTrivialSectionZero`. -/
@[simp, grind =]
lemma addCircleTrivialSectionZero_apply (z : AddCircle (1 : ℝ)) :
    addCircleTrivialSectionZero z = (z, 0) :=
  rfl

/-- Second continuous section `z ↦ (z, 1)` of the trivial two-sheeted circle cover
`Prod.fst : AddCircle (1 : ℝ) × Fin 2 → AddCircle (1 : ℝ)`. -/
def addCircleTrivialSectionOne : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ) × Fin 2) :=
  ⟨fun z ↦ (z, 1), continuous_id.prodMk continuous_const⟩

/-- Definitional formula for `addCircleTrivialSectionOne`. -/
lemma addCircleTrivialSectionOne_def :
    addCircleTrivialSectionOne =
      ⟨fun z : AddCircle (1 : ℝ) ↦ (z, (1 : Fin 2)), continuous_id.prodMk continuous_const⟩ :=
  rfl

/-- Pointwise evaluation of `addCircleTrivialSectionOne`. -/
@[simp, grind =]
lemma addCircleTrivialSectionOne_apply (z : AddCircle (1 : ℝ)) :
    addCircleTrivialSectionOne z = (z, 1) :=
  rfl

/-- Positive circle witness: the product projection
`Prod.fst : AddCircle (1 : ℝ) × Fin 2 → AddCircle (1 : ℝ)` is globally trivial. -/
theorem isGloballyTrivial_prod_fst_addCircle_fin_two :
    IsGloballyTrivial (Prod.fst : AddCircle (1 : ℝ) × Fin 2 → AddCircle (1 : ℝ)) :=
  isGloballyTrivial_prod_fst

/-- Positive circle section witness: `Prod.fst : AddCircle (1 : ℝ) × Fin 2 → AddCircle (1 : ℝ)`
admits distinct continuous global sections. -/
theorem exists_ne_continuous_sections_addCircle_fin_two :
    ∃ s₁ s₂ : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ) × Fin 2),
      s₁ ≠ s₂ ∧
      (∀ z, (s₁ z).1 = z) ∧
      (∀ z, (s₂ z).1 = z) := by
  refine ⟨addCircleTrivialSectionZero, addCircleTrivialSectionOne, ?_,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  intro h
  have h0 : (addCircleTrivialSectionZero 0).2 = (addCircleTrivialSectionOne 0).2 :=
    congr_arg Prod.snd (DFunLike.congr_fun h 0)
  exact Fin.zero_ne_one h0

/-- The doubling map `z ↦ (2 : ℕ) • z` on `AddCircle (1 : ℝ)` is a surjective finite covering map
(`TauCeti.IsFiniteCover`). -/
theorem isFiniteCover_nsmul_two_addCircle :
    TauCeti.IsFiniteCover (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z) := by
  have hq := AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2
  have hp : IsCoveringMap (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z) := hq.isCoveringMap
  refine ⟨hp, hq.surjective, fun x ↦ ?_⟩
  exact ((isClosed_singleton.preimage hp.continuous).isCompact.finite
    ⟨(hp x).discreteTopology_fiber⟩).to_subtype

/-- Negative circle section witness: the connected two-sheeted covering map
`z ↦ (2 : ℕ) • z` on `AddCircle (1 : ℝ)` admits no continuous right inverse (section). -/
theorem not_exists_continuous_leftInverse_nsmul_two_addCircle :
    ¬ ∃ s : AddCircle (1 : ℝ) → AddCircle (1 : ℝ),
      Continuous s ∧ LeftInverse (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z) s := by
  rintro ⟨s, hs, hps⟩
  have hcov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe (1 : ℝ)
  let γ : C(I, AddCircle (1 : ℝ)) :=
    ⟨fun t : I ↦ s ((t : ℝ) : AddCircle (1 : ℝ)),
      hs.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)⟩
  obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (γ 0)
  obtain ⟨f, hf_lifts, _⟩ := hcov.exists_path_lifts γ r₀ hr₀.symm
  have hf_coe (t : I) : (f t : AddCircle (1 : ℝ)) = s ((t : ℝ) : AddCircle (1 : ℝ)) :=
    congr_fun hf_lifts t
  have hdiff_mem (t : I) : (2 : ℝ) * f t - (t : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    rw [← QuotientAddGroup.eq_iff_sub_mem]
    have h1 : (((2 : ℝ) * f t : ℝ) : AddCircle (1 : ℝ)) = (2 : ℕ) • (f t : AddCircle (1 : ℝ)) := by
      have : (2 : ℝ) * f t = (2 : ℕ) • f t := by ring
      rw [this, QuotientAddGroup.mk_nsmul]
    rw [h1, hf_coe t]
    exact hps ((t : ℝ) : AddCircle (1 : ℝ))
  let g : I → AddSubgroup.zmultiples (1 : ℝ) := fun t ↦ ⟨(2 : ℝ) * f t - (t : ℝ), hdiff_mem t⟩
  have hg_cont : Continuous g :=
    ((continuous_const.mul f.continuous).sub continuous_subtype_val).subtype_mk hdiff_mem
  have hg_eq : (g 1 : ℝ) = (g 0 : ℝ) :=
    congr_arg Subtype.val (isPreconnected_univ.constant hg_cont.continuousOn trivial trivial)
  dsimp only [g] at hg_eq
  have hs10 : (f 1 : AddCircle (1 : ℝ)) = (f 0 : AddCircle (1 : ℝ)) := by
    rw [hf_coe 1, hf_coe 0]
    congr 1
    simp
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hs10)
  have hk' : f 1 - f 0 = (k : ℝ) := by simpa [zsmul_eq_mul] using hk.symm
  have h2k : (2 : ℝ) * (k : ℝ) = 1 := by
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    rw [h0, h1] at hg_eq
    linarith
  have h2k_int : 2 * k = 1 := by exact_mod_cast h2k
  omega

/-- The doubling covering map `z ↦ (2 : ℕ) • z` on `AddCircle (1 : ℝ)` is not globally trivial. -/
theorem not_isGloballyTrivial_nsmul_two_addCircle :
    ¬ IsGloballyTrivial (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z) := by
  intro htriv
  obtain ⟨s, ⟨hs_proj, -⟩, -⟩ := htriv.forall_existsUnique_section (0 : AddCircle (1 : ℝ))
  exact not_exists_continuous_leftInverse_nsmul_two_addCircle ⟨s, s.continuous, hs_proj⟩

/-- Nontrivial positive witness for `IsGloballyTrivial`: there exist nontrivial topological spaces
`E` and `X` and a noninjective finite cover `p : E → X` that is globally trivial. -/
theorem exists_isGloballyTrivial_nontrivial :
    ∃ (E X : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace X) (_ : Nontrivial E)
      (_ : Nontrivial X) (p : E → X),
      TauCeti.IsFiniteCover p ∧ IsGloballyTrivial p ∧ ¬ Function.Injective p := by
  have hntX : Nontrivial (AddCircle (1 : ℝ)) := (ZMod.toAddCircle_injective 2).nontrivial
  refine ⟨AddCircle (1 : ℝ) × Fin 2, AddCircle (1 : ℝ), inferInstance, inferInstance,
    inferInstance, hntX, Prod.fst, isFiniteCover_prod_fst,
    isGloballyTrivial_prod_fst_addCircle_fin_two, ?_⟩
  intro hinj
  have heq : ((0 : AddCircle (1 : ℝ)), (0 : Fin 2)) = (0, 1) := hinj rfl
  exact Fin.zero_ne_one (congr_arg Prod.snd heq)

/-- Nontrivial negative witness separating `TauCeti.IsFiniteCover` from `IsGloballyTrivial` on
`AddCircle (1 : ℝ)`. -/
theorem exists_isFiniteCover_and_not_isGloballyTrivial :
    ∃ (E X : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace X) (_ : Nontrivial E)
      (_ : Nontrivial X) (p : E → X),
      TauCeti.IsFiniteCover p ∧ ¬ IsGloballyTrivial p := by
  have hnt : Nontrivial (AddCircle (1 : ℝ)) := (ZMod.toAddCircle_injective 2).nontrivial
  exact ⟨AddCircle (1 : ℝ), AddCircle (1 : ℝ), inferInstance, inferInstance, hnt, hnt,
    fun z ↦ (2 : ℕ) • z, isFiniteCover_nsmul_two_addCircle,
    not_isGloballyTrivial_nsmul_two_addCircle⟩

end CircleWitnesses
