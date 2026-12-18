module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Algebra.Group.NormalizerQuotient.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Fiber.Orbit
public import TauCeti.Topology.Covering.Degree
public import TauCeti.Topology.Covering.IsFiniteCover

import PaperLib.Topology.Covering.Section
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Algebra.AddCircle
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Fiber.Monodromy
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.Covering
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Factorization
import TauCeti.Topology.Covering.Sigma
import TauCeti.Topology.Homotopy.Monodromy.Basic

/-!
# Covering Degree, Finite-Cover Towers, Deck Divisibility, and the Normalizer Theorem

This module develops the quantitative theory of `IsCoveringMap.degree` and `TauCeti.IsFiniteCover`
on top of `TauCeti.Topology.Covering` and `TauCeti.AlgebraicTopology.UniversalCover`, guarding
`Nat.card`'s totalized value `0` on both empty and infinite fibres and eliminating unnecessary
connectedness or universal-cover hypotheses on the base space.

1. **Finite covers and homeomorphisms via `degree`**:
   Because `Nat.card α > 0 ↔ Nonempty α ∧ Finite α` and
   `Nat.card α = 1 ↔ Subsingleton α ∧ Nonempty α`, positivity of `IsCoveringMap.degree` everywhere
   (or at one point of a preconnected base) characterizes `TauCeti.IsFiniteCover`, while
   `degree = 1` characterizes `IsHomeomorph` among covering maps
   (`isHomeomorph_iff_isCoveringMap_and_bijective`).
2. **Tower fibre equivalence, degree multiplicativity, and tower cancellation**:
   The canonical fibre equivalence `compFiberEquiv` identifies `(q ∘ p) ⁻¹' {x}` with
   `Σ y : q ⁻¹' {x}, p ⁻¹' {(y : Y)}`, yielding the exact cardinal sum formula
   `Cardinal.mk_preimage_comp_singleton`, the finite-fibre `finsum` degree formula
   `IsCoveringMap.degree_comp_eq_finsum` (guarded against infinite fibres of `p`), the unconditional
   multiplicative formula `IsCoveringMap.degree_comp` over a preconnected intermediate space `Y`,
   and left/right cancellation of `TauCeti.IsFiniteCover` in towers
   (`TauCeti.IsFiniteCover.of_comp_left`, `TauCeti.IsFiniteCover.of_comp_right`).
3. **Deck-group divisibility, regularity criterion, and prime-degree dichotomy**:
   For a covering map `p : E → X` with preconnected `E`, freeness of the `deck p`-action on fibres
   implies `Finite (deck p)`, `0 < Nat.card (deck p)`, and the exact orbit-counting identity
   `hp.degree x = Nat.card (TauCeti.Deck.FiberOrbitQuotient p x) * Nat.card (deck p)` over any
   finite nonempty fibre. Over a preconnected base, a finite cover is regular if and only if
   `Nat.card (deck p) = hp.isCoveringMap.degree x₀`, so any finite cover of prime degree either has
   subsingleton deck group or is regular.
4. **Universal-cover-free normalizer theorem**:
   For any covering map `p : E → X` with path-connected, locally path-connected total space `E` and
   chosen point `e₀ : p ⁻¹' {x₀}` — with **zero** connectedness, local path-connectedness, or
   semilocal simple connectedness hypotheses on `X` — the deck group satisfies
   `deck p ≃* (N(H) ⧸ H)ᵐᵒᵖ` (`IsCoveringMap.deckMulEquivNormalizerQuotientOp`) and
   `deck p ≃* N(H) ⧸ H` (`IsCoveringMap.deckMulEquivNormalizerQuotient`), where
   `H = (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range`.
5. **Nontrivial tower and infinite-fibre sharpness witnesses**:
   Multiplication coverings on `AddCircle (1 : ℝ)` witness multiplicative tower degree (`6 = 3 * 2`)
   and regularity on a nontrivial connected carrier, while `addCircleInfFiberProj` over the
   disconnected nontrivial intermediate base `AddCircle (1 : ℝ) × Bool` shows that `(q ∘ p)` can
   have `degree = 0` while `∑ᶠ y : q ⁻¹' {x}, hp.degree y = 1`, proving sharpness of the
   finite-fibre guard in `IsCoveringMap.degree_comp_eq_finsum`.

## Main declarations

- `TauCeti.IsFiniteCover.degree_pos`, `IsCoveringMap.isFiniteCover_iff_degree_pos`,
  `IsCoveringMap.isFiniteCover_iff_degree_pos_of_preconnected`: positivity characterizations of
  finite covers via `IsCoveringMap.degree`.
- `isHomeomorph_iff_isCoveringMap_and_bijective`, `IsCoveringMap.isHomeomorph_iff_degree_eq_one`,
  `IsCoveringMap.isHomeomorph_iff_degree_eq_one_of_preconnected`: covering-map and degree-one
  characterizations of homeomorphisms.
- `compFiberEquiv`, `compFiberEquiv_def`, `compFiberEquiv_apply`, `compFiberEquiv_symm_apply`,
  `Cardinal.lift_mk_preimage_comp_singleton`, `Cardinal.mk_preimage_comp_singleton`: composite fibre
  sigma-equivalence and cardinal sum identities.
- `IsCoveringMap.degree_comp_eq_finsum`, `TauCeti.IsFiniteCover.degree_comp_eq_finsum`,
  `IsCoveringMap.degree_comp`, `TauCeti.IsFiniteCover.degree_comp`: guarded `finsum` and
  preconnected multiplicative tower degree formulas.
- `TauCeti.IsFiniteCover.of_comp_left`, `TauCeti.IsFiniteCover.of_comp_right`,
  `TauCeti.IsFiniteCover.of_comp_left_of_preconnected`,
  `TauCeti.IsFiniteCover.of_comp_right_of_connected`: tower cancellation of finite covers.
- `IsCoveringMap.finite_deck`, `IsCoveringMap.natCard_deck_pos`,
  `IsCoveringMap.degree_eq_natCard_fiberOrbitQuotient_mul_natCard_deck`,
  `IsCoveringMap.natCard_deck_dvd_degree`, `TauCeti.IsFiniteCover.finite_deck`,
  `TauCeti.IsFiniteCover.natCard_deck_pos`,
  `TauCeti.IsFiniteCover.degree_eq_natCard_fiberOrbitQuotient_mul_natCard_deck`,
  `TauCeti.IsFiniteCover.natCard_deck_dvd_degree`,
  `TauCeti.IsFiniteCover.isRegular_iff_natCard_deck_eq_degree`,
  `TauCeti.IsFiniteCover.subsingleton_deck_or_isRegular_of_prime_degree`: deck-order divisibility,
  numerical regularity criterion, and prime-degree dichotomy.
- `IsCoveringMap.deckMulEquivNormalizerQuotientOp`,
  `IsCoveringMap.deckMulEquivNormalizerQuotientOp_symm_op_mk_smul`,
  `IsCoveringMap.deckMulEquivNormalizerQuotientOp_apply_eq_op_mk_iff`,
  `IsCoveringMap.deckMulEquivNormalizerQuotient`,
  `IsCoveringMap.deckMulEquivNormalizerQuotient_apply_eq_mk_iff`,
  `IsCoveringMap.deckMulEquivNormalizerQuotient_symm_mk_smul`: universal-cover-free normalizer
  isomorphisms for `deck p`.
- `AddCircle.isFiniteCover_nsmul`, `AddCircle.degree_nsmul`,
  `AddCircle.isRegular_nsmul`, `AddCircle.degree_nsmul_three_comp_two`,
  `AddCircle.isRegular_nsmul_three_comp_two`, `addCircleInfFiberProj`, `addCircleInfFiberProj_def`,
  `addCircleInfFiberProj_inl`, `addCircleInfFiberProj_inr`, `isCoveringMap_addCircleInfFiberProj`,
  `isFiniteCover_prodFst_bool`, `degree_comp_addCircleInfFiberProj_eq_zero`,
  `finsum_degree_addCircleInfFiberProj_eq_one`, `exists_nontrivial_degree_comp_ne_finsum`:
  nontrivial tower witnesses and infinite-fibre sharpness witness.
-/

public section

open Function Set Topology

/-! ### Finite covers and homeomorphisms characterized by covering degree -/

section DegreeCharacterizations

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Every fibre of a finite cover has strictly positive finite sheet count. -/
theorem TauCeti.IsFiniteCover.degree_pos (hp : TauCeti.IsFiniteCover p) (x : X) :
    0 < hp.isCoveringMap.degree x := by
  rw [IsCoveringMap.degree_apply, Nat.card_pos_iff]
  obtain ⟨e, he⟩ := hp.surjective x
  exact ⟨⟨⟨e, he⟩⟩, hp.finite_fiber x⟩

/-- A covering map is a finite cover if and only if its `Nat.card`-valued degree is strictly
positive at every base point (ruling out both empty fibres and infinite fibres). -/
theorem IsCoveringMap.isFiniteCover_iff_degree_pos (hp : IsCoveringMap p) :
    TauCeti.IsFiniteCover p ↔ ∀ x, 0 < hp.degree x := by
  constructor
  · exact fun h x ↦ h.degree_pos x
  · intro h
    refine ⟨hp, fun x ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨⟨e, he⟩, -⟩ := Nat.card_pos_iff.mp (hp.degree_apply x ▸ h x)
      exact ⟨e, he⟩
    · exact (Nat.card_pos_iff.mp (hp.degree_apply x ▸ h x)).2

/-- Over a preconnected base, a covering map is a finite cover if and only if its degree is strictly
positive at a single point `x₀`. -/
theorem IsCoveringMap.isFiniteCover_iff_degree_pos_of_preconnected [PreconnectedSpace X]
    (hp : IsCoveringMap p) (x₀ : X) :
    TauCeti.IsFiniteCover p ↔ 0 < hp.degree x₀ := by
  rw [hp.isFiniteCover_iff_degree_pos]
  exact ⟨fun h ↦ h x₀, fun h x ↦ hp.degree.apply_eq_of_preconnectedSpace x x₀ ▸ h⟩

/-- A map between topological spaces is a homeomorphism if and only if it is a bijective covering
map. -/
theorem isHomeomorph_iff_isCoveringMap_and_bijective :
    IsHomeomorph p ↔ IsCoveringMap p ∧ Function.Bijective p :=
  ⟨fun h ↦ ⟨h.isCoveringMap, h.bijective⟩,
    fun ⟨hp, hbij⟩ ↦ ⟨hp.continuous, hp.isOpenMap, hbij⟩⟩

/-- A covering map is a homeomorphism if and only if its degree equals `1` at every base point. -/
theorem IsCoveringMap.isHomeomorph_iff_degree_eq_one (hp : IsCoveringMap p) :
    IsHomeomorph p ↔ ∀ x, hp.degree x = 1 := by
  rw [isHomeomorph_iff_isCoveringMap_and_bijective, and_iff_right hp,
    Function.bijective_iff_existsUnique]
  refine forall_congr' fun x ↦ ?_
  rw [hp.degree_apply, Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨e, he, huniq⟩
    exact ⟨⟨e, he⟩, fun y ↦ Subtype.ext (huniq y.1 y.2)⟩
  · rintro ⟨⟨e, he⟩, huniq⟩
    exact ⟨e, he, fun e' he' ↦ congrArg Subtype.val (huniq ⟨e', he'⟩)⟩

/-- Over a preconnected base, a covering map is a homeomorphism if and only if its degree equals `1`
at a single point `x₀`. -/
theorem IsCoveringMap.isHomeomorph_iff_degree_eq_one_of_preconnected [PreconnectedSpace X]
    (hp : IsCoveringMap p) (x₀ : X) :
    IsHomeomorph p ↔ hp.degree x₀ = 1 := by
  rw [hp.isHomeomorph_iff_degree_eq_one]
  exact ⟨fun h ↦ h x₀, fun h x ↦ hp.degree.apply_eq_of_preconnectedSpace x x₀ ▸ h⟩

end DegreeCharacterizations

/-! ### Tower fibre decomposition, degree formulas, and cancellation of finite covers -/

section CompFiber

universe u v w

/-- Canonical equivalence decomposing the fibre of a composite `q ∘ p` over `x` as the dependent sum
of the fibres of `p` over the points of the fibre of `q` over `x`. -/
@[expose] def compFiberEquiv {E : Type u} {Y : Type v} {X : Type w} (q : Y → X) (p : E → Y)
    (x : X) :
    (q ∘ p) ⁻¹' {x} ≃ Σ y : q ⁻¹' {x}, p ⁻¹' {(y : Y)} where
  toFun e := ⟨⟨p e.1, e.2⟩, ⟨e.1, rfl⟩⟩
  invFun ye := ⟨ye.2.1, by
    simpa only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] using
      (congrArg q (Set.mem_singleton_iff.mp ye.2.2)).trans (Set.mem_singleton_iff.mp ye.1.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv ye := Sigma.subtype_ext (Subtype.ext (Set.mem_singleton_iff.mp ye.2.2)) rfl

/-- Unfolded definition of `compFiberEquiv`. -/
theorem compFiberEquiv_def {E : Type u} {Y : Type v} {X : Type w} (q : Y → X) (p : E → Y) (x : X) :
    compFiberEquiv q p x =
      { toFun := fun e ↦ ⟨⟨p e.1, e.2⟩, ⟨e.1, rfl⟩⟩
        invFun := fun ye ↦ ⟨ye.2.1, by
          simpa only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] using
            (congrArg q (Set.mem_singleton_iff.mp ye.2.2)).trans
              (Set.mem_singleton_iff.mp ye.1.2)⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun ye ↦
          Sigma.subtype_ext (Subtype.ext (Set.mem_singleton_iff.mp ye.2.2)) rfl } :=
  rfl

/-- Forward evaluation of `compFiberEquiv`. -/
@[simp, grind =]
theorem compFiberEquiv_apply {E : Type u} {Y : Type v} {X : Type w} (q : Y → X) (p : E → Y)
    (x : X) (e : (q ∘ p) ⁻¹' {x}) :
    compFiberEquiv q p x e = ⟨⟨p e.1, e.2⟩, ⟨e.1, rfl⟩⟩ :=
  rfl

/-- Underlying total-space point of `(compFiberEquiv q p x).symm`. -/
@[simp, grind =]
theorem compFiberEquiv_symm_apply {E : Type u} {Y : Type v} {X : Type w} (q : Y → X) (p : E → Y)
    (x : X) (ye : Σ y : q ⁻¹' {x}, p ⁻¹' {(y : Y)}) :
    ((compFiberEquiv q p x).symm ye : E) = ye.2.1 :=
  rfl

/-- Universe-polymorphic cardinal sum decomposition of the fibre of `q ∘ p` over `x`. -/
theorem Cardinal.lift_mk_preimage_comp_singleton {E : Type u} {Y : Type v} {X : Type w}
    (q : Y → X) (p : E → Y) (x : X) :
    Cardinal.lift.{v} (Cardinal.mk ((q ∘ p) ⁻¹' {x})) =
      Cardinal.sum fun y : q ⁻¹' {x} ↦ Cardinal.mk (p ⁻¹' {(y : Y)}) := by
  calc
    Cardinal.lift.{v} (Cardinal.mk ((q ∘ p) ⁻¹' {x})) =
        Cardinal.lift.{max u v} (Cardinal.mk ((q ∘ p) ⁻¹' {x})) :=
      (congrFun Cardinal.lift_umax.{u, v} _).symm
    _ = Cardinal.lift.{u} (Cardinal.mk (Σ y : q ⁻¹' {x}, p ⁻¹' {(y : Y)})) :=
      Cardinal.mk_congr_lift (compFiberEquiv q p x)
    _ = Cardinal.mk (Σ y : q ⁻¹' {x}, p ⁻¹' {(y : Y)}) :=
      Cardinal.lift_id'.{u, max u v} _
    _ = Cardinal.sum fun y : q ⁻¹' {x} ↦ Cardinal.mk (p ⁻¹' {(y : Y)}) :=
      Cardinal.mk_sigma _

/-- Cardinal sum formula for the fibre of `q ∘ p` over `x` when `E` and `Y` share a universe. -/
theorem Cardinal.mk_preimage_comp_singleton {E Y : Type u} {X : Type w}
    (q : Y → X) (p : E → Y) (x : X) :
    Cardinal.mk ((q ∘ p) ⁻¹' {x}) =
      Cardinal.sum fun y : q ⁻¹' {x} ↦ Cardinal.mk (p ⁻¹' {(y : Y)}) := by
  rw [Cardinal.mk_congr (compFiberEquiv q p x), Cardinal.mk_sigma]

end CompFiber

section TowerDegreeAndCancellation

variable {E Y X : Type*} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace X]
  {q : Y → X} {p : E → Y}

/-- Pointwise finite-sum formula for the degree of a composite covering map `q ∘ p` at `x`,
assuming `q` has finite fibres everywhere and `p` has finite fibres over every point of `q ⁻¹' {x}`.
The hypothesis `hp_fin` is essential when `Y` is disconnected because `Nat.card` assigns `0` to
infinite fibres. -/
theorem IsCoveringMap.degree_comp_eq_finsum (hq : IsCoveringMap q) (hp : IsCoveringMap p)
    (hfin : ∀ x, (q ⁻¹' {x}).Finite) {x : X}
    (hp_fin : ∀ y ∈ q ⁻¹' {x}, (p ⁻¹' {y}).Finite) :
    (hq.comp hp hfin).degree x = ∑ᶠ y : q ⁻¹' {x}, hp.degree y := by
  have : Finite (q ⁻¹' {x}) := (hfin x).to_subtype
  have : Fintype (q ⁻¹' {x}) := Fintype.ofFinite (q ⁻¹' {x})
  have (y : q ⁻¹' {x}) : Finite (p ⁻¹' {(y : Y)}) := (hp_fin y.1 y.2).to_subtype
  rw [IsCoveringMap.degree_apply, Nat.card_congr (compFiberEquiv q p x), Nat.card_sigma,
    finsum_eq_sum_of_fintype]
  simp only [IsCoveringMap.degree_apply]

/-- For a composite of two finite covers, the degree at `x` is the sum of the degrees of the upper
cover over the points in `q ⁻¹' {x}`. -/
theorem TauCeti.IsFiniteCover.degree_comp_eq_finsum (hq : TauCeti.IsFiniteCover q)
    (hp : TauCeti.IsFiniteCover p) (x : X) :
    (hq.comp hp).isCoveringMap.degree x =
      ∑ᶠ y : q ⁻¹' {x}, hp.isCoveringMap.degree y :=
  hq.isCoveringMap.degree_comp_eq_finsum hp.isCoveringMap
    (fun z ↦ Set.finite_coe_iff.mp (hq.finite_fiber z))
    (fun y _ ↦ Set.finite_coe_iff.mp (hp.finite_fiber y))

/-- Over a preconnected intermediate space `Y`, the degree of a composite covering map `q ∘ p`
(with `q` having finite fibres) multiplies unconditionally: `(q ∘ p)` has degree
`hq.degree x * hp.degree y₀` whether `q ⁻¹' {x}` is empty or `p` has empty, finite, or infinite
fibres. -/
theorem IsCoveringMap.degree_comp [PreconnectedSpace Y] (hq : IsCoveringMap q)
    (hp : IsCoveringMap p) (hfin : ∀ x, (q ⁻¹' {x}).Finite) (x : X) (y₀ : Y) :
    (hq.comp hp hfin).degree x = hq.degree x * hp.degree y₀ := by
  rw [IsCoveringMap.degree_apply, hq.degree_apply, hp.degree_apply,
    Nat.card_congr (compFiberEquiv q p x), mul_comm]
  exact Nat.card_sigma_of_forall_card_eq fun y ↦
    Nat.card_congr (hp.nonempty_fiber_equiv y.1 y₀).some

/-- Over a preconnected intermediate space `Y`, the degree of a composite of two finite covers is
the product of their degrees. -/
theorem TauCeti.IsFiniteCover.degree_comp [PreconnectedSpace Y] (hq : TauCeti.IsFiniteCover q)
    (hp : TauCeti.IsFiniteCover p) (x : X) (y₀ : Y) :
    (hq.comp hp).isCoveringMap.degree x =
      hq.isCoveringMap.degree x * hp.isCoveringMap.degree y₀ :=
  hq.isCoveringMap.degree_comp hp.isCoveringMap
    (fun z ↦ Set.finite_coe_iff.mp (hq.finite_fiber z)) x y₀

/-- Left tower cancellation for finite covers: if `q : Y → X` is a covering map, `p : E → Y` is
surjective, and `q ∘ p` is a finite cover, then `q` is a finite cover. -/
theorem TauCeti.IsFiniteCover.of_comp_left (hq : IsCoveringMap q)
    (hp_surj : Function.Surjective p) (hqp : TauCeti.IsFiniteCover (q ∘ p)) :
    TauCeti.IsFiniteCover q where
  isCoveringMap := hq
  surjective := Function.Surjective.of_comp hqp.surjective
  finite_fiber x := by
    have hsub : q ⁻¹' {x} ⊆ p '' ((q ∘ p) ⁻¹' {x}) := by
      intro y hy
      obtain ⟨e, rfl⟩ := hp_surj y
      exact ⟨e, hy, rfl⟩
    exact (((Set.finite_coe_iff.mp (hqp.finite_fiber x)).image p).subset hsub).to_subtype

/-- Right tower cancellation for finite covers: if `Y` is locally connected, `q : Y → X` is a
covering map, `p : E → Y` is continuous and surjective, and `q ∘ p` is a finite cover, then `p` is
a finite cover. -/
theorem TauCeti.IsFiniteCover.of_comp_right [LocallyConnectedSpace Y] (hq : IsCoveringMap q)
    (hp_cont : Continuous p) (hp_surj : Function.Surjective p)
    (hqp : TauCeti.IsFiniteCover (q ∘ p)) :
    TauCeti.IsFiniteCover p where
  isCoveringMap := hqp.isCoveringMap.of_comp_eq hq hp_cont rfl
  surjective := hp_surj
  finite_fiber y := by
    have hsub : p ⁻¹' {y} ⊆ (q ∘ p) ⁻¹' {q y} := fun e he ↦ by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] using
        congrArg q (Set.mem_singleton_iff.mp he)
    exact ((Set.finite_coe_iff.mp (hqp.finite_fiber (q y))).subset hsub).to_subtype

/-- Left tower cancellation over a preconnected, locally connected intermediate space `Y` with
nonempty total space `E`: surjectivity of `p` follows automatically from `IsCoveringMap.of_comp_eq`
and `IsCoveringMap.surjective`. -/
theorem TauCeti.IsFiniteCover.of_comp_left_of_preconnected [PreconnectedSpace Y]
    [LocallyConnectedSpace Y] [Nonempty E] (hq : IsCoveringMap q) (hp_cont : Continuous p)
    (hqp : TauCeti.IsFiniteCover (q ∘ p)) :
    TauCeti.IsFiniteCover q :=
  hqp.of_comp_left hq (hqp.isCoveringMap.of_comp_eq hq hp_cont rfl).surjective

/-- Right tower cancellation over a connected, locally connected intermediate space `Y` with
nonempty total space `E`: surjectivity of `p` follows automatically without assuming `hp_surj`. -/
theorem TauCeti.IsFiniteCover.of_comp_right_of_connected [ConnectedSpace Y]
    [LocallyConnectedSpace Y] [Nonempty E] (hq : IsCoveringMap q) (hp_cont : Continuous p)
    (hqp : TauCeti.IsFiniteCover (q ∘ p)) :
    TauCeti.IsFiniteCover p :=
  hqp.of_comp_right hq hp_cont (hqp.isCoveringMap.of_comp_eq hq hp_cont rfl).surjective

end TowerDegreeAndCancellation

/-! ### Deck-group order divisibility, regularity, and prime-degree dichotomy -/

section DeckDivisibility

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- If a covering map `p : E → X` with preconnected total space has at least one finite nonempty
fibre, then its deck transformation group `deck p` is finite. -/
theorem IsCoveringMap.finite_deck [PreconnectedSpace E] (hp : IsCoveringMap p) {x : X}
    [Nonempty (p ⁻¹' {x})] [Finite (p ⁻¹' {x})] : Finite (deck p) := by
  obtain ⟨e⟩ := ‹Nonempty (p ⁻¹' {x})›
  exact Finite.of_injective (fun φ : deck p ↦ φ • e) (TauCeti.Deck.orbitMap_injective hp e)

/-- Under the hypotheses of `IsCoveringMap.finite_deck`, `Nat.card (deck p)` is strictly
positive. -/
theorem IsCoveringMap.natCard_deck_pos [PreconnectedSpace E] (hp : IsCoveringMap p) {x : X}
    [Nonempty (p ⁻¹' {x})] [Finite (p ⁻¹' {x})] : 0 < Nat.card (deck p) := by
  have := hp.finite_deck (x := x)
  exact Nat.card_pos

/-- Orbit-counting formula for a finite nonempty fibre of a covering map with preconnected total
space: every deck orbit has cardinality `Nat.card (deck p)` by freeness, so the sheet count factors
as `Nat.card (FiberOrbitQuotient p x) * Nat.card (deck p)`. -/
theorem IsCoveringMap.degree_eq_natCard_fiberOrbitQuotient_mul_natCard_deck
    [PreconnectedSpace E] (hp : IsCoveringMap p) (x : X)
    [Nonempty (p ⁻¹' {x})] [Finite (p ⁻¹' {x})] :
    hp.degree x =
      Nat.card (TauCeti.Deck.FiberOrbitQuotient p x) * Nat.card (deck p) := by
  have : Finite (TauCeti.Deck.FiberOrbitQuotient p x) := Quotient.finite _
  have : Fintype (TauCeti.Deck.FiberOrbitQuotient p x) := Fintype.ofFinite _
  have : Finite (deck p) := hp.finite_deck (x := x)
  have hcard_stab : ∀ ω : TauCeti.Deck.FiberOrbitQuotient p x,
      Nat.card (deck p ⧸ MulAction.stabilizer (deck p) ω.out) = Nat.card (deck p) := fun ω ↦ by
    rw [TauCeti.Deck.fiber_stabilizer_eq_bot hp ω.out]
    exact Nat.card_congr (QuotientGroup.quotientBot (G := deck p)).toEquiv
  have (ω : TauCeti.Deck.FiberOrbitQuotient p x) :
      Finite (deck p ⧸ MulAction.stabilizer (deck p) ω.out) :=
    Quotient.finite _
  rw [hp.degree_apply,
    Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer (deck p) (p ⁻¹' {x})),
    Nat.card_sigma]
  simp only [hcard_stab, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card]

/-- For a covering map with preconnected total space, `Nat.card (deck p)` divides the sheet count
`hp.degree x` at every base point with a finite nonempty fibre. -/
theorem IsCoveringMap.natCard_deck_dvd_degree [PreconnectedSpace E] (hp : IsCoveringMap p)
    (x : X) [Nonempty (p ⁻¹' {x})] [Finite (p ⁻¹' {x})] :
    Nat.card (deck p) ∣ hp.degree x := by
  rw [hp.degree_eq_natCard_fiberOrbitQuotient_mul_natCard_deck x]
  exact dvd_mul_left _ _

/-- The deck transformation group of a finite cover with preconnected total space and nonempty base
is finite. -/
theorem TauCeti.IsFiniteCover.finite_deck [PreconnectedSpace E] [Nonempty X]
    (hp : TauCeti.IsFiniteCover p) : Finite (deck p) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have : Nonempty (p ⁻¹' {x₀}) := let ⟨e, he⟩ := hp.surjective x₀; ⟨⟨e, he⟩⟩
  have : Finite (p ⁻¹' {x₀}) := hp.finite_fiber x₀
  exact hp.isCoveringMap.finite_deck (x := x₀)

/-- The deck transformation group of a finite cover with preconnected total space and nonempty base
has strictly positive finite cardinality. -/
theorem TauCeti.IsFiniteCover.natCard_deck_pos [PreconnectedSpace E] [Nonempty X]
    (hp : TauCeti.IsFiniteCover p) : 0 < Nat.card (deck p) := by
  have := hp.finite_deck
  exact Nat.card_pos

/-- For a finite cover with preconnected total space, the degree at any point `x` equals the number
of deck orbits in `p ⁻¹' {x}` multiplied by `Nat.card (deck p)`. -/
theorem TauCeti.IsFiniteCover.degree_eq_natCard_fiberOrbitQuotient_mul_natCard_deck
    [PreconnectedSpace E] (hp : TauCeti.IsFiniteCover p) (x : X) :
    hp.isCoveringMap.degree x =
      Nat.card (TauCeti.Deck.FiberOrbitQuotient p x) * Nat.card (deck p) := by
  have : Nonempty (p ⁻¹' {x}) := let ⟨e, he⟩ := hp.surjective x; ⟨⟨e, he⟩⟩
  have : Finite (p ⁻¹' {x}) := hp.finite_fiber x
  exact hp.isCoveringMap.degree_eq_natCard_fiberOrbitQuotient_mul_natCard_deck x

/-- For a finite cover with preconnected total space, `Nat.card (deck p)` divides the degree at
every base point. -/
theorem TauCeti.IsFiniteCover.natCard_deck_dvd_degree [PreconnectedSpace E]
    (hp : TauCeti.IsFiniteCover p) (x : X) :
    Nat.card (deck p) ∣ hp.isCoveringMap.degree x := by
  rw [hp.degree_eq_natCard_fiberOrbitQuotient_mul_natCard_deck x]
  exact dvd_mul_left _ _

/-- Numerical regularity criterion for finite covers: when `E` and `X` are preconnected, `p` has a
regular deck action if and only if `Nat.card (deck p)` equals the covering degree at `x₀`. -/
theorem TauCeti.IsFiniteCover.isRegular_iff_natCard_deck_eq_degree
    [PreconnectedSpace E] [PreconnectedSpace X] (hp : TauCeti.IsFiniteCover p) (x₀ : X) :
    TauCeti.Deck.IsRegular p ↔ Nat.card (deck p) = hp.isCoveringMap.degree x₀ := by
  have hne : ∀ x, Nonempty (p ⁻¹' {x}) := fun x ↦
    let ⟨e, he⟩ := hp.surjective x; ⟨⟨e, he⟩⟩
  rw [TauCeti.Deck.isRegular_iff_surjective_subsingleton_fiberOrbitQuotient,
    and_iff_right hp.surjective]
  constructor
  · intro hsub
    have : Nonempty (TauCeti.Deck.FiberOrbitQuotient p x₀) :=
      ⟨TauCeti.Deck.fiberOrbitClass (hne x₀).some⟩
    have := hsub x₀
    rw [hp.degree_eq_natCard_fiberOrbitQuotient_mul_natCard_deck x₀,
      Nat.card_unique (α := TauCeti.Deck.FiberOrbitQuotient p x₀), one_mul]
  · intro hcard x
    have : Nonempty X := ⟨x₀⟩
    have hdeg : hp.isCoveringMap.degree x = hp.isCoveringMap.degree x₀ :=
      hp.isCoveringMap.degree.apply_eq_of_preconnectedSpace x x₀
    have hmul :
        Nat.card (TauCeti.Deck.FiberOrbitQuotient p x) * Nat.card (deck p) =
          1 * Nat.card (deck p) := by
      rw [← hp.degree_eq_natCard_fiberOrbitQuotient_mul_natCard_deck x, hdeg, ← hcard, one_mul]
    have hq1 : Nat.card (TauCeti.Deck.FiberOrbitQuotient p x) = 1 :=
      Nat.eq_of_mul_eq_mul_right hp.natCard_deck_pos hmul
    exact (Nat.card_eq_one_iff_unique.mp hq1).1

/-- Prime-degree dichotomy: a finite cover between preconnected spaces of prime degree either has
trivial deck group (`Subsingleton (deck p)`) or is regular (`TauCeti.Deck.IsRegular p`). -/
theorem TauCeti.IsFiniteCover.subsingleton_deck_or_isRegular_of_prime_degree
    [PreconnectedSpace E] [PreconnectedSpace X] (hp : TauCeti.IsFiniteCover p) {x₀ : X}
    (hprime : Nat.Prime (hp.isCoveringMap.degree x₀)) :
    Subsingleton (deck p) ∨ TauCeti.Deck.IsRegular p := by
  rcases hprime.eq_one_or_self_of_dvd _ (hp.natCard_deck_dvd_degree x₀) with h1 | hself
  · exact Or.inl (Nat.card_eq_one_iff_unique.mp h1).1
  · exact Or.inr ((hp.isRegular_iff_natCard_deck_eq_degree x₀).mpr hself)

end DeckDivisibility

/-! ### Universal-cover-free normalizer theorem for deck transformation groups -/

section NormalizerHelpers

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {x₀ : X}

private theorem range_eq_of_mem_normalizer (hp : IsCoveringMap p) (e₀ : p ⁻¹' {x₀})
    {γ : FundamentalGroup X x₀}
    (hγ : γ ∈ Subgroup.normalizer
      ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range : Set (FundamentalGroup X x₀))) :
    (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range =
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (hp.monodromy γ.toPath e₀).2).range := by
  have heq := Subgroup.mem_normalizer_iff_map_conj_eq.mp hγ
  rw [← MulEquiv.toMonoidHom_eq_coe] at heq
  exact heq.symm.trans (hp.range_mapOfEq_monodromy e₀ γ).symm

end NormalizerHelpers

section NormalizerQuotient

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {x₀ : X}
  [PathConnectedSpace E] [LocallyPathConnectedSpace E]

private noncomputable def normalizerDeckElem (hp : IsCoveringMap p) (e₀ : p ⁻¹' {x₀})
    (γ : Subgroup.normalizer
      ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range : Set (FundamentalGroup X x₀))) :
    deck p :=
  ⟨IsCoveringMap.totalSpaceHomeomorphOfRangeEq hp hp e₀.2 (hp.monodromy γ.1.toPath e₀).2
      (range_eq_of_mem_normalizer hp e₀ γ.2),
    IsCoveringMap.comp_totalSpaceHomeomorphOfRangeEq hp hp e₀.2 (hp.monodromy γ.1.toPath e₀).2
      (range_eq_of_mem_normalizer hp e₀ γ.2)⟩

private theorem normalizerDeckElem_smul (hp : IsCoveringMap p) (e₀ : p ⁻¹' {x₀})
    (γ : Subgroup.normalizer
      ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range : Set (FundamentalGroup X x₀))) :
    normalizerDeckElem hp e₀ γ • e₀ = hp.monodromy γ.1.toPath e₀ := by
  apply Subtype.ext
  rw [deck.fiber_smul_coe]
  exact IsCoveringMap.totalSpaceHomeomorphOfRangeEq_apply_basepoint hp hp e₀.2
    (hp.monodromy γ.1.toPath e₀).2 (range_eq_of_mem_normalizer hp e₀ γ.2)

private noncomputable def normalizerToDeckOpHom (hp : IsCoveringMap p) (e₀ : p ⁻¹' {x₀}) :
    Subgroup.normalizer
        ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range : Set (FundamentalGroup X x₀)) →*
      (deck p)ᵐᵒᵖ where
  toFun γ := MulOpposite.op (normalizerDeckElem hp e₀ γ)
  map_one' := by
    apply congrArg MulOpposite.op
    apply TauCeti.Deck.eq_of_fiber_smul_eq_fiber_smul hp _ _ (e := e₀)
    rw [normalizerDeckElem_smul, one_smul]
    exact congrFun hp.monodromy_refl e₀
  map_mul' γ₁ γ₂ := by
    rw [← MulOpposite.op_mul]
    apply congrArg MulOpposite.op
    apply TauCeti.Deck.eq_of_fiber_smul_eq_fiber_smul hp _ _ (e := e₀)
    calc
      normalizerDeckElem hp e₀ (γ₁ * γ₂) • e₀ = hp.monodromy (γ₁ * γ₂).1.toPath e₀ :=
        normalizerDeckElem_smul hp e₀ (γ₁ * γ₂)
      _ = hp.monodromy γ₁.1.toPath (hp.monodromy γ₂.1.toPath e₀) :=
        hp.monodromy_trans_apply γ₂.1.toPath γ₁.1.toPath e₀
      _ = hp.monodromy γ₁.1.toPath (normalizerDeckElem hp e₀ γ₂ • e₀) :=
        congrArg (hp.monodromy γ₁.1.toPath) (normalizerDeckElem_smul hp e₀ γ₂).symm
      _ = normalizerDeckElem hp e₀ γ₂ • hp.monodromy γ₁.1.toPath e₀ :=
        TauCeti.Deck.monodromy_smul hp γ₁.1.toPath (normalizerDeckElem hp e₀ γ₂) e₀
      _ = normalizerDeckElem hp e₀ γ₂ • (normalizerDeckElem hp e₀ γ₁ • e₀) :=
        congrArg (normalizerDeckElem hp e₀ γ₂ • ·) (normalizerDeckElem_smul hp e₀ γ₁).symm
      _ = (normalizerDeckElem hp e₀ γ₂ * normalizerDeckElem hp e₀ γ₁) • e₀ :=
        (mul_smul _ _ _).symm

private theorem ker_normalizerToDeckOpHom (hp : IsCoveringMap p) (e₀ : p ⁻¹' {x₀}) :
    (normalizerToDeckOpHom hp e₀).ker =
      ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range).subgroupOf
        (Subgroup.normalizer
          ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range :
            Set (FundamentalGroup X x₀))) := by
  ext γ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← hp.monodromy_eq_self_iff_mem_range e₀ γ.1]
  constructor
  · intro h
    have hφ : normalizerDeckElem hp e₀ γ = 1 := MulOpposite.op_injective h
    rw [← normalizerDeckElem_smul hp e₀ γ, hφ, one_smul]
  · intro h
    apply congrArg MulOpposite.op
    apply TauCeti.Deck.eq_of_fiber_smul_eq_fiber_smul hp _ _ (e := e₀)
    rw [normalizerDeckElem_smul, one_smul, h]

private theorem normalizerToDeckOpHom_surjective (hp : IsCoveringMap p) (e₀ : p ⁻¹' {x₀}) :
    Function.Surjective (normalizerToDeckOpHom hp e₀) := by
  rintro ⟨φ⟩
  obtain ⟨γ, hγ⟩ := hp.exists_monodromy_eq e₀ (φ • e₀)
  have hhomeo : ∃ h : E ≃ₜ E, h e₀ = (φ • e₀ : E) ∧ p ∘ h = p :=
    ⟨φ.1, (deck.fiber_smul_coe φ e₀).symm, deck.comp_eq φ⟩
  have hrange : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range =
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (φ • e₀).2).range :=
    (IsCoveringMap.exists_homeomorph_comp_eq_iff_range_eq hp hp e₀.2 (φ • e₀).2).mp hhomeo
  have hmem : γ ∈ Subgroup.normalizer
      ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range : Set (FundamentalGroup X x₀)) := by
    have h1 := (hp.range_mapOfEq_monodromy e₀ γ).symm.trans (hγ ▸ hrange.symm)
    rw [Subgroup.mem_normalizer_iff_map_conj_eq, ← MulEquiv.toMonoidHom_eq_coe]
    exact h1
  refine ⟨⟨γ, hmem⟩, congrArg MulOpposite.op ?_⟩
  apply TauCeti.Deck.eq_of_fiber_smul_eq_fiber_smul hp _ _ (e := e₀)
  rw [normalizerDeckElem_smul, hγ]

/-- **Universal-cover-free normalizer theorem (opposite form).** For any covering map `p : E → X`
with path-connected, locally path-connected total space `E` and any chosen lift `e₀ : p ⁻¹' {x₀}`
(with zero connectedness or semilocal simple connectedness hypotheses on `X`), the deck
transformation group `deck p` is canonically isomorphic to `(N(H) ⧸ H)ᵐᵒᵖ`, where
`H = (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range` is the subgroup of `π₁(X, x₀)`
recovered by `(E, e₀)`. The `ᵐᵒᵖ` reflects that deck transformations act on the left while
path-concatenation monodromy acts on the right. -/
noncomputable def IsCoveringMap.deckMulEquivNormalizerQuotientOp
    (hp : IsCoveringMap p) (e₀ : p ⁻¹' {x₀}) :
    deck p ≃*
      ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range.normalizerQuotient)ᵐᵒᵖ :=
  (MulEquiv.opOp (deck p)).trans
    (MulEquiv.op
      ((QuotientGroup.quotientMulEquivOfEq (ker_normalizerToDeckOpHom hp e₀).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective (normalizerToDeckOpHom hp e₀)
          (normalizerToDeckOpHom_surjective hp e₀))).symm)

/-- The inverse of `IsCoveringMap.deckMulEquivNormalizerQuotientOp` sends the opposite coset of a
normalizing loop class `γ` to the unique deck transformation moving `e₀` to
`hp.monodromy γ.1.toPath e₀`. -/
theorem IsCoveringMap.deckMulEquivNormalizerQuotientOp_symm_op_mk_smul
    (hp : IsCoveringMap p) (e₀ : p ⁻¹' {x₀})
    (γ : Subgroup.normalizer
      ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range : Set (FundamentalGroup X x₀))) :
    (hp.deckMulEquivNormalizerQuotientOp e₀).symm (MulOpposite.op (QuotientGroup.mk γ)) • e₀ =
      hp.monodromy γ.1.toPath e₀ := by
  let ψ :=
    (QuotientGroup.quotientMulEquivOfEq (ker_normalizerToDeckOpHom hp e₀).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (normalizerToDeckOpHom hp e₀)
        (normalizerToDeckOpHom_surjective hp e₀))
  have hψ : ψ (QuotientGroup.mk γ) = MulOpposite.op (normalizerDeckElem hp e₀ γ) := by
    change normalizerToDeckOpHom hp e₀ γ = MulOpposite.op (normalizerDeckElem hp e₀ γ)
    rfl
  have hsymm :
      (hp.deckMulEquivNormalizerQuotientOp e₀).symm (MulOpposite.op (QuotientGroup.mk γ)) =
        normalizerDeckElem hp e₀ γ := by
    change MulOpposite.unop (ψ (QuotientGroup.mk γ)) = normalizerDeckElem hp e₀ γ
    rw [hψ, MulOpposite.unop_op]
  rw [hsymm, normalizerDeckElem_smul]

/-- Characterization of `IsCoveringMap.deckMulEquivNormalizerQuotientOp` on deck transformations:
`φ` maps to `MulOpposite.op (QuotientGroup.mk γ)` if and only if
`φ • e₀ = hp.monodromy γ.1.toPath e₀`. -/
theorem IsCoveringMap.deckMulEquivNormalizerQuotientOp_apply_eq_op_mk_iff
    (hp : IsCoveringMap p) (e₀ : p ⁻¹' {x₀}) (φ : deck p)
    (γ : Subgroup.normalizer
      ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range : Set (FundamentalGroup X x₀))) :
    hp.deckMulEquivNormalizerQuotientOp e₀ φ = MulOpposite.op (QuotientGroup.mk γ) ↔
      φ • e₀ = hp.monodromy γ.1.toPath e₀ := by
  rw [← MulEquiv.eq_symm_apply]
  constructor
  · rintro rfl
    exact hp.deckMulEquivNormalizerQuotientOp_symm_op_mk_smul e₀ γ
  · intro h
    apply TauCeti.Deck.eq_of_fiber_smul_eq_fiber_smul hp _ _ (e := e₀)
    rw [h, hp.deckMulEquivNormalizerQuotientOp_symm_op_mk_smul]

/-- **Universal-cover-free normalizer theorem (direct group isomorphism).** Composing
`IsCoveringMap.deckMulEquivNormalizerQuotientOp` with group inversion `MulEquiv.inv'` yields the
direct group isomorphism `deck p ≃* N(H) ⧸ H` without any hypotheses on the base space `X`. -/
@[expose] noncomputable def IsCoveringMap.deckMulEquivNormalizerQuotient
    (hp : IsCoveringMap p) (e₀ : p ⁻¹' {x₀}) :
    deck p ≃* (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range.normalizerQuotient :=
  (hp.deckMulEquivNormalizerQuotientOp e₀).trans
    (MulEquiv.inv' (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range.normalizerQuotient).symm

/-- Under `IsCoveringMap.deckMulEquivNormalizerQuotient`, the coset of `γ ∈ N(H)` corresponds to the
unique deck transformation sending `e₀` to `hp.monodromy γ⁻¹.1.toPath e₀`. -/
theorem IsCoveringMap.deckMulEquivNormalizerQuotient_symm_mk_smul
    (hp : IsCoveringMap p) (e₀ : p ⁻¹' {x₀})
    (γ : Subgroup.normalizer
      ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range : Set (FundamentalGroup X x₀))) :
    (hp.deckMulEquivNormalizerQuotient e₀).symm (QuotientGroup.mk γ) • e₀ =
      hp.monodromy γ⁻¹.1.toPath e₀ := by
  have hq :
      (hp.deckMulEquivNormalizerQuotient e₀).symm (QuotientGroup.mk γ) =
        (hp.deckMulEquivNormalizerQuotientOp e₀).symm (MulOpposite.op (QuotientGroup.mk γ⁻¹)) :=
    rfl
  rw [hq, IsCoveringMap.deckMulEquivNormalizerQuotientOp_symm_op_mk_smul]

/-- Characterization of `IsCoveringMap.deckMulEquivNormalizerQuotient` on deck transformations:
`φ` maps to `QuotientGroup.mk γ` if and only if `φ • e₀ = hp.monodromy γ⁻¹.1.toPath e₀`. -/
theorem IsCoveringMap.deckMulEquivNormalizerQuotient_apply_eq_mk_iff
    (hp : IsCoveringMap p) (e₀ : p ⁻¹' {x₀}) (φ : deck p)
    (γ : Subgroup.normalizer
      ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e₀.2).range : Set (FundamentalGroup X x₀))) :
    hp.deckMulEquivNormalizerQuotient e₀ φ = QuotientGroup.mk γ ↔
      φ • e₀ = hp.monodromy γ⁻¹.1.toPath e₀ := by
  rw [← MulEquiv.eq_symm_apply]
  constructor
  · rintro rfl
    exact hp.deckMulEquivNormalizerQuotient_symm_mk_smul e₀ γ
  · intro h
    apply TauCeti.Deck.eq_of_fiber_smul_eq_fiber_smul hp _ _ (e := e₀)
    rw [h, hp.deckMulEquivNormalizerQuotient_symm_mk_smul]

end NormalizerQuotient

/-! ### Nontrivial tower degree and infinite-fibre sharpness witnesses -/

section TowerWitnesses

private theorem natCard_ker_nsmul_addCircle (n : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := AddCircle (1 : ℝ)) n).ker = n := by
  have heqv : (nsmulAddMonoidHom (α := AddCircle (1 : ℝ)) n).ker ≃
      AddSubgroup.torsionBy (AddCircle (1 : ℝ)) (n : ℤ) :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, AddSubgroup.torsionBy.nsmul_iff]
  have : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
  exact (Nat.card_congr heqv).trans (AddCircle.natCard_torsionBy (p := (1 : ℝ)) (n := n))

/-- Multiplication by a nonzero natural number `n` on the unit circle `AddCircle (1 : ℝ)` is a
finite cover. -/
theorem AddCircle.isFiniteCover_nsmul (n : ℕ) [NeZero n] :
    TauCeti.IsFiniteCover (fun z : AddCircle (1 : ℝ) ↦ n • z) := by
  have hqc := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n).toMultiplicative _
  have hcard : Nat.card (Multiplicative (nsmulAddMonoidHom (α := AddCircle (1 : ℝ)) n).ker) = n :=
    (Nat.card_congr Multiplicative.toAdd).trans (natCard_ker_nsmul_addCircle n)
  have : Finite (Multiplicative (nsmulAddMonoidHom (α := AddCircle (1 : ℝ)) n).ker) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact NeZero.ne n)
  refine ⟨hqc.isCoveringMap, hqc.surjective, fun x ↦ ?_⟩
  obtain ⟨e, he⟩ := hqc.surjective x
  exact Finite.of_equiv _ (hqc.fiberEquivGroup ⟨e, he⟩).symm

/-- Multiplication by `n ≠ 0` on `AddCircle (1 : ℝ)` has constant covering degree `n`. -/
theorem AddCircle.degree_nsmul (n : ℕ) [NeZero n] (x : AddCircle (1 : ℝ)) :
    (AddCircle.isFiniteCover_nsmul n).isCoveringMap.degree x = n := by
  have hqc := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n).toMultiplicative _
  obtain ⟨e, he⟩ := hqc.surjective x
  rw [IsCoveringMap.degree_apply, Nat.card_congr (hqc.fiberEquivGroup ⟨e, he⟩),
    Nat.card_congr Multiplicative.toAdd, natCard_ker_nsmul_addCircle]

/-- Multiplication by `n ≠ 0` on `AddCircle (1 : ℝ)` is a regular cover. -/
theorem AddCircle.isRegular_nsmul (n : ℕ) [NeZero n] :
    TauCeti.Deck.IsRegular (fun z : AddCircle (1 : ℝ) ↦ n • z) :=
  ((AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n).toMultiplicative _).isRegular

/-- Concrete tower witness on the nontrivial connected carrier `AddCircle (1 : ℝ)`: composing the
2-sheeted cover `z ↦ 2 • z` with the 3-sheeted cover `z ↦ 3 • z` yields degree `6 = 3 * 2`. -/
theorem AddCircle.degree_nsmul_three_comp_two (x : AddCircle (1 : ℝ)) :
    ((AddCircle.isFiniteCover_nsmul 3).comp
        (AddCircle.isFiniteCover_nsmul 2)).isCoveringMap.degree x = 6 := by
  have : ConnectedSpace (AddCircle (1 : ℝ)) :=
    QuotientAddGroup.mk_surjective.connectedSpace (AddCircle.continuous_mk' (1 : ℝ))
  rw [TauCeti.IsFiniteCover.degree_comp (AddCircle.isFiniteCover_nsmul 3)
      (AddCircle.isFiniteCover_nsmul 2) x 0,
    AddCircle.degree_nsmul, AddCircle.degree_nsmul]

/-- The composite tower `(z ↦ 3 • z) ∘ (z ↦ 2 • z)` on `AddCircle (1 : ℝ)` is regular. -/
theorem AddCircle.isRegular_nsmul_three_comp_two :
    TauCeti.Deck.IsRegular
      ((fun z : AddCircle (1 : ℝ) ↦ (3 : ℕ) • z) ∘
        (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z)) := by
  have hcomp :
      ((fun z : AddCircle (1 : ℝ) ↦ (3 : ℕ) • z) ∘
        (fun z : AddCircle (1 : ℝ) ↦ (2 : ℕ) • z)) =
      fun z : AddCircle (1 : ℝ) ↦ (6 : ℕ) • z := by
    funext z
    rw [Function.comp_apply, ← mul_smul]
    rfl
  rw [hcomp]
  exact AddCircle.isRegular_nsmul 6

/-- Covering projection onto the disconnected base `AddCircle (1 : ℝ) × Bool` having countably
infinite `ℤ`-fibres over the `false` component and singleton fibres over the `true` component. -/
@[expose] def addCircleInfFiberProj :
    (AddCircle (1 : ℝ) × ℤ) ⊕ AddCircle (1 : ℝ) → AddCircle (1 : ℝ) × Bool
  | Sum.inl (z, _) => (z, false)
  | Sum.inr z => (z, true)

/-- Unfolded definition of `addCircleInfFiberProj`. -/
theorem addCircleInfFiberProj_def (s : (AddCircle (1 : ℝ) × ℤ) ⊕ AddCircle (1 : ℝ)) :
    addCircleInfFiberProj s =
      match s with
      | Sum.inl (z, _) => (z, false)
      | Sum.inr z => (z, true) :=
  rfl

/-- Evaluation of `addCircleInfFiberProj` on the left (infinite-fiber) summand. -/
@[simp, grind =]
theorem addCircleInfFiberProj_inl (z : AddCircle (1 : ℝ)) (k : ℤ) :
    addCircleInfFiberProj (Sum.inl (z, k)) = (z, false) :=
  rfl

/-- Evaluation of `addCircleInfFiberProj` on the right (single-sheet) summand. -/
@[simp, grind =]
theorem addCircleInfFiberProj_inr (z : AddCircle (1 : ℝ)) :
    addCircleInfFiberProj (Sum.inr z) = (z, true) :=
  rfl

/-- `addCircleInfFiberProj` is a covering map with infinite fibres over `(z, false)` and 1-point
fibres over `(z, true)`. -/
theorem isCoveringMap_addCircleInfFiberProj : IsCoveringMap addCircleInfFiberProj := by
  let _ : ∀ b : Bool, TopologicalSpace (Bool.rec (AddCircle (1 : ℝ) × ℤ) (AddCircle (1 : ℝ)) b) :=
    fun | false => inferInstance | true => inferInstance
  let f : ∀ b : Bool, Bool.rec (AddCircle (1 : ℝ) × ℤ) (AddCircle (1 : ℝ)) b → AddCircle (1 : ℝ) :=
    fun | false => Prod.fst | true => id
  let eE : (AddCircle (1 : ℝ) × ℤ) ⊕ AddCircle (1 : ℝ) ≃ₜ
      Σ b : Bool, Bool.rec (AddCircle (1 : ℝ) × ℤ) (AddCircle (1 : ℝ)) b :=
    { toFun := fun | Sum.inl p => ⟨false, p⟩ | Sum.inr z => ⟨true, z⟩
      invFun := fun | ⟨false, p⟩ => Sum.inl p | ⟨true, z⟩ => Sum.inr z
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun ⟨b, _⟩ ↦ by cases b <;> rfl
      continuous_toFun := by
        refine continuous_sum_dom.mpr ⟨?_, ?_⟩
        · exact continuous_sigmaMk (σ := Bool.rec (AddCircle (1 : ℝ) × ℤ) (AddCircle (1 : ℝ)))
            (i := false)
        · exact continuous_sigmaMk (σ := Bool.rec (AddCircle (1 : ℝ) × ℤ) (AddCircle (1 : ℝ)))
            (i := true)
      continuous_invFun := continuous_sigma fun
        | false => continuous_inl
        | true => continuous_inr }
  let eB : (Σ _ : Bool, AddCircle (1 : ℝ)) ≃ₜ AddCircle (1 : ℝ) × Bool :=
    { toFun := fun p ↦ (p.2, p.1)
      invFun := fun p ↦ ⟨p.2, p.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_sigma fun _ ↦ continuous_id.prodMk continuous_const
      continuous_invFun := by
        refine continuous_prod_of_discrete_right.mpr fun b ↦ ?_
        exact continuous_sigmaMk (σ := fun _ : Bool ↦ AddCircle (1 : ℝ)) (i := b) }
  have hf : ∀ b, IsCoveringMap (f b) := fun
    | false => isCoveringMap_prod_fst
    | true => IsCoveringMap.id
  have heq : addCircleInfFiberProj = eB ∘ Sigma.map id f ∘ eE := by
    funext s
    cases s <;> rfl
  rw [heq]
  exact ((TauCeti.isCoveringMap_sigmaMap f hf).comp_homeomorph eE).homeomorph_comp eB

/-- The trivial 2-sheeted projection `X × Bool → X` is a finite cover for every topological space
`X`. -/
theorem isFiniteCover_prodFst_bool (X : Type*) [TopologicalSpace X] :
    TauCeti.IsFiniteCover (Prod.fst : X × Bool → X) :=
  isFiniteCover_prod_fst

/-- Every composite fibre of `Prod.fst ∘ addCircleInfFiberProj` is infinite, so its `Nat.card`
covering degree vanishes everywhere. -/
theorem degree_comp_addCircleInfFiberProj_eq_zero (x : AddCircle (1 : ℝ)) :
    ((isFiniteCover_prodFst_bool (AddCircle (1 : ℝ))).isCoveringMap.comp
      isCoveringMap_addCircleInfFiberProj
      (fun z ↦ Set.finite_coe_iff.mp
        ((isFiniteCover_prodFst_bool (AddCircle (1 : ℝ))).finite_fiber z))).degree x = 0 := by
  rw [IsCoveringMap.degree_apply]
  have : Infinite (((Prod.fst : AddCircle (1 : ℝ) × Bool → AddCircle (1 : ℝ)) ∘
      addCircleInfFiberProj) ⁻¹' {x}) :=
    Infinite.of_injective
      (fun k : ℤ ↦ ⟨Sum.inl (x, k), rfl⟩)
      fun a b hab ↦ by
        have := congrArg Subtype.val hab
        injection this with hpair
        exact (Prod.mk.inj hpair).2
  exact Nat.card_eq_zero_of_infinite

/-- Summing `isCoveringMap_addCircleInfFiberProj.degree` over the 2-point fibre of `Prod.fst` above
`x` gives `0 + 1 = 1` rather than the composite degree `0`. -/
theorem finsum_degree_addCircleInfFiberProj_eq_one (x : AddCircle (1 : ℝ)) :
    (∑ᶠ y : (Prod.fst : AddCircle (1 : ℝ) × Bool → AddCircle (1 : ℝ)) ⁻¹' {x},
      isCoveringMap_addCircleInfFiberProj.degree y) = 1 := by
  have : Fintype ((Prod.fst : AddCircle (1 : ℝ) × Bool → AddCircle (1 : ℝ)) ⁻¹' {x}) :=
    Fintype.ofEquiv Bool (prodFstFiberEquiv (AddCircle (1 : ℝ)) Bool x).symm
  rw [finsum_eq_sum_of_fintype, ← (prodFstFiberEquiv (AddCircle (1 : ℝ)) Bool x).symm.sum_comp]
  simp only [Fintype.sum_bool]
  have htrue :
      isCoveringMap_addCircleInfFiberProj.degree
        ((prodFstFiberEquiv (AddCircle (1 : ℝ)) Bool x).symm true) = 1 := by
    change isCoveringMap_addCircleInfFiberProj.degree (x, true) = 1
    rw [IsCoveringMap.degree_apply]
    have : Unique (addCircleInfFiberProj ⁻¹' {(x, true)}) :=
      { default := ⟨Sum.inr x, rfl⟩
        uniq := fun ⟨s, hs⟩ ↦ by
          cases s with
          | inl p =>
            change (p.1, false) = (x, true) at hs
            cases (Prod.mk.inj hs).2
          | inr z =>
            change (z, true) = (x, true) at hs
            exact Subtype.ext (congrArg Sum.inr (Prod.mk.inj hs).1) }
    exact Nat.card_unique
  have hfalse :
      isCoveringMap_addCircleInfFiberProj.degree
        ((prodFstFiberEquiv (AddCircle (1 : ℝ)) Bool x).symm false) = 0 := by
    change isCoveringMap_addCircleInfFiberProj.degree (x, false) = 0
    rw [IsCoveringMap.degree_apply]
    have : Infinite (addCircleInfFiberProj ⁻¹' {(x, false)}) :=
      Infinite.of_injective
        (fun k : ℤ ↦ (⟨Sum.inl (x, k), rfl⟩ : addCircleInfFiberProj ⁻¹' {(x, false)}))
        fun a b hab ↦ by
          have := congrArg Subtype.val hab
          injection this with hpair
          exact (Prod.mk.inj hpair).2
    exact Nat.card_eq_zero_of_infinite
  rw [htrue, hfalse]

/-- Sharpness witness on nontrivial carriers `E`, `Y`, `X`: without the pointwise finite-fibre guard
`hp_fin`, a covering map `p : E → Y` followed by a finite cover `q : Y → X` over a disconnected
intermediate space `Y` can satisfy `(q ∘ p)` degree `0` while the fibrewise sum of `hp.degree` is
`1 ≠ 0`. -/
theorem exists_nontrivial_degree_comp_ne_finsum :
    ∃ (E Y X : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace Y) (_ : TopologicalSpace X)
      (_ : Nontrivial E) (_ : Nontrivial Y) (_ : Nontrivial X)
      (q : Y → X) (p : E → Y) (hq : TauCeti.IsFiniteCover q) (hp : IsCoveringMap p) (x : X),
      (hq.isCoveringMap.comp hp
          (fun z ↦ Set.finite_coe_iff.mp (hq.finite_fiber z))).degree x = 0 ∧
        (∑ᶠ y : q ⁻¹' {x}, hp.degree y) = 1 := by
  have hntX : Nontrivial (AddCircle (1 : ℝ)) := by
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    infer_instance
  have hntY : Nontrivial (AddCircle (1 : ℝ) × Bool) := inferInstance
  have hntE : Nontrivial ((AddCircle (1 : ℝ) × ℤ) ⊕ AddCircle (1 : ℝ)) :=
    ⟨Sum.inl (0, 0), Sum.inr 0, Sum.inl_ne_inr⟩
  exact ⟨(AddCircle (1 : ℝ) × ℤ) ⊕ AddCircle (1 : ℝ), AddCircle (1 : ℝ) × Bool, AddCircle (1 : ℝ),
    inferInstance, inferInstance, inferInstance, hntE, hntY, hntX,
    Prod.fst, addCircleInfFiberProj, isFiniteCover_prodFst_bool (AddCircle (1 : ℝ)),
    isCoveringMap_addCircleInfFiberProj, 0,
    degree_comp_addCircleInfFiberProj_eq_zero 0, finsum_degree_addCircleInfFiberProj_eq_one 0⟩

end TowerWitnesses

end
