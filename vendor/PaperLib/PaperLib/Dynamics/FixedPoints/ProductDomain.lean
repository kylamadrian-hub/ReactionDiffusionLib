module

public import PaperLib.Dynamics.FixedPoints.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean Product Domains, Skew-Product Maps, and Block Permutations

This module defines the canonical coordinate-splitting equivalence, vector concatenation, product
domain, product map, and triangular skew-product map on `EuclideanSpace ℝ (Fin (d₁ + d₂))`, proves
product admissibility of `Dynamics.IsAdmissibleTriple`, and establishes block-insertion
permutations on `Fin (d₁ + d₂)` together with their inverse coordinate formulas, injectivity, and
permutation sign identities.

## Main declarations

- `Dynamics.euclideanProdEquiv`, `Dynamics.euclideanProdVec`, `Dynamics.euclideanProdSet`,
  `Dynamics.euclideanProdMap`, `Dynamics.euclideanSkewProdMap`: canonical splitting equivalence,
  vector concatenation, product domain, product map, and triangular skew-product map on
  `EuclideanSpace ℝ (Fin (d₁ + d₂))`.
- `Dynamics.IsAdmissibleTriple.euclideanProdMap`: product admissibility on
  `EuclideanSpace ℝ (Fin (d₁ + d₂))`.
- `Dynamics.insertBlockPerm`, `Dynamics.insertBlockPerm_injective`,
  `Dynamics.finRotate_symm_pow_val`, `Dynamics.sign_blockSwapPerm`,
  `Dynamics.sign_insertBlockPerm`: block-insertion permutations on `Fin (d₁ + d₂)` and their
  inverse coordinates, injectivity, cyclic rotation powers, and permutation signs.
-/

@[expose] public section

namespace Dynamics

section EuclideanProductSpacesAndDomains

open Set

variable {d₁ d₂ : ℕ}

/-- Canonical continuous linear equivalence splitting `EuclideanSpace ℝ (Fin (d₁ + d₂))` into
`EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)` via `EuclideanSpace.finAddEquivProd`. -/
noncomputable def euclideanProdEquiv (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) :=
  EuclideanSpace.finAddEquivProd

/-- Definitional equality for `Dynamics.euclideanProdEquiv`. -/
theorem euclideanProdEquiv_def (d₁ d₂ : ℕ) :
    euclideanProdEquiv d₁ d₂ = EuclideanSpace.finAddEquivProd :=
  rfl

/-- First factor coordinate evaluation of `Dynamics.euclideanProdEquiv`. -/
@[simp, grind =]
theorem euclideanProdEquiv_fst_apply (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) (i : Fin d₁) :
    (euclideanProdEquiv d₁ d₂ x).1 i = x (Fin.castAdd d₂ i) :=
  rfl

/-- Second factor coordinate evaluation of `Dynamics.euclideanProdEquiv`. -/
@[simp, grind =]
theorem euclideanProdEquiv_snd_apply (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) (j : Fin d₂) :
    (euclideanProdEquiv d₁ d₂ x).2 j = x (Fin.natAdd d₁ j) :=
  rfl

/-- Concatenated Euclidean vector in `EuclideanSpace ℝ (Fin (d₁ + d₂))` formed from
`x₁ : EuclideanSpace ℝ (Fin d₁)` and `x₂ : EuclideanSpace ℝ (Fin d₂)` via
`(euclideanProdEquiv d₁ d₂).symm`. -/
noncomputable def euclideanProdVec (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) : EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  (euclideanProdEquiv d₁ d₂).symm (x₁, x₂)

/-- Definitional equality for `Dynamics.euclideanProdVec`. -/
theorem euclideanProdVec_def (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    euclideanProdVec x₁ x₂ = (euclideanProdEquiv d₁ d₂).symm (x₁, x₂) :=
  rfl

/-- Applying `euclideanProdEquiv` to `euclideanProdVec x₁ x₂` recovers `(x₁, x₂)`. -/
@[simp, grind =]
theorem euclideanProdEquiv_euclideanProdVec (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    euclideanProdEquiv d₁ d₂ (euclideanProdVec x₁ x₂) = (x₁, x₂) :=
  (euclideanProdEquiv d₁ d₂).apply_symm_apply (x₁, x₂)

/-- Reconcatenating the two factors of `euclideanProdEquiv d₁ d₂ x` recovers `x`. -/
@[simp, grind =]
theorem euclideanProdVec_fst_snd (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    euclideanProdVec (euclideanProdEquiv d₁ d₂ x).1 (euclideanProdEquiv d₁ d₂ x).2 = x :=
  (euclideanProdEquiv d₁ d₂).symm_apply_apply x

/-- Coordinate evaluation of `euclideanProdVec x₁ x₂` on the first `d₁` indices. -/
@[simp, grind =]
theorem euclideanProdVec_castAdd (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) (i : Fin d₁) :
    euclideanProdVec x₁ x₂ (Fin.castAdd d₂ i) = x₁ i := by
  rw [← euclideanProdEquiv_fst_apply, euclideanProdEquiv_euclideanProdVec]

/-- Coordinate evaluation of `euclideanProdVec x₁ x₂` on the last `d₂` indices. -/
@[simp, grind =]
theorem euclideanProdVec_natAdd (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) (j : Fin d₂) :
    euclideanProdVec x₁ x₂ (Fin.natAdd d₁ j) = x₂ j := by
  rw [← euclideanProdEquiv_snd_apply, euclideanProdEquiv_euclideanProdVec]

/-- Concatenating two zero Euclidean vectors yields `0`. -/
@[simp, grind =]
theorem euclideanProdVec_zero :
    euclideanProdVec (0 : EuclideanSpace ℝ (Fin d₁)) (0 : EuclideanSpace ℝ (Fin d₂)) = 0 :=
  map_zero (euclideanProdEquiv d₁ d₂).symm

/-- `Dynamics.euclideanProdVec` commutes with vector addition. -/
theorem euclideanProdVec_add (x₁ y₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    euclideanProdVec (x₁ + y₁) (x₂ + y₂) = euclideanProdVec x₁ x₂ + euclideanProdVec y₁ y₂ :=
  map_add (euclideanProdEquiv d₁ d₂).symm (x₁, x₂) (y₁, y₂)

/-- `Dynamics.euclideanProdVec` commutes with vector subtraction. -/
theorem euclideanProdVec_sub (x₁ y₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    euclideanProdVec (x₁ - y₁) (x₂ - y₂) = euclideanProdVec x₁ x₂ - euclideanProdVec y₁ y₂ :=
  map_sub (euclideanProdEquiv d₁ d₂).symm (x₁, x₂) (y₁, y₂)

/-- `Dynamics.euclideanProdVec` commutes with real scalar multiplication. -/
theorem euclideanProdVec_smul (c : ℝ) (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    euclideanProdVec (c • x₁) (c • x₂) = c • euclideanProdVec x₁ x₂ :=
  map_smul (euclideanProdEquiv d₁ d₂).symm c (x₁, x₂)

/-- Pythagorean squared-norm identity for `Dynamics.euclideanProdVec`. -/
theorem norm_euclideanProdVec_sq (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    ‖euclideanProdVec x₁ x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← finSumFinEquiv.sum_comp]
  simp [Fintype.sum_sum_type]

/-- Euclidean product domain in `EuclideanSpace ℝ (Fin (d₁ + d₂))` corresponding to `U₁ ×ˢ U₂`
under `euclideanProdEquiv d₁ d₂`. -/
noncomputable def euclideanProdSet (U₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (U₂ : Set (EuclideanSpace ℝ (Fin d₂))) : Set (EuclideanSpace ℝ (Fin (d₁ + d₂))) :=
  euclideanProdEquiv d₁ d₂ ⁻¹' (U₁ ×ˢ U₂)

/-- Definitional equality for `Dynamics.euclideanProdSet`. -/
theorem euclideanProdSet_def (U₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (U₂ : Set (EuclideanSpace ℝ (Fin d₂))) :
    euclideanProdSet U₁ U₂ = euclideanProdEquiv d₁ d₂ ⁻¹' (U₁ ×ˢ U₂) :=
  rfl

/-- Membership in `euclideanProdSet U₁ U₂` reduces to componentwise membership under
`euclideanProdEquiv d₁ d₂`. -/
@[simp, grind =]
theorem mem_euclideanProdSet_iff {U₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {U₂ : Set (EuclideanSpace ℝ (Fin d₂))} {x : EuclideanSpace ℝ (Fin (d₁ + d₂))} :
    x ∈ euclideanProdSet U₁ U₂ ↔
      (euclideanProdEquiv d₁ d₂ x).1 ∈ U₁ ∧ (euclideanProdEquiv d₁ d₂ x).2 ∈ U₂ :=
  Iff.rfl

/-- Membership of `euclideanProdVec x₁ x₂` in `euclideanProdSet U₁ U₂`. -/
theorem euclideanProdVec_mem_euclideanProdSet_iff {U₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {U₂ : Set (EuclideanSpace ℝ (Fin d₂))} {x₁ : EuclideanSpace ℝ (Fin d₁)}
    {x₂ : EuclideanSpace ℝ (Fin d₂)} :
    euclideanProdVec x₁ x₂ ∈ euclideanProdSet U₁ U₂ ↔ x₁ ∈ U₁ ∧ x₂ ∈ U₂ := by
  simp [mem_euclideanProdSet_iff]

/-- Left empty-factor law for `Dynamics.euclideanProdSet`. -/
@[simp, grind =]
theorem euclideanProdSet_empty_left (U₂ : Set (EuclideanSpace ℝ (Fin d₂))) :
    euclideanProdSet (∅ : Set (EuclideanSpace ℝ (Fin d₁))) U₂ = ∅ := by
  ext x; simp

/-- Right empty-factor law for `Dynamics.euclideanProdSet`. -/
@[simp, grind =]
theorem euclideanProdSet_empty_right (U₁ : Set (EuclideanSpace ℝ (Fin d₁))) :
    euclideanProdSet U₁ (∅ : Set (EuclideanSpace ℝ (Fin d₂))) = ∅ := by
  ext x; simp

/-- The Euclidean product of two open sets is open. -/
theorem isOpen_euclideanProdSet {U₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {U₂ : Set (EuclideanSpace ℝ (Fin d₂))} (h₁ : IsOpen U₁) (h₂ : IsOpen U₂) :
    IsOpen (euclideanProdSet U₁ U₂) :=
  (h₁.prod h₂).preimage (euclideanProdEquiv d₁ d₂).continuous

/-- The Euclidean product of two bounded sets is bounded. -/
theorem isBounded_euclideanProdSet {U₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {U₂ : Set (EuclideanSpace ℝ (Fin d₂))} (h₁ : Bornology.IsBounded U₁)
    (h₂ : Bornology.IsBounded U₂) :
    Bornology.IsBounded (euclideanProdSet U₁ U₂) :=
  (euclideanProdEquiv d₁ d₂).antilipschitzWith.isBounded_preimage (h₁.prod h₂)

/-- Closure of `euclideanProdSet U₁ U₂` equals `euclideanProdSet (closure U₁) (closure U₂)`. -/
theorem closure_euclideanProdSet (U₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (U₂ : Set (EuclideanSpace ℝ (Fin d₂))) :
    closure (euclideanProdSet U₁ U₂) = euclideanProdSet (closure U₁) (closure U₂) := by
  have hcl : closure (euclideanProdEquiv d₁ d₂ ⁻¹' (U₁ ×ˢ U₂)) =
      euclideanProdEquiv d₁ d₂ ⁻¹' closure (U₁ ×ˢ U₂) :=
    ((euclideanProdEquiv d₁ d₂).toHomeomorph.preimage_closure (U₁ ×ˢ U₂)).symm
  rw [euclideanProdSet_def, hcl, closure_prod_eq, ← euclideanProdSet_def]

/-- Frontier formula for `euclideanProdSet U₁ U₂`. -/
theorem frontier_euclideanProdSet (U₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (U₂ : Set (EuclideanSpace ℝ (Fin d₂))) :
    frontier (euclideanProdSet U₁ U₂) =
      euclideanProdSet (closure U₁) (frontier U₂) ∪
        euclideanProdSet (frontier U₁) (closure U₂) := by
  have hfr : frontier (euclideanProdEquiv d₁ d₂ ⁻¹' (U₁ ×ˢ U₂)) =
      euclideanProdEquiv d₁ d₂ ⁻¹' frontier (U₁ ×ˢ U₂) :=
    ((euclideanProdEquiv d₁ d₂).toHomeomorph.preimage_frontier (U₁ ×ˢ U₂)).symm
  rw [euclideanProdSet_def, hfr, frontier_prod_eq, preimage_union, ← euclideanProdSet_def,
    ← euclideanProdSet_def]

end EuclideanProductSpacesAndDomains

section EuclideanProductAndSkewProductMaps

variable {d₁ d₂ : ℕ}

/-- Euclidean product map $f_1 \times_{\mathrm{Euc}} f_2$ on `EuclideanSpace ℝ (Fin (d₁ + d₂))`
induced across `euclideanProdEquiv d₁ d₂`. -/
noncomputable def euclideanProdMap
    (f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (f₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) : EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  let p := euclideanProdEquiv d₁ d₂ x
  euclideanProdVec (f₁ p.1) (f₂ p.2)

/-- Definitional evaluation of `Dynamics.euclideanProdMap`. -/
theorem euclideanProdMap_def (f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (f₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    euclideanProdMap f₁ f₂ x =
      euclideanProdVec (f₁ (euclideanProdEquiv d₁ d₂ x).1)
        (f₂ (euclideanProdEquiv d₁ d₂ x).2) :=
  rfl

/-- Splitting `euclideanProdMap f₁ f₂ x` via `euclideanProdEquiv d₁ d₂`. -/
@[simp, grind =]
theorem euclideanProdEquiv_euclideanProdMap
    (f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (f₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    euclideanProdEquiv d₁ d₂ (euclideanProdMap f₁ f₂ x) =
      (f₁ (euclideanProdEquiv d₁ d₂ x).1, f₂ (euclideanProdEquiv d₁ d₂ x).2) :=
  euclideanProdEquiv_euclideanProdVec _ _

/-- Evaluating `euclideanProdMap f₁ f₂` on `euclideanProdVec x₁ x₂`. -/
@[simp, grind =]
theorem euclideanProdMap_euclideanProdVec
    (f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (f₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    euclideanProdMap f₁ f₂ (euclideanProdVec x₁ x₂) = euclideanProdVec (f₁ x₁) (f₂ x₂) := by
  simp [euclideanProdMap_def]

/-- The Euclidean product of identity maps is the identity map. -/
@[simp, grind =]
theorem euclideanProdMap_id :
    euclideanProdMap (id : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
      (id : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)) = id := by
  ext x : 1
  rw [euclideanProdMap_def, id_eq, id_eq, id_eq, euclideanProdVec_fst_snd]

/-- Functoriality of `Dynamics.euclideanProdMap` under map composition. -/
@[simp, grind =]
theorem euclideanProdMap_comp
    (g₁ f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (g₂ f₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)) :
    euclideanProdMap (g₁ ∘ f₁) (g₂ ∘ f₂) = euclideanProdMap g₁ g₂ ∘ euclideanProdMap f₁ f₂ := by
  ext x : 1
  simp [euclideanProdMap_def]

/-- Compatibility of `Dynamics.affineShift` with `Dynamics.euclideanProdMap`. -/
theorem affineShift_euclideanProdMap
    (f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (f₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (y₁ : EuclideanSpace ℝ (Fin d₁)) (y₂ : EuclideanSpace ℝ (Fin d₂)) :
    affineShift (euclideanProdMap f₁ f₂) (euclideanProdVec y₁ y₂) =
      euclideanProdMap (affineShift f₁ y₁) (affineShift f₂ y₂) := by
  ext x : 1
  simp [affineShift_apply, euclideanProdMap_def, euclideanProdVec_sub]

/-- Product admissibility: if `(f₁, U₁, y₁)` and `(f₂, U₂, y₂)` are admissible triples on
`EuclideanSpace ℝ (Fin d₁)` and `EuclideanSpace ℝ (Fin d₂)`, then
`(euclideanProdMap f₁ f₂, euclideanProdSet U₁ U₂, euclideanProdVec y₁ y₂)` is an admissible triple
on `EuclideanSpace ℝ (Fin (d₁ + d₂))`. -/
theorem IsAdmissibleTriple.euclideanProdMap
    {f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {U₁ : Set (EuclideanSpace ℝ (Fin d₁))} {y₁ : EuclideanSpace ℝ (Fin d₁)}
    {f₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    {U₂ : Set (EuclideanSpace ℝ (Fin d₂))} {y₂ : EuclideanSpace ℝ (Fin d₂)}
    (h₁ : IsAdmissibleTriple f₁ U₁ y₁) (h₂ : IsAdmissibleTriple f₂ U₂ y₂) :
    IsAdmissibleTriple (Dynamics.euclideanProdMap f₁ f₂) (euclideanProdSet U₁ U₂)
      (euclideanProdVec y₁ y₂) := by
  rw [isAdmissibleTriple_iff]
  refine ⟨isOpen_euclideanProdSet h₁.isOpen h₂.isOpen,
    isBounded_euclideanProdSet h₁.isBounded h₂.isBounded, ?_, ?_⟩
  · rw [closure_euclideanProdSet]
    have hprod : ContinuousOn (Prod.map f₁ f₂) (closure U₁ ×ˢ closure U₂) :=
      h₁.continuousOn.prodMap h₂.continuousOn
    exact (euclideanProdEquiv d₁ d₂).symm.continuous.comp_continuousOn
      (hprod.comp (euclideanProdEquiv d₁ d₂).continuous.continuousOn fun _ hx ↦ hx)
  · rw [frontier_euclideanProdSet]
    rintro ⟨x, hx | hx, hEq⟩
    · have hEq' := congrArg (euclideanProdEquiv d₁ d₂) hEq
      rw [euclideanProdEquiv_euclideanProdMap, euclideanProdEquiv_euclideanProdVec] at hEq'
      exact h₂.notMem_image_frontier ⟨(euclideanProdEquiv d₁ d₂ x).2, hx.2, congrArg Prod.snd hEq'⟩
    · have hEq' := congrArg (euclideanProdEquiv d₁ d₂) hEq
      rw [euclideanProdEquiv_euclideanProdMap, euclideanProdEquiv_euclideanProdVec] at hEq'
      exact h₁.notMem_image_frontier ⟨(euclideanProdEquiv d₁ d₂ x).1, hx.1, congrArg Prod.fst hEq'⟩

/-- Triangular Euclidean skew-product map $(x_1, x_2) \mapsto (f_1(x_1), f_2(x_1, x_2))$ on
`EuclideanSpace ℝ (Fin (d₁ + d₂))` induced across `euclideanProdEquiv d₁ d₂`. -/
noncomputable def euclideanSkewProdMap
    (f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (f₂ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) : EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  let p := euclideanProdEquiv d₁ d₂ x
  euclideanProdVec (f₁ p.1) (f₂ p.1 p.2)

/-- Definitional evaluation of `Dynamics.euclideanSkewProdMap`. -/
theorem euclideanSkewProdMap_def
    (f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (f₂ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    euclideanSkewProdMap f₁ f₂ x =
      euclideanProdVec (f₁ (euclideanProdEquiv d₁ d₂ x).1)
        (f₂ (euclideanProdEquiv d₁ d₂ x).1 (euclideanProdEquiv d₁ d₂ x).2) :=
  rfl

/-- Splitting `euclideanSkewProdMap f₁ f₂ x` via `euclideanProdEquiv d₁ d₂`. -/
@[simp, grind =]
theorem euclideanProdEquiv_euclideanSkewProdMap
    (f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (f₂ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    euclideanProdEquiv d₁ d₂ (euclideanSkewProdMap f₁ f₂ x) =
      (f₁ (euclideanProdEquiv d₁ d₂ x).1,
        f₂ (euclideanProdEquiv d₁ d₂ x).1 (euclideanProdEquiv d₁ d₂ x).2) :=
  euclideanProdEquiv_euclideanProdVec _ _

/-- Evaluating `euclideanSkewProdMap f₁ f₂` on `euclideanProdVec x₁ x₂`. -/
@[simp, grind =]
theorem euclideanSkewProdMap_euclideanProdVec
    (f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (f₂ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    euclideanSkewProdMap f₁ f₂ (euclideanProdVec x₁ x₂) =
      euclideanProdVec (f₁ x₁) (f₂ x₁ x₂) := by
  simp [euclideanSkewProdMap_def]

/-- When the second factor does not depend on the first coordinate, `euclideanSkewProdMap` reduces
to `euclideanProdMap`. -/
@[simp]
theorem euclideanSkewProdMap_const_fst
    (f₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (g₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)) :
    euclideanSkewProdMap f₁ (fun _ ↦ g₂) = euclideanProdMap f₁ g₂ :=
  rfl

end EuclideanProductAndSkewProductMaps

section BlockPermutations

/-- Block-insertion permutation on `Fin (d₁ + d₂)` that inserts the `Fin d₁` block (permuted by
`σ₁`) at position `k : Fin (d₂ + 1)` inside the `Fin d₂` block (permuted by `σ₂`). -/
def insertBlockPerm {d₁ d₂ : ℕ} (k : Fin (d₂ + 1))
    (σ₁ : Equiv.Perm (Fin d₁)) (σ₂ : Equiv.Perm (Fin d₂)) :
    Equiv.Perm (Fin (d₁ + d₂)) where
  toFun r :=
    if h1 : (r : ℕ) < (k : ℕ) then
      Fin.natAdd d₁ (σ₂ ⟨(r : ℕ), lt_of_lt_of_le h1 (Nat.le_of_lt_succ k.isLt)⟩)
    else if h2 : (r : ℕ) < (k : ℕ) + d₁ then
      Fin.castAdd d₂ (σ₁ ⟨(r : ℕ) - (k : ℕ), by omega⟩)
    else
      Fin.natAdd d₁ (σ₂ ⟨(r : ℕ) - d₁, by omega⟩)
  invFun x :=
    match (finSumFinEquiv (m := d₁) (n := d₂)).symm x with
    | Sum.inl i => ⟨(k : ℕ) + (σ₁.symm i : ℕ), by have := (σ₁.symm i).isLt; have := k.isLt; omega⟩
    | Sum.inr j =>
      if (σ₂.symm j : ℕ) < (k : ℕ) then
        ⟨(σ₂.symm j : ℕ), by have := (σ₂.symm j).isLt; omega⟩
      else
        ⟨(σ₂.symm j : ℕ) + d₁, by have := (σ₂.symm j).isLt; omega⟩
  left_inv r := by
    ext; dsimp
    by_cases h1 : (r : ℕ) < (k : ℕ)
    · simp [h1]
    · by_cases h2 : (r : ℕ) < (k : ℕ) + d₁
      · simp only [h1, h2, ↓reduceDIte, finSumFinEquiv_symm_apply_castAdd, Equiv.symm_apply_apply]
        omega
      · have hnot : ¬ ((r : ℕ) - d₁ < (k : ℕ)) := by omega
        simp only [h1, h2, ↓reduceDIte, finSumFinEquiv_symm_apply_natAdd, Equiv.symm_apply_apply,
          hnot, ↓reduceIte]
        omega
  right_inv x := by
    rcases (finSumFinEquiv (m := d₁) (n := d₂)).surjective x with ⟨i | j, rfl⟩
    · have h1 : ¬ ((k : ℕ) + (σ₁.symm i : ℕ) < (k : ℕ)) := by omega
      have h2 : (k : ℕ) + (σ₁.symm i : ℕ) < (k : ℕ) + d₁ := by have := (σ₁.symm i).isLt; omega
      ext; simp [h1, h2]
    · by_cases hj : (σ₂.symm j : ℕ) < (k : ℕ)
      · ext; simp [hj]
      · have h1 : ¬ ((σ₂.symm j : ℕ) + d₁ < (k : ℕ)) := by omega
        have h2 : ¬ ((σ₂.symm j : ℕ) + d₁ < (k : ℕ) + d₁) := by omega
        ext; simp [hj, h1, h2]

/-- Definitional forward evaluation of `Dynamics.insertBlockPerm`. -/
theorem insertBlockPerm_def {d₁ d₂ : ℕ} (k : Fin (d₂ + 1))
    (σ₁ : Equiv.Perm (Fin d₁)) (σ₂ : Equiv.Perm (Fin d₂)) (r : Fin (d₁ + d₂)) :
    insertBlockPerm k σ₁ σ₂ r =
      if h1 : (r : ℕ) < (k : ℕ) then
        Fin.natAdd d₁ (σ₂ ⟨(r : ℕ), lt_of_lt_of_le h1 (Nat.le_of_lt_succ k.isLt)⟩)
      else if h2 : (r : ℕ) < (k : ℕ) + d₁ then
        Fin.castAdd d₂ (σ₁ ⟨(r : ℕ) - (k : ℕ), by omega⟩)
      else
        Fin.natAdd d₁ (σ₂ ⟨(r : ℕ) - d₁, by omega⟩) :=
  rfl

/-- Inverse of `insertBlockPerm k σ₁ σ₂` evaluated on a first-block index `Fin.castAdd d₂ i`. -/
@[simp, grind =]
theorem insertBlockPerm_symm_castAdd {d₁ d₂ : ℕ} (k : Fin (d₂ + 1))
    (σ₁ : Equiv.Perm (Fin d₁)) (σ₂ : Equiv.Perm (Fin d₂)) (i : Fin d₁) :
    ((insertBlockPerm k σ₁ σ₂).symm (Fin.castAdd d₂ i) : ℕ) = (k : ℕ) + (σ₁.symm i : ℕ) := by
  have hinl : (finSumFinEquiv (m := d₁) (n := d₂)).symm (Fin.castAdd d₂ i) = Sum.inl i :=
    finSumFinEquiv.symm_apply_eq.mpr rfl
  dsimp [insertBlockPerm]
  rw [hinl]

/-- Inverse of `insertBlockPerm k σ₁ σ₂` evaluated on a second-block index `Fin.natAdd d₁ j`. -/
@[simp, grind =]
theorem insertBlockPerm_symm_natAdd {d₁ d₂ : ℕ} (k : Fin (d₂ + 1))
    (σ₁ : Equiv.Perm (Fin d₁)) (σ₂ : Equiv.Perm (Fin d₂)) (j : Fin d₂) :
    ((insertBlockPerm k σ₁ σ₂).symm (Fin.natAdd d₁ j) : ℕ) =
      if (σ₂.symm j : ℕ) < (k : ℕ) then (σ₂.symm j : ℕ) else (σ₂.symm j : ℕ) + d₁ := by
  have hinr : (finSumFinEquiv (m := d₁) (n := d₂)).symm (Fin.natAdd d₁ j) = Sum.inr j :=
    finSumFinEquiv.symm_apply_eq.mpr rfl
  dsimp [insertBlockPerm]
  rw [hinr]
  dsimp
  split_ifs <;> rfl

/-- When `0 < d₁`, two block-insertion permutations at strictly ordered insertion indices `k < k'`
cannot be equal. -/
theorem insertBlockPerm_eq_of_lt {d₁ d₂ : ℕ} {k k' : Fin (d₂ + 1)}
    {σ₁ τ₁ : Equiv.Perm (Fin d₁)} {σ₂ τ₂ : Equiv.Perm (Fin d₂)} (hd₁ : 0 < d₁)
    (hlt : (k : ℕ) < (k' : ℕ)) (h : insertBlockPerm k σ₁ σ₂ = insertBlockPerm k' τ₁ τ₂) :
    False := by
  let r : Fin (d₁ + d₂) := ⟨(k : ℕ), by have := k'.isLt; omega⟩
  have hr := congrFun (congrArg DFunLike.coe h) r
  have h1 : ¬ ((r : ℕ) < (k : ℕ)) := by simp [r]
  have h2 : (r : ℕ) < (k : ℕ) + d₁ := by simp [r, hd₁]
  have h3 : (r : ℕ) < (k' : ℕ) := hlt
  dsimp [insertBlockPerm] at hr
  simp only [h1, ↓reduceDIte, h2, h3] at hr
  have hval := congrArg Fin.val hr
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

/-- When `0 < d₁`, the block-insertion map `(k, σ₁, σ₂) ↦ insertBlockPerm k σ₁ σ₂` is injective. -/
theorem insertBlockPerm_injective {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) :
    Function.Injective (fun p : Fin (d₂ + 1) × Equiv.Perm (Fin d₁) × Equiv.Perm (Fin d₂) ↦
      insertBlockPerm p.1 p.2.1 p.2.2) := by
  rintro ⟨k, σ₁, σ₂⟩ ⟨k', τ₁, τ₂⟩ h
  dsimp at h
  have hk : k = k' := by
    rcases lt_trichotomy (k : ℕ) (k' : ℕ) with hlt | heq | hgt
    · exact False.elim (insertBlockPerm_eq_of_lt hd₁ hlt h)
    · exact Fin.ext heq
    · exact False.elim (insertBlockPerm_eq_of_lt hd₁ hgt h.symm)
  subst hk
  have hsymm := congrArg Equiv.symm h
  have hσ₁ : σ₁.symm = τ₁.symm := by
    ext i
    have hi := congrArg Fin.val (congrFun (congrArg DFunLike.coe hsymm) (Fin.castAdd d₂ i))
    rw [insertBlockPerm_symm_castAdd, insertBlockPerm_symm_castAdd] at hi
    exact Nat.add_left_cancel hi
  have hσ₂ : σ₂.symm = τ₂.symm := by
    ext j
    have hj := congrArg Fin.val (congrFun (congrArg DFunLike.coe hsymm) (Fin.natAdd d₁ j))
    rw [insertBlockPerm_symm_natAdd, insertBlockPerm_symm_natAdd] at hj
    by_cases hlt1 : (σ₂.symm j : ℕ) < (k : ℕ) <;> by_cases hlt2 : (τ₂.symm j : ℕ) < (k : ℕ)
    · simp only [hlt1, hlt2, ↓reduceIte] at hj
      exact hj
    · simp only [hlt1, hlt2, ↓reduceIte] at hj
      omega
    · simp only [hlt1, hlt2, ↓reduceIte] at hj
      omega
    · simp only [hlt1, hlt2, ↓reduceIte] at hj
      exact Nat.add_right_cancel hj
  exact Prod.ext rfl (Prod.ext (Equiv.symm_bijective.injective hσ₁)
    (Equiv.symm_bijective.injective hσ₂))

/-- Explicit coordinate formula for the `m`-th power of `(finRotate N).symm` when `m ≤ N`. -/
theorem finRotate_symm_pow_val (N m : ℕ) (hm : m ≤ N) (x : Fin N) :
    ((((finRotate N).symm) ^ m) x : ℕ) = if (x : ℕ) < m then N - m + (x : ℕ) else (x : ℕ) - m := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ N := Nat.le_of_succ_le hm
    have hN_ne : N ≠ 0 := by omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_ne
    rw [pow_succ, Equiv.Perm.mul_apply]
    by_cases hx0 : x = 0
    · subst hx0
      have hrot : (finRotate n.succ).symm 0 = Fin.last n :=
        (finRotate (n + 1)).symm_apply_eq.mpr finRotate_last.symm
      rw [hrot, ih hm' (Fin.last n)]
      have hnot : ¬ (n < m) := by omega
      simp [hnot]
    · have hrot := coe_finRotate_symm_of_ne_zero hx0
      rw [ih hm']
      have hx_pos : 1 ≤ (x : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hx0)
      rw [hrot]
      by_cases hlt : (x : ℕ) - 1 < m
      · have hlt' : (x : ℕ) < m + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte]
        omega
      · have hlt' : ¬ ((x : ℕ) < m + 1) := by omega
        simp only [hlt, hlt', ↓reduceIte]
        omega

/-- Sign of the canonical block-swapping permutation on `Fin (m + n)` exchanging the first `m`
indices with the last `n` indices: `sign = (-1) ^ (m * n)`. -/
theorem sign_blockSwapPerm (m n : ℕ) :
    (Equiv.Perm.sign
      ((finSumFinEquiv (m := m) (n := n)).symm.trans
        ((Equiv.sumComm (Fin m) (Fin n)).trans
          ((finSumFinEquiv (m := n) (n := m)).trans
            (finCongr (Nat.add_comm n m))))) : ℤ) = (-1 : ℤ) ^ (m * n) := by
  set π : Equiv.Perm (Fin (m + n)) :=
    (finSumFinEquiv (m := m) (n := n)).symm.trans
      ((Equiv.sumComm (Fin m) (Fin n)).trans
        ((finSumFinEquiv (m := n) (n := m)).trans
          (finCongr (Nat.add_comm n m))))
  have hπ : π = ((finRotate (m + n)).symm) ^ m := by
    ext x
    rw [finRotate_symm_pow_val (m + n) m (Nat.le_add_right m n) x]
    rcases (finSumFinEquiv (m := m) (n := n)).surjective x with ⟨i | j, rfl⟩
    · simp only [π, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply, Sum.swap_inl,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd,
        i.isLt, ↓reduceIte]
      omega
    · have hnot : ¬ (m + (j : ℕ) < m) := by omega
      simp [π, hnot]
  rw [hπ, map_pow, Units.val_pow_eq_pow_val]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hrot : (Equiv.Perm.sign (finRotate (m + n)).symm : ℤ) = (-1 : ℤ) ^ (m + n - 1) := by
      rw [Equiv.Perm.sign_symm, sign_finRotate]
      simp
    rw [hrot, ← pow_mul]
    have heq : (m + n - 1) * m = m * (m - 1) + m * n := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have h1 : k.succ + n - 1 = k + n := by omega
      have h2 : k.succ - 1 = k := rfl
      rw [h1, h2]
      ring
    rw [heq, pow_add, Even.neg_one_pow (Nat.even_mul_pred_self m), one_mul]

/-- Sign of `insertBlockPerm k σ₁ σ₂`:
`sign (insertBlockPerm k σ₁ σ₂) = (-1) ^ (k * d₁) * sign σ₁ * sign σ₂`. -/
@[simp, grind =]
theorem sign_insertBlockPerm {d₁ d₂ : ℕ} (k : Fin (d₂ + 1))
    (σ₁ : Equiv.Perm (Fin d₁)) (σ₂ : Equiv.Perm (Fin d₂)) :
    (Equiv.Perm.sign (insertBlockPerm k σ₁ σ₂) : ℤ) =
      (-1 : ℤ) ^ ((k : ℕ) * d₁) * (Equiv.Perm.sign σ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ) := by
  let shift : Equiv.Perm (Fin (d₁ + d₂)) := insertBlockPerm k 1 1
  have hshift_apply : ∀ r : Fin (d₁ + d₂),
      shift r =
        if h1 : (r : ℕ) < (k : ℕ) then
          Fin.natAdd d₁ ⟨(r : ℕ), lt_of_lt_of_le h1 (Nat.le_of_lt_succ k.isLt)⟩
        else if h2 : (r : ℕ) < (k : ℕ) + d₁ then
          Fin.castAdd d₂ ⟨(r : ℕ) - (k : ℕ), by omega⟩
        else
          Fin.natAdd d₁ ⟨(r : ℕ) - d₁, by omega⟩ := fun _ ↦ rfl
  have hcomp : insertBlockPerm k σ₁ σ₂ =
      (finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ₁ σ₂)) * shift := by
    ext r
    rw [Equiv.Perm.mul_apply]
    by_cases h1 : (r : ℕ) < (k : ℕ)
    · have hsh : shift r =
          Fin.natAdd d₁ ⟨(r : ℕ), lt_of_lt_of_le h1 (Nat.le_of_lt_succ k.isLt)⟩ := by
        rw [hshift_apply]; simp [h1]
      have hsymm : (finSumFinEquiv (m := d₁) (n := d₂)).symm (shift r) =
          Sum.inr ⟨(r : ℕ), lt_of_lt_of_le h1 (Nat.le_of_lt_succ k.isLt)⟩ := by
        rw [hsh]; exact finSumFinEquiv.symm_apply_eq.mpr rfl
      rw [Equiv.permCongr_apply, hsymm]
      dsimp [insertBlockPerm]; simp [h1]
    · by_cases h2 : (r : ℕ) < (k : ℕ) + d₁
      · have hsh : shift r = Fin.castAdd d₂ ⟨(r : ℕ) - (k : ℕ), by omega⟩ := by
          rw [hshift_apply]; simp [h1, h2]
        have hsymm : (finSumFinEquiv (m := d₁) (n := d₂)).symm (shift r) =
            Sum.inl ⟨(r : ℕ) - (k : ℕ), by omega⟩ := by
          rw [hsh]; exact finSumFinEquiv.symm_apply_eq.mpr rfl
        rw [Equiv.permCongr_apply, hsymm]
        dsimp [insertBlockPerm]; simp [h1, h2]
      · have hsh : shift r = Fin.natAdd d₁ ⟨(r : ℕ) - d₁, by omega⟩ := by
          rw [hshift_apply]; simp [h1, h2]
        have hsymm : (finSumFinEquiv (m := d₁) (n := d₂)).symm (shift r) =
            Sum.inr ⟨(r : ℕ) - d₁, by omega⟩ := by
          rw [hsh]; exact finSumFinEquiv.symm_apply_eq.mpr rfl
        rw [Equiv.permCongr_apply, hsymm]
        dsimp [insertBlockPerm]; simp [h1, h2]
  have hshift_sign : (Equiv.Perm.sign shift : ℤ) = (-1 : ℤ) ^ ((k : ℕ) * d₁) := by
    have hk : (k : ℕ) + d₁ + (d₂ - (k : ℕ)) = d₁ + d₂ := by have := k.isLt; omega
    let swap1 : Equiv.Perm (Fin ((k : ℕ) + d₁)) :=
      (finSumFinEquiv (m := (k : ℕ)) (n := d₁)).symm.trans
        ((Equiv.sumComm (Fin (k : ℕ)) (Fin d₁)).trans
          ((finSumFinEquiv (m := d₁) (n := (k : ℕ))).trans
            (finCongr (Nat.add_comm d₁ (k : ℕ)))))
    let big : Equiv.Perm (Fin ((k : ℕ) + d₁ + (d₂ - (k : ℕ)))) :=
      finSumFinEquiv.permCongr (Equiv.Perm.sumCongr swap1 (1 : Equiv.Perm (Fin (d₂ - (k : ℕ)))))
    have hshift_eq : shift = (finCongr hk).permCongr big := by
      ext r
      rw [Equiv.permCongr_apply]
      have hcast : (finCongr hk).symm r = ⟨(r : ℕ), by omega⟩ := rfl
      rw [hcast]
      by_cases h1 : (r : ℕ) < (k : ℕ)
      · have h12 : (r : ℕ) < (k : ℕ) + d₁ := by omega
        have hsub : (finSumFinEquiv (m := (k : ℕ) + d₁) (n := d₂ - (k : ℕ))).symm ⟨r, by omega⟩ =
            Sum.inl ⟨r, h12⟩ := finSumFinEquiv.symm_apply_eq.mpr rfl
        have hsub2 : (finSumFinEquiv (m := (k : ℕ)) (n := d₁)).symm ⟨r, h12⟩ =
            Sum.inl ⟨r, h1⟩ := finSumFinEquiv.symm_apply_eq.mpr rfl
        have hsh : (shift r : ℕ) = d₁ + (r : ℕ) := by rw [hshift_apply]; simp [h1]
        rw [hsh]
        dsimp [big]; rw [hsub]; dsimp [swap1]; rw [hsub2]; simp
      · by_cases h2 : (r : ℕ) < (k : ℕ) + d₁
        · have hsub : (finSumFinEquiv (m := (k : ℕ) + d₁) (n := d₂ - (k : ℕ))).symm ⟨r, by omega⟩ =
              Sum.inl ⟨r, h2⟩ := finSumFinEquiv.symm_apply_eq.mpr rfl
          have hsub2 : (finSumFinEquiv (m := (k : ℕ)) (n := d₁)).symm ⟨r, h2⟩ =
              Sum.inr ⟨(r : ℕ) - (k : ℕ), by omega⟩ :=
            finSumFinEquiv.symm_apply_eq.mpr
              (Fin.ext (by simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]; omega))
          have hsh : (shift r : ℕ) = (r : ℕ) - (k : ℕ) := by rw [hshift_apply]; simp [h1, h2]
          rw [hsh]
          dsimp [big]; rw [hsub]; dsimp [swap1]; rw [hsub2]; simp
        · have hsub : (finSumFinEquiv (m := (k : ℕ) + d₁) (n := d₂ - (k : ℕ))).symm ⟨r, by omega⟩ =
              Sum.inr ⟨(r : ℕ) - ((k : ℕ) + d₁), by omega⟩ :=
            finSumFinEquiv.symm_apply_eq.mpr
              (Fin.ext (by simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]; omega))
          have hsh : (shift r : ℕ) = d₁ + ((r : ℕ) - d₁) := by rw [hshift_apply]; simp [h1, h2]
          rw [hsh]
          dsimp [big]
          rw [hsub]
          simp only [Sum.map_inr, finSumFinEquiv_apply_right, Fin.val_natAdd, id_eq]
          omega
    rw [hshift_eq, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_permCongr,
      Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one, sign_blockSwapPerm]
  rw [hcomp, Equiv.Perm.sign_mul, Units.val_mul, Equiv.Perm.sign_permCongr,
    Equiv.Perm.sign_sumCongr, Units.val_mul, hshift_sign]
  ring

end BlockPermutations

end Dynamics
