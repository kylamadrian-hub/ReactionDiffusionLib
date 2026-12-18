module

public import TauCeti.LinearAlgebra.Matrix.Idempotent

/-!
# Projective Dual Bases and Idempotent Gram Matrices

Replacing biorthogonal bases by a vector family `vec : ι → P` and an `R`-linear coordinate map
`repr : P →ₗ[R] (ι →₀ R)` satisfying `Finsupp.linearCombination R vec (repr p) = p` yields the
Cartan–Eilenberg dual basis characterization of projectivity over arbitrary (not necessarily
commutative) semirings. Over a finite index type `ι`, the pairwise evaluations
`G i j = coord j (vec i)` form an idempotent Gram matrix `G * G = G` whose right row-multiplication
image `LinearMap.range G.vecMulLinear` recovers `P` up to canonical `R`-linear equivalence, reducing
to `G = 1` precisely when `vec` is left `R`-linearly independent.

## Main declarations

* `Module.ProjectiveDualBasis`, `Module.ProjectiveDualBasis.coord`,
  `Module.ProjectiveDualBasis.retraction`, `Module.ProjectiveDualBasis.idempotent`,
  `Module.ProjectiveDualBasis.gramMatrix`, `Module.ProjectiveDualBasis.ofCoord`,
  `Module.ProjectiveDualBasis.ofFintype`: projective dual bases, coordinate functionals, canonical
  retractions, splitting idempotents, Gram matrices, and finite-support / `Fintype` constructors.
* `Module.ProjectiveDualBasis.map`, `Module.ProjectiveDualBasis.reindex`,
  `Module.ProjectiveDualBasis.prod`, `Module.ProjectiveDualBasis.ofRetract`,
  `Module.ProjectiveDualBasis.ofBasis`, `Module.ProjectiveDualBasis.self`: functorial operations and
  free-module specializations.
* `Module.ProjectiveDualBasis.projective`, `Module.ProjectiveDualBasis.choose`,
  `Module.projective_tfae`, `Module.finite_and_projective_tfae`: Cartan–Eilenberg general and
  finitely generated projectivity characterizations and `iff` bridges.
* `Module.ProjectiveDualBasis.isIdempotentElem_gramMatrix`,
  `Module.ProjectiveDualBasis.gramMatrix_eq_one_iff_linearIndependent`,
  `Module.ProjectiveDualBasis.basisOfGramMatrixEqOne`,
  `Module.ProjectiveDualBasis.ofIdempotentMatrix`,
  `IsIdempotentElem.projective_range_vecMulLinear`, `IsIdempotentElem.finite_range_vecMulLinear`,
  `Module.ProjectiveDualBasis.equivRangeGramMatrix`: idempotent Gram matrix calculus and row-space
  correspondence on `LinearMap.range E.vecMulLinear`.
* `IsIdempotentElem.not_free_span_singleton`,
  `Module.ProjectiveDualBasis.spanOneZeroRatProd`,
  `Module.ProjectiveDualBasis.spanOneZeroRatProd_witness`,
  `Module.ProjectiveDualBasis.isEmpty_projectiveDualBasis_zmod_two`,
  `Module.ProjectiveDualBasis.not_projective_int_zmod_two`: non-free projective and non-projective
  torsion witnesses.
-/

public section

universe u v w

namespace Module

/-! ### 1. Projective dual bases, coordinate functionals, and Gram matrices -/

/-- A projective dual basis of an `R`-module `P` indexed by `ι` consists of a family of vectors
`vec : ι → P` together with an `R`-linear coordinate map `repr : P →ₗ[R] (ι →₀ R)` such that
`Finsupp.linearCombination R vec (repr p) = p` for every `p : P`. -/
@[ext]
structure ProjectiveDualBasis (ι : Type*) (R : Type*) (P : Type*)
    [Semiring R] [AddCommMonoid P] [Module R P] where
  /-- The generating family of vectors `(x_i)_{i ∈ ι}` in `P`. -/
  vec : ι → P
  /-- The `R`-linear coordinate homomorphism `Φ : P →ₗ[R] (ι →₀ R)`. -/
  repr : P →ₗ[R] ι →₀ R
  /-- The reconstruction identity `∑_{i ∈ ι} Φ(p)_i • x_i = p` for every `p : P`. -/
  sum_repr : ∀ p : P, Finsupp.linearCombination R vec (repr p) = p

namespace ProjectiveDualBasis

section Basic

variable {ι R P : Type*} [Semiring R] [AddCommMonoid P] [Module R P] (b : ProjectiveDualBasis ι R P)

/-- Reconstructing `p : P` via `Finsupp.linearCombination R b.vec (b.repr p)`. -/
@[simp, grind =]
theorem linearCombination_repr (p : P) : Finsupp.linearCombination R b.vec (b.repr p) = p :=
  b.sum_repr p

/-- Reconstructing `p : P` via `(b.repr p).sum (fun i r ↦ r • b.vec i)`. -/
@[simp, grind =]
theorem sum_repr_smul (p : P) : (b.repr p).sum (fun i r ↦ r • b.vec i) = p := by
  rw [← Finsupp.linearCombination_apply, b.linearCombination_repr]

/-- Reconstructing `p : P` as a finite sum over `(b.repr p).support`. -/
@[simp, grind =]
theorem finsuppSum_repr_smul (p : P) : ∑ i ∈ (b.repr p).support, b.repr p i • b.vec i = p :=
  b.sum_repr_smul p

/-- For every `p : P`, the finitely supported sum `∑ᶠ i, b.repr p i • b.vec i` reconstructs `p`. -/
theorem finsum_repr_smul (p : P) : ∑ᶠ i, b.repr p i • b.vec i = p := by
  have hsupp : (Function.support fun i ↦ b.repr p i • b.vec i) ⊆ (b.repr p).support := fun i hi ↦
    Finsupp.mem_support_iff.mpr fun h0 ↦ hi (by simp [h0])
  rw [finsum_eq_sum_of_support_subset _ hsupp, b.finsuppSum_repr_smul]

/-- The `i`-th coordinate functional `f_i : P →ₗ[R] R` of a projective dual basis, defined by
`b.coord i p = b.repr p i`. -/
noncomputable def coord (i : ι) : P →ₗ[R] R := Finsupp.lapply i ∘ₗ b.repr

/-- Definitional unfolding of `b.coord i`. -/
theorem coord_def (i : ι) : b.coord i = Finsupp.lapply i ∘ₗ b.repr := by rw [coord]

/-- Pointwise evaluation of `b.coord i` at `p : P` gives `b.repr p i`. -/
@[simp, grind =]
theorem coord_apply (i : ι) (p : P) : b.coord i p = b.repr p i := by rw [coord]; rfl

/-- For every `p : P`, the support of `i ↦ b.coord i p` coincides with the support of `b.repr p`. -/
theorem support_coord_eq_support_repr (p : P) :
    (Function.support fun i ↦ b.coord i p) = (b.repr p).support := by ext i; simp

/-- For every `p : P`, only finitely many coordinate functionals `b.coord i` are nonzero at `p`. -/
theorem finite_support_coord (p : P) : (Function.support fun i ↦ b.coord i p).Finite := by
  rw [b.support_coord_eq_support_repr]; exact (b.repr p).support.finite_toSet

/-- Reconstruction of `p : P` over `(b.repr p).support` via `b.coord`. -/
@[grind =]
theorem sum_coord_smul (p : P) : ∑ i ∈ (b.repr p).support, b.coord i p • b.vec i = p := by
  simpa only [coord_apply] using b.finsuppSum_repr_smul p

/-- For every `p : P`, the finsum `∑ᶠ i, b.coord i p • b.vec i` equals `p`. -/
theorem finsum_coord_smul (p : P) : ∑ᶠ i, b.coord i p • b.vec i = p := by
  simpa only [coord_apply] using b.finsum_repr_smul p

/-- Over a `Fintype` index set `ι`, `∑ i : ι, b.repr p i • b.vec i = p` for every `p : P`. -/
@[simp]
theorem fintype_sum_repr_smul [Fintype ι] (p : P) : ∑ i : ι, b.repr p i • b.vec i = p :=
  (Finsupp.sum_fintype (b.repr p) (fun i r ↦ r • b.vec i)
    (fun i ↦ zero_smul R (b.vec i))).symm.trans (b.sum_repr_smul p)

/-- Over a `Fintype` index set `ι`, `∑ i : ι, b.coord i p • b.vec i = p` for every `p : P`. -/
theorem fintype_sum_coord_smul [Fintype ι] (p : P) : ∑ i : ι, b.coord i p • b.vec i = p := by
  simp

/-- The canonical retraction `π : (ι →₀ R) →ₗ[R] P` sending `Finsupp.single i 1` to `b.vec i`. -/
noncomputable def retraction : (ι →₀ R) →ₗ[R] P := Finsupp.linearCombination R b.vec

/-- Definitional unfolding of `b.retraction`. -/
theorem retraction_def : b.retraction = Finsupp.linearCombination R b.vec := by rw [retraction]

/-- Pointwise evaluation of `b.retraction` as `Finsupp.linearCombination R b.vec`. -/
@[grind =]
theorem retraction_apply (c : ι →₀ R) : b.retraction c = Finsupp.linearCombination R b.vec c := by
  rw [retraction]

/-- Evaluating `b.retraction` on `Finsupp.single i r` yields `r • b.vec i`. -/
@[simp, grind =]
theorem retraction_single (i : ι) (r : R) : b.retraction (Finsupp.single i r) = r • b.vec i := by
  rw [retraction_apply, Finsupp.linearCombination_single]

/-- `b.retraction` is a left inverse to `b.repr`. -/
@[simp, grind =]
theorem retraction_repr (p : P) : b.retraction (b.repr p) = p := by
  rw [retraction_apply, b.linearCombination_repr]

/-- Composition of `b.retraction` with `b.repr` is `LinearMap.id`. -/
@[simp, grind =]
theorem retraction_comp_repr : b.retraction ∘ₗ b.repr = LinearMap.id :=
  LinearMap.ext b.retraction_repr

/-- The coordinate homomorphism `b.repr : P →ₗ[R] (ι →₀ R)` is injective. -/
theorem repr_injective : Function.Injective b.repr :=
  Function.LeftInverse.injective b.retraction_repr

/-- The kernel of `b.repr` is `⊥`. -/
@[simp, grind =]
theorem ker_repr : LinearMap.ker b.repr = ⊥ := by
  ext p
  simp only [LinearMap.mem_ker, Submodule.mem_bot]
  exact ⟨fun hp ↦ b.repr_injective (by simpa using hp), fun hp ↦ by simp [hp]⟩

/-- The canonical retraction `b.retraction : (ι →₀ R) →ₗ[R] P` is surjective. -/
theorem retraction_surjective : Function.Surjective b.retraction :=
  Function.LeftInverse.surjective b.retraction_repr

/-- The range of `b.retraction` is `⊤`. -/
@[simp, grind =]
theorem range_retraction : LinearMap.range b.retraction = ⊤ :=
  LinearMap.range_eq_top.mpr b.retraction_surjective

/-- The vectors `b.vec i` (`i : ι`) span `P` over `R`. -/
@[simp, grind =]
theorem span_range_vec : Submodule.span R (Set.range b.vec) = ⊤ := by
  rw [← Finsupp.range_linearCombination, ← retraction_def, b.range_retraction]

/-- If all coordinate functionals `b.coord i` vanish at `p : P`, then `p = 0`. -/
theorem eq_zero_of_forall_coord_eq_zero {p : P} (h : ∀ i, b.coord i p = 0) : p = 0 :=
  b.repr_injective (Finsupp.ext fun i ↦ by simpa using h i)

/-- Two elements of `P` are equal if their coordinates along `b` agree. -/
theorem ext_coord {p₁ p₂ : P} (h : ∀ i, b.coord i p₁ = b.coord i p₂) : p₁ = p₂ :=
  b.repr_injective (Finsupp.ext fun i ↦ by simpa using h i)

/-- The splitting idempotent `ε = b.repr ∘ₗ b.retraction : Module.End R (ι →₀ R)`. -/
noncomputable def idempotent : Module.End R (ι →₀ R) := b.repr ∘ₗ b.retraction

/-- Definitional unfolding of `b.idempotent`. -/
theorem idempotent_def : b.idempotent = b.repr ∘ₗ b.retraction := by rw [idempotent]

/-- Pointwise evaluation of the splitting idempotent `b.idempotent`. -/
@[grind =]
theorem idempotent_apply (c : ι →₀ R) : b.idempotent c = b.repr (b.retraction c) := by
  rw [idempotent]; rfl

/-- The splitting idempotent `b.idempotent` fixes every vector in the image of `b.repr`. -/
@[simp, grind =]
theorem idempotent_repr (p : P) : b.idempotent (b.repr p) = b.repr p := by
  rw [idempotent_apply, b.retraction_repr]

/-- The splitting endomorphism `b.idempotent` satisfies `ε * ε = ε`. -/
@[simp, grind =]
theorem idempotent_mul_self : b.idempotent * b.idempotent = b.idempotent := by
  change b.idempotent ∘ₗ b.idempotent = b.idempotent
  rw [idempotent_def, LinearMap.comp_assoc, ← LinearMap.comp_assoc b.retraction,
    b.retraction_comp_repr, LinearMap.id_comp]

/-- The splitting endomorphism `b.idempotent : Module.End R (ι →₀ R)` is idempotent. -/
theorem isIdempotentElem_idempotent : IsIdempotentElem b.idempotent := b.idempotent_mul_self

/-- The range of `b.idempotent` coincides with the range of `b.repr`. -/
@[simp, grind =]
theorem range_idempotent : LinearMap.range b.idempotent = LinearMap.range b.repr := by
  rw [idempotent_def, LinearMap.range_comp_of_range_eq_top _ b.range_retraction]

/-- The Gram matrix `G : Matrix ι ι R` of a projective dual basis, with entries
`b.gramMatrix i j = b.coord j (b.vec i)`. -/
noncomputable def gramMatrix : Matrix ι ι R := Matrix.of fun i j ↦ b.coord j (b.vec i)

/-- Definitional unfolding of `b.gramMatrix`. -/
theorem gramMatrix_def : b.gramMatrix = Matrix.of fun i j ↦ b.coord j (b.vec i) := by
  rw [gramMatrix]

/-- The `(i, j)` entry of `b.gramMatrix` is `b.coord j (b.vec i)`. -/
@[simp, grind =]
theorem gramMatrix_apply (i j : ι) : b.gramMatrix i j = b.coord j (b.vec i) := by
  rw [gramMatrix, Matrix.of_apply]

/-- Construct a `ProjectiveDualBasis` from a vector family `vec : ι → P` and coordinate
functionals `coord : ι → (P →ₗ[R] R)` with pointwise finite support satisfying
`∑ᶠ i, coord i p • vec i = p`. -/
noncomputable def ofCoord (vec : ι → P) (coord : ι → (P →ₗ[R] R))
    (hfin : ∀ p : P, (Function.support fun i ↦ coord i p).Finite)
    (hsum : ∀ p : P, ∑ᶠ i, coord i p • vec i = p) : ProjectiveDualBasis ι R P where
  vec := vec
  repr :=
    { toFun := fun p ↦ Finsupp.ofSupportFinite (fun i ↦ coord i p) (hfin p)
      map_add' := fun p q ↦ Finsupp.ext fun i ↦ by
        rw [Finsupp.add_apply, congrFun Finsupp.ofSupportFinite_coe i,
          congrFun Finsupp.ofSupportFinite_coe i, congrFun Finsupp.ofSupportFinite_coe i, map_add]
      map_smul' := fun r p ↦ Finsupp.ext fun i ↦ by
        rw [RingHom.id_apply, Finsupp.smul_apply, congrFun Finsupp.ofSupportFinite_coe i,
          congrFun Finsupp.ofSupportFinite_coe i, map_smul] }
  sum_repr p := by
    change (Finsupp.ofSupportFinite (fun i ↦ coord i p) (hfin p)).sum (fun i r ↦ r • vec i) = p
    rw [Finsupp.sum]
    have hcoe : ∀ i, (Finsupp.ofSupportFinite (fun i ↦ coord i p) (hfin p)) i = coord i p :=
      fun i ↦ congrFun Finsupp.ofSupportFinite_coe i
    have hsub : (Function.support fun i ↦ coord i p • vec i) ⊆
        (Finsupp.ofSupportFinite (fun i ↦ coord i p) (hfin p)).support := fun i hi ↦ by
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hcoe]
      exact fun h0 ↦ hi (by simp [h0])
    have hfin_eq := finsum_eq_sum_of_support_subset (fun i ↦ coord i p • vec i) hsub
    have hsum_eq :
        ∑ i ∈ (Finsupp.ofSupportFinite (fun i ↦ coord i p) (hfin p)).support,
            (Finsupp.ofSupportFinite (fun i ↦ coord i p) (hfin p)) i • vec i =
          ∑ i ∈ (Finsupp.ofSupportFinite (fun i ↦ coord i p) (hfin p)).support,
            coord i p • vec i := Finset.sum_congr rfl fun i _ ↦ by rw [hcoe]
    rw [hsum_eq, ← hfin_eq, hsum p]

/-- The vector family of `ofCoord vec coord hfin hsum` is `vec`. -/
@[simp, grind =]
theorem ofCoord_vec (vec : ι → P) (coord : ι → (P →ₗ[R] R))
    (hfin : ∀ p : P, (Function.support fun i ↦ coord i p).Finite)
    (hsum : ∀ p : P, ∑ᶠ i, coord i p • vec i = p) : (ofCoord vec coord hfin hsum).vec = vec := by
  rw [ofCoord]

/-- Evaluating the representation of `ofCoord vec coord hfin hsum` at `(p, i)` gives `coord i p`. -/
@[simp, grind =]
theorem ofCoord_repr_apply (vec : ι → P) (coord : ι → (P →ₗ[R] R))
    (hfin : ∀ p : P, (Function.support fun i ↦ coord i p).Finite)
    (hsum : ∀ p : P, ∑ᶠ i, coord i p • vec i = p) (p : P) (i : ι) :
    (ofCoord vec coord hfin hsum).repr p i = coord i p := by
  rw [ofCoord]; exact congrFun Finsupp.ofSupportFinite_coe i

/-- The `i`-th coordinate functional of `ofCoord vec coord hfin hsum` is `coord i`. -/
@[simp, grind =]
theorem ofCoord_coord (vec : ι → P) (coord : ι → (P →ₗ[R] R))
    (hfin : ∀ p : P, (Function.support fun i ↦ coord i p).Finite)
    (hsum : ∀ p : P, ∑ᶠ i, coord i p • vec i = p) (i : ι) :
    (ofCoord vec coord hfin hsum).coord i = coord i := by ext p; simp

/-- Construct a `ProjectiveDualBasis` over a `Fintype` index set `ι` from vectors `vec : ι → P` and
functionals `coord : ι → (P →ₗ[R] R)` satisfying `∑ i, coord i p • vec i = p`. -/
noncomputable def ofFintype [Fintype ι] (vec : ι → P) (coord : ι → (P →ₗ[R] R))
    (hsum : ∀ p : P, ∑ i, coord i p • vec i = p) : ProjectiveDualBasis ι R P where
  vec := vec
  repr := (Finsupp.linearEquivFunOnFinite R R ι).symm.toLinearMap ∘ₗ LinearMap.pi coord
  sum_repr p := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun i ↦ zero_smul R (vec i))]
    have hcoe : ∀ i,
        ((Finsupp.linearEquivFunOnFinite R R ι).symm (LinearMap.pi coord p)) i = coord i p :=
      fun _ ↦ rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcoe]
    exact hsum p

/-- Definitional unfolding of `ofFintype vec coord hsum`. -/
theorem ofFintype_def [Fintype ι] (vec : ι → P) (coord : ι → (P →ₗ[R] R))
    (hsum : ∀ p : P, ∑ i, coord i p • vec i = p) :
    (ofFintype vec coord hsum).vec = vec ∧
      (ofFintype vec coord hsum).repr =
        (Finsupp.linearEquivFunOnFinite R R ι).symm.toLinearMap ∘ₗ LinearMap.pi coord := by
  rw [ofFintype]; exact ⟨rfl, rfl⟩

/-- The vector family of `ofFintype vec coord hsum` is `vec`. -/
@[simp, grind =]
theorem ofFintype_vec [Fintype ι] (vec : ι → P) (coord : ι → (P →ₗ[R] R))
    (hsum : ∀ p : P, ∑ i, coord i p • vec i = p) : (ofFintype vec coord hsum).vec = vec := by
  rw [ofFintype]

/-- Evaluating the representation of `ofFintype vec coord hsum` at `(p, i)` gives `coord i p`. -/
@[simp, grind =]
theorem ofFintype_repr_apply [Fintype ι] (vec : ι → P) (coord : ι → (P →ₗ[R] R))
    (hsum : ∀ p : P, ∑ i, coord i p • vec i = p) (p : P) (i : ι) :
    (ofFintype vec coord hsum).repr p i = coord i p := by rw [ofFintype]; rfl

/-- The `i`-th coordinate functional of `ofFintype vec coord hsum` is `coord i`. -/
@[simp, grind =]
theorem ofFintype_coord [Fintype ι] (vec : ι → P) (coord : ι → (P →ₗ[R] R))
    (hsum : ∀ p : P, ∑ i, coord i p • vec i = p) (i : ι) :
    (ofFintype vec coord hsum).coord i = coord i := by ext p; simp

/-- Entries of the Gram matrix of `ofFintype vec coord hsum`. -/
@[grind =]
theorem ofFintype_gramMatrix_apply [Fintype ι] (vec : ι → P) (coord : ι → (P →ₗ[R] R))
    (hsum : ∀ p : P, ∑ i, coord i p • vec i = p) (i j : ι) :
    (ofFintype vec coord hsum).gramMatrix i j = coord j (vec i) := by simp

end Basic

/-! ### 2. Operations on projective dual bases -/

section Operations

variable {ι κ μ R P Q M : Type*} [Semiring R] [AddCommMonoid P] [Module R P]
  [AddCommMonoid Q] [Module R Q] [AddCommMonoid M] [Module R M]

/-- Transport a projective dual basis of `P` across an `R`-linear equivalence `e : P ≃ₗ[R] Q`. -/
noncomputable def map (b : ProjectiveDualBasis ι R P) (e : P ≃ₗ[R] Q) :
    ProjectiveDualBasis ι R Q where
  vec := e ∘ b.vec
  repr := b.repr ∘ₗ e.symm.toLinearMap
  sum_repr q := by
    have hcomp : (e : P → Q) ∘ b.vec = (e.toLinearMap : P → Q) ∘ b.vec := rfl
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcomp,
      ← Finsupp.apply_linearCombination R e.toLinearMap, LinearEquiv.coe_toLinearMap,
      b.linearCombination_repr, e.apply_symm_apply]

/-- Definitional unfolding of `b.map e`. -/
theorem map_def (b : ProjectiveDualBasis ι R P) (e : P ≃ₗ[R] Q) :
    (b.map e).vec = e ∘ b.vec ∧ (b.map e).repr = b.repr ∘ₗ e.symm.toLinearMap := by
  rw [map]; exact ⟨rfl, rfl⟩

/-- The `i`-th vector of `b.map e` is `e (b.vec i)`. -/
@[simp, grind =]
theorem map_vec (b : ProjectiveDualBasis ι R P) (e : P ≃ₗ[R] Q) (i : ι) :
    (b.map e).vec i = e (b.vec i) := by rw [map]; rfl

/-- The coordinate representation of `q` in `b.map e` is `b.repr (e.symm q)`. -/
@[simp, grind =]
theorem map_repr (b : ProjectiveDualBasis ι R P) (e : P ≃ₗ[R] Q) (q : Q) :
    (b.map e).repr q = b.repr (e.symm q) := by rw [map]; rfl

/-- The `i`-th coordinate functional of `b.map e` is `b.coord i ∘ₗ e.symm.toLinearMap`. -/
@[simp, grind =]
theorem map_coord (b : ProjectiveDualBasis ι R P) (e : P ≃ₗ[R] Q) (i : ι) :
    (b.map e).coord i = b.coord i ∘ₗ e.symm.toLinearMap := by ext q; simp

/-- Transporting a projective dual basis along an isomorphism leaves its Gram matrix unchanged. -/
@[simp, grind =]
theorem map_gramMatrix (b : ProjectiveDualBasis ι R P) (e : P ≃ₗ[R] Q) :
    (b.map e).gramMatrix = b.gramMatrix := by ext i j; simp

/-- Transporting a projective dual basis along `LinearEquiv.refl R P` leaves it unchanged. -/
@[simp, grind =]
theorem map_refl (b : ProjectiveDualBasis ι R P) : b.map (LinearEquiv.refl R P) = b := by
  ext <;> simp

/-- Transporting a projective dual basis is functorial with respect to `LinearEquiv.trans`. -/
@[simp, grind =]
theorem map_trans (b : ProjectiveDualBasis ι R P) (e₁ : P ≃ₗ[R] Q) (e₂ : Q ≃ₗ[R] M) :
    (b.map e₁).map e₂ = b.map (e₁.trans e₂) := by ext <;> simp

/-- Reindex a projective dual basis of `P` along a bijection `σ : ι ≃ κ`. -/
noncomputable def reindex (b : ProjectiveDualBasis ι R P) (σ : ι ≃ κ) :
    ProjectiveDualBasis κ R P where
  vec := b.vec ∘ σ.symm
  repr := (Finsupp.domLCongr σ).toLinearMap ∘ₗ b.repr
  sum_repr p := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.domLCongr_apply,
      Finsupp.domCongr_apply, Finsupp.linearCombination_equivMapDomain]
    have hcomp : (b.vec ∘ σ.symm) ∘ σ = b.vec := funext fun i ↦ by simp
    rw [hcomp, b.linearCombination_repr]

/-- Definitional unfolding of `b.reindex σ`. -/
theorem reindex_def (b : ProjectiveDualBasis ι R P) (σ : ι ≃ κ) :
    (b.reindex σ).vec = b.vec ∘ σ.symm ∧
      (b.reindex σ).repr = (Finsupp.domLCongr σ).toLinearMap ∘ₗ b.repr := by
  rw [reindex]; exact ⟨rfl, rfl⟩

/-- The `k`-th vector of `b.reindex σ` is `b.vec (σ.symm k)`. -/
@[simp, grind =]
theorem reindex_vec (b : ProjectiveDualBasis ι R P) (σ : ι ≃ κ) (k : κ) :
    (b.reindex σ).vec k = b.vec (σ.symm k) := by rw [reindex]; rfl

/-- The `k`-th coordinate of `p` in `b.reindex σ` is `b.repr p (σ.symm k)`. -/
@[simp, grind =]
theorem reindex_repr_apply (b : ProjectiveDualBasis ι R P) (σ : ι ≃ κ) (p : P) (k : κ) :
    (b.reindex σ).repr p k = b.repr p (σ.symm k) := by rw [reindex]; simp

/-- The `k`-th coordinate functional of `b.reindex σ` is `b.coord (σ.symm k)`. -/
@[simp, grind =]
theorem reindex_coord (b : ProjectiveDualBasis ι R P) (σ : ι ≃ κ) (k : κ) :
    (b.reindex σ).coord k = b.coord (σ.symm k) := by ext p; simp

/-- Reindexing a projective dual basis conjugates its Gram matrix by `σ.symm`. -/
@[simp, grind =]
theorem reindex_gramMatrix (b : ProjectiveDualBasis ι R P) (σ : ι ≃ κ) :
    (b.reindex σ).gramMatrix = b.gramMatrix.submatrix σ.symm σ.symm := by ext i j; simp

/-- Reindexing a projective dual basis along `Equiv.refl ι` leaves it unchanged. -/
@[simp, grind =]
theorem reindex_refl (b : ProjectiveDualBasis ι R P) : b.reindex (Equiv.refl ι) = b := by
  ext <;> simp

/-- Reindexing a projective dual basis is functorial with respect to `Equiv.trans`. -/
@[simp, grind =]
theorem reindex_trans (b : ProjectiveDualBasis ι R P) (σ₁ : ι ≃ κ) (σ₂ : κ ≃ μ) :
    (b.reindex σ₁).reindex σ₂ = b.reindex (σ₁.trans σ₂) := by ext <;> simp

/-- Direct product of projective dual bases `bP` of `P` indexed by `ι` and `bQ` of `Q` indexed by
`κ`, forming a projective dual basis of `P × Q` indexed by `ι ⊕ κ`. -/
noncomputable def prod (bP : ProjectiveDualBasis ι R P) (bQ : ProjectiveDualBasis κ R Q) :
    ProjectiveDualBasis (ι ⊕ κ) R (P × Q) where
  vec := Sum.elim (fun i ↦ (bP.vec i, 0)) (fun j ↦ (0, bQ.vec j))
  repr := (Finsupp.sumFinsuppLEquivProdFinsupp R).symm.toLinearMap ∘ₗ bP.repr.prodMap bQ.repr
  sum_repr pq := by
    rcases pq with ⟨p, q⟩
    have hsymm : (Finsupp.sumFinsuppLEquivProdFinsupp R).symm (bP.repr p, bQ.repr q) =
        Finsupp.mapDomain Sum.inl (bP.repr p) + Finsupp.mapDomain Sum.inr (bQ.repr q) :=
      Finsupp.sumElim_eq_add (bP.repr p) (bQ.repr q)
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.prodMap_apply, hsymm,
      map_add, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain]
    have hl : (Sum.elim (fun i ↦ (bP.vec i, (0 : Q))) (fun j ↦ ((0 : P), bQ.vec j))) ∘ Sum.inl =
        LinearMap.inl R P Q ∘ bP.vec := rfl
    have hr : (Sum.elim (fun i ↦ (bP.vec i, (0 : Q))) (fun j ↦ ((0 : P), bQ.vec j))) ∘ Sum.inr =
        LinearMap.inr R P Q ∘ bQ.vec := rfl
    rw [hl, hr, ← Finsupp.apply_linearCombination, ← Finsupp.apply_linearCombination,
      bP.linearCombination_repr, bQ.linearCombination_repr]
    ext <;> simp

/-- Definitional unfolding of `bP.prod bQ`. -/
theorem prod_def (bP : ProjectiveDualBasis ι R P) (bQ : ProjectiveDualBasis κ R Q) :
    (bP.prod bQ).vec = Sum.elim (fun i ↦ (bP.vec i, 0)) (fun j ↦ (0, bQ.vec j)) ∧
      (bP.prod bQ).repr =
        (Finsupp.sumFinsuppLEquivProdFinsupp R).symm.toLinearMap ∘ₗ bP.repr.prodMap bQ.repr := by
  rw [prod]; exact ⟨rfl, rfl⟩

/-- The `Sum.inl i`-th vector of `bP.prod bQ` is `(bP.vec i, 0)`. -/
@[simp, grind =]
theorem prod_vec_inl (bP : ProjectiveDualBasis ι R P) (bQ : ProjectiveDualBasis κ R Q) (i : ι) :
    (bP.prod bQ).vec (Sum.inl i) = (bP.vec i, 0) := by rw [prod]; rfl

/-- The `Sum.inr j`-th vector of `bP.prod bQ` is `(0, bQ.vec j)`. -/
@[simp, grind =]
theorem prod_vec_inr (bP : ProjectiveDualBasis ι R P) (bQ : ProjectiveDualBasis κ R Q) (j : κ) :
    (bP.prod bQ).vec (Sum.inr j) = (0, bQ.vec j) := by rw [prod]; rfl

/-- The `Sum.inl i`-th coordinate of `(p, q)` in `bP.prod bQ` is `bP.repr p i`. -/
@[simp, grind =]
theorem prod_repr_inl (bP : ProjectiveDualBasis ι R P) (bQ : ProjectiveDualBasis κ R Q)
    (pq : P × Q) (i : ι) : (bP.prod bQ).repr pq (Sum.inl i) = bP.repr pq.1 i := by rw [prod]; rfl

/-- The `Sum.inr j`-th coordinate of `(p, q)` in `bP.prod bQ` is `bQ.repr q j`. -/
@[simp, grind =]
theorem prod_repr_inr (bP : ProjectiveDualBasis ι R P) (bQ : ProjectiveDualBasis κ R Q)
    (pq : P × Q) (j : κ) : (bP.prod bQ).repr pq (Sum.inr j) = bQ.repr pq.2 j := by rw [prod]; rfl

/-- The `Sum.inl i`-th coordinate functional of `bP.prod bQ` factors through `LinearMap.fst`. -/
@[simp, grind =]
theorem prod_coord_inl (bP : ProjectiveDualBasis ι R P) (bQ : ProjectiveDualBasis κ R Q)
    (i : ι) : (bP.prod bQ).coord (Sum.inl i) = bP.coord i ∘ₗ LinearMap.fst R P Q :=
  LinearMap.ext fun pq ↦ by simp

/-- The `Sum.inr j`-th coordinate functional of `bP.prod bQ` factors through `LinearMap.snd`. -/
@[simp, grind =]
theorem prod_coord_inr (bP : ProjectiveDualBasis ι R P) (bQ : ProjectiveDualBasis κ R Q)
    (j : κ) : (bP.prod bQ).coord (Sum.inr j) = bQ.coord j ∘ₗ LinearMap.snd R P Q :=
  LinearMap.ext fun pq ↦ by simp

/-- The Gram matrix of `bP.prod bQ` is the block-diagonal matrix
`Matrix.fromBlocks bP.gramMatrix 0 0 bQ.gramMatrix`. -/
@[simp, grind =]
theorem prod_gramMatrix (bP : ProjectiveDualBasis ι R P) (bQ : ProjectiveDualBasis κ R Q) :
    (bP.prod bQ).gramMatrix = Matrix.fromBlocks bP.gramMatrix 0 0 bQ.gramMatrix := by
  ext (i | i) (j | j) <;> simp

/-- Pull back a projective dual basis of `P` along a split injection `i : M →ₗ[R] P` and retraction
`r : P →ₗ[R] M` satisfying `r ∘ₗ i = LinearMap.id`. -/
noncomputable def ofRetract (b : ProjectiveDualBasis ι R P) (i : M →ₗ[R] P) (r : P →ₗ[R] M)
    (hri : r ∘ₗ i = LinearMap.id) : ProjectiveDualBasis ι R M where
  vec := r ∘ b.vec
  repr := b.repr ∘ₗ i
  sum_repr m := by
    rw [LinearMap.comp_apply, ← Finsupp.apply_linearCombination, b.linearCombination_repr,
      ← LinearMap.comp_apply, hri, LinearMap.id_apply]

/-- Definitional unfolding of `b.ofRetract i r hri`. -/
theorem ofRetract_def (b : ProjectiveDualBasis ι R P) (i : M →ₗ[R] P) (r : P →ₗ[R] M)
    (hri : r ∘ₗ i = LinearMap.id) :
    (b.ofRetract i r hri).vec = r ∘ b.vec ∧ (b.ofRetract i r hri).repr = b.repr ∘ₗ i := by
  rw [ofRetract]; exact ⟨rfl, rfl⟩

/-- The `k`-th vector of `b.ofRetract i r hri` is `r (b.vec k)`. -/
@[simp, grind =]
theorem ofRetract_vec (b : ProjectiveDualBasis ι R P) (i : M →ₗ[R] P) (r : P →ₗ[R] M)
    (hri : r ∘ₗ i = LinearMap.id) (k : ι) : (b.ofRetract i r hri).vec k = r (b.vec k) := by
  rw [ofRetract]; rfl

/-- The coordinate representation of `m` in `b.ofRetract i r hri` is `b.repr (i m)`. -/
@[simp, grind =]
theorem ofRetract_repr (b : ProjectiveDualBasis ι R P) (i : M →ₗ[R] P) (r : P →ₗ[R] M)
    (hri : r ∘ₗ i = LinearMap.id) (m : M) : (b.ofRetract i r hri).repr m = b.repr (i m) := by
  rw [ofRetract]; rfl

/-- The `k`-th coordinate functional of `b.ofRetract i r hri` is `b.coord k ∘ₗ i`. -/
@[simp, grind =]
theorem ofRetract_coord (b : ProjectiveDualBasis ι R P) (i : M →ₗ[R] P) (r : P →ₗ[R] M)
    (hri : r ∘ₗ i = LinearMap.id) (k : ι) :
    (b.ofRetract i r hri).coord k = b.coord k ∘ₗ i := by ext m; simp

/-- Every `R`-basis `b : Module.Basis ι R P` of a free left `R`-module determines a canonical
projective dual basis `(b, b.repr)`. -/
noncomputable def ofBasis (b : Module.Basis ι R P) : ProjectiveDualBasis ι R P where
  vec := b
  repr := b.repr.toLinearMap
  sum_repr := b.linearCombination_repr

/-- Definitional unfolding of `ofBasis b`. -/
theorem ofBasis_def (b : Module.Basis ι R P) :
    ofBasis b = { vec := b, repr := b.repr.toLinearMap, sum_repr := b.linearCombination_repr } := by
  rw [ofBasis]

/-- The vector family of `ofBasis b` is `b`. -/
@[simp, grind =]
theorem ofBasis_vec (b : Module.Basis ι R P) : (ofBasis b).vec = b := by rw [ofBasis]

/-- The coordinate map of `ofBasis b` is `b.repr.toLinearMap`. -/
@[simp, grind =]
theorem ofBasis_repr (b : Module.Basis ι R P) : (ofBasis b).repr = b.repr.toLinearMap := by
  rw [ofBasis]

/-- The `i`-th coordinate functional of `ofBasis b` is `b.coord i`. -/
@[simp, grind =]
theorem ofBasis_coord (b : Module.Basis ι R P) (i : ι) : (ofBasis b).coord i = b.coord i := by
  ext p; simp

/-- The canonical retraction of `ofBasis b` is `b.repr.symm.toLinearMap`. -/
@[simp, grind =]
theorem ofBasis_retraction (b : Module.Basis ι R P) :
    (ofBasis b).retraction = b.repr.symm.toLinearMap := by ext i; simp [retraction_def]

/-- The splitting idempotent of `ofBasis b` is `LinearMap.id`. -/
@[simp, grind =]
theorem ofBasis_idempotent (b : Module.Basis ι R P) : (ofBasis b).idempotent = LinearMap.id := by
  ext i; simp [idempotent_def]

/-- The Gram matrix of `ofBasis b` is the identity matrix `1`. -/
@[simp, grind =]
theorem ofBasis_gramMatrix [DecidableEq ι] (b : Module.Basis ι R P) :
    (ofBasis b).gramMatrix = 1 := by ext i j; simp [Matrix.one_apply, Finsupp.single_apply]

end Operations

section Self

variable (R : Type*) [Semiring R]

/-- The canonical `PUnit`-indexed projective dual basis of `R` over itself. -/
noncomputable def self : ProjectiveDualBasis PUnit R R := ofBasis (Module.Basis.singleton PUnit R)

/-- Definitional unfolding of `ProjectiveDualBasis.self R`. -/
theorem self_def : self R = ofBasis (Module.Basis.singleton PUnit R) := by rw [self]

/-- The sole vector of `ProjectiveDualBasis.self R` is `1`. -/
@[simp, grind =]
theorem self_vec (u : PUnit) : (self R).vec u = 1 := by
  rw [self_def, ofBasis_vec, Module.Basis.singleton_apply]

/-- The sole coordinate of `r : R` in `ProjectiveDualBasis.self R` is `r`. -/
@[simp, grind =]
theorem self_repr_apply (r : R) (u : PUnit) : (self R).repr r u = r := by
  rw [← coord_apply, self_def, ofBasis_coord, Module.Basis.coord_apply]
  simp

/-- The sole coordinate functional of `ProjectiveDualBasis.self R` is `LinearMap.id`. -/
@[simp, grind =]
theorem self_coord (u : PUnit) : (self R).coord u = LinearMap.id := LinearMap.ext fun r ↦ by simp

/-- The Gram matrix of `ProjectiveDualBasis.self R` is the identity matrix `1`. -/
@[simp, grind =]
theorem self_gramMatrix : (self R).gramMatrix = 1 := by rw [self_def, ofBasis_gramMatrix]

end Self

/-! ### 3. Cartan–Eilenberg dual basis characterizations -/

section Characterization

variable {ι : Type*} {R : Type u} {P : Type v} [Semiring R] [AddCommMonoid P] [Module R P]

/-- Any module admitting a projective dual basis is projective. -/
theorem projective (b : ProjectiveDualBasis ι R P) : Module.Projective R P :=
  Module.Projective.of_split b.repr b.retraction b.retraction_comp_repr

/-- Any module admitting a finitely indexed projective dual basis is finitely generated. -/
theorem finite [Finite ι] (b : ProjectiveDualBasis ι R P) : Module.Finite R P :=
  Module.Finite.of_surjective b.retraction b.retraction_surjective

variable (R P) in
/-- Every projective `R`-module `P` carries a canonical projective dual basis indexed by `P` itself
with `vec = id`. -/
noncomputable def choose [Module.Projective R P] : ProjectiveDualBasis P R P where
  vec := id
  repr := (Module.projective_def.mp ‹Module.Projective R P›).choose
  sum_repr := (Module.projective_def.mp ‹Module.Projective R P›).choose_spec

variable (R P) in
/-- The `p`-th vector of `ProjectiveDualBasis.choose R P` is `p`. -/
@[simp, grind =]
theorem choose_vec [Module.Projective R P] (p : P) : (choose R P).vec p = p := by rw [choose]; rfl

end Characterization

end ProjectiveDualBasis

section CartanEilenberg

variable {R : Type u} {P : Type v} [Semiring R] [AddCommMonoid P] [Module R P]

/-- A left `R`-module `P` is projective if and only if it admits a projective dual basis indexed by
`P`. -/
theorem projective_iff_nonempty_projectiveDualBasis_self :
    Module.Projective R P ↔ Nonempty (ProjectiveDualBasis P R P) :=
  ⟨fun _ ↦ ⟨ProjectiveDualBasis.choose R P⟩, fun ⟨b⟩ ↦ b.projective⟩

/-- A left `R`-module `P` is projective if and only if there exist an index type `ι` and a
projective dual basis of `P` indexed by `ι`. -/
theorem projective_iff_exists_nonempty_projectiveDualBasis :
    Module.Projective R P ↔ ∃ (ι : Type v), Nonempty (ProjectiveDualBasis ι R P) :=
  ⟨fun _ ↦ ⟨P, ⟨ProjectiveDualBasis.choose R P⟩⟩, fun ⟨_, ⟨b⟩⟩ ↦ b.projective⟩

/-- **Cartan–Eilenberg coordinate characterization of projectivity**: a left `R`-module `P` is
projective if and only if there exist families `x : P → P` and `f : P → (P →ₗ[R] R)` with pointwise
finite support such that `∑ᶠ q, f q p • x q = p` for every `p : P`. -/
theorem projective_iff_exists_coord_self : Module.Projective R P ↔
    ∃ (x : P → P) (f : P → (P →ₗ[R] R)),
      (∀ p : P, {q : P | f q p ≠ 0}.Finite) ∧ ∀ p : P, ∑ᶠ q, f q p • x q = p := by
  rw [projective_iff_nonempty_projectiveDualBasis_self]
  exact ⟨fun ⟨b⟩ ↦ ⟨b.vec, b.coord, b.finite_support_coord, b.finsum_coord_smul⟩,
    fun ⟨x, f, hfin, hsum⟩ ↦ ⟨ProjectiveDualBasis.ofCoord x f hfin hsum⟩⟩

variable (R P) in
/-- **Cartan–Eilenberg Dual Basis Characterization (Part 1, General Projectivity)**: the following
are equivalent for a left `R`-module `P`:
1. `Module.Projective R P`;
2. `Nonempty (ProjectiveDualBasis P R P)`;
3. `∃ (ι : Type v), Nonempty (ProjectiveDualBasis ι R P)`;
4. `∃ (x : P → P) (f : P → (P →ₗ[R] R)), (∀ p : P, {q : P | f q p ≠ 0}.Finite) ∧
     ∀ p : P, ∑ᶠ q, f q p • x q = p`. -/
theorem projective_tfae :
    List.TFAE [Module.Projective R P, Nonempty (ProjectiveDualBasis P R P),
      ∃ (ι : Type v), Nonempty (ProjectiveDualBasis ι R P),
      ∃ (x : P → P) (f : P → (P →ₗ[R] R)),
        (∀ p : P, {q : P | f q p ≠ 0}.Finite) ∧ ∀ p : P, ∑ᶠ q, f q p • x q = p] := by
  tfae_have 1 ↔ 2 := projective_iff_nonempty_projectiveDualBasis_self
  tfae_have 1 ↔ 3 := projective_iff_exists_nonempty_projectiveDualBasis
  tfae_have 1 ↔ 4 := projective_iff_exists_coord_self
  tfae_finish

/-- A left `R`-module `P` is finitely generated and projective if and only if it admits a
projective dual basis indexed by `Fin n` for some `n : ℕ`. -/
theorem finite_and_projective_iff_exists_projectiveDualBasis_fin :
    Module.Finite R P ∧ Module.Projective R P ↔
      ∃ n : ℕ, Nonempty (ProjectiveDualBasis (Fin n) R P) := by
  refine ⟨fun ⟨hfin, hproj⟩ ↦ ?_, fun ⟨n, ⟨b⟩⟩ ↦ ⟨b.finite, b.projective⟩⟩
  obtain ⟨n, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  exact ⟨n, ⟨(ProjectiveDualBasis.ofBasis (Pi.basisFun R (Fin n))).ofRetract g f hfg⟩⟩

/-- A left `R`-module `P` is finitely generated and projective if and only if there exist `n : ℕ`,
vectors `x : Fin n → P`, and coordinate functionals `f : Fin n → (P →ₗ[R] R)` such that
`∑ k : Fin n, f k p • x k = p` for every `p : P`. -/
theorem finite_and_projective_iff_exists_coord_fin : Module.Finite R P ∧ Module.Projective R P ↔
    ∃ (n : ℕ) (x : Fin n → P) (f : Fin n → (P →ₗ[R] R)),
      ∀ p : P, ∑ k : Fin n, f k p • x k = p := by
  rw [finite_and_projective_iff_exists_projectiveDualBasis_fin]
  exact ⟨fun ⟨n, ⟨b⟩⟩ ↦ ⟨n, b.vec, b.coord, b.fintype_sum_coord_smul⟩,
    fun ⟨n, x, f, hsum⟩ ↦ ⟨n, ⟨ProjectiveDualBasis.ofFintype x f hsum⟩⟩⟩

variable (R P) in
/-- **Cartan–Eilenberg Dual Basis Characterization (Part 2, Finite Projectivity)**: the following
are equivalent for a left `R`-module `P`:
1. `Module.Finite R P ∧ Module.Projective R P`;
2. `∃ n : ℕ, Nonempty (ProjectiveDualBasis (Fin n) R P)`;
3. `∃ (n : ℕ) (x : Fin n → P) (f : Fin n → (P →ₗ[R] R)), ∀ p : P, ∑ k : Fin n, f k p • x k = p`. -/
theorem finite_and_projective_tfae :
    List.TFAE [Module.Finite R P ∧ Module.Projective R P,
      ∃ n : ℕ, Nonempty (ProjectiveDualBasis (Fin n) R P),
      ∃ (n : ℕ) (x : Fin n → P) (f : Fin n → (P →ₗ[R] R)),
        ∀ p : P, ∑ k : Fin n, f k p • x k = p] := by
  tfae_have 1 ↔ 2 := finite_and_projective_iff_exists_projectiveDualBasis_fin
  tfae_have 1 ↔ 3 := finite_and_projective_iff_exists_coord_fin
  tfae_finish

end CartanEilenberg

namespace ProjectiveDualBasis

/-! ### 4. Idempotent Gram matrices and row-space summands -/

section GramMatrix

variable {ι R P : Type*} [Semiring R] [AddCommMonoid P] [Module R P]

/-- For a projective dual basis `b` over a `Fintype` index set `ι`, applying `b.coord j` to a
linear combination `∑ i, r i • b.vec i` computes the `j`-th entry of the row-matrix product
`r ᵥ* b.gramMatrix`. -/
theorem coord_sum_smul [Fintype ι] (b : ProjectiveDualBasis ι R P) (r : ι → R) (j : ι) :
    b.coord j (∑ i, r i • b.vec i) = Matrix.vecMul r b.gramMatrix j := by
  rw [map_sum]; simp [Matrix.vecMul, dotProduct]

/-- Over a `Fintype` index set `ι`, the Gram matrix `b.gramMatrix` satisfies `G * G = G`. -/
@[simp, grind =]
theorem gramMatrix_mul_self [Fintype ι] (b : ProjectiveDualBasis ι R P) :
    b.gramMatrix * b.gramMatrix = b.gramMatrix := by
  ext i j
  rw [Matrix.mul_apply]
  have h := b.coord_sum_smul (fun k ↦ b.coord k (b.vec i)) j
  rw [b.fintype_sum_coord_smul (b.vec i)] at h
  exact h.symm

/-- Over a `Fintype` index set `ι`, the Gram matrix `b.gramMatrix` is idempotent. -/
theorem isIdempotentElem_gramMatrix [Fintype ι] (b : ProjectiveDualBasis ι R P) :
    IsIdempotentElem b.gramMatrix := b.gramMatrix_mul_self

private lemma repr_retraction_eq_self_of_gramMatrix_eq_one [DecidableEq ι]
    (b : ProjectiveDualBasis ι R P) (hG : b.gramMatrix = 1) (c : ι →₀ R) :
    b.repr (b.retraction c) = c := by
  have hsingle : ∀ i, b.repr (b.vec i) = Finsupp.single i 1 := fun i ↦ Finsupp.ext fun j ↦ by
    simpa [Matrix.one_apply, Finsupp.single_apply] using congrFun (congrFun hG i) j
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single i r => simp [hsingle]

/-- The Gram matrix of a projective dual basis `b` equals the identity matrix `1` if and only if
`b.vec` is left `R`-linearly independent. -/
theorem gramMatrix_eq_one_iff_linearIndependent [DecidableEq ι] (b : ProjectiveDualBasis ι R P) :
    b.gramMatrix = 1 ↔ LinearIndependent R b.vec := by
  rw [linearIndependent_iff_injective_finsuppLinearCombination, ← b.retraction_def]
  refine ⟨fun hG c₁ c₂ hc ↦ ?_, fun hinj ↦ ?_⟩
  · rw [← repr_retraction_eq_self_of_gramMatrix_eq_one b hG c₁, hc,
      repr_retraction_eq_self_of_gramMatrix_eq_one b hG c₂]
  · ext i j
    have hvec : b.retraction (b.repr (b.vec i)) = b.retraction (Finsupp.single i 1) := by simp
    simpa [Matrix.one_apply, Finsupp.single_apply] using DFunLike.congr_fun (hinj hvec) j

/-- When `b.gramMatrix = 1`, the generating family `b.vec` forms a free `R`-basis of `P` with
coordinate representation `b.repr`. -/
noncomputable def basisOfGramMatrixEqOne [DecidableEq ι] (b : ProjectiveDualBasis ι R P)
    (hG : b.gramMatrix = 1) : Module.Basis ι R P :=
  Module.Basis.ofRepr <| LinearEquiv.ofLinearMap b.repr b.retraction
    (LinearMap.ext (repr_retraction_eq_self_of_gramMatrix_eq_one b hG)) b.retraction_comp_repr

/-- Evaluating `basisOfGramMatrixEqOne b hG` at `i` returns `b.vec i`. -/
@[simp, grind =]
theorem basisOfGramMatrixEqOne_apply [DecidableEq ι] (b : ProjectiveDualBasis ι R P)
    (hG : b.gramMatrix = 1) (i : ι) : b.basisOfGramMatrixEqOne hG i = b.vec i := by
  simp [basisOfGramMatrixEqOne]

/-- The coordinate representation of `basisOfGramMatrixEqOne b hG` equals `b.repr`. -/
@[simp, grind =]
theorem basisOfGramMatrixEqOne_repr [DecidableEq ι] (b : ProjectiveDualBasis ι R P)
    (hG : b.gramMatrix = 1) (p : P) : (b.basisOfGramMatrixEqOne hG).repr p = b.repr p := by
  simp [basisOfGramMatrixEqOne]

/-- For any idempotent matrix `E : Matrix ι ι R` over a `Fintype` index set `ι`, the row-space
image `LinearMap.range E.vecMulLinear` carries a canonical projective dual basis indexed by `ι`
whose `i`-th vector is the `i`-th row `E i` and whose `j`-th coordinate functional is the `j`-th
ambient coordinate projection. -/
noncomputable def ofIdempotentMatrix [Fintype ι] (E : Matrix ι ι R) (hE : IsIdempotentElem E) :
    ProjectiveDualBasis ι R (LinearMap.range E.vecMulLinear) :=
  ofFintype (fun i ↦ ⟨E i, E.row_mem_range_vecMulLinear i⟩)
    (fun j ↦ LinearMap.proj j ∘ₗ (LinearMap.range E.vecMulLinear).subtype)
    fun v ↦ (hE.eq_sum_smul_row v).symm

/-- The `i`-th vector of `ofIdempotentMatrix E hE` is the `i`-th row `E i`. -/
@[simp, grind =]
theorem ofIdempotentMatrix_vec [Fintype ι] (E : Matrix ι ι R) (hE : IsIdempotentElem E) (i : ι) :
    (ofIdempotentMatrix E hE).vec i = ⟨E i, E.row_mem_range_vecMulLinear i⟩ :=
  congrFun (ofFintype_vec _ _ _) i

/-- The `j`-th coordinate of `v ∈ LinearMap.range E.vecMulLinear` in `ofIdempotentMatrix E hE` is
`(v : ι → R) j`. -/
@[simp, grind =]
theorem ofIdempotentMatrix_repr_apply [Fintype ι] (E : Matrix ι ι R) (hE : IsIdempotentElem E)
    (v : LinearMap.range E.vecMulLinear) (j : ι) :
    (ofIdempotentMatrix E hE).repr v j = (v : ι → R) j :=
  ofFintype_repr_apply _ _ _ v j

/-- The `j`-th coordinate functional of `ofIdempotentMatrix E hE` is `LinearMap.proj j` restricted
to `LinearMap.range E.vecMulLinear`. -/
@[simp, grind =]
theorem ofIdempotentMatrix_coord [Fintype ι] (E : Matrix ι ι R) (hE : IsIdempotentElem E)
    (j : ι) :
    (ofIdempotentMatrix E hE).coord j =
      LinearMap.proj j ∘ₗ (LinearMap.range E.vecMulLinear).subtype :=
  LinearMap.ext fun v ↦ by simp

/-- The Gram matrix of `ofIdempotentMatrix E hE` equals `E`. -/
@[simp, grind =]
theorem gramMatrix_ofIdempotentMatrix [Fintype ι] (E : Matrix ι ι R) (hE : IsIdempotentElem E) :
    (ofIdempotentMatrix E hE).gramMatrix = E := by ext i j; simp

/-- The row-space image `LinearMap.range E.vecMulLinear` of an idempotent matrix `E` over a
`Fintype` index set `ι` is a projective left `R`-module. -/
theorem _root_.IsIdempotentElem.projective_range_vecMulLinear [Fintype ι] {E : Matrix ι ι R}
    (hE : IsIdempotentElem E) : Module.Projective R (LinearMap.range E.vecMulLinear) :=
  (ofIdempotentMatrix E hE).projective

/-- The row-space image `LinearMap.range E.vecMulLinear` of an idempotent matrix `E` over a
`Fintype` index set `ι` is a finitely generated left `R`-module. -/
theorem _root_.IsIdempotentElem.finite_range_vecMulLinear [Fintype ι] {E : Matrix ι ι R}
    (hE : IsIdempotentElem E) : Module.Finite R (LinearMap.range E.vecMulLinear) :=
  (ofIdempotentMatrix E hE).finite

/-- For any projective dual basis `b` over a `Fintype` index set `ι`, the coordinate tuple
`fun j ↦ b.coord j p` lies in `LinearMap.range b.gramMatrix.vecMulLinear`. -/
theorem coord_mem_range_gramMatrix_vecMulLinear [Fintype ι] (b : ProjectiveDualBasis ι R P)
    (p : P) : (fun j ↦ b.coord j p) ∈ LinearMap.range b.gramMatrix.vecMulLinear := by
  rw [b.isIdempotentElem_gramMatrix.mem_range_vecMulLinear_iff]
  ext j
  rw [← b.coord_sum_smul, b.fintype_sum_coord_smul]

/-- For any projective dual basis `b : ProjectiveDualBasis ι R P` over a `Fintype` index set `ι`,
the coordinate map induces a canonical `R`-linear equivalence
`P ≃ₗ[R] LinearMap.range b.gramMatrix.vecMulLinear`. -/
noncomputable def equivRangeGramMatrix [Fintype ι] (b : ProjectiveDualBasis ι R P) :
    P ≃ₗ[R] LinearMap.range b.gramMatrix.vecMulLinear where
  toFun p := ⟨fun j ↦ b.coord j p, b.coord_mem_range_gramMatrix_vecMulLinear p⟩
  invFun v := ∑ i, (v : ι → R) i • b.vec i
  map_add' p q := by ext j; simp
  map_smul' r p := by ext j; simp
  left_inv p := b.fintype_sum_coord_smul p
  right_inv v := by
    ext j
    change b.coord j (∑ i, (v : ι → R) i • b.vec i) = (v : ι → R) j
    rw [b.coord_sum_smul, b.isIdempotentElem_gramMatrix.mem_range_vecMulLinear_iff.mp v.2]

/-- Coercing `b.equivRangeGramMatrix p` to `ι → R` returns `fun j ↦ b.coord j p`. -/
@[simp, grind =]
theorem coe_equivRangeGramMatrix_apply [Fintype ι] (b : ProjectiveDualBasis ι R P) (p : P) :
    (b.equivRangeGramMatrix p : ι → R) = fun j ↦ b.coord j p := by rw [equivRangeGramMatrix]; rfl

/-- The `j`-th entry of `b.equivRangeGramMatrix p` is `b.coord j p`. -/
@[simp, grind =]
theorem equivRangeGramMatrix_apply [Fintype ι] (b : ProjectiveDualBasis ι R P) (p : P) (j : ι) :
    (b.equivRangeGramMatrix p : ι → R) j = b.coord j p := by rw [equivRangeGramMatrix]; rfl

/-- Applying `b.equivRangeGramMatrix.symm` to `v` forms the linear combination
`∑ i, (v : ι → R) i • b.vec i`. -/
@[simp, grind =]
theorem equivRangeGramMatrix_symm_apply [Fintype ι] (b : ProjectiveDualBasis ι R P)
    (v : LinearMap.range b.gramMatrix.vecMulLinear) :
    b.equivRangeGramMatrix.symm v = ∑ i, (v : ι → R) i • b.vec i := by
  rw [equivRangeGramMatrix]; rfl

/-- Transporting `b` along `b.equivRangeGramMatrix` recovers
`ofIdempotentMatrix b.gramMatrix b.isIdempotentElem_gramMatrix`. -/
@[simp, grind =]
theorem map_equivRangeGramMatrix [Fintype ι] (b : ProjectiveDualBasis ι R P) :
    b.map b.equivRangeGramMatrix =
      ofIdempotentMatrix b.gramMatrix b.isIdempotentElem_gramMatrix := by
  ext i j
  · simp
  · have hv := b.isIdempotentElem_gramMatrix.mem_range_vecMulLinear_iff.mp i.2
    have hcoord := b.coord_sum_smul (i : ι → R) j
    rw [hv] at hcoord
    rw [map_repr, equivRangeGramMatrix_symm_apply, ← b.coord_apply, hcoord,
      ofIdempotentMatrix_repr_apply]

end GramMatrix

/-! ### 5. Non-free projective dual basis and non-projective torsion witnesses -/

section Witnesses

/-- Explicit `1`-element projective dual basis on the principal ideal
`Ideal.span {((1 : ℚ), (0 : ℚ))}` over the commutative product ring `ℚ × ℚ`. -/
noncomputable def spanOneZeroRatProd :
    ProjectiveDualBasis (Fin 1) (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))}) :=
  ofFintype (fun _ ↦ ⟨((1 : ℚ), (0 : ℚ)), Ideal.subset_span rfl⟩)
    (fun _ ↦ (Ideal.span {((1 : ℚ), (0 : ℚ))}).subtype) fun ⟨m, hm⟩ ↦ by
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hm
      apply Subtype.ext; ext <;> simp

/-- The sole vector of `spanOneZeroRatProd` is `(1, 0)`. -/
@[simp, grind =]
theorem spanOneZeroRatProd_vec (i : Fin 1) :
    spanOneZeroRatProd.vec i = ⟨((1 : ℚ), (0 : ℚ)), Ideal.subset_span rfl⟩ := by
  rw [spanOneZeroRatProd, ofFintype_vec]

/-- The sole coordinate of `x` in `spanOneZeroRatProd` is `(x : ℚ × ℚ)`. -/
@[simp, grind =]
theorem spanOneZeroRatProd_repr_apply (x : Ideal.span {((1 : ℚ), (0 : ℚ))}) (i : Fin 1) :
    spanOneZeroRatProd.repr x i = (x : ℚ × ℚ) := by
  rw [spanOneZeroRatProd, ofFintype_repr_apply]; rfl

/-- The sole coordinate functional of `spanOneZeroRatProd` is the ideal subtype inclusion. -/
@[simp, grind =]
theorem spanOneZeroRatProd_coord (i : Fin 1) :
    spanOneZeroRatProd.coord i = (Ideal.span {((1 : ℚ), (0 : ℚ))}).subtype :=
  LinearMap.ext fun x ↦ by simp

/-- Every entry of the `1 × 1` Gram matrix of `spanOneZeroRatProd` equals `(1, 0)`. -/
theorem spanOneZeroRatProd_gramMatrix_apply (i j : Fin 1) :
    spanOneZeroRatProd.gramMatrix i j = ((1 : ℚ), (0 : ℚ)) := by simp

/-- The `1 × 1` Gram matrix of `spanOneZeroRatProd` is `((1, 0)) ≠ 1`. -/
theorem spanOneZeroRatProd_gramMatrix_ne_one : spanOneZeroRatProd.gramMatrix ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [spanOneZeroRatProd_gramMatrix_apply] at h00
  exact zero_ne_one (congrArg Prod.snd h00)

/-- The generating vector of `spanOneZeroRatProd` is not `(ℚ × ℚ)`-linearly independent. -/
theorem not_linearIndependent_spanOneZeroRatProd_vec :
    ¬ LinearIndependent (ℚ × ℚ) spanOneZeroRatProd.vec := by
  rw [← spanOneZeroRatProd.gramMatrix_eq_one_iff_linearIndependent]
  exact spanOneZeroRatProd_gramMatrix_ne_one

/-- The principal ideal generated by a nontrivial idempotent `e` (`e ≠ 0`, `e ≠ 1`) in a
commutative ring `R` is not a free `R`-module, since `1 - e ≠ 0` annihilates
`Ideal.span {e}`. -/
theorem _root_.IsIdempotentElem.not_free_span_singleton {R : Type*} [CommRing R] {e : R}
    (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    ¬ Module.Free R (Ideal.span ({e} : Set R)) := by
  intro hfree
  have : Nontrivial (Ideal.span ({e} : Set R)) :=
    ⟨⟨⟨e, Ideal.subset_span rfl⟩, 0, by simp [Subtype.ext_iff, he0]⟩⟩
  have hann := eq_of_smul_eq_smul (α := Ideal.span ({e} : Set R))
    (m₁ := 1 - e) (m₂ := 0) fun ⟨m, hm⟩ ↦ by
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hm
      ext
      change (1 - e) * (a * e) = 0 * (a * e)
      rw [mul_left_comm, sub_mul, one_mul, he.eq, sub_self, mul_zero, zero_mul]
  exact he1 (sub_eq_zero.mp hann).symm

/-- The principal ideal `Ideal.span {((1 : ℚ), (0 : ℚ))}` over `ℚ × ℚ` is a nontrivial finitely
generated projective module whose projective dual basis `spanOneZeroRatProd` has non-identity Gram
matrix and linearly dependent generator, and which is not free over `ℚ × ℚ`. -/
theorem spanOneZeroRatProd_witness :
    Nontrivial (Ideal.span {((1 : ℚ), (0 : ℚ))}) ∧
      Module.Finite (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))}) ∧
      Module.Projective (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))}) ∧
      spanOneZeroRatProd.gramMatrix ≠ 1 ∧
      ¬ LinearIndependent (ℚ × ℚ) spanOneZeroRatProd.vec ∧
      ¬ Module.Free (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))}) := by
  have hnt : Nontrivial (Ideal.span {((1 : ℚ), (0 : ℚ))}) :=
    ⟨⟨⟨((1 : ℚ), (0 : ℚ)), Ideal.subset_span rfl⟩, 0, by simp [Subtype.ext_iff]⟩⟩
  refine ⟨hnt, spanOneZeroRatProd.finite, spanOneZeroRatProd.projective,
    spanOneZeroRatProd_gramMatrix_ne_one, not_linearIndependent_spanOneZeroRatProd_vec,
    IsIdempotentElem.not_free_span_singleton (e := ((1 : ℚ), (0 : ℚ)))
      (by simp [IsIdempotentElem]) (by simp) (by simp)⟩

/-- Every `ℤ`-linear functional `ZMod 2 →ₗ[ℤ] ℤ` vanishes identically. -/
theorem zmod_two_linearMap_int_eq_zero (φ : ZMod 2 →ₗ[ℤ] ℤ) : φ = 0 := by
  ext z
  have h2 : (2 : ℤ) • φ z = 0 := by
    rw [← map_smul, show (2 : ℤ) • z = z + z from two_zsmul z, CharTwo.add_self_eq_zero z, map_zero]
  simpa [smul_eq_mul] using h2

/-- The dual module `ZMod 2 →ₗ[ℤ] ℤ` is a subsingleton. -/
theorem subsingleton_zmod_two_linearMap_int : Subsingleton (ZMod 2 →ₗ[ℤ] ℤ) :=
  ⟨fun φ ψ ↦ by rw [zmod_two_linearMap_int_eq_zero φ, zmod_two_linearMap_int_eq_zero ψ]⟩

/-- The nontrivial torsion `ℤ`-module `ZMod 2` admits no projective dual basis over `ℤ` for any
index type `ι`. -/
theorem isEmpty_projectiveDualBasis_zmod_two (ι : Type*) :
    IsEmpty (ProjectiveDualBasis ι ℤ (ZMod 2)) := by
  refine ⟨fun b ↦ ?_⟩
  have h1 := b.finsuppSum_repr_smul (1 : ZMod 2)
  have h0 : ∀ i : ι, b.repr (1 : ZMod 2) i = 0 := fun i ↦ by
    rw [← b.coord_apply, zmod_two_linearMap_int_eq_zero (b.coord i), LinearMap.zero_apply]
  simp only [h0, zero_smul, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

/-- The nontrivial torsion `ℤ`-module `ZMod 2` is not projective over `ℤ`. -/
theorem not_projective_int_zmod_two : ¬ Module.Projective ℤ (ZMod 2) := by
  rw [projective_iff_nonempty_projectiveDualBasis_self]
  exact not_nonempty_iff.mpr (isEmpty_projectiveDualBasis_zmod_two (ZMod 2))

end Witnesses

end ProjectiveDualBasis

end Module
