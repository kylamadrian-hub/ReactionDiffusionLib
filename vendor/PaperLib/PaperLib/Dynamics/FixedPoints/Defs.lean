module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Axiomatic Brouwer Degree Theory

This module formalizes the Browder axiomatic characterization of the Brouwer topological degree on
real normed vector spaces, together with admissible triples, admissible pairs, affine shifts,
admissible homotopies, straight-line homotopies, and the fundamental derived properties of the
degree: normalization, Kronecker existence of solutions and zeros, contrapositive vanishing,
empty-domain vanishing, excision, finite pairwise disjoint additivity, target translation
invariance, boundary determination, Poincaré–Bohl and Rouché boundary perturbation stability, and
parametric continuity invariance.

## Main declarations

- `Dynamics.IsAdmissibleTriple`, `Dynamics.IsAdmissiblePair`, `Dynamics.affineShift`: admissible
  triples `(f, U, p)`, admissible pairs `(f, U)` avoiding `0` on `frontier U`, and `affineShift`.
- `Dynamics.IsAdmissibleHomotopy`, `Dynamics.linearHomotopy`, `Dynamics.AdmissibleLinearHomotopy`:
  admissible homotopies `(H, y)` on `U` and straight-line homotopies `(1 - t) • f x + t • g x`.
- `Dynamics.BrouwerDegreeTheory`, `Dynamics.IsBrouwerDegree`, `Dynamics.brouwerDegree`,
  `Dynamics.brouwerDegreeZero`: characteristic typeclass, predicate, and canonical degrees on `E`.
- `Dynamics.brouwerDegree_empty`, `Dynamics.brouwerDegree_excision`,
  `Dynamics.brouwerDegree_eq_sum_of_pairwiseDisjoint`: empty-domain degree, excision, and finite
  pairwise disjoint additivity.
- `Dynamics.exists_mem_and_eq_of_brouwerDegree_ne_zero`,
  `Dynamics.brouwerDegree_eq_of_eq_on_frontier`,
  `Dynamics.brouwerDegree_eq_of_norm_sub_lt_on_frontier`: Kronecker existence, boundary
  determination, and Poincaré–Bohl / Rouché perturbation invariance.
-/

@[expose] public section

namespace Dynamics

section AdmissibleTriplesAndPairs

variable {E : Type*} [NormedAddCommGroup E]

/-- Let `E` be a normed additive commutative group. A triple `(f, U, p)` consisting of a map
`f : E → E`, a subset `U : Set E`, and a target vector `p : E` is an admissible triple if `U` is
open and bounded, `f` is continuous on `closure U`, and `p ∉ f '' frontier U`. -/
def IsAdmissibleTriple (f : E → E) (U : Set E) (p : E) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ ContinuousOn f (closure U) ∧ p ∉ f '' frontier U

/-- Characterization of `Dynamics.IsAdmissibleTriple` by its defining conjunction. -/
@[simp, grind =] theorem isAdmissibleTriple_iff (f : E → E) (U : Set E) (p : E) :
    IsAdmissibleTriple f U p ↔
      IsOpen U ∧ Bornology.IsBounded U ∧ ContinuousOn f (closure U) ∧ p ∉ f '' frontier U := Iff.rfl

/-- The domain `U` of an admissible triple `(f, U, p)` is open. -/
lemma IsAdmissibleTriple.isOpen {f : E → E} {U : Set E} {p : E} (h : IsAdmissibleTriple f U p) :
    IsOpen U := h.1

/-- The domain `U` of an admissible triple `(f, U, p)` is bounded. -/
lemma IsAdmissibleTriple.isBounded {f : E → E} {U : Set E} {p : E} (h : IsAdmissibleTriple f U p) :
    Bornology.IsBounded U := h.2.1

/-- The map `f` of an admissible triple `(f, U, p)` is continuous on `closure U`. -/
lemma IsAdmissibleTriple.continuousOn {f : E → E} {U : Set E} {p : E}
    (h : IsAdmissibleTriple f U p) : ContinuousOn f (closure U) := h.2.2.1

/-- The target `p` of an admissible triple `(f, U, p)` is omitted on `frontier U`. -/
lemma IsAdmissibleTriple.notMem_image_frontier {f : E → E} {U : Set E} {p : E}
    (h : IsAdmissibleTriple f U p) : p ∉ f '' frontier U := h.2.2.2

/-- Let `E` be a normed additive commutative group. A pair `(f, U)` consisting of a map `f : E → E`
and a subset `U : Set E` is an admissible pair if `U` is open and bounded, `f` is continuous on
`closure U`, and `(0 : E) ∉ f '' frontier U`. -/
def IsAdmissiblePair (f : E → E) (U : Set E) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ ContinuousOn f (closure U) ∧ (0 : E) ∉ f '' frontier U

/-- Characterization of `Dynamics.IsAdmissiblePair` by its defining conjunction. -/
@[simp, grind =] theorem isAdmissiblePair_iff (f : E → E) (U : Set E) :
    IsAdmissiblePair f U ↔
      IsOpen U ∧ Bornology.IsBounded U ∧ ContinuousOn f (closure U) ∧ (0 : E) ∉ f '' frontier U :=
  Iff.rfl

/-- Pointwise frontier characterization of `Dynamics.IsAdmissiblePair`: `(f, U)` is an admissible
pair if and only if `U` is open and bounded, `f` is continuous on `closure U`, and `f x ≠ 0` for
all `x ∈ frontier U`. -/
theorem isAdmissiblePair_iff_forall_frontier (f : E → E) (U : Set E) :
    IsAdmissiblePair f U ↔ IsOpen U ∧ Bornology.IsBounded U ∧ ContinuousOn f (closure U) ∧
      ∀ x ∈ frontier U, f x ≠ 0 := by
  simp only [isAdmissiblePair_iff, Set.mem_image, not_exists, not_and]

/-- Equivalence between `IsAdmissiblePair f U` and `IsAdmissibleTriple f U 0`. -/
theorem isAdmissiblePair_iff_isAdmissibleTriple (f : E → E) (U : Set E) :
    IsAdmissiblePair f U ↔ IsAdmissibleTriple f U 0 := Iff.rfl

/-- View an admissible pair `(f, U)` as an admissible triple `(f, U, 0)`. -/
lemma IsAdmissiblePair.isAdmissibleTriple {f : E → E} {U : Set E} (h : IsAdmissiblePair f U) :
    IsAdmissibleTriple f U 0 := h

/-- The domain `U` of an admissible pair `(f, U)` is open. -/
lemma IsAdmissiblePair.isOpen {f : E → E} {U : Set E} (h : IsAdmissiblePair f U) : IsOpen U := h.1

/-- The domain `U` of an admissible pair `(f, U)` is bounded. -/
lemma IsAdmissiblePair.isBounded {f : E → E} {U : Set E} (h : IsAdmissiblePair f U) :
    Bornology.IsBounded U := h.2.1

/-- The map `f` of an admissible pair `(f, U)` is continuous on `closure U`. -/
lemma IsAdmissiblePair.continuousOn {f : E → E} {U : Set E} (h : IsAdmissiblePair f U) :
    ContinuousOn f (closure U) := h.2.2.1

/-- The origin `0` is omitted by `f` on `frontier U` for an admissible pair `(f, U)`. -/
lemma IsAdmissiblePair.notMem_image_frontier {f : E → E} {U : Set E} (h : IsAdmissiblePair f U) :
    (0 : E) ∉ f '' frontier U := h.2.2.2

/-- Pointwise nonvanishing on `frontier U` for an admissible pair `(f, U)`. -/
lemma IsAdmissiblePair.ne_zero_of_mem_frontier {f : E → E} {U : Set E} (h : IsAdmissiblePair f U)
    {x : E} (hx : x ∈ frontier U) : f x ≠ 0 :=
  fun hEq ↦ h.notMem_image_frontier ⟨x, hx, hEq⟩

/-- The affine shift of a map `f : E → E` by a target vector `p : E`, defined by
`affineShift f p x = f x - p`. -/
def affineShift (f : E → E) (p : E) (x : E) : E := f x - p

/-- Definitional equality for `Dynamics.affineShift`. -/
theorem affineShift_def (f : E → E) (p : E) : affineShift f p = fun x ↦ f x - p := rfl

/-- Evaluation formula for `Dynamics.affineShift`: `affineShift f p x = f x - p`. -/
@[simp, grind =] theorem affineShift_apply (f : E → E) (p x : E) : affineShift f p x = f x - p :=
  rfl

/-- Shifting by `0` leaves `f` unchanged. -/
@[simp, grind =] theorem affineShift_zero (f : E → E) : affineShift f 0 = f := by ext x; simp

/-- For every map `f : E → E` and target `p : E`, `(f, ∅, p)` is an admissible triple. -/
theorem isAdmissibleTriple_empty (f : E → E) (p : E) : IsAdmissibleTriple f ∅ p :=
  ⟨isOpen_empty, Bornology.isBounded_empty, by simp, by simp⟩

/-- For every map `f : E → E`, `(f, ∅)` is an admissible pair. -/
theorem isAdmissiblePair_empty (f : E → E) : IsAdmissiblePair f ∅ := isAdmissibleTriple_empty f 0

/-- For every bounded open set `U ⊆ E` and every `p ∈ U`, `(id, U, p)` is an admissible triple. -/
theorem isAdmissibleTriple_id {U : Set E} {p : E} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hp : p ∈ U) : IsAdmissibleTriple id U p := by
  refine ⟨hU_open, hU_bdd, continuousOn_id, ?_⟩
  rintro ⟨_, hx_fr, rfl⟩
  exact hx_fr.2 (hU_open.interior_eq.symm ▸ hp)

/-- For every bounded open neighborhood `U ⊆ E` of `0`, `(id, U)` is an admissible pair. -/
theorem isAdmissiblePair_id {U : Set E} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (h0 : (0 : E) ∈ U) : IsAdmissiblePair id U :=
  isAdmissibleTriple_id hU_open hU_bdd h0

/-- Translating both a map `f` and target `p` by `c : E` preserves `IsAdmissibleTriple`. -/
theorem IsAdmissibleTriple.add_const {f : E → E} {U : Set E} {p : E}
    (h : IsAdmissibleTriple f U p) (c : E) :
    IsAdmissibleTriple (fun x ↦ f x + c) U (p + c) := by
  refine ⟨h.isOpen, h.isBounded, h.continuousOn.add continuousOn_const, ?_⟩
  rintro ⟨x, hx_fr, hEq⟩
  exact h.notMem_image_frontier ⟨x, hx_fr, add_right_cancel hEq⟩

/-- Subtracting `p` from `f` sends an admissible triple `(f, U, p)` to an admissible triple at `0`.
-/
theorem IsAdmissibleTriple.sub_const {f : E → E} {U : Set E} {p : E}
    (h : IsAdmissibleTriple f U p) : IsAdmissibleTriple (affineShift f p) U 0 := by
  refine ⟨h.isOpen, h.isBounded, h.continuousOn.sub continuousOn_const, ?_⟩
  rintro ⟨x, hx_fr, hEq⟩
  exact h.notMem_image_frontier ⟨x, hx_fr, sub_eq_zero.mp hEq⟩

/-- The shifted pair `(affineShift f p, U)` is an admissible pair if and only if `(f, U, p)` is an
admissible triple. -/
theorem isAdmissiblePair_affineShift_iff {f : E → E} {U : Set E} {p : E} :
    IsAdmissiblePair (affineShift f p) U ↔ IsAdmissibleTriple f U p :=
  ⟨fun h ↦ by simpa [affineShift] using h.isAdmissibleTriple.add_const p, fun h ↦ h.sub_const⟩

/-- Restricting a continuous map on `closure U` to an open subset `W ⊆ U` yields an admissible
triple `(f, W, p)` whenever `p ∉ f '' (closure U \ W)`. -/
theorem IsAdmissibleTriple.of_subset {f : E → E} {U W : Set E} {p : E}
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hW_open : IsOpen W) (hWU : W ⊆ U) (hp : p ∉ f '' (closure U \ W)) :
    IsAdmissibleTriple f W p := by
  refine ⟨hW_open, hU_bdd.subset hWU, hf.mono (closure_mono hWU), ?_⟩
  rintro ⟨x, hx_fr, rfl⟩
  exact hp ⟨x, ⟨closure_mono hWU hx_fr.1, hW_open.interior_eq ▸ hx_fr.2⟩, rfl⟩

/-- If `(f, U)` is an admissible pair and `W ⊆ U` is an open subset containing every zero of `f` in
`U`, then `(f, W)` is an admissible pair. -/
theorem IsAdmissiblePair.of_subset_zeros {f : E → E} {U W : Set E} (h : IsAdmissiblePair f U)
    (hW_open : IsOpen W) (hWU : W ⊆ U) (hzeros : ∀ x ∈ U, f x = 0 → x ∈ W) :
    IsAdmissiblePair f W := by
  refine IsAdmissibleTriple.of_subset h.isBounded h.continuousOn hW_open hWU ?_
  rintro ⟨x, ⟨hx_cl, hx_not_W⟩, hfx⟩
  by_cases hxU : x ∈ U
  · exact hx_not_W (hzeros x hxU hfx)
  · exact h.ne_zero_of_mem_frontier ⟨hx_cl, by rwa [h.isOpen.interior_eq]⟩ hfx

/-- A finite union of bounded open sets on whose closure `f` is continuous and on each of whose
frontiers `f` omits `p` forms an admissible triple. -/
theorem isAdmissibleTriple_biUnion {ι : Type*} (s : Finset ι) (U : ι → Set E) {f : E → E} {p : E}
    (hU_open : ∀ i ∈ s, IsOpen (U i)) (hU_bdd : ∀ i ∈ s, Bornology.IsBounded (U i))
    (hf : ContinuousOn f (closure (⋃ i ∈ s, U i))) (hp : ∀ i ∈ s, p ∉ f '' frontier (U i)) :
    IsAdmissibleTriple f (⋃ i ∈ s, U i) p := by
  have h_open : IsOpen (⋃ i ∈ s, U i) := isOpen_biUnion hU_open
  refine ⟨h_open, (Bornology.isBounded_biUnion_finset s).mpr hU_bdd, hf, ?_⟩
  rintro ⟨x, hx_fr, rfl⟩
  have hx_cl : x ∈ closure (⋃ i ∈ s, U i) := hx_fr.1
  have hx_not_mem : x ∉ ⋃ i ∈ s, U i := h_open.interior_eq ▸ hx_fr.2
  rw [Finset.closure_biUnion, Set.mem_iUnion₂] at hx_cl
  rcases hx_cl with ⟨i, hi, hxi⟩
  refine hp i hi ⟨x, ⟨hxi, ?_⟩, rfl⟩
  rw [(hU_open i hi).interior_eq]
  exact fun hxUi ↦ hx_not_mem (Set.mem_biUnion hi hxUi)

end AdmissibleTriplesAndPairs

section AdmissibleHomotopies

variable {E : Type*} [NormedAddCommGroup E]

/-- A pair `(H, y)` consisting of a one-parameter family `H : ℝ → E → E` and a target curve
`y : ℝ → E` is an admissible homotopy on `U : Set E` if `U` is open and bounded,
`Function.uncurry H` is continuous on `Set.Icc 0 1 ×ˢ closure U`, `y` is continuous on
`Set.Icc 0 1`, and `y t ∉ H t '' frontier U` for every `t ∈ Set.Icc 0 1`. -/
def IsAdmissibleHomotopy (H : ℝ → E → E) (U : Set E) (y : ℝ → E) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧
    ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure U) ∧
    ContinuousOn y (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc 0 1, y t ∉ H t '' frontier U

/-- Characterization of `Dynamics.IsAdmissibleHomotopy` by its defining conjunction. -/
@[simp, grind =] theorem isAdmissibleHomotopy_iff (H : ℝ → E → E) (U : Set E) (y : ℝ → E) :
    IsAdmissibleHomotopy H U y ↔ IsOpen U ∧ Bornology.IsBounded U ∧
      ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure U) ∧
      ContinuousOn y (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc 0 1, y t ∉ H t '' frontier U := Iff.rfl

/-- Every time slice `(H t, U, y t)` (`t ∈ Set.Icc 0 1`) of an admissible homotopy `(H, y)` on `U`
is an admissible triple. -/
theorem IsAdmissibleHomotopy.isAdmissibleTriple {H : ℝ → E → E} {U : Set E} {y : ℝ → E}
    (h : IsAdmissibleHomotopy H U y) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    IsAdmissibleTriple (H t) U (y t) := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.2 t ht⟩
  have h_slice : ContinuousOn (fun x : E ↦ (t, x)) (closure U) :=
    continuousOn_const.prodMk continuousOn_id
  exact h.2.2.1.comp h_slice fun x hx ↦ ⟨ht, hx⟩

/-- Every admissible triple `(f, U, p)` induces the constant admissible homotopy
`(fun _ ↦ f, fun _ ↦ p)` on `U`. -/
theorem IsAdmissibleTriple.isAdmissibleHomotopy_const {f : E → E} {U : Set E} {p : E}
    (h : IsAdmissibleTriple f U p) : IsAdmissibleHomotopy (fun _ ↦ f) U (fun _ ↦ p) := by
  have hf' : ContinuousOn (fun q : ℝ × E ↦ f q.2) (Set.Icc 0 1 ×ˢ closure U) :=
    h.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
  exact ⟨h.isOpen, h.isBounded, hf', continuousOn_const, fun _ _ ↦ h.notMem_image_frontier⟩

private lemma notMem_image_frontier_right_of_norm_sub_lt_on_frontier {f g : E → E} {U : Set E}
    {p : E} (h_lt : ∀ x ∈ frontier U, ‖g x - f x‖ < ‖f x - p‖) : p ∉ g '' frontier U := by
  rintro ⟨x, hx, rfl⟩
  exact lt_irrefl _ (norm_sub_rev (g x) (f x) ▸ h_lt x hx)

variable [NormedSpace ℝ E]

/-- The straight-line homotopy `linearHomotopy f g t x = (1 - t) • f x + t • g x` between two maps
`f, g : E → E`. -/
def linearHomotopy (f g : E → E) (t : ℝ) (x : E) : E := (1 - t) • f x + t • g x

/-- Definitional equality for `Dynamics.linearHomotopy`. -/
theorem linearHomotopy_def (f g : E → E) :
    linearHomotopy f g = fun t x ↦ (1 - t) • f x + t • g x := rfl

/-- Evaluation formula for `Dynamics.linearHomotopy`. -/
@[simp, grind =] theorem linearHomotopy_apply (f g : E → E) (t : ℝ) (x : E) :
    linearHomotopy f g t x = (1 - t) • f x + t • g x := rfl

/-- At `t = 0`, `linearHomotopy f g` equals `f`. -/
@[simp, grind =] lemma linearHomotopy_zero (f g : E → E) : linearHomotopy f g 0 = f := by
  ext x; simp

/-- At `t = 1`, `linearHomotopy f g` equals `g`. -/
@[simp, grind =] lemma linearHomotopy_one (f g : E → E) : linearHomotopy f g 1 = g := by
  ext x; simp

/-- The straight-line homotopy from `f` to `f` is constant and equal to `f`. -/
@[simp, grind =] lemma linearHomotopy_self (f : E → E) (t : ℝ) : linearHomotopy f f t = f := by
  ext x; simp [← add_smul]

/-- Two maps `f, g : E → E` on a subset `U : Set E` with target `p : E` form an admissible
straight-line homotopy `AdmissibleLinearHomotopy f g U p` if `U` is open and bounded, `f` and `g`
are continuous on `closure U`, and `(1 - t) • f x + t • g x ≠ p` for all `t ∈ Set.Icc 0 1` and
`x ∈ frontier U`. -/
def AdmissibleLinearHomotopy (f g : E → E) (U : Set E) (p : E) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ ContinuousOn f (closure U) ∧ ContinuousOn g (closure U) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier U, (1 - t) • f x + t • g x ≠ p

/-- Characterization of `Dynamics.AdmissibleLinearHomotopy` by its defining conjunction. -/
@[simp, grind =] theorem admissibleLinearHomotopy_iff (f g : E → E) (U : Set E) (p : E) :
    AdmissibleLinearHomotopy f g U p ↔ IsOpen U ∧ Bornology.IsBounded U ∧
      ContinuousOn f (closure U) ∧ ContinuousOn g (closure U) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier U, (1 - t) • f x + t • g x ≠ p := Iff.rfl

/-- An admissible straight-line homotopy `AdmissibleLinearHomotopy f g U p` induces an admissible
homotopy `(linearHomotopy f g, fun _ ↦ p)` on `U`. -/
theorem AdmissibleLinearHomotopy.isAdmissibleHomotopy {f g : E → E} {U : Set E} {p : E}
    (h : AdmissibleLinearHomotopy f g U p) :
    IsAdmissibleHomotopy (linearHomotopy f g) U (fun _ ↦ p) := by
  refine ⟨h.1, h.2.1, ?_, continuousOn_const, ?_⟩
  · have hf' : ContinuousOn (fun q : ℝ × E ↦ f q.2) (Set.Icc 0 1 ×ˢ closure U) :=
      h.2.2.1.comp continuousOn_snd fun _ hq ↦ hq.2
    have hg' : ContinuousOn (fun q : ℝ × E ↦ g q.2) (Set.Icc 0 1 ×ˢ closure U) :=
      h.2.2.2.1.comp continuousOn_snd fun _ hq ↦ hq.2
    exact ((continuousOn_const.sub continuousOn_fst).smul hf').add (continuousOn_fst.smul hg')
  · rintro t ht ⟨x, hx, hEq⟩
    exact h.2.2.2.2 t ht x hx hEq

/-- The initial map `(f, U, p)` of an admissible straight-line homotopy is an admissible triple. -/
theorem AdmissibleLinearHomotopy.isAdmissibleTriple_left {f g : E → E} {U : Set E} {p : E}
    (h : AdmissibleLinearHomotopy f g U p) : IsAdmissibleTriple f U p := by
  simpa using h.isAdmissibleHomotopy.isAdmissibleTriple (Set.left_mem_Icc.mpr zero_le_one)

/-- The terminal map `(g, U, p)` of an admissible straight-line homotopy is an admissible triple. -/
theorem AdmissibleLinearHomotopy.isAdmissibleTriple_right {f g : E → E} {U : Set E} {p : E}
    (h : AdmissibleLinearHomotopy f g U p) : IsAdmissibleTriple g U p := by
  simpa using h.isAdmissibleHomotopy.isAdmissibleTriple (Set.right_mem_Icc.mpr zero_le_one)

/-- If `f` and `g` are continuous on `closure U` for a bounded open set `U`, `p ∉ f '' frontier U`,
and `f` agrees with `g` on `frontier U`, then `(f, g, U, p)` forms an admissible straight-line
homotopy. -/
theorem admissibleLinearHomotopy_of_eq_on_frontier {f g : E → E} {U : Set E} {p : E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hg : ContinuousOn g (closure U))
    (hp : p ∉ f '' frontier U) (hfg : Set.EqOn f g (frontier U)) :
    AdmissibleLinearHomotopy f g U p := by
  refine ⟨hU_open, hU_bdd, hf, hg, fun t _ x hx hEq ↦ hp ⟨x, hx, ?_⟩⟩
  rw [← hfg hx, ← add_smul, sub_add_cancel, one_smul] at hEq
  exact hEq

/-- If `f` and `g` are continuous on `closure U` for a bounded open set `U` and
`‖g x - f x‖ < ‖f x - p‖` for all `x ∈ frontier U`, then `(f, g, U, p)` forms an admissible
straight-line homotopy. -/
theorem admissibleLinearHomotopy_of_norm_sub_lt_on_frontier {f g : E → E} {U : Set E} {p : E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hg : ContinuousOn g (closure U))
    (h_lt : ∀ x ∈ frontier U, ‖g x - f x‖ < ‖f x - p‖) :
    AdmissibleLinearHomotopy f g U p := by
  refine ⟨hU_open, hU_bdd, hf, hg, fun t ⟨ht0, ht1⟩ x hx hEq ↦ ?_⟩
  have h_eq : f x - p = -(t • (g x - f x)) := by
    rw [← hEq, sub_smul, one_smul, smul_sub]; abel
  have h_norm : ‖f x - p‖ ≤ ‖g x - f x‖ := by
    rw [h_eq, norm_neg, norm_smul, Real.norm_of_nonneg ht0]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1
  exact (h_lt x hx).not_ge h_norm

private lemma nonempty_frontier_unit_ball [Nontrivial E] :
    (frontier (Metric.ball (0 : E) 1)).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨(‖v‖⁻¹ : ℝ) • v, ?_⟩
  rw [frontier_ball (0 : E) one_ne_zero]
  simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- On any nontrivial real normed space `E`, the constant triple `(fun _ ↦ p, Metric.ball 0 1, p)`
is not admissible because `frontier (Metric.ball 0 1)` is nonempty. -/
theorem not_isAdmissibleTriple_const_ball [Nontrivial E] (p : E) :
    ¬ IsAdmissibleTriple (fun _ : E ↦ p) (Metric.ball (0 : E) 1) p := by
  intro h
  obtain ⟨w, hw_fr⟩ := nonempty_frontier_unit_ball (E := E)
  exact h.notMem_image_frontier ⟨w, hw_fr, rfl⟩

/-- On any nontrivial real normed space `E`, the constant homotopy `(fun _ _ ↦ p, fun _ ↦ p)` on
`Metric.ball 0 1` is not an admissible homotopy. -/
theorem not_isAdmissibleHomotopy_const_ball [Nontrivial E] (p : E) :
    ¬ IsAdmissibleHomotopy (fun (_ : ℝ) (_ : E) ↦ p) (Metric.ball (0 : E) 1) (fun _ ↦ p) :=
  fun h ↦ not_isAdmissibleTriple_const_ball p
    (h.isAdmissibleTriple (Set.left_mem_Icc.mpr zero_le_one))

/-- Positive non-vacuity witness on a nontrivial real normed space `E`: there exists a non-identity
map `f : E → E` and a bounded open set `U` with nonempty frontier forming an admissible triple at
`0`. -/
theorem exists_isAdmissibleTriple [Nontrivial E] :
    ∃ (f : E → E) (U : Set E) (p : E),
      f ≠ id ∧ (frontier U).Nonempty ∧ IsAdmissibleTriple f U p := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c : E := ((4 * ‖v‖)⁻¹ : ℝ) • v
  have hc_norm : ‖c‖ = 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos hv_pos, mul_inv, mul_assoc, inv_mul_cancel₀ hv_pos.ne']
    ring
  have hne : (fun x : E ↦ x + c) ≠ id := fun hEq ↦ by
    have hc0 : c = 0 := by simpa using congrFun hEq 0
    rw [hc0, norm_zero] at hc_norm; linarith
  have hadm : AdmissibleLinearHomotopy id (fun x ↦ x + c) (Metric.ball (0 : E) 1) 0 := by
    apply admissibleLinearHomotopy_of_norm_sub_lt_on_frontier Metric.isOpen_ball
      Metric.isBounded_ball continuousOn_id (continuousOn_id.add continuousOn_const)
    rw [frontier_ball (0 : E) one_ne_zero]
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    change ‖x + c - x‖ < ‖x - 0‖
    rw [add_sub_cancel_left, sub_zero, hc_norm, hx]
    norm_num
  exact ⟨fun x ↦ x + c, Metric.ball 0 1, 0, hne, nonempty_frontier_unit_ball,
    hadm.isAdmissibleTriple_right⟩

/-- Negative non-tautology witness on a nontrivial real normed space `E`: there exist a bounded open
set `U`, a map `f` continuous on `closure U`, and `p : E` such that `¬ IsAdmissibleTriple f U p`. -/
theorem exists_not_isAdmissibleTriple [Nontrivial E] :
    ∃ (f : E → E) (U : Set E) (p : E),
      IsOpen U ∧ Bornology.IsBounded U ∧ ContinuousOn f (closure U) ∧ ¬ IsAdmissibleTriple f U p :=
  ⟨fun _ ↦ 0, Metric.ball 0 1, 0, Metric.isOpen_ball, Metric.isBounded_ball, continuousOn_const,
    not_isAdmissibleTriple_const_ball 0⟩

/-- Positive non-vacuity witness for `Dynamics.IsAdmissiblePair` on a nontrivial real normed space.
-/
theorem exists_isAdmissiblePair [Nontrivial E] :
    ∃ (f : E → E) (U : Set E), (frontier U).Nonempty ∧ IsAdmissiblePair f U :=
  ⟨id, Metric.ball 0 1, nonempty_frontier_unit_ball,
    isAdmissiblePair_id Metric.isOpen_ball Metric.isBounded_ball (Metric.mem_ball_self zero_lt_one)⟩

/-- Negative non-tautology witness for `Dynamics.IsAdmissiblePair` on a nontrivial real normed
space. -/
theorem exists_not_isAdmissiblePair [Nontrivial E] :
    ∃ (f : E → E) (U : Set E),
      IsOpen U ∧ Bornology.IsBounded U ∧ ContinuousOn f (closure U) ∧ ¬ IsAdmissiblePair f U :=
  ⟨fun _ ↦ 0, Metric.ball 0 1, Metric.isOpen_ball, Metric.isBounded_ball, continuousOn_const,
    not_isAdmissibleTriple_const_ball 0⟩

/-- Positive non-vacuity witness for `Dynamics.IsAdmissibleHomotopy` on a nontrivial real normed
space. -/
theorem exists_isAdmissibleHomotopy [Nontrivial E] :
    ∃ (H : ℝ → E → E) (U : Set E) (y : ℝ → E),
      (frontier U).Nonempty ∧ IsAdmissibleHomotopy H U y := by
  obtain ⟨f, U, p, _, hfr, hadm⟩ := exists_isAdmissibleTriple (E := E)
  exact ⟨fun _ ↦ f, U, fun _ ↦ p, hfr, hadm.isAdmissibleHomotopy_const⟩

/-- Negative non-tautology witness for `Dynamics.IsAdmissibleHomotopy` on a nontrivial real normed
space. -/
theorem exists_not_isAdmissibleHomotopy [Nontrivial E] :
    ∃ (H : ℝ → E → E) (U : Set E) (y : ℝ → E),
      IsOpen U ∧ Bornology.IsBounded U ∧ ¬ IsAdmissibleHomotopy H U y :=
  ⟨fun _ _ ↦ 0, Metric.ball 0 1, fun _ ↦ 0, Metric.isOpen_ball, Metric.isBounded_ball,
    not_isAdmissibleHomotopy_const_ball 0⟩

/-- Positive non-vacuity witness for `Dynamics.AdmissibleLinearHomotopy` on a nontrivial real normed
space. -/
theorem exists_admissibleLinearHomotopy [Nontrivial E] :
    ∃ (f g : E → E) (U : Set E) (p : E),
      (frontier U).Nonempty ∧ AdmissibleLinearHomotopy f g U p := by
  refine ⟨id, id, Metric.ball 0 1, 0, nonempty_frontier_unit_ball,
    admissibleLinearHomotopy_of_eq_on_frontier Metric.isOpen_ball Metric.isBounded_ball
      continuousOn_id continuousOn_id ?_ (Set.eqOn_refl _ _)⟩
  exact (isAdmissibleTriple_id Metric.isOpen_ball Metric.isBounded_ball
    (Metric.mem_ball_self zero_lt_one)).notMem_image_frontier

/-- Negative non-tautology witness for `Dynamics.AdmissibleLinearHomotopy` on a nontrivial real
normed space. -/
theorem exists_not_admissibleLinearHomotopy [Nontrivial E] :
    ∃ (f g : E → E) (U : Set E) (p : E),
      IsOpen U ∧ Bornology.IsBounded U ∧ ¬ AdmissibleLinearHomotopy f g U p :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, Metric.ball 0 1, 0, Metric.isOpen_ball, Metric.isBounded_ball,
    fun h ↦ not_isAdmissibleTriple_const_ball 0 h.isAdmissibleTriple_left⟩

end AdmissibleHomotopies

section DegreeTheoryAxioms

/-- Characteristic typeclass for an axiomatic Brouwer degree theory on a real normed space `E`.

To each map `f : E → E`, subset `U : Set E`, and target point `p : E`,
`BrouwerDegreeTheory.deg f U p : ℤ` assigns an integer topological degree satisfying closure
congruence, the Kronecker solution property, normalization on `id`, domain additivity over disjoint
open subsets, and homotopy invariance. -/
@[ext]
class BrouwerDegreeTheory (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The integer-valued Brouwer degree `deg f U p` of `f : E → E` on `U : Set E` at `p : E`. -/
  deg : (E → E) → Set E → E → ℤ
  /-- Closure congruence: `deg f U p` depends only on the values of `f` on `closure U`. -/
  congr_closure : ∀ {f g : E → E} {U : Set E} {p : E},
    Set.EqOn f g (closure U) → deg f U p = deg g U p
  /-- Kronecker solution property: if `deg f U p ≠ 0` for an admissible triple, then `p ∈ f '' U`.
  -/
  mem_image_of_deg_ne_zero : ∀ {f : E → E} {U : Set E} {p : E},
    IsOpen U → Bornology.IsBounded U → ContinuousOn f (closure U) →
    p ∉ f '' frontier U → deg f U p ≠ 0 → p ∈ f '' U
  /-- Normalization property: for any bounded open set `U` and `p ∈ U`, `deg id U p = 1`. -/
  deg_id : ∀ {U : Set E} {p : E}, IsOpen U → Bornology.IsBounded U → p ∈ U → deg id U p = 1
  /-- Domain additivity: for disjoint open subsets `U₁, U₂ ⊆ U` such that `f` omits `p` on
  `closure U \ (U₁ ∪ U₂)`, `deg f U p = deg f U₁ p + deg f U₂ p`. -/
  deg_add_of_disjoint : ∀ {f : E → E} {U U₁ U₂ : Set E} {p : E},
    IsOpen U → Bornology.IsBounded U → ContinuousOn f (closure U) →
    IsOpen U₁ → IsOpen U₂ → Disjoint U₁ U₂ → U₁ ⊆ U → U₂ ⊆ U →
    p ∉ f '' (closure U \ (U₁ ∪ U₂)) → deg f U p = deg f U₁ p + deg f U₂ p
  /-- Homotopy invariance: along an admissible homotopy `(H, y)` on `U`, `deg (H t) U (y t)` is
  constant on `Set.Icc 0 1`. -/
  deg_homotopy_invariant : ∀ {H : ℝ → E → E} {U : Set E} {y : ℝ → E},
    IsOpen U → Bornology.IsBounded U →
    ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure U) →
    ContinuousOn y (Set.Icc 0 1) → (∀ t ∈ Set.Icc 0 1, y t ∉ H t '' frontier U) →
    ∀ t ∈ Set.Icc 0 1, deg (H t) U (y t) = deg (H 0) U (y 0)

variable {E : Type*} [NormedAddCommGroup E]

/-- Characteristic predicate stating that `d : (E → E) → Set E → E → ℤ` satisfies the five axioms
of a Brouwer degree on a normed additive commutative group `E`. -/
def IsBrouwerDegree (d : (E → E) → Set E → E → ℤ) : Prop :=
  (∀ {f g : E → E} {U : Set E} {p : E}, Set.EqOn f g (closure U) → d f U p = d g U p) ∧
  (∀ {f : E → E} {U : Set E} {p : E}, IsOpen U → Bornology.IsBounded U →
    ContinuousOn f (closure U) → p ∉ f '' frontier U → d f U p ≠ 0 → p ∈ f '' U) ∧
  (∀ {U : Set E} {p : E}, IsOpen U → Bornology.IsBounded U → p ∈ U → d id U p = 1) ∧
  (∀ {f : E → E} {U U₁ U₂ : Set E} {p : E}, IsOpen U → Bornology.IsBounded U →
    ContinuousOn f (closure U) → IsOpen U₁ → IsOpen U₂ → Disjoint U₁ U₂ → U₁ ⊆ U → U₂ ⊆ U →
    p ∉ f '' (closure U \ (U₁ ∪ U₂)) → d f U p = d f U₁ p + d f U₂ p) ∧
  (∀ {H : ℝ → E → E} {U : Set E} {y : ℝ → E}, IsOpen U → Bornology.IsBounded U →
    ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure U) →
    ContinuousOn y (Set.Icc 0 1) → (∀ t ∈ Set.Icc 0 1, y t ∉ H t '' frontier U) →
    ∀ t ∈ Set.Icc 0 1, d (H t) U (y t) = d (H 0) U (y 0))

/-- Characterization of `Dynamics.IsBrouwerDegree` by its five defining axioms. -/
@[simp, grind =] theorem isBrouwerDegree_iff (d : (E → E) → Set E → E → ℤ) :
    IsBrouwerDegree d ↔
      (∀ {f g : E → E} {U : Set E} {p : E}, Set.EqOn f g (closure U) → d f U p = d g U p) ∧
      (∀ {f : E → E} {U : Set E} {p : E}, IsOpen U → Bornology.IsBounded U →
        ContinuousOn f (closure U) → p ∉ f '' frontier U → d f U p ≠ 0 → p ∈ f '' U) ∧
      (∀ {U : Set E} {p : E}, IsOpen U → Bornology.IsBounded U → p ∈ U → d id U p = 1) ∧
      (∀ {f : E → E} {U U₁ U₂ : Set E} {p : E}, IsOpen U → Bornology.IsBounded U →
        ContinuousOn f (closure U) → IsOpen U₁ → IsOpen U₂ → Disjoint U₁ U₂ → U₁ ⊆ U → U₂ ⊆ U →
        p ∉ f '' (closure U \ (U₁ ∪ U₂)) → d f U p = d f U₁ p + d f U₂ p) ∧
      (∀ {H : ℝ → E → E} {U : Set E} {y : ℝ → E}, IsOpen U → Bornology.IsBounded U →
        ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure U) →
        ContinuousOn y (Set.Icc 0 1) → (∀ t ∈ Set.Icc 0 1, y t ∉ H t '' frontier U) →
        ∀ t ∈ Set.Icc 0 1, d (H t) U (y t) = d (H 0) U (y 0)) := Iff.rfl

/-- Negative non-tautology witness for `Dynamics.IsBrouwerDegree` on any normed additive
commutative group. -/
theorem exists_not_isBrouwerDegree :
    ∃ d : (E → E) → Set E → E → ℤ, ¬ IsBrouwerDegree d :=
  ⟨fun _ _ _ ↦ 0, fun h ↦ by
    have h1 := h.2.2.1 Metric.isOpen_ball Metric.isBounded_ball
      (Metric.mem_ball_self (x := (0 : E)) zero_lt_one)
    norm_num at h1⟩

variable [NormedSpace ℝ E]

/-- Canonical Brouwer topological degree `brouwerDegree f U p : ℤ` of a map `f : E → E` on a
subset `U : Set E` with respect to a target point `p : E`. -/
def brouwerDegree [BrouwerDegreeTheory E] (f : E → E) (U : Set E) (p : E) : ℤ :=
  BrouwerDegreeTheory.deg f U p

/-- Definitional equation expressing `brouwerDegree` as `BrouwerDegreeTheory.deg`. -/
theorem brouwerDegree_def [BrouwerDegreeTheory E] (f : E → E) (U : Set E) (p : E) :
    brouwerDegree f U p = BrouwerDegreeTheory.deg f U p := rfl

/-- Canonical origin-specialized Brouwer topological degree `brouwerDegreeZero f U : ℤ`, defined as
`brouwerDegree f U 0`. -/
def brouwerDegreeZero [BrouwerDegreeTheory E] (f : E → E) (U : Set E) : ℤ :=
  brouwerDegree f U 0

/-- Definitional equation expressing `brouwerDegreeZero f U` as `brouwerDegree f U 0`. -/
theorem brouwerDegreeZero_def [BrouwerDegreeTheory E] (f : E → E) (U : Set E) :
    brouwerDegreeZero f U = brouwerDegree f U 0 := rfl

namespace BrouwerDegreeTheory

/-- The degree function of any `BrouwerDegreeTheory E` instance satisfies `IsBrouwerDegree`. -/
theorem isBrouwerDegree_deg [BrouwerDegreeTheory E] : IsBrouwerDegree (deg (E := E)) :=
  ⟨congr_closure, mem_image_of_deg_ne_zero, deg_id, deg_add_of_disjoint, deg_homotopy_invariant⟩

/-- Construct a `BrouwerDegreeTheory E` instance from a function `d` satisfying
`IsBrouwerDegree d`. -/
@[instance_reducible]
def ofIsBrouwerDegree (d : (E → E) → Set E → E → ℤ) (hd : IsBrouwerDegree d) :
    BrouwerDegreeTheory E where
  deg := d
  congr_closure := hd.1
  mem_image_of_deg_ne_zero := hd.2.1
  deg_id := hd.2.2.1
  deg_add_of_disjoint := hd.2.2.2.1
  deg_homotopy_invariant := hd.2.2.2.2

/-- The degree field of `ofIsBrouwerDegree d hd` is `d`. -/
@[simp] theorem ofIsBrouwerDegree_deg (d : (E → E) → Set E → E → ℤ) (hd : IsBrouwerDegree d) :
    (ofIsBrouwerDegree d hd).deg = d := rfl

end BrouwerDegreeTheory

end DegreeTheoryAxioms

section FundamentalProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [BrouwerDegreeTheory E]
variable {f g : E → E} {U U₁ U₂ W : Set E} {p a : E}

/-- Closure congruence for `brouwerDegree`: if `f` and `g` agree on `closure U`, then
`brouwerDegree f U p = brouwerDegree g U p`. -/
theorem brouwerDegree_congr_closure (hfg : Set.EqOn f g (closure U)) :
    brouwerDegree f U p = brouwerDegree g U p := BrouwerDegreeTheory.congr_closure hfg

/-- Closure congruence for `brouwerDegreeZero`: if `f` and `g` agree on `closure U`, then
`brouwerDegreeZero f U = brouwerDegreeZero g U`. -/
theorem brouwerDegreeZero_congr_closure (hfg : Set.EqOn f g (closure U)) :
    brouwerDegreeZero f U = brouwerDegreeZero g U := brouwerDegree_congr_closure hfg

/-- Normalization of `brouwerDegree`: for any bounded open set `U ⊆ E` and `p ∈ U`,
`brouwerDegree id U p = 1`. -/
theorem brouwerDegree_id (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hp : p ∈ U) :
    brouwerDegree id U p = 1 := BrouwerDegreeTheory.deg_id hU_open hU_bdd hp

/-- Normalization of `brouwerDegreeZero`: for any bounded open neighborhood `U ⊆ E` of `0`,
`brouwerDegreeZero id U = 1`. -/
theorem brouwerDegreeZero_id (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (h0 : (0 : E) ∈ U) : brouwerDegreeZero id U = 1 := brouwerDegree_id hU_open hU_bdd h0

/-- Weakened `±1` normalization: for any bounded open set `U ⊆ E` and `p ∈ U`,
`brouwerDegree id U p = 1 ∨ brouwerDegree id U p = -1`. -/
theorem brouwerDegree_id_eq_one_or_neg_one (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hp : p ∈ U) : brouwerDegree id U p = 1 ∨ brouwerDegree id U p = -1 :=
  Or.inl (brouwerDegree_id hU_open hU_bdd hp)

/-- Any map `f : E → E` that agrees with `id` on `closure U` has degree `1` at every `p ∈ U` for a
bounded open set `U`. -/
theorem brouwerDegree_eq_one_of_eqOn_id (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hp : p ∈ U) (hf : Set.EqOn f id (closure U)) : brouwerDegree f U p = 1 := by
  rw [brouwerDegree_congr_closure hf, brouwerDegree_id hU_open hU_bdd hp]

/-- Kronecker solution property: if `U ⊆ E` is open and bounded, `f` is continuous on `closure U`,
`p ∉ f '' frontier U`, and `brouwerDegree f U p ≠ 0`, then `p ∈ f '' U`. -/
theorem mem_image_of_brouwerDegree_ne_zero (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hp : p ∉ f '' frontier U)
    (hdeg : brouwerDegree f U p ≠ 0) : p ∈ f '' U :=
  BrouwerDegreeTheory.mem_image_of_deg_ne_zero hU_open hU_bdd hf hp hdeg

/-- Kronecker existence of solutions: if `U ⊆ E` is open and bounded, `f` is continuous on
`closure U`, `p ∉ f '' frontier U`, and `brouwerDegree f U p ≠ 0`, then there exists `x ∈ U` such
that `f x = p`. -/
theorem exists_mem_and_eq_of_brouwerDegree_ne_zero (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hp : p ∉ f '' frontier U) (hdeg : brouwerDegree f U p ≠ 0) : ∃ x ∈ U, f x = p :=
  mem_image_of_brouwerDegree_ne_zero hU_open hU_bdd hf hp hdeg

/-- Kronecker existence of zeros: if `U ⊆ E` is open and bounded, `f` is continuous on `closure U`,
`(0 : E) ∉ f '' frontier U`, and `brouwerDegreeZero f U ≠ 0`, then there exists `x ∈ U` such that
`f x = 0`. -/
theorem exists_mem_and_eq_zero_of_brouwerDegreeZero_ne_zero (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (h0 : (0 : E) ∉ f '' frontier U) (hdeg : brouwerDegreeZero f U ≠ 0) : ∃ x ∈ U, f x = 0 :=
  exists_mem_and_eq_of_brouwerDegree_ne_zero hU_open hU_bdd hf h0 hdeg

/-- Contrapositive vanishing: if `U` is open and bounded, `f` is continuous on `closure U`,
`p ∉ f '' frontier U`, and `p ∉ f '' U`, then `brouwerDegree f U p = 0`. -/
theorem brouwerDegree_eq_zero_of_notMem_image (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hp_fr : p ∉ f '' frontier U) (hp_U : p ∉ f '' U) :
    brouwerDegree f U p = 0 := by
  by_contra hne
  exact hp_U (mem_image_of_brouwerDegree_ne_zero hU_open hU_bdd hf hp_fr hne)

/-- If `U` is open and bounded, `f` is continuous on `closure U`, and `p ∉ f '' closure U`, then
`brouwerDegree f U p = 0`. -/
theorem brouwerDegree_eq_zero_of_notMem_image_closure (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hp : p ∉ f '' closure U) : brouwerDegree f U p = 0 :=
  brouwerDegree_eq_zero_of_notMem_image hU_open hU_bdd hf
    (fun h ↦ hp (Set.image_mono frontier_subset_closure h))
    (fun h ↦ hp (Set.image_mono subset_closure h))

/-- If `(f, U)` is an admissible pair and `f` has no zeros in `U`, then
`brouwerDegreeZero f U = 0`. -/
theorem brouwerDegreeZero_eq_zero_of_forall_ne_zero (h : IsAdmissiblePair f U)
    (hne : ∀ x ∈ U, f x ≠ 0) : brouwerDegreeZero f U = 0 := by
  refine brouwerDegree_eq_zero_of_notMem_image h.isOpen h.isBounded h.continuousOn
    h.notMem_image_frontier ?_
  rintro ⟨x, hx, hfx⟩
  exact hne x hx hfx

/-- The Brouwer degree on the empty open set is `0`. -/
@[simp, grind =] theorem brouwerDegree_empty (f : E → E) (p : E) :
    brouwerDegree f (∅ : Set E) p = 0 :=
  brouwerDegree_eq_zero_of_notMem_image isOpen_empty Bornology.isBounded_empty
    (by simp) (by simp [frontier_empty]) (by simp)

/-- The origin-specialized Brouwer degree on the empty open set is `0`. -/
@[simp, grind =] theorem brouwerDegreeZero_empty (f : E → E) :
    brouwerDegreeZero f (∅ : Set E) = 0 := brouwerDegree_empty f 0

/-- Domain additivity of `brouwerDegree`: for disjoint open subsets `U₁, U₂ ⊆ U` of a bounded open
set `U` such that `p ∉ f '' (closure U \ (U₁ ∪ U₂))`,
`brouwerDegree f U p = brouwerDegree f U₁ p + brouwerDegree f U₂ p`. -/
theorem brouwerDegree_add_of_disjoint (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hU₁_open : IsOpen U₁) (hU₂_open : IsOpen U₂)
    (hdisj : Disjoint U₁ U₂) (hU₁U : U₁ ⊆ U) (hU₂U : U₂ ⊆ U)
    (hp : p ∉ f '' (closure U \ (U₁ ∪ U₂))) :
    brouwerDegree f U p = brouwerDegree f U₁ p + brouwerDegree f U₂ p :=
  BrouwerDegreeTheory.deg_add_of_disjoint hU_open hU_bdd hf hU₁_open hU₂_open hdisj hU₁U hU₂U hp

/-- Domain additivity of `brouwerDegreeZero` over disjoint open subsets `U₁, U₂ ⊆ U`. -/
theorem brouwerDegreeZero_add_of_disjoint (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hU₁_open : IsOpen U₁) (hU₂_open : IsOpen U₂)
    (hdisj : Disjoint U₁ U₂) (hU₁U : U₁ ⊆ U) (hU₂U : U₂ ⊆ U)
    (h0 : (0 : E) ∉ f '' (closure U \ (U₁ ∪ U₂))) :
    brouwerDegreeZero f U = brouwerDegreeZero f U₁ + brouwerDegreeZero f U₂ :=
  brouwerDegree_add_of_disjoint hU_open hU_bdd hf hU₁_open hU₂_open hdisj hU₁U hU₂U h0

/-- Excision property of `brouwerDegree`: if `W ⊆ U` are open subsets of `E` with `U` bounded, `f`
is continuous on `closure U`, and `p ∉ f '' (closure U \ W)`, then
`brouwerDegree f U p = brouwerDegree f W p`. -/
theorem brouwerDegree_excision (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hW_open : IsOpen W) (hWU : W ⊆ U)
    (hp : p ∉ f '' (closure U \ W)) : brouwerDegree f U p = brouwerDegree f W p := by
  have h_add := brouwerDegree_add_of_disjoint hU_open hU_bdd hf hW_open isOpen_empty
    disjoint_bot_right hWU (Set.empty_subset U) (by simpa using hp)
  rw [h_add, brouwerDegree_empty, add_zero]

/-- Excision property of `brouwerDegreeZero`: if `W ⊆ U` are open subsets of `E` with `U` bounded,
`f` is continuous on `closure U`, and `(0 : E) ∉ f '' (closure U \ W)`, then
`brouwerDegreeZero f U = brouwerDegreeZero f W`. -/
theorem brouwerDegreeZero_excision (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hW_open : IsOpen W) (hWU : W ⊆ U)
    (h0 : (0 : E) ∉ f '' (closure U \ W)) : brouwerDegreeZero f U = brouwerDegreeZero f W :=
  brouwerDegree_excision hU_open hU_bdd hf hW_open hWU h0

/-- Excision preservation of nonzero degree around an isolated zero `a ∈ W ⊆ U`. -/
theorem brouwerDegreeZero_ne_zero_of_subset_of_forall_ne_zero
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hW_open : IsOpen W) (hWU : W ⊆ U) (haW : a ∈ W)
    (hne : ∀ z ∈ closure U \ {a}, f z ≠ 0) (hdeg : brouwerDegreeZero f U ≠ 0) :
    brouwerDegreeZero f W ≠ 0 :=
  (brouwerDegreeZero_excision hU_open hU_bdd hf hW_open hWU fun ⟨z, ⟨hz_cl, hz_not_W⟩, hfz⟩ ↦
    hne z ⟨hz_cl, fun hza ↦ hz_not_W (hza ▸ haW)⟩ hfz).symm.trans_ne hdeg

/-- Additivity of `brouwerDegree` on the union of two disjoint bounded open sets `U₁` and `U₂`. -/
theorem brouwerDegree_union_of_disjoint (hU₁_open : IsOpen U₁) (hU₂_open : IsOpen U₂)
    (hU₁_bdd : Bornology.IsBounded U₁) (hU₂_bdd : Bornology.IsBounded U₂)
    (hdisj : Disjoint U₁ U₂) (hf : ContinuousOn f (closure (U₁ ∪ U₂)))
    (hp₁ : p ∉ f '' frontier U₁) (hp₂ : p ∉ f '' frontier U₂) :
    brouwerDegree f (U₁ ∪ U₂) p = brouwerDegree f U₁ p + brouwerDegree f U₂ p := by
  apply brouwerDegree_add_of_disjoint (hU₁_open.union hU₂_open) (hU₁_bdd.union hU₂_bdd) hf
    hU₁_open hU₂_open hdisj Set.subset_union_left Set.subset_union_right
  rintro ⟨x, ⟨hx_cl, hx_not_union⟩, rfl⟩
  rw [closure_union] at hx_cl
  rcases hx_cl with hx₁ | hx₂
  · exact hp₁ ⟨x, ⟨hx₁, by rw [hU₁_open.interior_eq]; exact fun hx ↦ hx_not_union (Or.inl hx)⟩, rfl⟩
  · exact hp₂ ⟨x, ⟨hx₂, by rw [hU₂_open.interior_eq]; exact fun hx ↦ hx_not_union (Or.inr hx)⟩, rfl⟩

/-- Additivity of `brouwerDegree` over a finite union of pairwise disjoint bounded open sets. -/
theorem brouwerDegree_biUnion_of_pairwiseDisjoint {ι : Type*} (s : Finset ι) (V : ι → Set E)
    (hV_open : ∀ i ∈ s, IsOpen (V i)) (hV_bdd : ∀ i ∈ s, Bornology.IsBounded (V i))
    (hdisj : (s : Set ι).PairwiseDisjoint V) (hf : ContinuousOn f (closure (⋃ i ∈ s, V i)))
    (hp : ∀ i ∈ s, p ∉ f '' frontier (V i)) :
    brouwerDegree f (⋃ i ∈ s, V i) p = ∑ i ∈ s, brouwerDegree f (V i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    rw [Finset.forall_mem_insert] at hV_open hV_bdd hp
    rw [Finset.set_biUnion_insert] at hf ⊢
    have hdisj_₀s : Disjoint (V i₀) (⋃ i ∈ s, V i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hdisj (Finset.mem_insert_self i₀ s)
        (Finset.mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi hi₀).symm
    have h_adm_s : IsAdmissibleTriple f (⋃ i ∈ s, V i) p :=
      isAdmissibleTriple_biUnion s V hV_open.2 hV_bdd.2
        (hf.mono (closure_mono Set.subset_union_right)) hp.2
    rw [Finset.sum_insert hi₀, brouwerDegree_union_of_disjoint hV_open.1 h_adm_s.isOpen
      hV_bdd.1 h_adm_s.isBounded hdisj_₀s hf hp.1 h_adm_s.notMem_image_frontier,
      ih hV_open.2 hV_bdd.2 (hdisj.subset (Finset.subset_insert i₀ s)) h_adm_s.continuousOn hp.2]

/-- Finite additivity with excision: if `{V i}_{i ∈ s}` is a finite family of pairwise disjoint
open subsets of a bounded open set `U` and `p ∉ f '' (closure U \ ⋃ i ∈ s, V i)`, then
`brouwerDegree f U p = ∑ i ∈ s, brouwerDegree f (V i) p`. -/
theorem brouwerDegree_eq_sum_of_pairwiseDisjoint {ι : Type*} (s : Finset ι) (V : ι → Set E)
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hV_open : ∀ i ∈ s, IsOpen (V i)) (hVU : ∀ i ∈ s, V i ⊆ U)
    (hdisj : (s : Set ι).PairwiseDisjoint V) (hp : p ∉ f '' (closure U \ ⋃ i ∈ s, V i)) :
    brouwerDegree f U p = ∑ i ∈ s, brouwerDegree f (V i) p := by
  have hW_open : IsOpen (⋃ i ∈ s, V i) := isOpen_biUnion hV_open
  have hWU : (⋃ i ∈ s, V i) ⊆ U := Set.iUnion₂_subset hVU
  rw [brouwerDegree_excision hU_open hU_bdd hf hW_open hWU hp]
  apply brouwerDegree_biUnion_of_pairwiseDisjoint s V hV_open
    (fun i hi ↦ hU_bdd.subset (hVU i hi)) hdisj (hf.mono (closure_mono hWU))
  rintro i hi ⟨x, hx_fr, rfl⟩
  refine hp ⟨x, ⟨closure_mono (hVU i hi) hx_fr.1, ?_⟩, rfl⟩
  rw [Set.mem_iUnion₂]
  rintro ⟨j, hj, hxj⟩
  by_cases hij : i = j
  · subst hij; exact hx_fr.2 ((hV_open i hi).interior_eq.symm ▸ hxj)
  · exact Set.disjoint_left.mp ((hdisj hi hj hij).closure_left (hV_open j hj)) hx_fr.1 hxj

end FundamentalProperties

section HomotopyAndPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [BrouwerDegreeTheory E]
variable {f g : E → E} {U : Set E} {p : E}

/-- Homotopy invariance of `brouwerDegree`: along a continuous homotopy `H` on
`Set.Icc 0 1 ×ˢ closure U` and continuous target curve `y` on `Set.Icc 0 1` avoiding
`H t '' frontier U`, `brouwerDegree (H t) U (y t) = brouwerDegree (H 0) U (y 0)`. -/
theorem brouwerDegree_homotopy_invariant {H : ℝ → E → E} {y : ℝ → E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hH : ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure U))
    (hy : ContinuousOn y (Set.Icc 0 1)) (h_fr : ∀ t ∈ Set.Icc 0 1, y t ∉ H t '' frontier U)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : brouwerDegree (H t) U (y t) = brouwerDegree (H 0) U (y 0) :=
  BrouwerDegreeTheory.deg_homotopy_invariant hU_open hU_bdd hH hy h_fr t ht

/-- Along any admissible homotopy `(H, y)` on `U`,
`brouwerDegree (H t) U (y t) = brouwerDegree (H 0) U (y 0)` for all `t ∈ Set.Icc 0 1`. -/
theorem IsAdmissibleHomotopy.brouwerDegree_eq {H : ℝ → E → E} {y : ℝ → E}
    (h : IsAdmissibleHomotopy H U y) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    brouwerDegree (H t) U (y t) = brouwerDegree (H 0) U (y 0) :=
  brouwerDegree_homotopy_invariant h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 ht

/-- Endpoint homotopy invariance for an admissible homotopy `(H, y)` on `U`:
`brouwerDegree (H 1) U (y 1) = brouwerDegree (H 0) U (y 0)`. -/
theorem IsAdmissibleHomotopy.brouwerDegree_one_eq_zero {H : ℝ → E → E} {y : ℝ → E}
    (h : IsAdmissibleHomotopy H U y) : brouwerDegree (H 1) U (y 1) = brouwerDegree (H 0) U (y 0) :=
  h.brouwerDegree_eq (Set.right_mem_Icc.mpr zero_le_one)

/-- Endpoint homotopy invariance of `brouwerDegree` at `t = 1` vs `t = 0`. -/
lemma brouwerDegree_homotopy_invariant_one {H : ℝ → E → E} {y : ℝ → E}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hH : ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure U))
    (hy : ContinuousOn y (Set.Icc 0 1)) (h_fr : ∀ t ∈ Set.Icc 0 1, y t ∉ H t '' frontier U) :
    brouwerDegree (H 1) U (y 1) = brouwerDegree (H 0) U (y 0) :=
  brouwerDegree_homotopy_invariant hU_open hU_bdd hH hy h_fr (Set.right_mem_Icc.mpr zero_le_one)

/-- Target translation invariance of `brouwerDegree`: for any `c : E`,
`brouwerDegree (fun x ↦ f x + c) U (p + c) = brouwerDegree f U p`. -/
theorem brouwerDegree_add_const (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hp : p ∉ f '' frontier U) (c : E) :
    brouwerDegree (fun x ↦ f x + c) U (p + c) = brouwerDegree f U p := by
  let H : ℝ → E → E := fun t x ↦ f x + t • c
  let y : ℝ → E := fun t ↦ p + t • c
  have hf' : ContinuousOn (fun q : ℝ × E ↦ f q.2) (Set.Icc 0 1 ×ˢ closure U) :=
    hf.comp continuousOn_snd fun _ hq ↦ hq.2
  have hH : ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure U) :=
    hf'.add (continuousOn_fst.smul continuousOn_const)
  have hy : ContinuousOn y (Set.Icc 0 1) :=
    continuousOn_const.add (continuousOn_id.smul continuousOn_const)
  have h_fr : ∀ t ∈ Set.Icc 0 1, y t ∉ H t '' frontier U := by
    rintro t _ ⟨x, hx, hEq⟩; exact hp ⟨x, hx, add_right_cancel hEq⟩
  simpa [H, y] using brouwerDegree_homotopy_invariant_one hU_open hU_bdd hH hy h_fr

/-- Translation of the target value to the origin:
`brouwerDegree (fun x ↦ f x - p) U 0 = brouwerDegree f U p`. -/
theorem brouwerDegree_sub_const (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hp : p ∉ f '' frontier U) :
    brouwerDegree (fun x ↦ f x - p) U 0 = brouwerDegree f U p := by
  simpa [sub_eq_add_neg] using brouwerDegree_add_const hU_open hU_bdd hf hp (-p)

/-- Reduction of `brouwerDegree f U p` to `brouwerDegreeZero (affineShift f p) U`. -/
theorem brouwerDegreeZero_affineShift (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hp : p ∉ f '' frontier U) :
    brouwerDegreeZero (affineShift f p) U = brouwerDegree f U p :=
  brouwerDegree_sub_const hU_open hU_bdd hf hp

/-- An admissible straight-line homotopy `AdmissibleLinearHomotopy f g U p` implies
`brouwerDegree g U p = brouwerDegree f U p`. -/
theorem AdmissibleLinearHomotopy.brouwerDegree_eq (h : AdmissibleLinearHomotopy f g U p) :
    brouwerDegree g U p = brouwerDegree f U p := by
  have h1 := h.isAdmissibleHomotopy.brouwerDegree_one_eq_zero
  rwa [linearHomotopy_one, linearHomotopy_zero] at h1

/-- Straight-line homotopy invariance: if `(1 - t) • f x + t • g x ≠ p` for all
`t ∈ Set.Icc 0 1` and `x ∈ frontier U`, then `brouwerDegree g U p = brouwerDegree f U p`. -/
theorem brouwerDegree_eq_of_straightLine_notMem_frontier (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hg : ContinuousOn g (closure U))
    (h_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier U, (1 - t) • f x + t • g x ≠ p) :
    brouwerDegree g U p = brouwerDegree f U p :=
  AdmissibleLinearHomotopy.brouwerDegree_eq ⟨hU_open, hU_bdd, hf, hg, h_seg⟩

/-- Boundary determination of `brouwerDegree`: if `f` and `g` are continuous on `closure U` for a
bounded open set `U`, `p ∉ f '' frontier U`, and `f` agrees with `g` on `frontier U`, then
`brouwerDegree f U p = brouwerDegree g U p`. -/
theorem brouwerDegree_eq_of_eq_on_frontier (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hg : ContinuousOn g (closure U))
    (hp : p ∉ f '' frontier U) (hfg : Set.EqOn f g (frontier U)) :
    brouwerDegree f U p = brouwerDegree g U p :=
  (admissibleLinearHomotopy_of_eq_on_frontier hU_open hU_bdd hf hg hp hfg).brouwerDegree_eq.symm

/-- Boundary determination of `brouwerDegreeZero`: if `f` and `g` agree on `frontier U` and
`(0 : E) ∉ f '' frontier U`, then `brouwerDegreeZero f U = brouwerDegreeZero g U`. -/
theorem brouwerDegreeZero_eq_of_eq_on_frontier (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hg : ContinuousOn g (closure U)) (h0 : (0 : E) ∉ f '' frontier U)
    (hfg : Set.EqOn f g (frontier U)) : brouwerDegreeZero f U = brouwerDegreeZero g U :=
  brouwerDegree_eq_of_eq_on_frontier hU_open hU_bdd hf hg h0 hfg

/-- Poincaré–Bohl / Rouché boundary perturbation invariance: if `f` and `g` are continuous on
`closure U` for a bounded open set `U` and `‖g x - f x‖ < ‖f x - p‖` for all `x ∈ frontier U`,
then `brouwerDegree g U p = brouwerDegree f U p`. -/
theorem brouwerDegree_eq_of_norm_sub_lt_on_frontier (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hg : ContinuousOn g (closure U)) (h_lt : ∀ x ∈ frontier U, ‖g x - f x‖ < ‖f x - p‖) :
    brouwerDegree g U p = brouwerDegree f U p :=
  (admissibleLinearHomotopy_of_norm_sub_lt_on_frontier hU_open hU_bdd hf hg h_lt).brouwerDegree_eq

/-- Origin-specialized Rouché boundary perturbation invariance: if `‖g x - f x‖ < ‖f x‖` for all
`x ∈ frontier U`, then `brouwerDegreeZero g U = brouwerDegreeZero f U`. -/
theorem brouwerDegreeZero_eq_of_norm_sub_lt_on_frontier (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hg : ContinuousOn g (closure U)) (h_lt : ∀ x ∈ frontier U, ‖g x - f x‖ < ‖f x‖) :
    brouwerDegreeZero g U = brouwerDegreeZero f U := by
  refine brouwerDegree_eq_of_norm_sub_lt_on_frontier hU_open hU_bdd hf hg fun x hx ↦ ?_
  simpa using h_lt x hx

/-- Rouché perturbation invariance on an open ball `Metric.ball x₀ r` (`0 < r`): if `f` and `g`
are continuous on `closure (Metric.ball x₀ r)` and `‖g x - f x‖ < ‖f x - p‖` on the bounding
sphere `Metric.sphere x₀ r`, then
`brouwerDegree g (Metric.ball x₀ r) p = brouwerDegree f (Metric.ball x₀ r) p`. -/
theorem brouwerDegree_ball_eq_of_norm_sub_lt_on_sphere {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closure (Metric.ball x₀ r)))
    (hg : ContinuousOn g (closure (Metric.ball x₀ r)))
    (h_lt : ∀ x ∈ Metric.sphere x₀ r, ‖g x - f x‖ < ‖f x - p‖) :
    brouwerDegree g (Metric.ball x₀ r) p = brouwerDegree f (Metric.ball x₀ r) p := by
  apply brouwerDegree_eq_of_norm_sub_lt_on_frontier Metric.isOpen_ball Metric.isBounded_ball hf hg
  rw [frontier_ball x₀ hr.ne']
  exact h_lt

/-- Existence of solutions under small boundary perturbations: if `brouwerDegree f U p ≠ 0` and
`‖g x - f x‖ < ‖f x - p‖` on `frontier U`, then `g` attains `p` in `U`. -/
theorem exists_mem_and_eq_of_norm_sub_lt_on_frontier (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hg : ContinuousOn g (closure U)) (hdeg : brouwerDegree f U p ≠ 0)
    (h_lt : ∀ x ∈ frontier U, ‖g x - f x‖ < ‖f x - p‖) : ∃ z ∈ U, g z = p := by
  have hg_fr : p ∉ g '' frontier U := notMem_image_frontier_right_of_norm_sub_lt_on_frontier h_lt
  have hdeg_g : brouwerDegree g U p ≠ 0 := by
    rw [brouwerDegree_eq_of_norm_sub_lt_on_frontier hU_open hU_bdd hf hg h_lt]; exact hdeg
  exact exists_mem_and_eq_of_brouwerDegree_ne_zero hU_open hU_bdd hg hg_fr hdeg_g

/-- Existence of zeros under small boundary perturbations: if `brouwerDegreeZero f U ≠ 0` and
`‖g x - f x‖ < ‖f x‖` on `frontier U`, then `g` has a zero in `U`. -/
theorem exists_mem_and_eq_zero_of_norm_sub_lt_on_frontier (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hg : ContinuousOn g (closure U)) (hdeg : brouwerDegreeZero f U ≠ 0)
    (h_lt : ∀ x ∈ frontier U, ‖g x - f x‖ < ‖f x‖) : ∃ z ∈ U, g z = 0 := by
  refine exists_mem_and_eq_of_norm_sub_lt_on_frontier hU_open hU_bdd hf hg hdeg fun x hx ↦ ?_
  simpa using h_lt x hx

/-- Parametric continuity invariance of `brouwerDegree` over an undirected closed interval
`Set.uIcc α₀ α₁`. -/
theorem brouwerDegree_parametric_invariance {F : ℝ → E → E} {y : ℝ → E} {α₀ α₁ : ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hF : ContinuousOn (Function.uncurry F) (Set.uIcc α₀ α₁ ×ˢ closure U))
    (hy : ContinuousOn y (Set.uIcc α₀ α₁))
    (h_fr : ∀ α ∈ Set.uIcc α₀ α₁, y α ∉ F α '' frontier U) :
    brouwerDegree (F α₁) U (y α₁) = brouwerDegree (F α₀) U (y α₀) := by
  let γ : ℝ → ℝ := fun t ↦ (1 - t) * α₀ + t * α₁
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_maps : Set.MapsTo γ (Set.Icc 0 1) (Set.uIcc α₀ α₁) := by
    intro t ⟨ht0, ht1⟩
    rcases le_total α₀ α₁ with hle | hle
    · rw [Set.uIcc_of_le hle]; exact ⟨by nlinarith, by nlinarith⟩
    · rw [Set.uIcc_of_ge hle]; exact ⟨by nlinarith, by nlinarith⟩
  let H : ℝ → E → E := fun t x ↦ F (γ t) x
  let y' : ℝ → E := fun t ↦ y (γ t)
  have h_prod : ContinuousOn (fun q : ℝ × E ↦ (γ q.1, q.2)) (Set.Icc 0 1 ×ˢ closure U) :=
    (hγ_cont.continuousOn.comp continuousOn_fst (Set.mapsTo_univ _ _)).prodMk continuousOn_snd
  have hH : ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure U) :=
    hF.comp h_prod fun ⟨_, _⟩ ⟨ht, hx⟩ ↦ ⟨hγ_maps ht, hx⟩
  have hy' : ContinuousOn y' (Set.Icc 0 1) := hy.comp hγ_cont.continuousOn hγ_maps
  have h_fr' : ∀ t ∈ Set.Icc 0 1, y' t ∉ H t '' frontier U :=
    fun t ht ↦ h_fr (γ t) (hγ_maps ht)
  simpa [H, y', γ] using brouwerDegree_homotopy_invariant_one hU_open hU_bdd hH hy' h_fr'

/-- Parametric continuity invariance of `brouwerDegree` with a fixed target point `p` along
`Set.uIcc α₀ α₁`. -/
theorem brouwerDegree_parametric_invariance_const {F : ℝ → E → E} {α₀ α₁ : ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hF : ContinuousOn (Function.uncurry F) (Set.uIcc α₀ α₁ ×ˢ closure U))
    (h_fr : ∀ α ∈ Set.uIcc α₀ α₁, p ∉ F α '' frontier U) :
    brouwerDegree (F α₁) U p = brouwerDegree (F α₀) U p :=
  brouwerDegree_parametric_invariance hU_open hU_bdd hF continuousOn_const h_fr

end HomotopyAndPerturbation

end Dynamics
