module

public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Cone Span Banach Space `ConeSpan X`

This module constructs the linear span `coneSpanSubmodule X = X_+ - X_+` of the positive cone of
an ordered real normed space `X`, the density typeclass `HasDenseConeSpan X`, and the ordered
Banach space `ConeSpan X` endowed with the infimal decomposition norm
`‖x‖ = inf {‖y‖ + ‖z‖ : 0 ≤ y, 0 ≤ z, x = y - z}`.

## Main declarations

- `coneSpanSubmodule`, `coneSpanSubmodule_def`, `mem_coneSpanSubmodule_iff`,
  `coneSpanSubmodule_eq_span_nonneg`: the linear span of the positive cone realized as `X_+ - X_+`.
- `HasDenseConeSpan`, `hasDenseConeSpan_iff`, `HasDenseConeSpan.of_isGeneratingCone`,
  `HasDenseConeSpan.of_lattice`: density of the cone span in `X`.
- `ConeSpan`, `ConeSpan.val`, `ConeSpan.mk`, `ConeSpan.ofNonneg`, `ConeSpan.ext`,
  `ConeSpan.instPreorder`, `ConeSpan.instPartialOrder`, `ConeSpan.instAddCommGroup`,
  `ConeSpan.instModule`, `ConeSpan.instIsOrderedAddMonoid`, `ConeSpan.instIsOrderedModule`,
  `ConeSpan.isGeneratingCone`: algebraic and order structure of `ConeSpan X`.
- `ConeSpan.decompNormSet`, `ConeSpan.instNorm`, `ConeSpan.norm_def`,
  `ConeSpan.norm_le_norm_add_norm`, `ConeSpan.norm_val_le`, `ConeSpan.norm_eq_of_nonneg`,
  `ConeSpan.instNormedAddCommGroup`, `ConeSpan.instNormedSpace`, `ConeSpan.valCLM`,
  `ConeSpan.valCLM_injective`, `ConeSpan.isBipositiveLinearMap_valCLM`,
  `ConeSpan.norm_valCLM_le_one`, `ConeSpan.hasDenseConeSpan_iff_denseRange_valCLM`,
  `ConeSpan.isClosed_nonneg`, `ConeSpan.instOrderClosedTopology`, `ConeSpan.isNormalCone`,
  `ConeSpan.completeSpace_of_isClosed_nonneg`, `ConeSpan.instCompleteSpace`,
  `ConeSpan.equivOfIsGeneratingCone`, `ConeSpan.exists_tendsto_of_monotone_of_tendsto_val`:
  normed and Banach space structure of `ConeSpan X`, equivalence with `X` when the cone is
  closed and generating, and convergence of monotone nets.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Pointwise

/-! ### The Cone Span Submodule and Density Typeclass -/

section ConeSpanSubmodule

variable (X : Type*) [AddCommGroup X] [Preorder X] [IsOrderedAddMonoid X]
  [Module ℝ X] [PosSMulMono ℝ X]

/-- The linear span of the positive cone `X_+`, realized concretely as `X_+ - X_+`. -/
def coneSpanSubmodule : Submodule ℝ X where
  carrier := {x : X | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z}
  zero_mem' := ⟨0, 0, le_rfl, le_rfl, (sub_zero 0).symm⟩
  add_mem' := by
    rintro _ _ ⟨y₁, z₁, hy₁, hz₁, rfl⟩ ⟨y₂, z₂, hy₂, hz₂, rfl⟩
    exact ⟨y₁ + y₂, z₁ + z₂, add_nonneg hy₁ hy₂, add_nonneg hz₁ hz₂, by abel⟩
  smul_mem' := by
    rintro c _ ⟨y, z, hy, hz, rfl⟩
    rcases le_total 0 c with hc | hc
    · exact ⟨c • y, c • z, smul_nonneg hc hy, smul_nonneg hc hz, smul_sub c y z⟩
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      refine ⟨(-c) • z, (-c) • y, smul_nonneg hnc hz, smul_nonneg hnc hy, ?_⟩
      rw [neg_smul, neg_smul, sub_neg_eq_add, neg_add_eq_sub, smul_sub]

theorem coneSpanSubmodule_def :
    (coneSpanSubmodule X : Set X) = {x : X | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z} := rfl

/-- `coneSpanSubmodule X` equals the `ℝ`-linear span of `{x : X | 0 ≤ x}`. -/
theorem coneSpanSubmodule_eq_span_nonneg :
    coneSpanSubmodule X = Submodule.span ℝ {x : X | 0 ≤ x} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun x hx ↦ ⟨x, 0, hx, le_rfl, (sub_zero x).symm⟩)
  rintro x ⟨y, z, hy, hz, rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span hy) (Submodule.subset_span hz)

end ConeSpanSubmodule

@[simp, grind =]
theorem mem_coneSpanSubmodule_iff {X : Type*} [AddCommGroup X] [Preorder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {x : X} :
    x ∈ coneSpanSubmodule X ↔ ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z := Iff.rfl

/-- Typeclass asserting that the cone span `X_+ - X_+` is dense in `X`. This is the exact
condition ensuring that the dual wedge on `OrderedDual X` is pointed (turning `OrderedDual X` into
a `PartialOrder`). -/
class HasDenseConeSpan (X : Type*) [TopologicalSpace X] [AddCommGroup X] [Preorder X] : Prop where
  /-- The set of differences of nonnegative elements is dense in `X`. -/
  dense_coneSpan : Dense {x : X | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z}

@[simp, grind =]
theorem hasDenseConeSpan_iff (X : Type*) [TopologicalSpace X] [AddCommGroup X] [Preorder X] :
    HasDenseConeSpan X ↔ Dense {x : X | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z} :=
  ⟨fun h ↦ h.dense_coneSpan, fun h ↦ ⟨h⟩⟩

theorem HasDenseConeSpan.of_isGeneratingCone {X : Type*} [TopologicalSpace X] [AddCommGroup X]
    [Preorder X] (hgen : IsGeneratingCone X) : HasDenseConeSpan X :=
  ⟨by
    have huniv : {x : X | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z} = univ := eq_univ_of_forall hgen
    rw [huniv]
    exact dense_univ⟩

instance HasDenseConeSpan.of_lattice (X : Type*) [TopologicalSpace X] [AddCommGroup X]
    [Lattice X] [IsOrderedAddMonoid X] : HasDenseConeSpan X :=
  HasDenseConeSpan.of_isGeneratingCone (IsGeneratingCone.of_lattice X)

/-! ### The Banach Space `ConeSpan X` -/

/-- The cone span `span(X_+) = X_+ - X_+` as a type synonym carrying its own infimal
decomposition norm `‖x‖ = inf {‖y‖ + ‖z‖ : 0 ≤ y, 0 ≤ z, x = y - z}` without conflicting with
the subtype norm on `X`. -/
def ConeSpan (X : Type*) [AddCommGroup X] [Preorder X] : Type _ :=
  {x : X // ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z}

namespace ConeSpan

section Basic

variable {X : Type*} [AddCommGroup X] [Preorder X]

/-- Underlying vector in `X` of an element of `ConeSpan X`. -/
def val (u : ConeSpan X) : X := Subtype.val u

/-- Construct an element of `ConeSpan X` from `x : X` and a decomposition witness. -/
def mk (x : X) (hx : ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z) : ConeSpan X := ⟨x, hx⟩

/-- Embed a nonnegative vector `0 ≤ x` into `ConeSpan X`. -/
def ofNonneg (x : X) (hx : 0 ≤ x) : ConeSpan X :=
  ⟨x, x, 0, hx, le_rfl, (sub_zero x).symm⟩

theorem val_mem (u : ConeSpan X) : ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ u.val = y - z := u.2

@[ext]
theorem ext {u v : ConeSpan X} (h : u.val = v.val) : u = v := Subtype.ext h

@[simp, grind =]
theorem val_mk (x : X) (hx : ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z) : (mk x hx).val = x := rfl

@[simp, grind =]
theorem val_ofNonneg (x : X) (hx : 0 ≤ x) : (ofNonneg x hx).val = x := rfl

/-- Preorder on `ConeSpan X` induced from `X`. -/
instance instPreorder : Preorder (ConeSpan X) := Preorder.lift val

@[simp, grind =]
theorem le_iff {u v : ConeSpan X} : u ≤ v ↔ u.val ≤ v.val := Iff.rfl

/-- Partial order on `ConeSpan X` induced from `PartialOrder X`. -/
instance instPartialOrder {Y : Type*} [AddCommGroup Y] [PartialOrder Y] :
    PartialOrder (ConeSpan Y) :=
  { toPreorder := instPreorder
    le_antisymm := fun _ _ huv hvu ↦ ext (le_antisymm huv hvu) }

end Basic

section Algebra

variable {X : Type*} [AddCommGroup X] [Preorder X] [IsOrderedAddMonoid X]

/-- Additive commutative group structure on `ConeSpan X` inherited from `X`. -/
instance instAddCommGroup : AddCommGroup (ConeSpan X) where
  zero := mk 0 ⟨0, 0, le_rfl, le_rfl, (sub_zero 0).symm⟩
  add u v := mk (u.val + v.val) <| by
    obtain ⟨y₁, z₁, hy₁, hz₁, h1⟩ := u.val_mem
    obtain ⟨y₂, z₂, hy₂, hz₂, h2⟩ := v.val_mem
    exact ⟨y₁ + y₂, z₁ + z₂, add_nonneg hy₁ hy₂, add_nonneg hz₁ hz₂, by rw [h1, h2]; abel⟩
  neg u := mk (-u.val) <| by
    obtain ⟨y, z, hy, hz, h⟩ := u.val_mem
    exact ⟨z, y, hz, hy, by rw [h, neg_sub]⟩
  sub u v := mk (u.val - v.val) <| by
    obtain ⟨y₁, z₁, hy₁, hz₁, h1⟩ := u.val_mem
    obtain ⟨y₂, z₂, hy₂, hz₂, h2⟩ := v.val_mem
    exact ⟨y₁ + z₂, z₁ + y₂, add_nonneg hy₁ hz₂, add_nonneg hz₁ hy₂, by rw [h1, h2]; abel⟩
  nsmul n u := mk (n • u.val) <| by
    obtain ⟨y, z, hy, hz, h⟩ := u.val_mem
    exact ⟨n • y, n • z, nsmul_nonneg hy n, nsmul_nonneg hz n, by rw [h, smul_sub]⟩
  zsmul n u := mk (n • u.val) <| by
    obtain ⟨y, z, hy, hz, h⟩ := u.val_mem
    cases n with
    | ofNat k =>
      exact ⟨k • y, k • z, nsmul_nonneg hy k, nsmul_nonneg hz k, by simp [h, smul_sub]⟩
    | negSucc k =>
      refine ⟨(k + 1) • z, (k + 1) • y, nsmul_nonneg hz _, nsmul_nonneg hy _, ?_⟩
      simp only [negSucc_zsmul, h, smul_sub]
      abel
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  add_comm _ _ := ext (add_comm _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n u := ext <| by
    change ((n + 1 : ℕ) : ℤ) • u.val = (n : ℤ) • u.val + u.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n u := ext <| by
    change Int.negSucc n • u.val = -(((n + 1 : ℕ) : ℤ) • u.val)
    rw [negSucc_zsmul, natCast_zsmul]

@[simp, grind =] theorem val_zero : (0 : ConeSpan X).val = 0 := rfl
@[simp, grind =] theorem val_add (u v : ConeSpan X) : (u + v).val = u.val + v.val := rfl
@[simp, grind =] theorem val_neg (u : ConeSpan X) : (-u).val = -u.val := rfl
@[simp, grind =] theorem val_sub (u v : ConeSpan X) : (u - v).val = u.val - v.val := rfl

@[grind =]
theorem nonneg_iff {u : ConeSpan X} : 0 ≤ u ↔ 0 ≤ u.val := Iff.rfl

/-- Translation-invariant ordered additive monoid structure on `ConeSpan X`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (ConeSpan X) where
  add_le_add_left _ _ h c := by
    change _ + c.val ≤ _ + c.val
    exact add_le_add_left (le_iff.mp h) c.val

/-- The cone of `ConeSpan X` is always generating. -/
theorem isGeneratingCone : IsGeneratingCone (ConeSpan X) := fun u ↦ by
  obtain ⟨y, z, hy, hz, h⟩ := u.val_mem
  exact ⟨ofNonneg y hy, ofNonneg z hz, nonneg_iff.mpr hy, nonneg_iff.mpr hz, ext h⟩

variable [Module ℝ X] [PosSMulMono ℝ X]

/-- Real vector space structure on `ConeSpan X` inherited from `X`. -/
instance instModule : Module ℝ (ConeSpan X) where
  smul c u := mk (c • u.val) <| by
    obtain ⟨y, z, hy, hz, h⟩ := u.val_mem
    rcases le_total 0 c with hc | hc
    · exact ⟨c • y, c • z, smul_nonneg hc hy, smul_nonneg hc hz, by rw [h, smul_sub]⟩
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      refine ⟨(-c) • z, (-c) • y, smul_nonneg hnc hz, smul_nonneg hnc hy, ?_⟩
      rw [h, neg_smul, neg_smul, sub_neg_eq_add, neg_add_eq_sub, smul_sub]
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

@[simp, grind =]
theorem val_smul (c : ℝ) (u : ConeSpan X) : (c • u).val = c • u.val := rfl

/-- Ordered real module structure on `ConeSpan X` (supplying `PosSMulMono` and `SMulPosMono`). -/
instance instIsOrderedModule : IsOrderedModule ℝ (ConeSpan X) where
  smul_le_smul_of_nonneg_left c hc u v h := by
    change c • u.val ≤ c • v.val
    exact smul_le_smul_of_nonneg_left (le_iff.mp h) hc
  smul_le_smul_of_nonneg_right u hu a b hab := by
    change a • u.val ≤ b • u.val
    rw [← sub_nonneg, ← sub_smul]
    exact smul_nonneg (sub_nonneg.mpr hab) hu

end Algebra

section NormDef

variable {X : Type*} [NormedAddCommGroup X] [Preorder X]

/-- The set `{‖y‖ + ‖z‖ | 0 ≤ y, 0 ≤ z, u.val = y - z}` defining the cone-span norm of `u`. -/
def decompNormSet (u : ConeSpan X) : Set ℝ :=
  {r : ℝ | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ u.val = y - z ∧ r = ‖y‖ + ‖z‖}

theorem decompNormSet_nonempty (u : ConeSpan X) : (decompNormSet u).Nonempty := by
  obtain ⟨y, z, hy, hz, h⟩ := u.val_mem
  exact ⟨‖y‖ + ‖z‖, y, z, hy, hz, h, rfl⟩

theorem decompNormSet_bddBelow (u : ConeSpan X) : BddBelow (decompNormSet u) :=
  ⟨‖u.val‖, fun _ ⟨y, z, _, _, huv, hr⟩ ↦ hr ▸ huv ▸ norm_sub_le y z⟩

/-- The infimal decomposition norm on `ConeSpan X`. -/
noncomputable instance instNorm : Norm (ConeSpan X) where
  norm u := sInf (decompNormSet u)

theorem norm_def (u : ConeSpan X) :
    ‖u‖ = sInf {r : ℝ | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ u.val = y - z ∧ r = ‖y‖ + ‖z‖} := rfl

/-- Upper bound on `‖u‖` from any positive decomposition `u.val = y - z`. -/
theorem norm_le_norm_add_norm {u : ConeSpan X} {y z : X} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : u.val = y - z) : ‖u‖ ≤ ‖y‖ + ‖z‖ :=
  csInf_le (decompNormSet_bddBelow u) ⟨y, z, hy, hz, h, rfl⟩

/-- The ambient norm is always bounded by the cone-span norm: `‖u.val‖ ≤ ‖u‖`. -/
theorem norm_val_le (u : ConeSpan X) : ‖u.val‖ ≤ ‖u‖ :=
  le_csInf (decompNormSet_nonempty u) fun _ ⟨y, z, _, _, huv, hr⟩ ↦ hr ▸ huv ▸ norm_sub_le y z

variable [IsOrderedAddMonoid X]

/-- On the positive cone of `ConeSpan X`, the cone-span norm coincides with the ambient norm. -/
theorem norm_eq_of_nonneg {u : ConeSpan X} (hu : 0 ≤ u) : ‖u‖ = ‖u.val‖ := by
  refine le_antisymm ?_ (norm_val_le u)
  simpa using norm_le_norm_add_norm (u := u) (y := u.val) (z := 0) (nonneg_iff.mp hu) le_rfl
    (sub_zero u.val).symm

private lemma norm_neg_eq (u : ConeSpan X) : ‖-u‖ = ‖u‖ := by
  change sInf (decompNormSet (-u)) = sInf (decompNormSet u)
  congr 1
  ext r
  constructor
  · rintro ⟨y, z, hy, hz, h, rfl⟩
    exact ⟨z, y, hz, hy, by simpa [neg_sub] using congrArg Neg.neg h, add_comm _ _⟩
  · rintro ⟨y, z, hy, hz, h, rfl⟩
    exact ⟨z, y, hz, hy, by rw [val_neg, h, neg_sub], add_comm _ _⟩

private lemma norm_add_le_aux (u v : ConeSpan X) : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r₁, ⟨y₁, z₁, hy₁, hz₁, h1, rfl⟩, hr₁⟩ :=
    exists_lt_of_csInf_lt (decompNormSet_nonempty u) (lt_add_of_pos_right ‖u‖ (half_pos hε))
  obtain ⟨r₂, ⟨y₂, z₂, hy₂, hz₂, h2, rfl⟩, hr₂⟩ :=
    exists_lt_of_csInf_lt (decompNormSet_nonempty v) (lt_add_of_pos_right ‖v‖ (half_pos hε))
  have hle : ‖u + v‖ ≤ ‖y₁ + y₂‖ + ‖z₁ + z₂‖ :=
    norm_le_norm_add_norm (add_nonneg hy₁ hy₂) (add_nonneg hz₁ hz₂) (by rw [val_add, h1, h2]; abel)
  have htri : ‖y₁ + y₂‖ + ‖z₁ + z₂‖ ≤ (‖y₁‖ + ‖z₁‖) + (‖y₂‖ + ‖z₂‖) := by
    linarith [norm_add_le y₁ y₂, norm_add_le z₁ z₂]
  linarith

private lemma norm_zero_eq : ‖(0 : ConeSpan X)‖ = 0 := by
  refine le_antisymm ?_ ?_
  · have h := norm_le_norm_add_norm (u := (0 : ConeSpan X)) (y := (0 : X)) (z := (0 : X))
      le_rfl le_rfl (sub_zero 0).symm
    simpa using h
  · simpa using norm_val_le (0 : ConeSpan X)

end NormDef

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

private lemma norm_smul_eq_aux (c : ℝ) (u : ConeSpan X) : ‖c • u‖ = ‖c‖ * ‖u‖ := by
  have hpos : ∀ {a : ℝ}, 0 < a → ∀ v : ConeSpan X, ‖a • v‖ = a * ‖v‖ := fun {a} ha v ↦ by
    have hset : decompNormSet (a • v) = (fun r : ℝ ↦ a * r) '' decompNormSet v := by
      ext r
      constructor
      · rintro ⟨y, z, hy, hz, h, rfl⟩
        refine ⟨‖a⁻¹ • y‖ + ‖a⁻¹ • z‖, ⟨a⁻¹ • y, a⁻¹ • z,
          smul_nonneg (inv_nonneg.mpr ha.le) hy, smul_nonneg (inv_nonneg.mpr ha.le) hz, ?_, rfl⟩,
          ?_⟩
        · have h1 := congrArg (a⁻¹ • ·) h
          simpa [val_smul, inv_smul_smul₀ ha.ne', smul_sub] using h1
        · dsimp only
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), ← mul_add,
            mul_inv_cancel_left₀ ha.ne']
      · rintro ⟨_, ⟨y, z, hy, hz, h, rfl⟩, rfl⟩
        refine ⟨a • y, a • z, smul_nonneg ha.le hy, smul_nonneg ha.le hz,
          by rw [val_smul, h, smul_sub], ?_⟩
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha, ← mul_add]
    change sInf (decompNormSet (a • v)) = a * sInf (decompNormSet v)
    rw [hset]
    change sInf (a • decompNormSet v) = a • sInf (decompNormSet v)
    exact Real.sInf_smul_of_nonneg ha.le (decompNormSet v)
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hcu : c • u = (-c) • (-u) := by simp
    rw [hcu, hpos (neg_pos.mpr hc), norm_neg_eq, Real.norm_eq_abs, abs_of_neg hc]
  · rw [zero_smul, norm_zero, zero_mul, norm_zero_eq]
  · rw [hpos hc, Real.norm_eq_abs, abs_of_pos hc]

/-- `NormedSpace.Core` witness for the cone-span norm on `ConeSpan X`. -/
lemma normedSpaceCore : NormedSpace.Core ℝ (ConeSpan X) where
  norm_nonneg u := (norm_nonneg u.val).trans (norm_val_le u)
  norm_eq_zero_iff u :=
    ⟨fun h ↦ ext (norm_eq_zero.mp (le_antisymm ((norm_val_le u).trans_eq h) (norm_nonneg u.val))),
      fun h ↦ h ▸ norm_zero_eq⟩
  norm_smul := norm_smul_eq_aux
  norm_triangle := norm_add_le_aux

/-- Normed additive commutative group structure on `ConeSpan X`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ConeSpan X) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Normed real vector space structure on `ConeSpan X`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (ConeSpan X) :=
  NormedSpace.ofCore normedSpaceCore

/-- The canonical continuous linear inclusion `ConeSpan X →L[ℝ] X`. -/
noncomputable def valCLM : ConeSpan X →L[ℝ] X :=
  LinearMap.mkContinuous
    ({ toFun := val
       map_add' := val_add
       map_smul' := fun c u ↦ val_smul c u } : ConeSpan X →ₗ[ℝ] X)
    1 fun u ↦ by
      change ‖u.val‖ ≤ 1 * ‖u‖
      simpa only [one_mul] using norm_val_le u

@[simp, grind =]
theorem valCLM_apply (u : ConeSpan X) : valCLM u = u.val := rfl

theorem valCLM_injective : Function.Injective (valCLM (X := X)) :=
  fun _ _ h ↦ ext h

theorem isBipositiveLinearMap_valCLM : IsBipositiveLinearMap (valCLM (X := X)) :=
  fun _ ↦ Iff.rfl

theorem norm_valCLM_le_one : ‖(valCLM : ConeSpan X →L[ℝ] X)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun u ↦ by
    change ‖u.val‖ ≤ 1 * ‖u‖
    simpa only [one_mul] using norm_val_le u

theorem hasDenseConeSpan_iff_denseRange_valCLM :
    HasDenseConeSpan X ↔ DenseRange (valCLM (X := X)) := by
  rw [hasDenseConeSpan_iff, DenseRange]
  have hrange : range (valCLM (X := X)) = {x : X | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z} := by
    ext x
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.val_mem, fun hx ↦ ⟨mk x hx, rfl⟩⟩
  rw [hrange]

/-- If the positive cone of `X` is closed, then the positive cone of `ConeSpan X` is closed. -/
theorem isClosed_nonneg (hclosed : IsClosed {x : X | 0 ≤ x}) :
    IsClosed {u : ConeSpan X | 0 ≤ u} :=
  hclosed.preimage valCLM.continuous

/-- `OrderClosedTopology (ConeSpan X)` inherited from `OrderClosedTopology X`. -/
instance instOrderClosedTopology [OrderClosedTopology X] : OrderClosedTopology (ConeSpan X) :=
  orderClosedTopology_iff_isClosed_nonneg.mpr (isClosed_nonneg isClosed_Ici)

/-- If `X` has a normal cone, then `ConeSpan X` also has a normal cone (with the same constant). -/
theorem isNormalCone (hnorm : IsNormalCone X) : IsNormalCone (ConeSpan X) := by
  obtain ⟨C, hC, h⟩ := hnorm
  refine ⟨C, hC, fun u v hu huv ↦ ?_⟩
  rw [norm_eq_of_nonneg hu, norm_eq_of_nonneg (hu.trans huv)]
  exact h u.val v.val hu huv

/-- If `X` is complete with a closed positive cone, then `ConeSpan X` is a Banach space. -/
theorem completeSpace_of_isClosed_nonneg [CompleteSpace X] (hclosed : IsClosed {x : X | 0 ≤ x}) :
    CompleteSpace (ConeSpan X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hsubseq : ∀ n : ℕ, ∃ N : ℕ, ∀ m k, N ≤ m → N ≤ k → ‖u m - u k‖ < (1 / 2 : ℝ) ^ n :=
    fun n ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ n) (by positivity)
      exact ⟨N, fun m k hm hk ↦ by simpa [dist_eq_norm] using hN m hm k hk⟩
  choose idx hidx using hsubseq
  let φ : ℕ → ℕ := Nat.rec (idx 0) (fun n prev ↦ max (prev + 1) (idx (n + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (le_max_left _ _)
  have hφ_ge : ∀ n : ℕ, idx n ≤ φ n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hstep : ∀ n : ℕ, ‖u (φ (n + 1)) - u (φ n)‖ < (1 / 2 : ℝ) ^ n := fun n ↦
    hidx n (φ (n + 1)) (φ n) ((hφ_ge n).trans (hφ_strict (Nat.lt_succ_self n)).le) (hφ_ge n)
  have hdecomp : ∀ n : ℕ, ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧
      (u (φ (n + 1)) - u (φ n)).val = y - z ∧ ‖y‖ + ‖z‖ < (1 / 2 : ℝ) ^ n := fun n ↦ by
    obtain ⟨r, ⟨y, z, hy, hz, h, rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt (decompNormSet_nonempty (u (φ (n + 1)) - u (φ n))) (hstep n)
    exact ⟨y, z, hy, hz, h, hr⟩
  choose y z hy0 hz0 hyz hnorm_yz using hdecomp
  have hysum : Summable y := Summable.of_norm_bounded summable_geometric_two fun n ↦ by
    have := hnorm_yz n; linarith [norm_nonneg (z n)]
  have hzsum : Summable z := Summable.of_norm_bounded summable_geometric_two fun n ↦ by
    have := hnorm_yz n; linarith [norm_nonneg (y n)]
  have hY0 : 0 ≤ ∑' n, y n :=
    hclosed.mem_of_tendsto hysum.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦ hy0 k)
  have hZ0 : 0 ≤ ∑' n, z n :=
    hclosed.mem_of_tendsto hzsum.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦ hz0 k)
  let L : ConeSpan X := u (φ 0) + (ofNonneg (∑' n, y n) hY0 - ofNonneg (∑' n, z n) hZ0)
  have hteles : ∀ N : ℕ, (u (φ N)).val - (u (φ 0)).val =
      (∑ k ∈ Finset.range N, y k) - (∑ k ∈ Finset.range N, z k) := fun N ↦ by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hk := hyz k
      rw [val_sub] at hk
      calc (u (φ (k + 1))).val - (u (φ 0)).val
          = ((u (φ (k + 1))).val - (u (φ k)).val) + ((u (φ k)).val - (u (φ 0)).val) := by abel
        _ = (y k - z k) + ((∑ i ∈ Finset.range k, y i) - (∑ i ∈ Finset.range k, z i)) := by
          rw [hk, ih]
        _ = (∑ i ∈ Finset.range k, y i + y k) - (∑ i ∈ Finset.range k, z i + z k) := by abel
  have htail_tendsto : Tendsto (fun N ↦ u (φ N)) atTop (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
      (g := fun N ↦ 4 * (1 / 2 : ℝ) ^ N)
    · have hysumN : Summable (fun k ↦ y (k + N)) := hysum.comp_injective (add_left_injective N)
      have hzsumN : Summable (fun k ↦ z (k + N)) := hzsum.comp_injective (add_left_injective N)
      have hYtail0 : 0 ≤ ∑' k, y (k + N) :=
        hclosed.mem_of_tendsto hysumN.hasSum.tendsto_sum_nat
          (Eventually.of_forall fun M ↦ Finset.sum_nonneg fun k _ ↦ hy0 (k + N))
      have hZtail0 : 0 ≤ ∑' k, z (k + N) :=
        hclosed.mem_of_tendsto hzsumN.hasSum.tendsto_sum_nat
          (Eventually.of_forall fun M ↦ Finset.sum_nonneg fun k _ ↦ hz0 (k + N))
      have hYeq : (∑' n, y n) - ∑ k ∈ Finset.range N, y k = ∑' k, y (k + N) := by
        rw [← hysum.sum_add_tsum_nat_add N, add_sub_cancel_left]
      have hZeq : (∑' n, z n) - ∑ k ∈ Finset.range N, z k = ∑' k, z (k + N) := by
        rw [← hzsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
      have hval : (u (φ N) - L).val = (∑' k, z (k + N)) - (∑' k, y (k + N)) := by
        dsimp only [L]
        rw [val_sub, val_add, val_sub, val_ofNonneg, val_ofNonneg]
        calc (u (φ N)).val - ((u (φ 0)).val + ((∑' n, y n) - (∑' n, z n)))
            = ((u (φ N)).val - (u (φ 0)).val) - ((∑' n, y n) - (∑' n, z n)) := by abel
          _ = ((∑ k ∈ Finset.range N, y k) - (∑ k ∈ Finset.range N, z k)) -
                ((∑' n, y n) - (∑' n, z n)) := by rw [hteles N]
          _ = ((∑' n, z n) - ∑ k ∈ Finset.range N, z k) -
                ((∑' n, y n) - ∑ k ∈ Finset.range N, y k) := by abel
          _ = (∑' k, z (k + N)) - (∑' k, y (k + N)) := by rw [hYeq, hZeq]
      have hgeomN : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k) :=
        summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ N)
      have htsumN : (∑' k : ℕ, (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k) = 2 * (1 / 2 : ℝ) ^ N := by
        rw [tsum_mul_left, tsum_geometric_two]; ring
      have hy_le : ∀ k : ℕ, ‖y (k + N)‖ ≤ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k := fun k ↦ by
        have := hnorm_yz (k + N)
        rw [pow_add, mul_comm] at this
        linarith [norm_nonneg (z (k + N))]
      have hz_le : ∀ k : ℕ, ‖z (k + N)‖ ≤ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k := fun k ↦ by
        have := hnorm_yz (k + N)
        rw [pow_add, mul_comm] at this
        linarith [norm_nonneg (y (k + N))]
      have hy_nsum : Summable (fun k ↦ ‖y (k + N)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hy_le hgeomN
      have hz_nsum : Summable (fun k ↦ ‖z (k + N)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hz_le hgeomN
      have hYbound : ‖∑' k, y (k + N)‖ ≤ 2 * (1 / 2 : ℝ) ^ N :=
        (norm_tsum_le_tsum_norm hy_nsum).trans
          ((hy_nsum.tsum_le_tsum hy_le hgeomN).trans_eq htsumN)
      have hZbound : ‖∑' k, z (k + N)‖ ≤ 2 * (1 / 2 : ℝ) ^ N :=
        (norm_tsum_le_tsum_norm hz_nsum).trans
          ((hz_nsum.tsum_le_tsum hz_le hgeomN).trans_eq htsumN)
      calc ‖u (φ N) - L‖ ≤ ‖∑' k, z (k + N)‖ + ‖∑' k, y (k + N)‖ :=
            norm_le_norm_add_norm hZtail0 hYtail0 hval
        _ ≤ 2 * (1 / 2 : ℝ) ^ N + 2 * (1 / 2 : ℝ) ^ N := add_le_add hZbound hYbound
        _ = 4 * (1 / 2 : ℝ) ^ N := by ring
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 4
  exact ⟨L, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_strict.tendsto_atTop htail_tendsto⟩

/-- Complete Banach space instance on `ConeSpan X` when `X` is complete with `OrderClosedTopology`.
-/
instance instCompleteSpace [CompleteSpace X] [OrderClosedTopology X] :
    CompleteSpace (ConeSpan X) :=
  completeSpace_of_isClosed_nonneg isClosed_Ici

/-- When `X` is a Banach space with a closed generating cone, the canonical inclusion
`ConeSpan X →L[ℝ] X` is a continuous linear isomorphism. -/
noncomputable def equivOfIsGeneratingCone [CompleteSpace X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) :
    ConeSpan X ≃L[ℝ] X where
  toLinearEquiv :=
    { toFun := val
      invFun := fun x ↦ mk x (hgen x)
      map_add' := val_add
      map_smul' := fun c u ↦ val_smul c u
      left_inv := fun _ ↦ ext rfl
      right_inv := fun _ ↦ rfl }
  continuous_toFun := (valCLM (X := X)).continuous.congr fun _ ↦ rfl
  continuous_invFun := by
    let invLin : X →ₗ[ℝ] ConeSpan X :=
      { toFun := fun x ↦ mk x (hgen x)
        map_add' := fun _ _ ↦ ext rfl
        map_smul' := fun _ _ ↦ ext rfl }
    obtain ⟨c, _, hdecomp⟩ := exists_decomp_norm_le_of_isGeneratingCone hclosed hgen
    refine (invLin.mkContinuous c fun x ↦ ?_).continuous.congr fun _ ↦ rfl
    obtain ⟨y, z, hy, hz, hxyz, hnorm⟩ := hdecomp x
    exact (norm_le_norm_add_norm (u := mk x (hgen x)) hy hz hxyz).trans hnorm

@[simp, grind =]
theorem equivOfIsGeneratingCone_apply [CompleteSpace X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (u : ConeSpan X) :
    equivOfIsGeneratingCone hclosed hgen u = u.val := rfl

@[simp, grind =]
theorem equivOfIsGeneratingCone_symm_val [CompleteSpace X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (x : X) :
    ((equivOfIsGeneratingCone hclosed hgen).symm x).val = x := rfl

theorem isBipositiveLinearMap_equivOfIsGeneratingCone [CompleteSpace X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) :
    IsBipositiveLinearMap (equivOfIsGeneratingCone hclosed hgen) :=
  fun _ ↦ Iff.rfl

theorem isBipositiveLinearMap_equivOfIsGeneratingCone_symm [CompleteSpace X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) :
    IsBipositiveLinearMap (equivOfIsGeneratingCone hclosed hgen).symm :=
  fun _ ↦ Iff.rfl

/-- An increasing directed net in `ConeSpan X` whose underlying net converges in `X` (when the
positive cone is closed) has its limit in `ConeSpan X` and converges in the cone-span norm. -/
theorem exists_tendsto_of_monotone_of_tendsto_val {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] (hclosed : IsClosed {x : X | 0 ≤ x}) {f : ι → ConeSpan X}
    (hf : Monotone f) {x : X} (hlim : Tendsto (fun i ↦ (f i).val) atTop (𝓝 x)) :
    ∃ u : ConeSpan X, u.val = x ∧ Tendsto f atTop (𝓝 u) := by
  have hle : ∀ i : ι, (f i).val ≤ x := fun i ↦ by
    have hsub : Tendsto (fun j ↦ (f j).val - (f i).val) atTop (𝓝 (x - (f i).val)) :=
      hlim.sub tendsto_const_nhds
    have hev : ∀ᶠ j in atTop, (f j).val - (f i).val ∈ {z : X | 0 ≤ z} :=
      (eventually_ge_atTop i).mono fun j hij ↦ sub_nonneg.mpr (hf hij)
    exact sub_nonneg.mp (hclosed.mem_of_tendsto hsub hev)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let u : ConeSpan X := f i₀ + ofNonneg (x - (f i₀).val) (sub_nonneg.mpr (hle i₀))
  have hu : u.val = x := by simp [u]
  refine ⟨u, hu, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun i ↦ ‖(f i).val - x‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hlim
  refine hlim0.congr fun i ↦ ?_
  have hnonneg : 0 ≤ u - f i := nonneg_iff.mpr <| by
    rw [val_sub, hu]
    exact sub_nonneg.mpr (hle i)
  rw [← norm_neg ((f i).val - x), neg_sub, ← hu, ← val_sub, ← norm_eq_of_nonneg hnonneg,
    ← norm_neg (u - f i), neg_sub]

end Normed

end ConeSpan

end
