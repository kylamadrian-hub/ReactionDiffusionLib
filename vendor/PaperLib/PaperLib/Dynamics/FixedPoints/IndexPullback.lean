module

public import PaperLib.Dynamics.FixedPoints.FixedPointIndex

/-!
# Homeomorphism Pullback Invariance, Subsingleton Models, and Discrete Realizations

This module establishes homeomorphism pullback invariance for $n$-admissible pairs, $n$-admissible
homotopies, `Dynamics.IsFixedPointIndex`, and `Dynamics.FixedPointIndexTheory` via
`Dynamics.indexComapHomeomorph` and `Dynamics.indexEquivOfHomeomorph`, constructs canonical
subsingleton fixed-point index and Brouwer topological degree realizations, and develops the
fixed-point-counting index and Brouwer topological degree on discrete topological spaces (including
$\mathbb{Z}$).

## Main declarations

- `Dynamics.IsIterateAdmissiblePair.comapHomeomorph`,
  `Dynamics.IsIterateAdmissibleHomotopy.comapHomeomorph`: pullback of $n$-admissible pairs and
  homotopies along homeomorphisms.
- `Dynamics.indexComapHomeomorph`, `Dynamics.indexEquivOfHomeomorph`,
  `Dynamics.IsFixedPointIndex.comapHomeomorph`,
  `Dynamics.isFixedPointIndex_indexComapHomeomorph_iff`,
  `Dynamics.FixedPointIndexTheory.ofHomeomorph`: contravariant homeomorphism pullback of
  map-subset functionals and transfer of fixed-point index theories.
- `Dynamics.subsingletonFixedPointIndex`, `Dynamics.isFixedPointIndex_subsingleton`,
  `Dynamics.subsingletonTopologicalDegree`, `Dynamics.isTopologicalDegree_subsingleton`: canonical
  fixed-point index and Brouwer topological degree on subsingleton spaces.
- `Dynamics.discreteFixedPointIndex`, `Dynamics.isFixedPointIndex_discrete`,
  `Dynamics.discreteTopologicalDegree`, `Dynamics.isTopologicalDegree_discrete`,
  `Dynamics.instFixedPointIndexTheoryDiscrete`, `Dynamics.instTopologicalDegreeTheoryDiscrete`:
  fixed-point-counting index and topological degree on discrete spaces and $\mathbb{Z}$ witnesses.
-/

@[expose] public section

namespace Dynamics

open Function Set Filter Topology

section HomeomorphPullbackAndSubsingleton

variable {E X Y Z : Type*}

/-- Pulling back an $n$-admissible pair $(g, V)$ on $Y$ along the inverse of a homeomorphism
$e : Y \simeq_{\mathrm{top}} Z$ yields an $n$-admissible pair
$(e \circ g \circ e^{-1}, (e^{-1})^{-1}(V))$ on $Z$. -/
theorem IsIterateAdmissiblePair.comapHomeomorph [TopologicalSpace Y] [TopologicalSpace Z]
    {n : ℕ} {g : Y → Y} {V : Set Y} (hg : IsIterateAdmissiblePair n g V) (e : Y ≃ₜ Z) :
    IsIterateAdmissiblePair n (e ∘ g ∘ e.symm) (e.symm ⁻¹' V) := by
  have hiter : (e ∘ g ∘ e.symm)^[n] = e ∘ g^[n] ∘ e.symm :=
    funext (iterate_conj_equiv e.toEquiv g n)
  have hcl : closure (e.symm ⁻¹' V) = e.symm ⁻¹' closure V := (e.symm.preimage_closure V).symm
  have hloc : iterateFixedLocus n (e ∘ g ∘ e.symm) (e.symm ⁻¹' V) =
      e '' iterateFixedLocus n g V := by
    ext z; simp only [mem_iterateFixedLocus, hiter, hcl, comp_apply, mem_preimage, mem_image]
    refine ⟨fun ⟨hz_fix, hz_cl⟩ ↦ ⟨e.symm z, ⟨e.injective (by simpa using hz_fix), hz_cl⟩,
      e.apply_symm_apply z⟩, ?_⟩
    rintro ⟨y, ⟨hy_fix, hy_cl⟩, rfl⟩; exact ⟨by simp [hy_fix], by simpa using hy_cl⟩
  refine ⟨hg.isOpen.preimage e.symm.continuous, ?_, ?_, hloc ▸ hg.isCompact.image e.continuous⟩
  · rw [hiter, hcl]
    exact e.continuous.comp_continuousOn
      (hg.continuousOn.comp e.symm.continuous.continuousOn fun _ hx ↦ hx)
  · rw [hloc]; rintro _ ⟨y, hy, rfl⟩; simpa using hg.subset hy

/-- Pulling back an $n$-admissible homotopy $H$ on $V \subseteq Y$ along a homeomorphism
$e : Y \simeq_{\mathrm{top}} Z$ yields an $n$-admissible homotopy
$t \mapsto e \circ H_t \circ e^{-1}$ on $(e^{-1})^{-1}(V) \subseteq Z$. -/
theorem IsIterateAdmissibleHomotopy.comapHomeomorph [TopologicalSpace Y] [TopologicalSpace Z]
    {n : ℕ} {H : ℝ → Y → Y} {V : Set Y} (hH : IsIterateAdmissibleHomotopy n H V) (e : Y ≃ₜ Z) :
    IsIterateAdmissibleHomotopy n (fun t ↦ e ∘ H t ∘ e.symm) (e.symm ⁻¹' V) := by
  have hiter : ∀ t : ℝ, (e ∘ H t ∘ e.symm)^[n] = e ∘ (H t)^[n] ∘ e.symm := fun t ↦
    funext (iterate_conj_equiv e.toEquiv (H t) n)
  have hcl : closure (e.symm ⁻¹' V) = e.symm ⁻¹' closure V := (e.symm.preimage_closure V).symm
  let φ : ℝ × Y → ℝ × Z := fun p ↦ (p.1, e p.2)
  have hφ_cont : Continuous φ := continuous_fst.prodMk (e.continuous.comp continuous_snd)
  have hloc : homotopyIterateFixedLocus n (fun t ↦ e ∘ H t ∘ e.symm) (e.symm ⁻¹' V) =
      φ '' homotopyIterateFixedLocus n H V := by
    ext ⟨t, z⟩; simp only [mem_homotopyIterateFixedLocus, hiter, hcl, comp_apply, mem_preimage,
      mem_image, Prod.exists, φ, Prod.mk.injEq]
    refine ⟨fun ⟨ht, hz_cl, hz_fix⟩ ↦ ⟨t, e.symm z,
      ⟨ht, hz_cl, e.injective (by simpa using hz_fix)⟩, rfl, e.apply_symm_apply z⟩, ?_⟩
    rintro ⟨s, y, ⟨hs, hy_cl, hy_fix⟩, rfl, rfl⟩
    exact ⟨hs, by simpa using hy_cl, by simp [hy_fix]⟩
  refine ⟨hH.isOpen.preimage e.symm.continuous, ?_, ?_, hloc ▸ hH.isCompact.image hφ_cont⟩
  · have hmap : Continuous (fun p : ℝ × Z ↦ (p.1, e.symm p.2)) :=
      continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
    have hcomp : ContinuousOn (fun p : ℝ × Z ↦ e ((H p.1)^[n] (e.symm p.2)))
        (Icc 0 1 ×ˢ closure (e.symm ⁻¹' V)) :=
      e.continuous.comp_continuousOn (hH.continuousOn.comp hmap.continuousOn fun p hp ↦ by
        rw [hcl] at hp; exact ⟨hp.1, hp.2⟩)
    exact hcomp.congr fun ⟨t, z⟩ _ ↦ by simp [hiter t]
  · rw [hloc]; rintro _ ⟨⟨t, y⟩, hp, rfl⟩
    exact ⟨(hH.subset hp).1, by simpa [φ] using (hH.subset hp).2⟩

/-- Pullback of a map-subset functional `idx : (Z → Z) → Set Z → ℤ` along a homeomorphism
$e : Y \simeq_{\mathrm{top}} Z$, defined by
$(e^* \mathrm{idx})(g, V) = \mathrm{idx}(e \circ g \circ e^{-1}, (e^{-1})^{-1}(V))$. -/
def indexComapHomeomorph [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (idx : (Z → Z) → Set Z → ℤ) (g : Y → Y) (V : Set Y) : ℤ :=
  idx (e ∘ g ∘ e.symm) (e.symm ⁻¹' V)

/-- Definitional equality for `Dynamics.indexComapHomeomorph`. -/
theorem indexComapHomeomorph_def [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (idx : (Z → Z) → Set Z → ℤ) :
    indexComapHomeomorph e idx = fun g V ↦ idx (e ∘ g ∘ e.symm) (e.symm ⁻¹' V) := rfl

/-- Evaluation formula for `Dynamics.indexComapHomeomorph`. -/
@[simp, grind =]
theorem indexComapHomeomorph_apply [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (idx : (Z → Z) → Set Z → ℤ) (g : Y → Y) (V : Set Y) :
    indexComapHomeomorph e idx g V = idx (e ∘ g ∘ e.symm) (e.symm ⁻¹' V) := rfl

/-- Pullback along the identity homeomorphism `Homeomorph.refl X` is the identity. -/
@[simp, grind =]
theorem indexComapHomeomorph_refl [TopologicalSpace X] (idx : (X → X) → Set X → ℤ) :
    indexComapHomeomorph (Homeomorph.refl X) idx = idx := rfl

/-- Contravariant functoriality of `indexComapHomeomorph` with respect to `Homeomorph.trans`. -/
theorem indexComapHomeomorph_trans [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) (idx : (Z → Z) → Set Z → ℤ) :
    indexComapHomeomorph (e₁.trans e₂) idx =
      indexComapHomeomorph e₁ (indexComapHomeomorph e₂ idx) := rfl

/-- Pulling back along `e` and then `e.symm` recovers `idx`. -/
@[simp, grind =]
theorem indexComapHomeomorph_symm_self [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (idx : (Z → Z) → Set Z → ℤ) :
    indexComapHomeomorph e.symm (indexComapHomeomorph e idx) = idx := by
  rw [← indexComapHomeomorph_trans, Homeomorph.symm_trans_self, indexComapHomeomorph_refl]

/-- Pulling back along `e.symm` and then `e` recovers `idx`. -/
@[simp, grind =]
theorem indexComapHomeomorph_self_symm [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (idx : (Y → Y) → Set Y → ℤ) :
    indexComapHomeomorph e (indexComapHomeomorph e.symm idx) = idx := by
  rw [← indexComapHomeomorph_trans, Homeomorph.self_trans_symm, indexComapHomeomorph_refl]

/-- Canonical equivalence between `((Z → Z) → Set Z → ℤ)` and `((Y → Y) → Set Y → ℤ)` induced by
pullback along a homeomorphism $e : Y \simeq_{\mathrm{top}} Z$. -/
def indexEquivOfHomeomorph [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) : ((Z → Z) → Set Z → ℤ) ≃ ((Y → Y) → Set Y → ℤ) where
  toFun := indexComapHomeomorph e
  invFun := indexComapHomeomorph e.symm
  left_inv := indexComapHomeomorph_symm_self e
  right_inv := indexComapHomeomorph_self_symm e

/-- Definitional equality for the coercion of `Dynamics.indexEquivOfHomeomorph`. -/
theorem indexEquivOfHomeomorph_def [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) :
    ⇑(indexEquivOfHomeomorph e) = indexComapHomeomorph e := rfl

/-- Forward application of `Dynamics.indexEquivOfHomeomorph`. -/
@[simp, grind =]
theorem indexEquivOfHomeomorph_apply [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (idx : (Z → Z) → Set Z → ℤ) :
    indexEquivOfHomeomorph e idx = indexComapHomeomorph e idx := rfl

/-- Inverse application of `Dynamics.indexEquivOfHomeomorph`. -/
@[simp, grind =]
theorem indexEquivOfHomeomorph_symm_apply [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (idx : (Y → Y) → Set Y → ℤ) :
    (indexEquivOfHomeomorph e).symm idx = indexComapHomeomorph e.symm idx := rfl

/-- Pulling back a fixed-point index `idx : (Z → Z) → Set Z → ℤ` along a homeomorphism
$e : Y \simeq_{\mathrm{top}} Z$ yields a fixed-point index on $Y$. -/
theorem IsFixedPointIndex.comapHomeomorph [TopologicalSpace Y] [TopologicalSpace Z]
    {idx : (Z → Z) → Set Z → ℤ} (hidx : IsFixedPointIndex idx) (e : Y ≃ₜ Z) :
    IsFixedPointIndex (indexComapHomeomorph e idx) where
  norm_in {U c} hU hc := by
    have hconst : e ∘ (fun _ : Y ↦ c) ∘ e.symm = fun _ : Z ↦ e c := rfl
    rw [indexComapHomeomorph_apply, hconst]
    exact hidx.norm (hU.preimage e.symm.continuous) (by simpa using hc)
  norm_out {U c} hU hc := by
    have hconst : e ∘ (fun _ : Y ↦ c) ∘ e.symm = fun _ : Z ↦ e c := rfl
    rw [indexComapHomeomorph_apply, hconst]
    refine hidx.norm_of_notMem_closure (hU.preimage e.symm.continuous) ?_
    rw [← e.symm.preimage_closure U]; simpa using hc
  add_disjoint {g V V₁ V₂} hg hV₁ hV₂ hsub₁ hsub₂ hdisj hcov := by
    refine hidx.additivity (hg.comapHomeomorph e)
      (hV₁.preimage e.symm.continuous) (hV₂.preimage e.symm.continuous)
      (preimage_mono hsub₁) (preimage_mono hsub₂) (hdisj.preimage e.symm) fun z ⟨hz_fix, hz_V⟩ ↦ ?_
    have hy_fix : e.symm z ∈ fixedPoints g := e.injective (by simpa [IsFixedPt] using hz_fix)
    exact hcov (hg.iterateFixedLocus_one_eq_fixedPoints_inter.symm ▸ ⟨hy_fix, hz_V⟩)
  homotopy_invariant hH := hidx.homotopy (hH.comapHomeomorph e)

/-- The pullback `indexComapHomeomorph e idx` along a homeomorphism $e : Y \simeq_{\mathrm{top}} Z$
satisfies `IsFixedPointIndex` on $Y$ if and only if `idx` satisfies `IsFixedPointIndex` on $Z$. -/
@[grind =]
theorem isFixedPointIndex_indexComapHomeomorph_iff [TopologicalSpace Y] [TopologicalSpace Z]
    (idx : (Z → Z) → Set Z → ℤ) (e : Y ≃ₜ Z) :
    IsFixedPointIndex (indexComapHomeomorph e idx) ↔ IsFixedPointIndex idx :=
  ⟨fun h ↦ by simpa using h.comapHomeomorph e.symm, fun h ↦ h.comapHomeomorph e⟩

/-- Transfer a `FixedPointIndexTheory` from $Z$ to $Y$ along a homeomorphism
$e : Y \simeq_{\mathrm{top}} Z$. -/
@[instance_reducible]
def FixedPointIndexTheory.ofHomeomorph [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (I : FixedPointIndexTheory Z) : FixedPointIndexTheory Y :=
  FixedPointIndexTheory.ofIsFixedPointIndex (indexComapHomeomorph e I.index)
    (IsFixedPointIndex.comapHomeomorph ⟨I.norm_in, I.norm_out,
      I.add_disjoint, I.homotopy_invariant⟩ e)

/-- Evaluation of the index field of `FixedPointIndexTheory.ofHomeomorph e I`. -/
@[simp]
theorem FixedPointIndexTheory.ofHomeomorph_index [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (I : FixedPointIndexTheory Z) (g : Y → Y) (V : Set Y) :
    (FixedPointIndexTheory.ofHomeomorph e I).index g V =
      I.index (e ∘ g ∘ e.symm) (e.symm ⁻¹' V) := rfl

variable (X) in
/-- Canonical fixed-point index functional on a subsingleton space $X$ (such as $\mathbb{R}^0$),
assigning $1$ to nonempty sets and $0$ to the empty set. -/
noncomputable def subsingletonFixedPointIndex (_ : X → X) (U : Set X) : ℤ :=
  if U.encard = 0 then 0 else 1

/-- Definitional equality for `Dynamics.subsingletonFixedPointIndex`. -/
theorem subsingletonFixedPointIndex_def (f : X → X) (U : Set X) :
    subsingletonFixedPointIndex X f U = if U.encard = 0 then 0 else 1 := rfl

/-- Evaluation of `Dynamics.subsingletonFixedPointIndex` on a nonempty subset. -/
@[simp]
theorem subsingletonFixedPointIndex_of_nonempty {f : X → X} {U : Set X} (hU : U.Nonempty) :
    subsingletonFixedPointIndex X f U = 1 :=
  ite_eq_right (encard_ne_zero.mpr hU)

/-- Evaluation of `Dynamics.subsingletonFixedPointIndex` on an empty subset. -/
@[simp]
theorem subsingletonFixedPointIndex_of_not_nonempty {f : X → X} {U : Set X} (hU : ¬ U.Nonempty) :
    subsingletonFixedPointIndex X f U = 0 :=
  ite_eq_left (encard_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hU))

/-- `Dynamics.subsingletonFixedPointIndex` vanishes on the empty set. -/
theorem subsingletonFixedPointIndex_empty (f : X → X) :
    subsingletonFixedPointIndex X f ∅ = 0 := by simp

/-- On any topological subsingleton space $X$, `subsingletonFixedPointIndex X` satisfies
`IsFixedPointIndex`. -/
theorem isFixedPointIndex_subsingleton [TopologicalSpace X] [Subsingleton X] :
    IsFixedPointIndex (subsingletonFixedPointIndex X) where
  norm_in {_ c} _ hc := subsingletonFixedPointIndex_of_nonempty ⟨c, hc⟩
  norm_out {_ c} _ hc := subsingletonFixedPointIndex_of_not_nonempty fun ⟨x, hx⟩ ↦
    hc (subset_closure (Subsingleton.elim x c ▸ hx))
  add_disjoint {_ U U₁ U₂} _ _ _ hsub₁ hsub₂ hdisj hcov := by
    by_cases hU : U.Nonempty
    · obtain ⟨x, hxU⟩ := hU
      rcases hcov ⟨Subsingleton.elim _ _, subset_closure hxU⟩ with hx₁ | hx₂
      · have hne₂ : ¬ U₂.Nonempty := fun ⟨y, hy₂⟩ ↦
          Set.disjoint_left.mp hdisj hx₁ (Subsingleton.elim y x ▸ hy₂)
        simp [show U.Nonempty from ⟨x, hxU⟩, show U₁.Nonempty from ⟨x, hx₁⟩, hne₂]
      · have hne₁ : ¬ U₁.Nonempty := fun ⟨y, hy₁⟩ ↦
          Set.disjoint_left.mp hdisj hy₁ (Subsingleton.elim x y ▸ hx₂)
        simp [show U.Nonempty from ⟨x, hxU⟩, show U₂.Nonempty from ⟨x, hx₂⟩, hne₁]
    · simp [hU, show ¬ U₁.Nonempty from fun h ↦ hU (h.mono hsub₁),
        show ¬ U₂.Nonempty from fun h ↦ hU (h.mono hsub₂)]
  homotopy_invariant _ := rfl

variable (E) in
/-- Canonical Brouwer topological degree functional on a subsingleton additive group $E$ (such as
$\mathbb{R}^0$). -/
noncomputable def subsingletonTopologicalDegree [Sub E] : (E → E) → Set E → ℤ :=
  displacementTransfer (subsingletonFixedPointIndex E)

/-- Definitional equality for `Dynamics.subsingletonTopologicalDegree`. -/
theorem subsingletonTopologicalDegree_def [Sub E] :
    subsingletonTopologicalDegree E = displacementTransfer (subsingletonFixedPointIndex E) := rfl

/-- Evaluation formula for `Dynamics.subsingletonTopologicalDegree`. -/
@[simp, grind =]
theorem subsingletonTopologicalDegree_apply [Sub E] (f : E → E) (U : Set E) :
    subsingletonTopologicalDegree E f U =
      subsingletonFixedPointIndex E (displacementMap f) U := rfl

/-- On any topological subsingleton commutative additive group $E$,
`subsingletonTopologicalDegree E` satisfies `IsTopologicalDegree`. -/
theorem isTopologicalDegree_subsingleton [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Subsingleton E] :
    IsTopologicalDegree (subsingletonTopologicalDegree E) :=
  isFixedPointIndex_subsingleton.displacementTransfer

end HomeomorphPullbackAndSubsingleton

section DiscreteModels

/-- Along a $1$-admissible homotopy $H$ on an open set $U$ in a discrete topological space $Y$,
every point $y \in U$ satisfies $H_0(y) = H_1(y)$. -/
theorem IsIterateAdmissibleHomotopy.apply_zero_eq_apply_one_of_discrete {Y : Type*}
    [TopologicalSpace Y] [DiscreteTopology Y] {H : ℝ → Y → Y} {U : Set Y}
    (hH : IsIterateAdmissibleHomotopy 1 H U) {y : Y} (hy : y ∈ U) : H 0 y = H 1 y :=
  isPreconnected_Icc.constant (Y := Y)
    (hH.continuousOn.comp (Continuous.prodMk_left y).continuousOn
      fun _ ht ↦ ⟨ht, subset_closure hy⟩)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

/-- Canonical fixed-point index on any type $Y$, counting $|\mathrm{Fix}(f) \cap U|$ via
`Set.ncard` when $\mathrm{Fix}(f) \cap U$ is finite and returning $0$ otherwise. -/
noncomputable def discreteFixedPointIndex {Y : Type*} (f : Y → Y) (U : Set Y) : ℤ :=
  ((fixedPoints f ∩ U).ncard : ℤ)

/-- Definitional equality for `Dynamics.discreteFixedPointIndex`. -/
theorem discreteFixedPointIndex_def {Y : Type*} (f : Y → Y) (U : Set Y) :
    discreteFixedPointIndex f U = ((fixedPoints f ∩ U).ncard : ℤ) := rfl

/-- Evaluation of `Dynamics.discreteFixedPointIndex` when `fixedPoints f ∩ U` is finite. -/
theorem discreteFixedPointIndex_of_finite {Y : Type*} {f : Y → Y} {U : Set Y}
    (h : (fixedPoints f ∩ U).Finite) :
    discreteFixedPointIndex f U = h.toFinset.card := by
  rw [discreteFixedPointIndex_def, ncard_eq_toFinset_card _ h]

/-- Evaluation of `Dynamics.discreteFixedPointIndex` when `fixedPoints f ∩ U` is infinite. -/
theorem discreteFixedPointIndex_of_not_finite {Y : Type*} {f : Y → Y} {U : Set Y}
    (h : ¬ (fixedPoints f ∩ U).Finite) :
    discreteFixedPointIndex f U = 0 := by
  rw [discreteFixedPointIndex_def, Infinite.ncard h, Nat.cast_zero]

/-- `Dynamics.discreteFixedPointIndex` vanishes on the empty set. -/
@[simp, grind =]
theorem discreteFixedPointIndex_empty {Y : Type*} (f : Y → Y) :
    discreteFixedPointIndex f (∅ : Set Y) = 0 := by
  rw [discreteFixedPointIndex_def, inter_empty, ncard_empty, Nat.cast_zero]

/-- On any discrete topological space $Y$, `discreteFixedPointIndex` satisfies `IsFixedPointIndex`.
-/
theorem isFixedPointIndex_discrete {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] :
    IsFixedPointIndex (discreteFixedPointIndex (Y := Y)) where
  norm_in {U c} _ hc := by
    have hset : fixedPoints (fun _ : Y ↦ c) ∩ U = {c} :=
      ext fun x ↦ ⟨fun h ↦ h.1.symm, fun (h : x = c) ↦ ⟨h.symm, h ▸ hc⟩⟩
    rw [discreteFixedPointIndex_def, hset, ncard_singleton, Nat.cast_one]
  norm_out {U c} _ hc := by
    have hcU : c ∉ U := fun h ↦ hc (subset_closure h)
    have hset : fixedPoints (fun _ : Y ↦ c) ∩ U = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨(h1 : c = _), h2⟩ ↦ hcU (h1 ▸ h2)
    rw [discreteFixedPointIndex_def, hset, ncard_empty, Nat.cast_zero]
  add_disjoint {f U U₁ U₂} hf _ _ hsub₁ hsub₂ hdisj hcov := by
    have hfinU : (fixedPoints f ∩ U).Finite :=
      (hf.iterateFixedLocus_one_eq_fixedPoints_inter ▸ hf.isCompact).finite_of_discrete
    have hfin₁ := hfinU.subset (inter_subset_inter_right _ hsub₁)
    have hfin₂ := hfinU.subset (inter_subset_inter_right _ hsub₂)
    have hunion : fixedPoints f ∩ U = (fixedPoints f ∩ U₁) ∪ (fixedPoints f ∩ U₂) := by
      ext x; simp only [mem_union, mem_inter_iff]
      exact ⟨fun ⟨hfx, hxU⟩ ↦ (hcov ⟨hfx, subset_closure hxU⟩).imp (⟨hfx, ·⟩) (⟨hfx, ·⟩),
        fun h ↦ h.elim (fun ⟨hfx, hx₁⟩ ↦ ⟨hfx, hsub₁ hx₁⟩) (fun ⟨hfx, hx₂⟩ ↦ ⟨hfx, hsub₂ hx₂⟩)⟩
    have hdisj' : Disjoint (fixedPoints f ∩ U₁) (fixedPoints f ∩ U₂) :=
      hdisj.mono inter_subset_right inter_subset_right
    rw [discreteFixedPointIndex_def, discreteFixedPointIndex_def, discreteFixedPointIndex_def,
      hunion, ncard_union_eq hdisj' hfin₁ hfin₂, Nat.cast_add]
  homotopy_invariant {H U} hH := by
    have heq_set : fixedPoints (H 0) ∩ U = fixedPoints (H 1) ∩ U := by
      ext x; simp only [mem_inter_iff, mem_fixedPoints, IsFixedPt]
      by_cases hxU : x ∈ U <;> simp [hxU, hH.apply_zero_eq_apply_one_of_discrete]
    rw [discreteFixedPointIndex_def, discreteFixedPointIndex_def, heq_set]

/-- Canonical Brouwer topological degree on a discrete additive group $E$, obtained from
`discreteFixedPointIndex` via `displacementTransfer`. -/
noncomputable def discreteTopologicalDegree {E : Type*} [Sub E] : (E → E) → Set E → ℤ :=
  displacementTransfer discreteFixedPointIndex

/-- Definitional equality for `Dynamics.discreteTopologicalDegree`. -/
theorem discreteTopologicalDegree_def {E : Type*} [Sub E] :
    discreteTopologicalDegree (E := E) = displacementTransfer discreteFixedPointIndex := rfl

/-- Evaluation formula for `Dynamics.discreteTopologicalDegree`. -/
@[simp, grind =]
theorem discreteTopologicalDegree_apply {E : Type*} [Sub E] (f : E → E) (U : Set E) :
    discreteTopologicalDegree f U = discreteFixedPointIndex (displacementMap f) U := rfl

/-- On any discrete commutative additive group $E$, `discreteTopologicalDegree` satisfies
`IsTopologicalDegree`. -/
theorem isTopologicalDegree_discrete {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [DiscreteTopology E] :
    IsTopologicalDegree (discreteTopologicalDegree (E := E)) :=
  isFixedPointIndex_discrete.displacementTransfer

/-- Canonical `FixedPointIndexTheory` instance on any discrete topological space $Y$. -/
noncomputable instance instFixedPointIndexTheoryDiscrete {Y : Type*} [TopologicalSpace Y]
    [DiscreteTopology Y] : FixedPointIndexTheory Y :=
  FixedPointIndexTheory.ofIsFixedPointIndex discreteFixedPointIndex isFixedPointIndex_discrete

/-- Canonical `TopologicalDegreeTheory` instance on any discrete commutative additive group $E$. -/
noncomputable instance instTopologicalDegreeTheoryDiscrete {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [DiscreteTopology E] : TopologicalDegreeTheory E :=
  TopologicalDegreeTheory.ofIsTopologicalDegree discreteTopologicalDegree
    isTopologicalDegree_discrete

/-- Satisfiability witness on the infinite discrete additive group $\mathbb{Z}$:
`discreteFixedPointIndex` satisfies `IsFixedPointIndex` on $\mathbb{Z}$. -/
theorem isFixedPointIndex_int : IsFixedPointIndex (discreteFixedPointIndex (Y := ℤ)) :=
  isFixedPointIndex_discrete

/-- Satisfiability witness on the infinite discrete additive group $\mathbb{Z}$:
`discreteTopologicalDegree` satisfies `IsTopologicalDegree` on $\mathbb{Z}$. -/
theorem isTopologicalDegree_int : IsTopologicalDegree (discreteTopologicalDegree (E := ℤ)) :=
  isTopologicalDegree_discrete

/-- Concrete counting witness on $\mathbb{Z}$: reflection $n \mapsto -n$ on $(-2, 2)$ has fixed
point $0$ and discrete fixed-point index $1$. -/
theorem discreteFixedPointIndex_neg_Ioo_int :
    discreteFixedPointIndex (fun n : ℤ ↦ -n) (Ioo (-2 : ℤ) 2) = 1 := by
  have hset : fixedPoints (fun n : ℤ ↦ -n) ∩ Ioo (-2 : ℤ) 2 = {0} := by
    ext n; simp only [mem_inter_iff, mem_fixedPoints, IsFixedPt, mem_Ioo, mem_singleton_iff]; omega
  rw [discreteFixedPointIndex_def, hset, ncard_singleton, Nat.cast_one]

end DiscreteModels

end Dynamics
