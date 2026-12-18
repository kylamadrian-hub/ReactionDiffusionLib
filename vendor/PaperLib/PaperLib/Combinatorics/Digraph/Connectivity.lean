module

public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Strong Connectivity, Quasi-Strong Connectivity, Equivariance, and Cut Expansion

This module develops connectivity and symmetry-preserving transformation theory for directed graphs
(`Digraph V`, permitting self-loops) on arbitrary universe-polymorphic vertex types, building on
`PaperLib.Combinatorics.Digraph.Basic` and `TauCeti`'s quiver-walk foundations:

1. **Arc-set realization and closed in-neighborhoods**:
   `Digraph.ofArcSet` realizing any relation `E : Set (V × V)` as a `Digraph V`, and
   `Digraph.closedInNeighborhood` (`insert v (D.inNeighborSet v)`) with membership, `⊥`/`⊤`, and
   monotonicity APIs.
2. **Strong and quasi-strong connectivity**:
   `Digraph.IsStronglyConnected` (mutual reachability along `Relation.ReflTransGen D.Adj`, bridged
   to `@Quiver.IsStronglyConnected V ⟨D.AdjHom⟩` via `Digraph.isStronglyConnected_iff_quiver`) and
   `Digraph.IsQuasiStronglyConnected` (existence of a globally reaching root), together with
   monotone upward closure, `toSimpleGraphInclusive.Preconnected` implications, converse invariance,
   and subsingleton/nontrivial boundary laws.
3. **Equivariance under vertex bijections and symmetric suprema**:
   `Digraph.mapEquiv` transporting a digraph along `e : V ≃ W` with functoriality, isomorphism
   witness `Digraph.isoMapEquiv`, and preservation/reflection of `ReflTransGen`,
   `toSimpleGraphInclusive.Preconnected`, `IsSymmetric`, `IsStronglyConnected`, and
   `IsQuasiStronglyConnected`; plus closure of `Digraph.IsSymmetric` under `iSup` and `sSup`.
4. **Cut-crossing expansion and nontrivial witnesses**:
   generic `Set V` cut-crossing theorems (`Digraph.IsStronglyConnected.exists_adj_mem_notMem`,
   `Digraph.exists_adj_mem_notMem_of_preconnected`, and
   `Digraph.exists_adj_mem_notMem_of_isSymmetric_of_preconnected`) without finiteness or
   decidability hypotheses, and explicit `[Nontrivial]` witnesses on `Fin 2` and `Fin 3`
   (`Digraph.outStarFinThree`).

### Boundary regimes (`\label{rem:digraph_connectivity_boundary}`)
On an empty vertex type, `IsStronglyConnected` and `toSimpleGraphInclusive.Preconnected` hold
vacuously whereas `IsQuasiStronglyConnected` fails for lack of a root (requiring `[Nonempty V]` in
`IsStronglyConnected.isQuasiStronglyConnected`). On `Fin 3`, `Digraph.outStarFinThree` witnesses a
quasi-strongly connected digraph whose underlying simple graph is preconnected yet is neither
strongly connected nor symmetric.

## Main declarations

- `Digraph.ofArcSet`, `Digraph.closedInNeighborhood`
- `Digraph.IsStronglyConnected`, `Digraph.isStronglyConnected_iff_forall_reflTransGen`,
  `Digraph.isStronglyConnected_iff_quiver`, `Digraph.IsStronglyConnected.preconnected`
- `Digraph.IsQuasiStronglyConnected`, `Digraph.IsStronglyConnected.isQuasiStronglyConnected`,
  `Digraph.IsQuasiStronglyConnected.preconnected`
- `Digraph.mapEquiv`, `Digraph.isoMapEquiv`, `Digraph.isSymmetric_iSup`, `Digraph.isSymmetric_sSup`
- `Digraph.IsStronglyConnected.exists_adj_mem_notMem`,
  `Digraph.exists_adj_mem_notMem_of_preconnected`,
  `Digraph.exists_adj_mem_notMem_of_isSymmetric_of_preconnected`
- `Digraph.outStarFinThree`,
  `Digraph.exists_fin_two_isStronglyConnected_and_not_isStronglyConnected`
-/

@[expose] public section

open Function Relation

namespace Digraph

section OfArcSet
variable {V : Type*}

/-- The digraph on `V` whose directed arcs are precisely the ordered pairs in `E`. -/
def ofArcSet (E : Set (V × V)) : Digraph V where Adj u v := (u, v) ∈ E

/-- Definitional unfolding of `Digraph.ofArcSet`. -/
lemma ofArcSet_def (E : Set (V × V)) : ofArcSet E = ⟨fun u v ↦ (u, v) ∈ E⟩ := rfl

/-- Adjacency in `ofArcSet E` is membership `(u, v) ∈ E`. -/
@[simp, grind =] theorem ofArcSet_adj (E : Set (V × V)) (u v : V) :
    (ofArcSet E).Adj u v ↔ (u, v) ∈ E := .rfl

/-- The arc set of `ofArcSet E` recovers `E`. -/
@[simp] theorem arcSet_ofArcSet (E : Set (V × V)) : (ofArcSet E).arcSet = E := rfl

/-- Rebuilding a digraph from its arc set recovers the original digraph. -/
@[simp] theorem ofArcSet_arcSet (D : Digraph V) : ofArcSet D.arcSet = D := rfl

/-- The digraph determined by the empty arc set is `⊥`. -/
@[simp] theorem ofArcSet_empty : ofArcSet (∅ : Set (V × V)) = ⊥ := rfl

/-- The digraph determined by the universal arc set is `⊤`. -/
@[simp] theorem ofArcSet_univ : ofArcSet (Set.univ : Set (V × V)) = ⊤ := rfl

end OfArcSet

section ClosedInNeighborhood
variable {V : Type*}

/-- The closed in-neighborhood `{u | u = v ∨ D.Adj u v}` of a vertex `v` in `D`. -/
def closedInNeighborhood (D : Digraph V) (v : V) : Set V := insert v (D.inNeighborSet v)

/-- Definitional unfolding of `Digraph.closedInNeighborhood`. -/
lemma closedInNeighborhood_def (D : Digraph V) (v : V) :
    D.closedInNeighborhood v = insert v (D.inNeighborSet v) := rfl

/-- Membership characterization for `Digraph.closedInNeighborhood`. -/
@[simp, grind =] theorem mem_closedInNeighborhood_iff {D : Digraph V} {u v : V} :
    u ∈ D.closedInNeighborhood v ↔ u = v ∨ D.Adj u v := .rfl

/-- Every vertex belongs to its own closed in-neighborhood. -/
theorem self_mem_closedInNeighborhood (D : Digraph V) (v : V) : v ∈ D.closedInNeighborhood v :=
  .inl rfl

/-- Any in-neighbor of `v` belongs to `D.closedInNeighborhood v`. -/
theorem mem_closedInNeighborhood_of_adj {D : Digraph V} {u v : V} (h : D.Adj u v) :
    u ∈ D.closedInNeighborhood v :=
  .inr h

/-- In the empty digraph `⊥`, the closed in-neighborhood of `v` is the singleton `{v}`. -/
@[simp] theorem closedInNeighborhood_bot (v : V) :
    (⊥ : Digraph V).closedInNeighborhood v = {v} := by
  ext u
  simp [mem_closedInNeighborhood_iff]

/-- In the complete digraph `⊤`, the closed in-neighborhood of any vertex is `Set.univ`. -/
@[simp] theorem closedInNeighborhood_top (v : V) :
    (⊤ : Digraph V).closedInNeighborhood v = Set.univ := by
  ext u
  simp [mem_closedInNeighborhood_iff]

/-- Closed in-neighborhoods are monotone with respect to spanning subdigraph inclusion. -/
@[gcongr, mono] theorem closedInNeighborhood_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (v : V) :
    D₁.closedInNeighborhood v ⊆ D₂.closedInNeighborhood v :=
  fun _ hu ↦ hu.elim .inl fun hadj ↦ .inr (h hadj)

end ClosedInNeighborhood

section StrongAndQuasiStrong
variable {V : Type*}

private lemma reachable_toSimpleGraphInclusive_of_reflTransGen {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) : D.toSimpleGraphInclusive.Reachable u v := by
  induction h with
  | refl => exact .refl _
  | @tail x y _ hxy ih =>
    by_cases hne : x = y
    exacts [hne ▸ ih, ih.trans (SimpleGraph.Adj.reachable ⟨hne, .inl hxy⟩)]

/-- A digraph `D` is strongly connected if every vertex reaches every other vertex along a
directed walk (`Relation.ReflTransGen D.Adj u v`). -/
def IsStronglyConnected (D : Digraph V) : Prop := ∀ u v : V, ReflTransGen D.Adj u v

/-- Definitional unfolding of `Digraph.IsStronglyConnected`. -/
lemma isStronglyConnected_def (D : Digraph V) :
    D.IsStronglyConnected = ∀ u v : V, ReflTransGen D.Adj u v := rfl

/-- Characterization of `Digraph.IsStronglyConnected` via `Relation.ReflTransGen D.Adj`. -/
@[grind =] theorem isStronglyConnected_iff_forall_reflTransGen {D : Digraph V} :
    D.IsStronglyConnected ↔ ∀ u v : V, ReflTransGen D.Adj u v := .rfl

/-- A digraph `D` is strongly connected if and only if its adjacency arrow family `⟨D.AdjHom⟩` is
strongly connected as a quiver. -/
theorem isStronglyConnected_iff_quiver {D : Digraph V} :
    D.IsStronglyConnected ↔ @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩ :=
  Digraph.isStronglyConnected_iff.symm

/-- Every ordered pair of vertices in a strongly connected digraph is connected by a directed walk.
-/
theorem IsStronglyConnected.reflTransGen {D : Digraph V} (h : D.IsStronglyConnected) (u v : V) :
    ReflTransGen D.Adj u v :=
  h u v

/-- Strong connectivity implies preconnectivity of the inclusive underlying simple graph. -/
theorem IsStronglyConnected.preconnected {D : Digraph V} (h : D.IsStronglyConnected) :
    D.toSimpleGraphInclusive.Preconnected :=
  fun u v ↦ reachable_toSimpleGraphInclusive_of_reflTransGen (h u v)

/-- Strong connectivity is upward closed under spanning subdigraph inclusion. -/
theorem IsStronglyConnected.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (h : D₁.IsStronglyConnected) : D₂.IsStronglyConnected :=
  fun u v ↦ ReflTransGen.mono hle _ _ (h u v)

/-- The complete digraph `⊤` is strongly connected. -/
@[simp] theorem isStronglyConnected_top : (⊤ : Digraph V).IsStronglyConnected :=
  fun _ _ ↦ .single trivial

/-- Arc reversal preserves and reflects strong connectivity. -/
@[simp] theorem isStronglyConnected_reverse_iff {D : Digraph V} :
    D.reverse.IsStronglyConnected ↔ D.IsStronglyConnected := by
  simp only [isStronglyConnected_iff_forall_reflTransGen, reflTransGen_reverse_iff]
  exact forall_comm

/-- The converse `D.reverse` of a strongly connected digraph `D` is strongly connected. -/
theorem IsStronglyConnected.reverse {D : Digraph V} (h : D.IsStronglyConnected) :
    D.reverse.IsStronglyConnected :=
  isStronglyConnected_reverse_iff.mpr h

/-- Every digraph on a subsingleton vertex type is strongly connected. -/
theorem isStronglyConnected_of_subsingleton [Subsingleton V] (D : Digraph V) :
    D.IsStronglyConnected :=
  fun u v ↦ Subsingleton.elim u v ▸ .refl

/-- On a vertex type with at least two vertices, the empty digraph `⊥` is not strongly connected.
-/
theorem not_isStronglyConnected_bot_of_nontrivial [Nontrivial V] :
    ¬ (⊥ : Digraph V).IsStronglyConnected := by
  intro h
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  cases h u v with
  | refl => exact huv rfl
  | tail _ hadj => exact hadj

/-- A digraph `D` is quasi-strongly connected (or rooted) if some vertex `r : V` reaches every
vertex `v : V` along `Relation.ReflTransGen D.Adj r v`. -/
def IsQuasiStronglyConnected (D : Digraph V) : Prop :=
  ∃ r : V, ∀ v : V, ReflTransGen D.Adj r v

/-- Definitional unfolding of `Digraph.IsQuasiStronglyConnected`. -/
lemma isQuasiStronglyConnected_def (D : Digraph V) :
    D.IsQuasiStronglyConnected = ∃ r : V, ∀ v : V, ReflTransGen D.Adj r v := rfl

/-- Characterization of `Digraph.IsQuasiStronglyConnected` via existence of a globally reaching
root. -/
@[grind =] theorem isQuasiStronglyConnected_iff {D : Digraph V} :
    D.IsQuasiStronglyConnected ↔ ∃ r : V, ∀ v : V, ReflTransGen D.Adj r v := .rfl

/-- Every strongly connected digraph on a nonempty vertex type is quasi-strongly connected. -/
theorem IsStronglyConnected.isQuasiStronglyConnected [Nonempty V] {D : Digraph V}
    (h : D.IsStronglyConnected) : D.IsQuasiStronglyConnected :=
  let ⟨r⟩ := ‹Nonempty V›
  ⟨r, h r⟩

/-- Quasi-strong connectivity is upward closed under spanning subdigraph inclusion. -/
theorem IsQuasiStronglyConnected.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (h : D₁.IsQuasiStronglyConnected) : D₂.IsQuasiStronglyConnected :=
  let ⟨r, hr⟩ := h
  ⟨r, fun v ↦ ReflTransGen.mono hle _ _ (hr v)⟩

/-- Quasi-strong connectivity implies preconnectivity of the inclusive underlying simple graph. -/
theorem IsQuasiStronglyConnected.preconnected {D : Digraph V} (h : D.IsQuasiStronglyConnected) :
    D.toSimpleGraphInclusive.Preconnected := fun u v ↦
  let ⟨_, hr⟩ := h
  (reachable_toSimpleGraphInclusive_of_reflTransGen (hr u)).symm.trans
    (reachable_toSimpleGraphInclusive_of_reflTransGen (hr v))

/-- Every digraph on a `Unique` (singleton) vertex type is quasi-strongly connected. -/
theorem isQuasiStronglyConnected_of_unique [Unique V] (D : Digraph V) :
    D.IsQuasiStronglyConnected :=
  ⟨default, fun v ↦ Unique.eq_default v ▸ .refl⟩

/-- On a vertex type with at least two vertices, the empty digraph `⊥` is not quasi-strongly
connected. -/
theorem not_isQuasiStronglyConnected_bot_of_nontrivial [Nontrivial V] :
    ¬ (⊥ : Digraph V).IsQuasiStronglyConnected := by
  rintro ⟨r, hr⟩
  obtain ⟨v, hv⟩ := exists_ne r
  cases hr v with
  | refl => exact hv rfl
  | tail _ hadj => exact hadj

end StrongAndQuasiStrong

section MapEquiv
variable {V W : Type*}

/-- Push a digraph `D` on `V` forward along a bijection `e : V ≃ W`. -/
def mapEquiv (D : Digraph V) (e : V ≃ W) : Digraph W where
  Adj u v := D.Adj (e.symm u) (e.symm v)

/-- Definitional unfolding of `Digraph.mapEquiv`. -/
lemma mapEquiv_def (D : Digraph V) (e : V ≃ W) :
    D.mapEquiv e = ⟨fun u v ↦ D.Adj (e.symm u) (e.symm v)⟩ := rfl

/-- Adjacency characterization for `Digraph.mapEquiv`. -/
@[simp, grind =] theorem mapEquiv_adj (D : Digraph V) (e : V ≃ W) (u v : W) :
    (D.mapEquiv e).Adj u v ↔ D.Adj (e.symm u) (e.symm v) := .rfl

/-- Transporting along the identity equivalence leaves a digraph unchanged. -/
@[simp] theorem mapEquiv_refl (D : Digraph V) : D.mapEquiv (Equiv.refl V) = D := rfl

/-- Transporting along a composite bijection agrees with successive transports. -/
theorem mapEquiv_trans {U : Type*} (D : Digraph V) (e₁ : V ≃ W) (e₂ : W ≃ U) :
    D.mapEquiv (e₁.trans e₂) = (D.mapEquiv e₁).mapEquiv e₂ := rfl

/-- The canonical digraph isomorphism `D ≃ D.mapEquiv e` induced by a vertex bijection `e`. -/
def isoMapEquiv (D : Digraph V) (e : V ≃ W) : D.Iso (D.mapEquiv e) where
  toEquiv := e
  map_rel_iff' := by simp

/-- Forward evaluation of `isoMapEquiv D e` agrees with `e`. -/
@[simp] theorem isoMapEquiv_apply (D : Digraph V) (e : V ≃ W) (v : V) :
    D.isoMapEquiv e v = e v := rfl

/-- Inverse evaluation of `isoMapEquiv D e` agrees with `e.symm`. -/
@[simp] theorem isoMapEquiv_symm_apply (D : Digraph V) (e : V ≃ W) (w : W) :
    (D.isoMapEquiv e).symm w = e.symm w := rfl

/-- Directed reachability in `D.mapEquiv e` corresponds to directed reachability in `D` via
`e.symm`. -/
theorem reflTransGen_mapEquiv_iff {D : Digraph V} {e : V ≃ W} {u v : W} :
    ReflTransGen (D.mapEquiv e).Adj u v ↔ ReflTransGen D.Adj (e.symm u) (e.symm v) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail ((mapEquiv_adj D e _ _).mp hadj)
  · have hfwd : ∀ {a b : V}, ReflTransGen D.Adj a b →
        ReflTransGen (D.mapEquiv e).Adj (e a) (e b) := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hadj ih => exact ih.tail (by simp [hadj])
    intro h
    simpa only [Equiv.apply_symm_apply] using hfwd h

/-- Pushing a digraph forward along `e` commutes with taking the inclusive underlying simple graph.
-/
theorem toSimpleGraphInclusive_mapEquiv (D : Digraph V) (e : V ≃ W) :
    (D.mapEquiv e).toSimpleGraphInclusive = e.simpleGraph D.toSimpleGraphInclusive := by
  ext u v
  simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, e.symm.injective.ne_iff]

/-- Transporting along a vertex bijection preserves and reflects preconnectivity of the inclusive
underlying simple graph. -/
@[simp] theorem preconnected_mapEquiv_iff {D : Digraph V} {e : V ≃ W} :
    (D.mapEquiv e).toSimpleGraphInclusive.Preconnected ↔ D.toSimpleGraphInclusive.Preconnected := by
  rw [toSimpleGraphInclusive_mapEquiv]
  exact (SimpleGraph.Iso.comap e.symm D.toSimpleGraphInclusive).preconnected_iff

/-- Transporting along a vertex bijection preserves and reflects symmetry. -/
@[simp] theorem isSymmetric_mapEquiv_iff {D : Digraph V} {e : V ≃ W} :
    (D.mapEquiv e).IsSymmetric ↔ D.IsSymmetric := by
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ h huv⟩
  have h' := h (u := e u) (v := e v)
  simp only [mapEquiv_adj, Equiv.symm_apply_apply] at h'
  exact h' huv

/-- Transporting along a vertex bijection preserves and reflects strong connectivity. -/
@[simp] theorem isStronglyConnected_mapEquiv_iff {D : Digraph V} {e : V ≃ W} :
    (D.mapEquiv e).IsStronglyConnected ↔ D.IsStronglyConnected := by
  simp only [isStronglyConnected_iff_forall_reflTransGen, reflTransGen_mapEquiv_iff]
  exact ⟨fun h u v ↦ by simpa using h (e u) (e v), fun h u v ↦ h (e.symm u) (e.symm v)⟩

/-- Transporting along a vertex bijection preserves and reflects quasi-strong connectivity. -/
@[simp] theorem isQuasiStronglyConnected_mapEquiv_iff {D : Digraph V} {e : V ≃ W} :
    (D.mapEquiv e).IsQuasiStronglyConnected ↔ D.IsQuasiStronglyConnected := by
  simp only [isQuasiStronglyConnected_iff, reflTransGen_mapEquiv_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨e.symm r, fun v ↦ by simpa using hr (e v)⟩,
    fun ⟨r, hr⟩ ↦ ⟨e r, fun v ↦ by simpa using hr (e.symm v)⟩⟩

end MapEquiv

section SymmetricSuprema
variable {V : Type*}

/-- Any indexed supremum of symmetric digraphs on `V` is symmetric. -/
theorem isSymmetric_iSup {ι : Sort*} {f : ι → Digraph V} (hf : ∀ i, (f i).IsSymmetric) :
    (⨆ i, f i).IsSymmetric := by
  intro u v huv
  obtain ⟨i, hi⟩ := iSup_adj.mp huv
  exact iSup_adj.mpr ⟨i, hf i hi⟩

/-- Any set supremum of symmetric digraphs on `V` is symmetric. -/
theorem isSymmetric_sSup {S : Set (Digraph V)} (hS : ∀ D ∈ S, D.IsSymmetric) :
    (sSup S).IsSymmetric := by
  intro u v huv
  obtain ⟨D, hD, hadj⟩ := sSup_adj.mp huv
  exact sSup_adj.mpr ⟨D, hD, hS D hD hadj⟩

end SymmetricSuprema

section CutExpansion
variable {V : Type*}

/-- **Directed cut expansion**: in a strongly connected digraph `D` on an arbitrary vertex type
`V`, every proper nonempty subset `S : Set V` has an outgoing arc `(u, v)` with `u ∈ S` and
`v ∉ S`. -/
theorem IsStronglyConnected.exists_adj_mem_notMem {D : Digraph V} (h : D.IsStronglyConnected)
    {S : Set V} (hne : S.Nonempty) (hnu : S ≠ Set.univ) :
    ∃ u ∈ S, ∃ v ∉ S, D.Adj u v := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨t, ht⟩ := Set.nonempty_compl.mpr hnu
  have hex : ∀ {a b : V}, ReflTransGen D.Adj a b → a ∈ S → b ∉ S →
      ∃ u ∈ S, ∃ v ∉ S, D.Adj u v := by
    intro a b hab ha hb
    induction hab with
    | refl => exact (hb ha).elim
    | @tail x y _ hxy ih =>
      by_cases hx : x ∈ S
      · exact ⟨x, hx, y, hb, hxy⟩
      · exact ih hx
  exact hex (h s t) hs ht

/-- **Weakly connected cut expansion**: whenever `D.toSimpleGraphInclusive` is preconnected on an
arbitrary vertex type `V`, every proper nonempty subset `S : Set V` has a crossing pair `(u, v)`
with `u ∈ S`, `v ∉ S`, and `D.Adj u v ∨ D.Adj v u`. -/
theorem exists_adj_mem_notMem_of_preconnected {D : Digraph V}
    (h : D.toSimpleGraphInclusive.Preconnected) {S : Set V} (hne : S.Nonempty)
    (hnu : S ≠ Set.univ) : ∃ u ∈ S, ∃ v ∉ S, D.Adj u v ∨ D.Adj v u := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨t, ht⟩ := Set.nonempty_compl.mpr hnu
  obtain ⟨p⟩ := h s t
  induction p with
  | nil => exact (ht hs).elim
  | @cons u w _ hadj _ ih =>
    by_cases hw : w ∈ S
    · exact ih hw ht
    · exact ⟨u, hs, w, hw, hadj.2⟩

/-- **Symmetric preconnected cut expansion**: in a symmetric digraph `D` whose inclusive underlying
simple graph is preconnected, every proper nonempty subset `S : Set V` has a directed outgoing arc
`(u, v)` with `u ∈ S` and `v ∉ S`. -/
theorem exists_adj_mem_notMem_of_isSymmetric_of_preconnected {D : Digraph V}
    (hsymm : D.IsSymmetric) (h : D.toSimpleGraphInclusive.Preconnected) {S : Set V}
    (hne : S.Nonempty) (hnu : S ≠ Set.univ) : ∃ u ∈ S, ∃ v ∉ S, D.Adj u v := by
  obtain ⟨u, hu, v, hv, hadj | hadj⟩ := exists_adj_mem_notMem_of_preconnected h hne hnu
  exacts [⟨u, hu, v, hv, hadj⟩, ⟨u, hu, v, hv, hsymm hadj⟩]

end CutExpansion

section Witnesses

/-- The directed out-star on `Fin 3` with arcs `(0, 1)` and `(0, 2)`. -/
def outStarFinThree : Digraph (Fin 3) := ofArcSet {(0, 1), (0, 2)}

/-- Definitional unfolding of `Digraph.outStarFinThree`. -/
lemma outStarFinThree_def : outStarFinThree = ofArcSet {(0, 1), (0, 2)} := rfl

/-- Adjacency characterization for `Digraph.outStarFinThree`. -/
@[simp, grind =] theorem outStarFinThree_adj (u v : Fin 3) :
    outStarFinThree.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) := by
  simp [outStarFinThree_def, ofArcSet_adj, Prod.mk.injEq]

/-- The directed out-star on `Fin 3` is quasi-strongly connected (rooted at `0`). -/
theorem isQuasiStronglyConnected_outStarFinThree : outStarFinThree.IsQuasiStronglyConnected := by
  refine ⟨0, fun v ↦ ?_⟩
  fin_cases v
  · exact .refl
  · exact .single (by simp)
  · exact .single (by simp)

/-- The inclusive underlying simple graph of `outStarFinThree` is preconnected. -/
theorem preconnected_outStarFinThree : outStarFinThree.toSimpleGraphInclusive.Preconnected :=
  isQuasiStronglyConnected_outStarFinThree.preconnected

/-- The directed out-star on `Fin 3` is not strongly connected. -/
theorem not_isStronglyConnected_outStarFinThree : ¬ outStarFinThree.IsStronglyConnected := by
  intro h
  cases h 1 0 with
  | tail _ hadj => simp at hadj

/-- The directed out-star on `Fin 3` is not symmetric. -/
theorem not_isSymmetric_outStarFinThree : ¬ outStarFinThree.IsSymmetric := by
  intro h
  have h10 : outStarFinThree.Adj 1 0 := h (by simp : outStarFinThree.Adj 0 1)
  simp at h10

/-- Nontrivial positive and negative witnesses for `IsStronglyConnected` on `Fin 2`. -/
theorem exists_fin_two_isStronglyConnected_and_not_isStronglyConnected :
    (∃ D : Digraph (Fin 2), D.IsStronglyConnected) ∧
      ∃ E : Digraph (Fin 2), ¬ E.IsStronglyConnected :=
  ⟨⟨⊤, isStronglyConnected_top⟩, ⟨⊥, not_isStronglyConnected_bot_of_nontrivial⟩⟩

end Witnesses

end Digraph
