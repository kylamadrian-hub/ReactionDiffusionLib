module

public import PaperLib.Topology.FixedPoint.Kakutani
public import PaperLib.Topology.FixedPoint.KyFanEquilibrium
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Upper Hemicontinuity, Closed Graphs, and the Fan–Glicksberg Fixed-Point Theorem

This module connects Mathlib's `UpperHemicontinuousOn` with closed-graph correspondences on subsets
(`HasClosedGraphOn`), establishes the equivalence between closed graphs and upper hemicontinuity
with closed values into compact Hausdorff targets (together with first-countable subspace
sequential characterizations), and proves the unconditional Fan–Glicksberg fixed-point theorem on
nonempty compact convex subsets of Hausdorff locally convex real topological vector spaces,
Tychonoff's single-valued fixed-point theorem, and fixed-point transfer along injective continuous
convex embeddings.

## Main declarations

- `upperHemicontinuousOn_iff_exists_nhds`, `upperHemicontinuousOn_iff_exists_open`,
  `UpperHemicontinuousOn.image_of_continuousOn`, `UpperHemicontinuousOn.image_of_continuous`:
  ambient and open neighborhood characterizations and postcomposition functoriality for
  `UpperHemicontinuousOn`.
- `hasClosedGraphOn_iff_upperHemicontinuousOn`, `hasClosedGraphOn_iff_seq_subspace`,
  `upperHemicontinuousOn_of_seq_tendsto_subseq`: equivalence between `HasClosedGraphOn` and
  `UpperHemicontinuousOn` with closed values on compact Hausdorff domains, and sequential
  characterizations on first-countable subspaces.
- `simplexBarycenter`, `fanThickenedSimplexMap`, `exists_approx_fixedPt_of_mem_nhds_zero`,
  `exists_isKakutaniFixedPtOn_of_locallyConvexSpace`,
  `exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn`: the Fan–Glicksberg fixed-point theorem in
  Hausdorff locally convex real topological vector spaces.
- `exists_isFixedPt_of_locallyConvexSpace`, `exists_isKakutaniFixedPtOn_of_continuousOn_injOn`,
  `exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn_of_continuousOn_injOn`,
  `exists_isFixedPt_of_continuousOn_injOn`: Tychonoff's fixed-point theorem and fixed-point
  transfer along injective continuous convex embeddings.
-/

@[expose] public section

section UpperHemicontinuousCorrespondences

open Filter Topology

variable {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]

/-- Let $E$ and $F$ be topological spaces, $K \subseteq E$, and $\Phi : E \to \mathcal{P}(F)$. Then
$\Phi$ satisfies `UpperHemicontinuousOn` on $K$ if and only if for every $x \in K$ and open
$U \subseteq F$ containing $\Phi(x)$, there exists an ambient neighborhood $V \in \mathcal{N}(x)$
such that $\Phi(x') \subseteq U$ for all $x' \in K \cap V$. -/
lemma upperHemicontinuousOn_iff_exists_nhds {K : Set E} {Φ : E → Set F} :
    UpperHemicontinuousOn Φ K ↔
      ∀ x ∈ K, ∀ U : Set F, IsOpen U → Φ x ⊆ U →
        ∃ V ∈ 𝓝 x, ∀ x' ∈ K, x' ∈ V → Φ x' ⊆ U := by
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  refine ⟨fun h x hx U hU hΦU ↦ ?_, fun h x hx U hU hΦU ↦ ?_⟩
  · have hV := eventually_nhdsWithin_iff.mp (h x hx U hU hΦU)
    exact ⟨{x' : E | x' ∈ K → Φ x' ⊆ U}, hV, fun x' hx'K hx'V ↦ hx'V hx'K⟩
  · rcases h x hx U hU hΦU with ⟨V, hV, hsub⟩
    exact eventually_nhdsWithin_iff.mpr
      (Filter.mem_of_superset hV fun x' hx'V hx'K ↦ hsub x' hx'K hx'V)

/-- Let $E$ and $F$ be topological spaces, $K \subseteq E$, and $\Phi : E \to \mathcal{P}(F)$. Then
$\Phi$ satisfies `UpperHemicontinuousOn` on $K$ if and only if for every $x \in K$ and open
$U \subseteq F$ containing $\Phi(x)$, there exists an open set $V \subseteq E$ with $x \in V$ such
that $\Phi(x') \subseteq U$ for all $x' \in K \cap V$. -/
lemma upperHemicontinuousOn_iff_exists_open {K : Set E} {Φ : E → Set F} :
    UpperHemicontinuousOn Φ K ↔
      ∀ x ∈ K, ∀ U : Set F, IsOpen U → Φ x ⊆ U →
        ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ ∀ x' ∈ K, x' ∈ V → Φ x' ⊆ U := by
  rw [upperHemicontinuousOn_iff_exists_nhds]
  refine ⟨fun h x hx U hU hΦU ↦ ?_, fun h x hx U hU hΦU ↦ ?_⟩
  · rcases h x hx U hU hΦU with ⟨W, hW, hsub⟩
    rcases mem_nhds_iff.mp hW with ⟨V, hVW, hVo, hxV⟩
    exact ⟨V, hVo, hxV, fun x' hx'K hx'V ↦ hsub x' hx'K (hVW hx'V)⟩
  · rcases h x hx U hU hΦU with ⟨V, hVo, hxV, hsub⟩
    exact ⟨V, hVo.mem_nhds hxV, hsub⟩

/-- Postcomposition of an upper hemicontinuous correspondence $\Phi : E \to \mathcal{P}(F)$ on
$K \subseteq E$ whose values on $K$ lie in $M \subseteq F$ with a map $g : F \to G$ continuous on
$M$ is upper hemicontinuous on $K$. -/
lemma UpperHemicontinuousOn.image_of_continuousOn {K : Set E} {M : Set F} {Φ : E → Set F}
    {g : F → G} (hΦ : UpperHemicontinuousOn Φ K) (hΦM : ∀ x ∈ K, Φ x ⊆ M)
    (hg : ContinuousOn g M) :
    UpperHemicontinuousOn (fun x ↦ g '' Φ x) K := by
  rw [upperHemicontinuousOn_iff_forall_isOpen] at hΦ ⊢
  intro x hx W hW hgW
  have hg_rest : Continuous (M.domRestrict g) := continuousOn_iff_continuous_domRestrict.mp hg
  rcases isOpen_induced_iff.mp (hW.preimage hg_rest) with ⟨O, hOo, hOeq⟩
  have hΦO : Φ x ⊆ O := fun y hy ↦ by
    have hyM : y ∈ M := hΦM x hx hy
    have hmem : (⟨y, hyM⟩ : M) ∈ M.domRestrict g ⁻¹' W := hgW ⟨y, hy, rfl⟩
    rw [← hOeq] at hmem
    exact hmem
  refine ((hΦ x hx O hOo hΦO).and self_mem_nhdsWithin).mono fun x' ⟨hx'O, hx'K⟩ ↦ ?_
  rintro _ ⟨y, hy, rfl⟩
  have hyM : y ∈ M := hΦM x' hx'K hy
  have hmem : (⟨y, hyM⟩ : M) ∈ Subtype.val ⁻¹' O := hx'O hy
  rw [hOeq] at hmem
  exact hmem

/-- Postcomposition of an upper hemicontinuous correspondence $\Phi : E \to \mathcal{P}(F)$ on
$K \subseteq E$ with a globally continuous map $g : F \to G$ is upper hemicontinuous on $K$. -/
lemma UpperHemicontinuousOn.image_of_continuous {K : Set E} {Φ : E → Set F} {g : F → G}
    (hΦ : UpperHemicontinuousOn Φ K) (hg : Continuous g) :
    UpperHemicontinuousOn (fun x ↦ g '' Φ x) K :=
  hΦ.image_of_continuousOn (fun _ _ ↦ Set.subset_univ _) hg.continuousOn

/-- On $[0, 1] \subseteq \mathbb{R}$, the interval-valued correspondence
$x \mapsto [x / 2, 1]$ satisfies `UpperHemicontinuousOn`. -/
lemma upperHemicontinuousOn_Icc_half :
    UpperHemicontinuousOn (fun x ↦ Set.Icc (x / 2) 1) (Set.Icc (0 : ℝ) 1) := by
  have hcg : HasClosedGraphOn (Set.Icc (0 : ℝ) 1) (fun x ↦ Set.Icc (x / 2) 1) := by
    have heq : correspondenceSubspaceGraph (Set.Icc (0 : ℝ) 1) (fun x ↦ Set.Icc (x / 2) 1) =
        {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
          (p.1 : ℝ) / 2 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1} := by
      ext p
      exact mem_correspondenceSubspaceGraph_iff
    rw [hasClosedGraphOn_iff, heq]
    exact (isClosed_le ((continuous_subtype_val.comp continuous_fst).div_const 2)
      (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hsub : ∀ z ∈ Set.Icc (0 : ℝ) 1, Set.Icc (z / 2) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
    fun z hz y hy ↦ ⟨by linarith [hz.1, hy.1], hy.2⟩
  rw [upperHemicontinuousOn_iff_exists_nhds]
  intro x hx U hU hΦU
  obtain ⟨δ, hδ, hball⟩ := hcg.exists_dist_lt_subset isCompact_Icc hsub hx hU hΦU
  exact ⟨Metric.ball x δ, Metric.ball_mem_nhds x hδ,
    fun x' hx'K hx'B ↦ hball x' hx'K (Metric.mem_ball.mp hx'B)⟩

/-- On $[0, 1] \subseteq \mathbb{R}$, the step correspondence mapping $x \le 0$ to $\{0\}$ and
$x > 0$ to $\{1\}$ fails `UpperHemicontinuousOn`. -/
lemma not_upperHemicontinuousOn_Icc_step :
    ¬ UpperHemicontinuousOn (fun x ↦ if x ≤ 0 then {(0 : ℝ)} else {1}) (Set.Icc (0 : ℝ) 1) := by
  rw [upperHemicontinuousOn_iff_exists_nhds]
  intro h
  have h0K : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h0U : (if (0 : ℝ) ≤ 0 then {(0 : ℝ)} else {1}) ⊆ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    simp only [le_refl, ↓reduceIte, Set.singleton_subset_iff, Set.mem_Ioo]
    norm_num
  rcases h 0 h0K (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) isOpen_Ioo h0U with ⟨V, hV, hsub⟩
  rcases Metric.mem_nhds_iff.mp hV with ⟨δ, hδ, hball⟩
  let x' : ℝ := min 1 (δ / 2)
  have hx'_pos : 0 < x' := lt_min zero_lt_one (half_pos hδ)
  have hx'K : x' ∈ Set.Icc (0 : ℝ) 1 := ⟨hx'_pos.le, min_le_left 1 (δ / 2)⟩
  have hx'V : x' ∈ V := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx'_pos]
    exact (min_le_right 1 (δ / 2)).trans_lt (half_lt_self hδ))
  have h1 : (1 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    have hmem := hsub x' hx'K hx'V
    simp only [not_le.mpr hx'_pos, ↓reduceIte, Set.singleton_subset_iff] at hmem
    exact hmem
  linarith [h1.2]

end UpperHemicontinuousCorrespondences

section ClosedGraphEquivalence

open Filter Topology

/-- Let $E$ and $F$ be topological spaces, $K \subseteq E$, and $L \subseteq F$ be compact. If
$\Phi : E \to \mathcal{P}(F)$ satisfies $\Phi(x) \subseteq L$ for all $x \in K$ and its subspace
graph $\{(x, y) \in K \times L \mid y \in \Phi(x)\}$ is closed in $K \times L$, then $\Phi$ is
upper hemicontinuous on $K$. -/
theorem upperHemicontinuousOn_of_isClosed_subspace_graph {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {K : Set E} {L : Set F} {Φ : E → Set F} (hL : IsCompact L)
    (hΦL : ∀ x ∈ K, Φ x ⊆ L)
    (hclosed : IsClosed {p : K × L | (p.2 : F) ∈ Φ (p.1 : E)}) :
    UpperHemicontinuousOn Φ K := by
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  rw [upperHemicontinuousOn_iff_exists_open]
  intro x hx U hU hΦU
  let bad : Set (K × L) := {p : K × L | (p.2 : F) ∈ Φ (p.1 : E)} ∩
    {p : K × L | (p.2 : F) ∉ U}
  have hbad_closed : IsClosed bad :=
    hclosed.inter (hU.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd))
  have hproj_closed : IsClosed (Prod.fst '' bad) :=
    isClosedMap_fst_of_compactSpace bad hbad_closed
  have hx_not_mem : (⟨x, hx⟩ : K) ∉ Prod.fst '' bad := by
    rintro ⟨⟨_, y, hyL⟩, ⟨hyΦ, hyU⟩, hfst⟩
    simp only at hfst
    subst hfst
    exact hyU (hΦU hyΦ)
  rcases isOpen_induced_iff.mp hproj_closed.isOpen_compl with ⟨V, hVo, hVeq⟩
  have hxV : x ∈ V := by
    have : (⟨x, hx⟩ : K) ∈ (Prod.fst '' bad)ᶜ := hx_not_mem
    rw [← hVeq] at this
    exact this
  refine ⟨V, hVo, hxV, fun x' hx'K hx'V y hyΦ ↦ ?_⟩
  by_contra hyU
  have hx'compl : (⟨x', hx'K⟩ : K) ∈ (Prod.fst '' bad)ᶜ := by
    rw [← hVeq]
    exact hx'V
  exact hx'compl ⟨(⟨x', hx'K⟩, ⟨y, hΦL x' hx'K hyΦ⟩), ⟨hyΦ, hyU⟩, rfl⟩

/-- If $K \subseteq X$ is compact and $\Phi : X \to \mathcal{P}(X)$ maps $K$ into subsets of $K$
and has a closed graph on $K$, then $\Phi$ is upper hemicontinuous on $K$. -/
theorem HasClosedGraphOn.upperHemicontinuousOn {X : Type*} [TopologicalSpace X] {K : Set X}
    {Φ : X → Set X} (hΦ : HasClosedGraphOn K Φ) (hK : IsCompact K) (hΦK : ∀ x ∈ K, Φ x ⊆ K) :
    UpperHemicontinuousOn Φ K := by
  have hclosed : IsClosed {p : K × K | (p.2 : X) ∈ Φ (p.1 : X)} := by
    rw [← correspondenceSubspaceGraph_def]
    exact hΦ.isClosed_correspondenceSubspaceGraph
  exact upperHemicontinuousOn_of_isClosed_subspace_graph hK hΦK hclosed

/-- Let $E$ be a topological space, $F$ be a Hausdorff space, $K \subseteq E$, $L \subseteq F$, and
$\Phi : E \to \mathcal{P}(F)$ be upper hemicontinuous on $K$ with compact values $\Phi(x)$ for all
$x \in K$. Then $\{(x, y) \in K \times L \mid y \in \Phi(x)\}$ is closed in $K \times L$. -/
theorem isClosed_subspace_graph_of_upperHemicontinuousOn_of_isCompact {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [T2Space F] {K : Set E} {L : Set F} {Φ : E → Set F}
    (hΦ : UpperHemicontinuousOn Φ K) (hcpt : ∀ x ∈ K, IsCompact (Φ x)) :
    IsClosed {p : K × L | (p.2 : F) ∈ Φ (p.1 : E)} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨⟨x, hxK⟩, ⟨y, hyL⟩⟩ hnot
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hnot
  obtain ⟨U, W, hUo, hWo, hΦU, hyW, hdisj⟩ := (hcpt x hxK).separation_of_notMem hnot
  rcases (upperHemicontinuousOn_iff_exists_open.mp hΦ) x hxK U hUo hΦU with ⟨V, hVo, hxV, hsub⟩
  refine ⟨(Subtype.val ⁻¹' V) ×ˢ (Subtype.val ⁻¹' W), ?_, ?_, ⟨hxV, hyW⟩⟩
  · rintro ⟨⟨x', hx'K⟩, ⟨y', hy'L⟩⟩ ⟨hx'V, hy'W⟩ hy'Φ
    exact Set.disjoint_left.mp hdisj (hsub x' hx'K hx'V hy'Φ) hy'W
  · exact (hVo.preimage continuous_subtype_val).prod (hWo.preimage continuous_subtype_val)

/-- In a Hausdorff space $X$, any correspondence $\Phi : X \to \mathcal{P}(X)$ that is upper
hemicontinuous on $K \subseteq X$ with compact values $\Phi(x)$ for every $x \in K$ satisfies
`HasClosedGraphOn` on $K$. -/
theorem UpperHemicontinuousOn.hasClosedGraphOn_of_isCompact {X : Type*} [TopologicalSpace X]
    [T2Space X] {K : Set X} {Φ : X → Set X} (hΦ : UpperHemicontinuousOn Φ K)
    (hcpt : ∀ x ∈ K, IsCompact (Φ x)) : HasClosedGraphOn K Φ := by
  rw [hasClosedGraphOn_iff, correspondenceSubspaceGraph_def]
  exact isClosed_subspace_graph_of_upperHemicontinuousOn_of_isCompact hΦ hcpt

/-- Let $X$ be a Hausdorff space, $K \subseteq X$ be compact, and $\Phi : X \to \mathcal{P}(X)$
satisfy $\Phi(x) \subseteq K$ for all $x \in K$. Then $\Phi$ has a closed graph on $K$ if and only
if $\Phi$ is upper hemicontinuous on $K$ and $\Phi(x)$ is closed in $X$ for every $x \in K$. -/
theorem hasClosedGraphOn_iff_upperHemicontinuousOn {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} {Φ : X → Set X} (hK : IsCompact K) (hΦK : ∀ x ∈ K, Φ x ⊆ K) :
    HasClosedGraphOn K Φ ↔ UpperHemicontinuousOn Φ K ∧ ∀ x ∈ K, IsClosed (Φ x) := by
  refine ⟨fun hcg ↦ ⟨hcg.upperHemicontinuousOn hK hΦK,
    fun x hx ↦ hcg.isClosed_apply hK.isClosed hΦK hx⟩, ?_⟩
  rintro ⟨huhc, hclosed⟩
  exact huhc.hasClosedGraphOn_of_isCompact
    fun x hx ↦ hK.of_isClosed_subset (hclosed x hx) (hΦK x hx)

/-- Sequential characterization of `HasClosedGraphOn` when the subspace $K \subseteq X$ is
first-countable: $\Phi$ has a closed graph on $K$ if and only if for all sequences $x_n \to x$ and
$y_n \to y$ in $K$ with $y_n \in \Phi(x_n)$ for all $n \in \mathbb{N}$, one has $y \in \Phi(x)$. -/
theorem hasClosedGraphOn_iff_seq_subspace {X : Type*} [TopologicalSpace X] {K : Set X}
    [FirstCountableTopology K] {Φ : X → Set X} :
    HasClosedGraphOn K Φ ↔
      ∀ (xseq yseq : ℕ → X) {x y : X}, x ∈ K → y ∈ K →
        (∀ n, xseq n ∈ K) → (∀ n, yseq n ∈ K) → (∀ n, yseq n ∈ Φ (xseq n)) →
        Tendsto xseq atTop (𝓝 x) → Tendsto yseq atTop (𝓝 y) → y ∈ Φ x := by
  refine ⟨fun hcg xseq yseq {x y} hx hy hxseq hyseq hmem htx hty ↦
    hcg.mem_of_tendsto hx hy hxseq hyseq hmem htx hty, fun hseq ↦ ?_⟩
  rw [hasClosedGraphOn_iff, ← isSeqClosed_iff_isClosed]
  intro pseq p hp_mem hp_tendsto
  have htx : Tendsto (fun n ↦ ((pseq n).1 : X)) atTop (𝓝 (p.1 : X)) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hp_tendsto
  have hty : Tendsto (fun n ↦ ((pseq n).2 : X)) atTop (𝓝 (p.2 : X)) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hp_tendsto
  exact mem_correspondenceSubspaceGraph_iff.mpr
    (hseq (fun n ↦ (pseq n).1) (fun n ↦ (pseq n).2) p.1.2 p.2.2
      (fun n ↦ (pseq n).1.2) (fun n ↦ (pseq n).2.2)
      (fun n ↦ mem_correspondenceSubspaceGraph_iff.mp (hp_mem n)) htx hty)

/-- Sequential characterization of `HasClosedGraphOn` on a closed first-countable subset
$K \subseteq X$ with $\Phi(x) \subseteq K$ for all $x \in K$: $\Phi$ has a closed graph on $K$ if
and only if whenever $x_n \in K$ converges to $x \in K$, $y_n \in \Phi(x_n)$, and $y_n \to y$ in
$X$, one has $y \in \Phi(x)$. -/
theorem hasClosedGraphOn_iff_seq_of_isClosed {X : Type*} [TopologicalSpace X] {K : Set X}
    [FirstCountableTopology K] {Φ : X → Set X} (hK : IsClosed K) (hΦK : ∀ x ∈ K, Φ x ⊆ K) :
    HasClosedGraphOn K Φ ↔
      ∀ (xseq yseq : ℕ → X) {x y : X}, x ∈ K →
        (∀ n, xseq n ∈ K) → (∀ n, yseq n ∈ Φ (xseq n)) →
        Tendsto xseq atTop (𝓝 x) → Tendsto yseq atTop (𝓝 y) → y ∈ Φ x := by
  rw [hasClosedGraphOn_iff_seq_subspace]
  refine ⟨fun h xseq yseq {x y} hx hxseq hmem htx hty ↦ ?_,
    fun h xseq yseq {x y} hx _ hxseq _ hmem htx hty ↦ h xseq yseq hx hxseq hmem htx hty⟩
  have hyseq : ∀ n, yseq n ∈ K := fun n ↦ hΦK (xseq n) (hxseq n) (hmem n)
  have hy : y ∈ K := hK.mem_of_tendsto hty (Eventually.of_forall hyseq)
  exact h xseq yseq hx hy hxseq hyseq hmem htx hty

/-- Let $E$ and $F$ be topological spaces and let $K \subseteq E$ be a subset whose subspace
topology is first-countable. Suppose that for every sequence $(x_n)$ in $K$ converging to $x \in K$
and every sequence $(y_n)$ in $F$ with $y_n \in \Phi(x_n)$ for all $n \in \mathbb{N}$:
1. $(y_n)$ admits a convergent subsequence in $F$; and
2. whenever $y_n \to y$ in $F$, one has $y \in \Phi(x)$.
Then $\Phi$ is upper hemicontinuous on $K$. -/
theorem upperHemicontinuousOn_of_seq_tendsto_subseq {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {K : Set E} [FirstCountableTopology K] {Φ : E → Set F}
    (hrel_cpt : ∀ (xseq : ℕ → E) (yseq : ℕ → F) {x : E}, x ∈ K → (∀ n, xseq n ∈ K) →
      (∀ n, yseq n ∈ Φ (xseq n)) → Tendsto xseq atTop (𝓝 x) →
      ∃ y : F, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (yseq ∘ φ) atTop (𝓝 y))
    (hseq_closed : ∀ (xseq : ℕ → E) (yseq : ℕ → F) {x : E} {y : F}, x ∈ K →
      (∀ n, xseq n ∈ K) → (∀ n, yseq n ∈ Φ (xseq n)) →
      Tendsto xseq atTop (𝓝 x) → Tendsto yseq atTop (𝓝 y) → y ∈ Φ x) :
    UpperHemicontinuousOn Φ K := by
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  intro x hx U hU hΦU
  by_contra hnot
  obtain ⟨B, hB⟩ := (𝓝 (⟨x, hx⟩ : K)).exists_antitone_basis
  have hex : ∀ n : ℕ, ∃ z : K, z ∈ B n ∧ ∃ y ∈ Φ z, y ∉ U := by
    intro n
    by_contra! hall
    have hBn : B n ∈ comap (Subtype.val : K → E) (𝓝 ((⟨x, hx⟩ : K) : E)) := by
      rw [← nhds_induced]
      exact hB.toHasBasis.mem_of_mem trivial
    rcases Filter.mem_comap.mp hBn with ⟨W, hW, hWB⟩
    have hmemK : K ∩ W ∈ 𝓝[K] x :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hW)
    refine hnot (Filter.eventually_iff.mpr (Filter.mem_of_superset hmemK ?_))
    rintro x' ⟨hx'K, hx'W⟩ y hyΦ
    exact hall ⟨x', hx'K⟩ (hWB hx'W) y hyΦ
  choose z hzB y hyΦ hyU using hex
  have htz_sub : Tendsto z atTop (𝓝 (⟨x, hx⟩ : K)) :=
    hB.toHasBasis.tendsto_right_iff.mpr fun n _ ↦
      Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hB.antitone hm (hzB m)⟩
  have htz : Tendsto (fun n ↦ (z n : E)) atTop (𝓝 x) :=
    continuous_subtype_val.continuousAt.tendsto.comp htz_sub
  obtain ⟨yStar, φ, hφ_mono, hty⟩ :=
    hrel_cpt (fun n ↦ z n) y hx (fun n ↦ (z n).2) hyΦ htz
  have hyStar_Φ : yStar ∈ Φ x :=
    hseq_closed (fun k ↦ z (φ k)) (y ∘ φ) hx (fun k ↦ (z (φ k)).2) (fun k ↦ hyΦ (φ k))
      (htz.comp hφ_mono.tendsto_atTop) hty
  have hyStar_compl : yStar ∈ Uᶜ :=
    hU.isClosed_compl.mem_of_tendsto hty (Eventually.of_forall fun k ↦ hyU (φ k))
  exact hyStar_compl (hΦU hyStar_Φ)

end ClosedGraphEquivalence

section FanGlicksbergFixedPoint

open Filter Topology

/-- In any topological additive group $E$, every neighborhood $U \in \mathcal{N}(0)$ contains an
open neighborhood $V_0$ of $0$ whose closure satisfies $\overline{V_0} \subseteq U$. -/
lemma exists_open_zero_closure_subset {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ V₀ : Set E, IsOpen V₀ ∧ (0 : E) ∈ V₀ ∧ closure V₀ ⊆ U := by
  have hsub_cont : ContinuousAt (fun p : E × E ↦ p.1 - p.2) (0, 0) :=
    (continuous_fst.sub continuous_snd).continuousAt
  have h00 : (fun p : E × E ↦ p.1 - p.2) ⁻¹' U ∈ 𝓝 ((0 : E), (0 : E)) :=
    hsub_cont (by simpa using hU)
  rcases mem_nhds_prod_iff.mp h00 with ⟨V₁, hV₁, V₂, hV₂, hprod⟩
  rcases mem_nhds_iff.mp (Filter.inter_mem hV₁ hV₂) with ⟨V₀, hV₀_sub, hV₀_open, h0V₀⟩
  refine ⟨V₀, hV₀_open, h0V₀, fun x hx ↦ ?_⟩
  have hx_open : IsOpen ((fun y : E ↦ y - x) ⁻¹' V₀) :=
    hV₀_open.preimage (continuous_id.sub continuous_const)
  have hx_mem : x ∈ (fun y : E ↦ y - x) ⁻¹' V₀ := by simpa using h0V₀
  rcases mem_closure_iff.mp hx ((fun y : E ↦ y - x) ⁻¹' V₀) hx_open hx_mem with ⟨y, hyx, hyV₀⟩
  have hdiff : y - (y - x) ∈ U := hprod (Set.mk_mem_prod (hV₀_sub hyV₀).1 (hV₀_sub hyx).2)
  simpa [sub_sub_cancel] using hdiff

/-- In a locally convex real topological vector space $E$, every neighborhood $U \in \mathcal{N}(0)$
contains a symmetric convex open neighborhood $W$ of $0$ whose closure satisfies
$\overline{W} \subseteq U$. -/
lemma exists_convex_open_symm_closure_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ Convex ℝ W ∧ (∀ w ∈ W, -w ∈ W) ∧ closure W ⊆ U := by
  obtain ⟨V₀, hV₀_open, h0V₀, hclos⟩ := exists_open_zero_closure_subset hU
  rcases (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.mp (hV₀_open.mem_nhds h0V₀) with
    ⟨S, ⟨h0S, hS_open, hS_conv⟩, hSV₀⟩
  let W : Set E := S ∩ (Neg.neg ⁻¹' S)
  have hW_open : IsOpen W := hS_open.inter (hS_open.preimage continuous_neg)
  have h0W : (0 : E) ∈ W := ⟨h0S, by simpa using h0S⟩
  have hW_conv : Convex ℝ W := hS_conv.inter (by
    intro x hx y hy a b ha hb hab
    rw [Set.mem_preimage]
    have heq : -(a • x + b • y) = a • (-x) + b • (-y) := by
      rw [neg_add, smul_neg, smul_neg]
    rw [heq]
    exact hS_conv hx hy ha hb hab)
  refine ⟨W, hW_open, h0W, hW_conv, fun w hw ↦ ⟨hw.2, by simpa using hw.1⟩, ?_⟩
  exact (closure_mono (Set.inter_subset_left.trans hSV₀)).trans hclos

/-- Barycentric combination $\beta_z(w) := \sum_{i \in \iota} w_i z_i$ of an indexed family
$z : \iota \to E$ over a finite index type $\iota$. -/
def simplexBarycenter {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*} [Fintype ι]
    (z : ι → E) (w : ι → ℝ) : E :=
  ∑ i, w i • z i

/-- Definitional unfolding of `simplexBarycenter`. -/
lemma simplexBarycenter_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*} [Fintype ι]
    (z : ι → E) :
    simplexBarycenter z = fun w : ι → ℝ ↦ ∑ i, w i • z i :=
  rfl

/-- Unfolding formula for `simplexBarycenter`. -/
@[simp, grind =]
lemma simplexBarycenter_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*} [Fintype ι]
    (z : ι → E) (w : ι → ℝ) :
    simplexBarycenter z w = ∑ i, w i • z i :=
  rfl

/-- Additivity of `simplexBarycenter` in the weight vector. -/
lemma simplexBarycenter_add {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*} [Fintype ι]
    (z : ι → E) (w₁ w₂ : ι → ℝ) :
    simplexBarycenter z (w₁ + w₂) = simplexBarycenter z w₁ + simplexBarycenter z w₂ := by
  simp [simplexBarycenter, add_smul, Finset.sum_add_distrib]

/-- Real scalar homogeneity of `simplexBarycenter` in the weight vector. -/
lemma simplexBarycenter_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*} [Fintype ι]
    (z : ι → E) (a : ℝ) (w : ι → ℝ) :
    simplexBarycenter z (a • w) = a • simplexBarycenter z w := by
  simp [simplexBarycenter, mul_smul, Finset.smul_sum]

/-- Continuity of `simplexBarycenter` into any topological real module with continuous addition and
scalar multiplication. -/
lemma continuous_simplexBarycenter {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {ι : Type*} [Fintype ι]
    (z : ι → E) : Continuous (simplexBarycenter z) :=
  continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const

/-- In a real vector space $E$, if $K \subseteq E$ is convex and $z_i \in K$ for all $i \in \iota$
over a finite index type $\iota$, then the barycenter $\beta_z(w)$ defined by `simplexBarycenter`
belongs to $K$ for every weight vector $w$ in the probability simplex `kkmSimplex`. -/
lemma simplexBarycenter_mem_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] {K : Set E} (hK : Convex ℝ K) {z : ι → E} (hz : ∀ i, z i ∈ K)
    {w : ι → ℝ} (hw : w ∈ kkmSimplex ι) :
    simplexBarycenter z w ∈ K :=
  hK.sum_mem (fun i _ ↦ (mem_kkmSimplex_iff.mp hw).1 i) (mem_kkmSimplex_iff.mp hw).2 fun i _ ↦ hz i

/-- Auxiliary thickened simplex correspondence
$\Psi_{z, \Phi, C}(w) := \{u \in \Delta_\iota \mid \exists y \in \Phi(\beta_z(w)),\,
\beta_z(u) - y \in C\}$ on a finite index type $\iota$. -/
def fanThickenedSimplexMap {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι]
    (z : ι → E) (Φ : E → Set E) (C : Set E) (w : ι → ℝ) : Set (ι → ℝ) :=
  {u : ι → ℝ | u ∈ kkmSimplex ι ∧ ∃ y ∈ Φ (simplexBarycenter z w), simplexBarycenter z u - y ∈ C}

/-- Definitional unfolding of `fanThickenedSimplexMap`. -/
lemma fanThickenedSimplexMap_def {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι]
    (z : ι → E) (Φ : E → Set E) (C : Set E) (w : ι → ℝ) :
    fanThickenedSimplexMap z Φ C w =
      {u : ι → ℝ | u ∈ kkmSimplex ι ∧
        ∃ y ∈ Φ (simplexBarycenter z w), simplexBarycenter z u - y ∈ C} :=
  rfl

/-- Unfolding characterization of `fanThickenedSimplexMap`. -/
@[simp, grind =]
lemma mem_fanThickenedSimplexMap_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    [Fintype ι] {z : ι → E} {Φ : E → Set E} {C : Set E} {w u : ι → ℝ} :
    u ∈ fanThickenedSimplexMap z Φ C w ↔
      u ∈ kkmSimplex ι ∧ ∃ y ∈ Φ (simplexBarycenter z w), simplexBarycenter z u - y ∈ C :=
  Iff.rfl

/-- Every value of `fanThickenedSimplexMap` is a subset of the unit probability simplex
`kkmSimplex`. -/
lemma fanThickenedSimplexMap_subset_kkmSimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (z : ι → E) (Φ : E → Set E) (C : Set E) (w : ι → ℝ) :
    fanThickenedSimplexMap z Φ C w ⊆ kkmSimplex ι :=
  fun _ hu ↦ (mem_fanThickenedSimplexMap_iff.mp hu).1

/-- In a real vector space $E$, if $K, C \subseteq E$ are convex, $z_i \in K$ for every $i$ in a
finite index type $\iota$, $\Phi(x)$ is convex for every $x \in K$, and $w$ belongs to
`kkmSimplex`, then the fiber $\Psi_{z, \Phi, C}(w)$ of `fanThickenedSimplexMap` is convex. -/
lemma convex_fanThickenedSimplexMap {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    [Fintype ι] {K C : Set E} {z : ι → E} {Φ : E → Set E} (hK : Convex ℝ K) (hz : ∀ i, z i ∈ K)
    (hΦ_conv : ∀ x ∈ K, Convex ℝ (Φ x)) (hC_conv : Convex ℝ C) {w : ι → ℝ}
    (hw : w ∈ kkmSimplex ι) :
    Convex ℝ (fanThickenedSimplexMap z Φ C w) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_fanThickenedSimplexMap_iff] at hu₁ hu₂ ⊢
  refine ⟨convex_kkmSimplex ι hu₁.1 hu₂.1 ha hb hab, ?_⟩
  rcases hu₁.2 with ⟨y₁, hy₁, hc₁⟩
  rcases hu₂.2 with ⟨y₂, hy₂, hc₂⟩
  have hbw : simplexBarycenter z w ∈ K := simplexBarycenter_mem_of_convex hK hz hw
  refine ⟨a • y₁ + b • y₂, hΦ_conv _ hbw hy₁ hy₂ ha hb hab, ?_⟩
  have heq : simplexBarycenter z (a • u₁ + b • u₂) - (a • y₁ + b • y₂) =
      a • (simplexBarycenter z u₁ - y₁) + b • (simplexBarycenter z u₂ - y₂) := by
    rw [simplexBarycenter_add, simplexBarycenter_smul, simplexBarycenter_smul, smul_sub, smul_sub]
    abel
  rw [heq]
  exact hC_conv hc₁ hc₂ ha hb hab

/-- In a real vector space $E$, if $K \subseteq E$ is convex, $z_i \in K$ for all $i$ in a finite
index type $\iota$, $\Phi(x)$ is nonempty and contained in $K$ for every $x \in K$, $W \subseteq C$
is closed under negation, $K \subseteq \bigcup_{i \in \iota} \{x \in E \mid x - z_i \in W\}$, and
$w$ belongs to `kkmSimplex`, then the fiber $\Psi_{z, \Phi, C}(w)$ of `fanThickenedSimplexMap` is
nonempty. -/
lemma nonempty_fanThickenedSimplexMap {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    [Fintype ι] {K W C : Set E} {z : ι → E} {Φ : E → Set E} (hK : Convex ℝ K)
    (hz : ∀ i, z i ∈ K) (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty) (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K)
    (hW_symm : ∀ v ∈ W, -v ∈ W) (hWC : W ⊆ C)
    (hcov : K ⊆ ⋃ i : ι, {x : E | x - z i ∈ W}) {w : ι → ℝ} (hw : w ∈ kkmSimplex ι) :
    (fanThickenedSimplexMap z Φ C w).Nonempty := by
  classical
  have hbw : simplexBarycenter z w ∈ K := simplexBarycenter_mem_of_convex hK hz hw
  obtain ⟨y, hyΦ⟩ := hΦ_ne _ hbw
  have hyK : y ∈ K := hΦ_sub _ hbw hyΦ
  rcases Set.mem_iUnion.mp (hcov hyK) with ⟨i₀, hyz⟩
  let u : ι → ℝ := fun i ↦ if i = i₀ then 1 else 0
  have hu_mem : u ∈ kkmSimplex ι := by
    rw [mem_kkmSimplex_iff]
    refine ⟨fun i ↦ ?_, by simp [u]⟩
    by_cases hi : i = i₀ <;> simp [u, hi]
  have hbu : simplexBarycenter z u = z i₀ := by
    simp [simplexBarycenter, u, ite_smul]
  refine ⟨u, mem_fanThickenedSimplexMap_iff.mpr ⟨hu_mem, y, hyΦ, ?_⟩⟩
  rw [hbu]
  have hneg : -(y - z i₀) ∈ W := hW_symm (y - z i₀) hyz
  rw [neg_sub] at hneg
  exact hWC hneg

/-- In a real topological vector space $E$, if $K \subseteq E$ is compact and convex, $z_i \in K$
for every $i$ in a finite index type $\iota$, $\Phi : E \to \mathcal{P}(E)$ has a closed graph on
$K$ with $\Phi(x) \subseteq K$ for all $x \in K$, and $C \subseteq E$ is closed, then
`fanThickenedSimplexMap` satisfies `HasClosedGraphOn` on `kkmSimplex`. -/
lemma hasClosedGraphOn_fanThickenedSimplexMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {ι : Type*} [Fintype ι]
    {K C : Set E} {z : ι → E} {Φ : E → Set E} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hz : ∀ i, z i ∈ K) (hΦ_closed : HasClosedGraphOn K Φ) (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K)
    (hC_closed : IsClosed C) :
    HasClosedGraphOn (kkmSimplex ι) (fanThickenedSimplexMap z Φ C) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  let Δ : Set (ι → ℝ) := kkmSimplex ι
  let bK : Δ → K := fun w ↦
    ⟨simplexBarycenter z w.1, simplexBarycenter_mem_of_convex hK_conv hz w.2⟩
  have hbK_cont : Continuous bK :=
    ((continuous_simplexBarycenter z).comp continuous_subtype_val).subtype_mk _
  let gMap : (Δ × Δ) × K → K × K := fun q ↦ (bK q.1.1, q.2)
  have hgMap_cont : Continuous gMap :=
    (hbK_cont.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd
  let dMap : (Δ × Δ) × K → E :=
    fun q ↦ simplexBarycenter z q.1.2.1 - (q.2 : E)
  have hdMap_cont : Continuous dMap :=
    ((continuous_simplexBarycenter z).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub
      (continuous_subtype_val.comp continuous_snd)
  let S : Set ((Δ × Δ) × K) :=
    (gMap ⁻¹' correspondenceSubspaceGraph K Φ) ∩ (dMap ⁻¹' C)
  have hS_closed : IsClosed S :=
    (hΦ_closed.isClosed_correspondenceSubspaceGraph.preimage hgMap_cont).inter
      (hC_closed.preimage hdMap_cont)
  have hproj_closed : IsClosed (Prod.fst '' S) :=
    isClosedMap_fst_of_compactSpace S hS_closed
  have heq : Prod.fst '' S =
      correspondenceSubspaceGraph Δ (fanThickenedSimplexMap z Φ C) := by
    ext ⟨w, u⟩
    rw [mem_correspondenceSubspaceGraph_iff, mem_fanThickenedSimplexMap_iff]
    constructor
    · rintro ⟨⟨⟨w', u'⟩, y⟩, ⟨hyΦ, hdiff⟩, hfst⟩
      simp only at hfst
      injection hfst with hw' hu'
      subst hw' hu'
      exact ⟨u'.2, y.1, mem_correspondenceSubspaceGraph_iff.mp hyΦ, hdiff⟩
    · rintro ⟨_, y, hyΦ, hdiff⟩
      have hyK : y ∈ K := hΦ_sub _ (simplexBarycenter_mem_of_convex hK_conv hz w.2) hyΦ
      exact ⟨((w, u), ⟨y, hyK⟩), ⟨mem_correspondenceSubspaceGraph_iff.mpr hyΦ, hdiff⟩, rfl⟩
  rw [hasClosedGraphOn_iff, ← heq]
  exact hproj_closed

/-- Approximate fixed-point lemma in locally convex spaces: for every nonempty compact convex
subset $K \subseteq E$ of a locally convex real topological vector space $E$, correspondence
$\Phi : E \to \mathcal{P}(E)$ with a closed graph on $K$ and nonempty convex values in $K$, and
zero neighborhood $U \in \mathcal{N}(0)$, there exist $x \in K$ and $y \in \Phi(x)$ such that
$y - x \in U$. -/
theorem exists_approx_fixedPt_of_mem_nhds_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} {Φ : E → Set E} (hne : K.Nonempty) (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K) (hΦ_closed : HasClosedGraphOn K Φ)
    (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty) (hΦ_convex : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ x ∈ K, ∃ y ∈ Φ x, y - x ∈ U := by
  classical
  have hU_neg : Neg.neg ⁻¹' U ∈ 𝓝 (0 : E) := continuous_neg.continuousAt (by simpa using hU)
  obtain ⟨W, hW_open, h0W, hW_conv, hW_symm, hW_clos⟩ :=
    exists_convex_open_symm_closure_subset hU_neg
  have hcover_nhds : ∀ z ∈ K, {x : E | x - z ∈ W} ∈ 𝓝 z := fun z _ ↦
    (hW_open.preimage (continuous_id.sub continuous_const)).mem_nhds (by simpa using h0W)
  obtain ⟨t, htK, ht_cov⟩ := hK_compact.elim_nhds_subcover _ hcover_nhds
  have ht_ne : t.Nonempty := by
    rcases hne with ⟨x₀, hx₀⟩
    rcases Set.mem_iUnion₂.mp (ht_cov hx₀) with ⟨z, hzt, -⟩
    exact ⟨z, hzt⟩
  have : Nonempty t := ht_ne.to_subtype
  let z : t → E := Subtype.val
  have hz : ∀ i : t, z i ∈ K := fun i ↦ htK i.1 i.2
  have hcov : K ⊆ ⋃ i : t, {x : E | x - z i ∈ W} := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (ht_cov hx) with ⟨zi, hzi, hmem⟩
    exact Set.mem_iUnion.mpr ⟨⟨zi, hzi⟩, hmem⟩
  have hC_conv : Convex ℝ (closure W) := hW_conv.closure
  have hΨ_closed : HasClosedGraphOn (kkmSimplex t)
      (fanThickenedSimplexMap z Φ (closure W)) :=
    hasClosedGraphOn_fanThickenedSimplexMap hK_compact hK_convex hz hΦ_closed hΦ_sub
      isClosed_closure
  have hΨ_ne : ∀ w ∈ kkmSimplex t, (fanThickenedSimplexMap z Φ (closure W) w).Nonempty :=
    fun w hw ↦ nonempty_fanThickenedSimplexMap hK_convex hz hΦ_ne hΦ_sub hW_symm subset_closure
      hcov hw
  have hΨ_conv : ∀ w ∈ kkmSimplex t, Convex ℝ (fanThickenedSimplexMap z Φ (closure W) w) :=
    fun w hw ↦ convex_fanThickenedSimplexMap hK_convex hz hΦ_convex hC_conv hw
  have hΨ_sub : ∀ w ∈ kkmSimplex t,
      fanThickenedSimplexMap z Φ (closure W) w ⊆ kkmSimplex t :=
    fun w _ ↦ fanThickenedSimplexMap_subset_kkmSimplex z Φ (closure W) w
  obtain ⟨wStar, hwStar⟩ := exists_isKakutaniFixedPtOn_of_isCompact_of_convex
    (kkmSimplex_nonempty t) (isCompact_kkmSimplex t) (convex_kkmSimplex t) hΨ_closed hΨ_ne
    hΨ_conv hΨ_sub
  rcases (mem_fanThickenedSimplexMap_iff.mp hwStar.mem_apply).2 with ⟨y, hyΦ, hdiff⟩
  refine ⟨simplexBarycenter z wStar,
    simplexBarycenter_mem_of_convex hK_convex hz hwStar.mem, y, hyΦ, ?_⟩
  have hnegU : -(simplexBarycenter z wStar - y) ∈ U := hW_clos hdiff
  simpa [neg_sub] using hnegU

/-- The Fan–Glicksberg fixed-point theorem (closed-graph form): let $E$ be a Hausdorff locally
convex real topological vector space, let $K \subseteq E$ be a nonempty, compact, and convex
subset, and let $\Phi : E \to \mathcal{P}(E)$ be a correspondence having a closed graph on $K$
such that $\Phi(x)$ is nonempty, convex, and contained in $K$ for every $x \in K$. Then there
exists $x^* \in K$ satisfying $x^* \in \Phi(x^*)$. -/
theorem exists_isKakutaniFixedPtOn_of_locallyConvexSpace {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} {Φ : E → Set E} (hne : K.Nonempty)
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hΦ_closed : HasClosedGraphOn K Φ)
    (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty) (hΦ_convex : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) :
    ∃ xStar : E, IsKakutaniFixedPtOn K Φ xStar := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let idx := {U : Set E // U ∈ 𝓝 (0 : E)}
  let F : idx → Set (K × K) := fun U ↦
    correspondenceSubspaceGraph K Φ ∩ {p : K × K | (p.2 : E) - (p.1 : E) ∈ closure U.1}
  have hF_closed : ∀ U : idx, IsClosed (F U) := fun U ↦
    hΦ_closed.isClosed_correspondenceSubspaceGraph.inter (isClosed_closure.preimage
      ((continuous_subtype_val.comp continuous_snd).sub
        (continuous_subtype_val.comp continuous_fst)))
  have hF_fip : ∀ s : Finset idx, (⋂ U ∈ s, F U).Nonempty := by
    intro s
    have hInter_nhds : (⋂ U ∈ s, U.1) ∈ 𝓝 (0 : E) :=
      (Filter.biInter_finset_mem s).mpr fun U _ ↦ U.2
    obtain ⟨x, hxK, y, hyΦ, hdiff⟩ := exists_approx_fixedPt_of_mem_nhds_zero hne hK_compact
      hK_convex hΦ_closed hΦ_ne hΦ_convex hΦ_sub hInter_nhds
    have hyK : y ∈ K := hΦ_sub x hxK hyΦ
    refine ⟨(⟨x, hxK⟩, ⟨y, hyK⟩),
      Set.mem_iInter₂.mpr fun U hUs ↦ ⟨mem_correspondenceSubspaceGraph_iff.mpr hyΦ, ?_⟩⟩
    exact subset_closure (Set.mem_iInter₂.mp hdiff U hUs)
  obtain ⟨⟨⟨xStar, hxStar⟩, ⟨yStar, hyStar⟩⟩, hmem⟩ :=
    CompactSpace.iInter_nonempty hF_closed hF_fip
  have hgraph : yStar ∈ Φ xStar :=
    mem_correspondenceSubspaceGraph_iff.mp (Set.mem_iInter.mp hmem ⟨Set.univ, Filter.univ_mem⟩).1
  have heq : yStar = xStar := by
    by_contra hne_xy
    have hne_zero : yStar - xStar ≠ 0 := sub_ne_zero.mpr hne_xy
    obtain ⟨Uz, U₀, hUz_open, hU₀_open, hyx_Uz, h0_U₀, hdisj⟩ := t2_separation hne_zero
    have hmem_clos : yStar - xStar ∈ closure U₀ :=
      (Set.mem_iInter.mp hmem ⟨U₀, hU₀_open.mem_nhds h0_U₀⟩).2
    rcases mem_closure_iff.mp hmem_clos Uz hUz_open hyx_Uz with ⟨w, hwUz, hwU₀⟩
    exact Set.disjoint_left.mp hdisj hwUz hwU₀
  rw [heq] at hgraph
  exact ⟨xStar, isKakutaniFixedPtOn_iff.mpr ⟨hxStar, hgraph⟩⟩

/-- For any nonempty compact convex subset $K$ of a Hausdorff locally convex real topological
vector space $E$ and correspondence $\Phi : E \to \mathcal{P}(E)$ with a closed graph on $K$ and
nonempty convex values contained in $K$, `kakutaniFixedPtOn` satisfies `IsKakutaniFixedPtOn` for
$\Phi$ on $K$. -/
lemma isKakutaniFixedPtOn_kakutaniFixedPtOn_of_locallyConvexSpace {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} {Φ : E → Set E} (hne : K.Nonempty)
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hΦ_closed : HasClosedGraphOn K Φ)
    (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty) (hΦ_convex : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) :
    IsKakutaniFixedPtOn K Φ (kakutaniFixedPtOn K Φ) :=
  isKakutaniFixedPtOn_kakutaniFixedPtOn_iff.mpr
    (exists_isKakutaniFixedPtOn_of_locallyConvexSpace hne hK_compact hK_convex hΦ_closed
      hΦ_ne hΦ_convex hΦ_sub)

/-- For any nonempty compact convex subset $K$ of a Hausdorff locally convex real topological
vector space $E$ and correspondence $\Phi : E \to \mathcal{P}(E)$ with a closed graph on $K$ and
nonempty convex values contained in $K$, `kakutaniFixedPtOn` belongs to $K$. -/
lemma kakutaniFixedPtOn_mem_of_locallyConvexSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] {K : Set E} {Φ : E → Set E} (hne : K.Nonempty) (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K) (hΦ_closed : HasClosedGraphOn K Φ)
    (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty) (hΦ_convex : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) :
    kakutaniFixedPtOn K Φ ∈ K :=
  (isKakutaniFixedPtOn_kakutaniFixedPtOn_of_locallyConvexSpace hne hK_compact hK_convex hΦ_closed
    hΦ_ne hΦ_convex hΦ_sub).mem

/-- For any nonempty compact convex subset $K$ of a Hausdorff locally convex real topological
vector space $E$ and correspondence $\Phi : E \to \mathcal{P}(E)$ with a closed graph on $K$ and
nonempty convex values contained in $K$, `kakutaniFixedPtOn` belongs to its image under $\Phi$. -/
lemma kakutaniFixedPtOn_mem_apply_of_locallyConvexSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] {K : Set E} {Φ : E → Set E} (hne : K.Nonempty) (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K) (hΦ_closed : HasClosedGraphOn K Φ)
    (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty) (hΦ_convex : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) :
    kakutaniFixedPtOn K Φ ∈ Φ (kakutaniFixedPtOn K Φ) :=
  (isKakutaniFixedPtOn_kakutaniFixedPtOn_of_locallyConvexSpace hne hK_compact hK_convex hΦ_closed
    hΦ_ne hΦ_convex hΦ_sub).mem_apply

/-- The Fan–Glicksberg fixed-point theorem (upper-hemicontinuous form): let $E$ be a Hausdorff
locally convex real topological vector space, let $K \subseteq E$ be a nonempty, compact, and
convex subset, and let $\Phi : E \to \mathcal{P}(E)$ satisfy `UpperHemicontinuousOn` on $K$ such
that for every $x \in K$, $\Phi(x)$ is nonempty, closed, convex, and contained in $K$. Then there
exists $x^* \in K$ satisfying $x^* \in \Phi(x^*)$. -/
theorem exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} {Φ : E → Set E} (hne : K.Nonempty)
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hΦ_uhc : UpperHemicontinuousOn Φ K)
    (hΦ_isClosed : ∀ x ∈ K, IsClosed (Φ x)) (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty)
    (hΦ_convex : ∀ x ∈ K, Convex ℝ (Φ x)) (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) :
    ∃ xStar : E, IsKakutaniFixedPtOn K Φ xStar :=
  exists_isKakutaniFixedPtOn_of_locallyConvexSpace hne hK_compact hK_convex
    ((hasClosedGraphOn_iff_upperHemicontinuousOn hK_compact hΦ_sub).mpr ⟨hΦ_uhc, hΦ_isClosed⟩)
    hΦ_ne hΦ_convex hΦ_sub

end FanGlicksbergFixedPoint

section TychonoffAndConvexEmbedding

open Filter Topology

/-- Tychonoff's fixed-point theorem: every continuous self-map $f : E \to E$ of a nonempty compact
convex subset $K$ of a Hausdorff locally convex real topological vector space $E$ admits a fixed
point $x^* \in K$ satisfying $f(x^*) = x^*$. -/
theorem exists_isFixedPt_of_locallyConvexSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] {K : Set E} {f : E → E} (hne : K.Nonempty) (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K) (hf_cont : ContinuousOn f K) (hf_maps : Set.MapsTo f K K) :
    ∃ xStar ∈ K, Function.IsFixedPt f xStar := by
  obtain ⟨xStar, hxStar⟩ := exists_isKakutaniFixedPtOn_of_locallyConvexSpace hne hK_compact
    hK_convex (hasClosedGraphOn_singleton_of_continuousOn hf_cont)
    (fun x _ ↦ Set.singleton_nonempty (f x)) (fun x _ ↦ convex_singleton (f x))
    (fun x hx ↦ Set.singleton_subset_iff.mpr (hf_maps hx))
  exact ⟨xStar, (isKakutaniFixedPtOn_singleton_iff.mp hxStar).1,
    (isKakutaniFixedPtOn_singleton_iff.mp hxStar).2⟩

/-- Convex-embedding fixed-point transfer (closed-graph form): let $X$ be a topological space,
$K \subseteq X$ be nonempty and compact, $E$ be a Hausdorff locally convex real topological vector
space, and $\iota : X \to E$ be continuous and injective on $K$ such that $\iota(K)$ is convex in
$E$. If $\Phi : X \to \mathcal{P}(X)$ has a closed graph on $K$ and satisfies $\Phi(x) \ne
\emptyset$, $\Phi(x) \subseteq K$, and convexity of $\iota(\Phi(x))$ in $E$ for every $x \in K$,
then there exists $x^* \in K$ with $x^* \in \Phi(x^*)$. -/
theorem exists_isKakutaniFixedPtOn_of_continuousOn_injOn {X E : Type*} [TopologicalSpace X]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] {K : Set X} {ι : X → E}
    {Φ : X → Set X} (hne : K.Nonempty) (hK_compact : IsCompact K)
    (hι_cont : ContinuousOn ι K) (hι_inj : Set.InjOn ι K) (hK_conv : Convex ℝ (ι '' K))
    (hΦ_closed : HasClosedGraphOn K Φ) (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty)
    (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) (hΦ_conv : ∀ x ∈ K, Convex ℝ (ι '' Φ x)) :
    ∃ xStar : X, IsKakutaniFixedPtOn K Φ xStar := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let K' : Set E := ι '' K
  let Φ' : E → Set E := fun u ↦ {v : E | ∃ x ∈ K, ι x = u ∧ v ∈ ι '' Φ x}
  have hΦ'_eq : ∀ x ∈ K, Φ' (ι x) = ι '' Φ x := by
    intro x hx
    ext v
    refine ⟨?_, fun hv ↦ ⟨x, hx, rfl, hv⟩⟩
    rintro ⟨x', hx', hιeq, hv⟩
    rwa [hι_inj hx' hx hιeq] at hv
  have hne' : K'.Nonempty := hne.image ι
  have hcpt' : IsCompact K' := hK_compact.image_of_continuousOn hι_cont
  have hΦ'_ne : ∀ u ∈ K', (Φ' u).Nonempty := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hΦ'_eq x hx]
    exact (hΦ_ne x hx).image ι
  have hΦ'_conv : ∀ u ∈ K', Convex ℝ (Φ' u) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hΦ'_eq x hx]
    exact hΦ_conv x hx
  have hΦ'_sub : ∀ u ∈ K', Φ' u ⊆ K' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hΦ'_eq x hx]
    exact Set.image_mono (hΦ_sub x hx)
  let ιK : K → K' := fun x ↦ ⟨ι x.1, ⟨x.1, x.2, rfl⟩⟩
  have hιK_cont : Continuous ιK :=
    (continuousOn_iff_continuous_domRestrict.mp hι_cont).subtype_mk _
  let pairMap : K × K → K' × K' := Prod.map ιK ιK
  have hpair_cont : Continuous pairMap := hιK_cont.prodMap hιK_cont
  have hG_cpt : IsCompact (correspondenceSubspaceGraph K Φ) :=
    hΦ_closed.isClosed_correspondenceSubspaceGraph.isCompact
  have himg_closed : IsClosed (pairMap '' correspondenceSubspaceGraph K Φ) :=
    (hG_cpt.image hpair_cont).isClosed
  have hG_eq : pairMap '' correspondenceSubspaceGraph K Φ =
      correspondenceSubspaceGraph K' Φ' := by
    ext ⟨⟨u, x, hxK, rfl⟩, ⟨v, y, hyK, rfl⟩⟩
    constructor
    · rintro ⟨⟨x', y'⟩, hy'Φ, hpair⟩
      injection hpair with hx'eq hy'eq
      have hx_eq : x'.1 = x := hι_inj x'.2 hxK (congrArg Subtype.val hx'eq)
      have hy_eq : y'.1 = y := hι_inj y'.2 hyK (congrArg Subtype.val hy'eq)
      have hy'Φ_mem : (y' : X) ∈ Φ (x' : X) := mem_correspondenceSubspaceGraph_iff.mp hy'Φ
      rw [mem_correspondenceSubspaceGraph_iff, hΦ'_eq x hxK]
      exact ⟨y, by simpa [hx_eq, hy_eq] using hy'Φ_mem, rfl⟩
    · intro hmem
      rw [mem_correspondenceSubspaceGraph_iff, hΦ'_eq x hxK] at hmem
      rcases hmem with ⟨y', hy'Φ, hιy⟩
      have hy'K : y' ∈ K := hΦ_sub x hxK hy'Φ
      have hy_eq : y' = y := hι_inj hy'K hyK hιy
      subst hy_eq
      exact ⟨(⟨x, hxK⟩, ⟨y', hyK⟩), mem_correspondenceSubspaceGraph_iff.mpr hy'Φ, rfl⟩
  have hΦ'_closed : HasClosedGraphOn K' Φ' := by
    rw [hasClosedGraphOn_iff, ← hG_eq]
    exact himg_closed
  obtain ⟨uStar, huStar⟩ := exists_isKakutaniFixedPtOn_of_locallyConvexSpace hne'
    hcpt' hK_conv hΦ'_closed hΦ'_ne hΦ'_conv hΦ'_sub
  rcases huStar.mem with ⟨xStar, hxStarK, rfl⟩
  have huStar_Φ := huStar.mem_apply
  rw [hΦ'_eq xStar hxStarK] at huStar_Φ
  rcases huStar_Φ with ⟨y, hyΦ, hιeq⟩
  have hyK : y ∈ K := hΦ_sub xStar hxStarK hyΦ
  have hyx : y = xStar := hι_inj hyK hxStarK hιeq
  subst hyx
  exact ⟨y, isKakutaniFixedPtOn_iff.mpr ⟨hxStarK, hyΦ⟩⟩

/-- Convex-embedding fixed-point transfer (upper-hemicontinuous form): on a nonempty compact subset
$K$ of a Hausdorff space $X$ admitting a continuous injection $\iota : X \to E$ on $K$ into a
Hausdorff locally convex real topological vector space $E$ with $\iota(K)$ convex, every
correspondence $\Phi : X \to \mathcal{P}(X)$ satisfying `UpperHemicontinuousOn` on $K$ with
nonempty closed values $\Phi(x) \subseteq K$ such that $\iota(\Phi(x))$ is convex in $E$ for every
$x \in K$ admits a Kakutani fixed point on $K$. -/
theorem exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn_of_continuousOn_injOn
    {X E : Type*} [TopologicalSpace X] [T2Space X] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [T2Space E] {K : Set X} {ι : X → E} {Φ : X → Set X} (hne : K.Nonempty)
    (hK_compact : IsCompact K) (hι_cont : ContinuousOn ι K) (hι_inj : Set.InjOn ι K)
    (hK_conv : Convex ℝ (ι '' K)) (hΦ_uhc : UpperHemicontinuousOn Φ K)
    (hΦ_isClosed : ∀ x ∈ K, IsClosed (Φ x)) (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty)
    (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) (hΦ_conv : ∀ x ∈ K, Convex ℝ (ι '' Φ x)) :
    ∃ xStar : X, IsKakutaniFixedPtOn K Φ xStar :=
  exists_isKakutaniFixedPtOn_of_continuousOn_injOn hne hK_compact hι_cont hι_inj hK_conv
    ((hasClosedGraphOn_iff_upperHemicontinuousOn hK_compact hΦ_sub).mpr ⟨hΦ_uhc, hΦ_isClosed⟩)
    hΦ_ne hΦ_sub hΦ_conv

/-- Single-valued convex-embedding fixed-point transfer: on a nonempty compact subset
$K \subseteq X$ of a Hausdorff space $X$ admitting a continuous injection $\iota : X \to E$ on $K$
into a Hausdorff locally convex real topological vector space $E$ with $\iota(K)$ convex, every
map $f : X \to X$ continuous on $K$ with $f(K) \subseteq K$ admits a fixed point $x^* \in K$ with
$f(x^*) = x^*$. -/
theorem exists_isFixedPt_of_continuousOn_injOn {X E : Type*} [TopologicalSpace X] [T2Space X]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] {K : Set X} {ι : X → E}
    {f : X → X} (hne : K.Nonempty) (hK_compact : IsCompact K)
    (hι_cont : ContinuousOn ι K) (hι_inj : Set.InjOn ι K) (hK_conv : Convex ℝ (ι '' K))
    (hf_cont : ContinuousOn f K) (hf_maps : Set.MapsTo f K K) :
    ∃ xStar ∈ K, Function.IsFixedPt f xStar := by
  obtain ⟨xStar, hxStar⟩ := exists_isKakutaniFixedPtOn_of_continuousOn_injOn hne hK_compact
    hι_cont hι_inj hK_conv (hasClosedGraphOn_singleton_of_continuousOn hf_cont)
    (fun x _ ↦ Set.singleton_nonempty (f x))
    (fun x hx ↦ Set.singleton_subset_iff.mpr (hf_maps hx))
    (fun x _ ↦ by simp [Set.image_singleton])
  exact ⟨xStar, (isKakutaniFixedPtOn_singleton_iff.mp hxStar).1,
    (isKakutaniFixedPtOn_singleton_iff.mp hxStar).2⟩

end TychonoffAndConvexEmbedding
