module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Closed-Graph Correspondences and Kakutani's Fixed-Point Theorem

This module develops set-valued correspondences with closed graphs on subsets, sequential
approximate fixed-point limit preservation on compact pseudometric subsets, nonexpansive
metric-projection retractions onto nonempty complete convex subsets of real inner product spaces,
and Kakutani's fixed-point theorem on nonempty compact convex subsets of finite-dimensional real
normed spaces.

## Main declarations

- `IsKakutaniFixedPtOn`, `correspondenceSubspaceGraph`, `correspondenceGraphOn`,
  `HasClosedGraphOn`: Kakutani fixed points and subspace/ambient closed-graph correspondences.
- `hasClosedGraphOn_iff_isClosed_correspondenceGraphOn`, `HasClosedGraphOn.mem_of_tendsto`,
  `hasClosedGraphOn_iff_seq`, `HasClosedGraphOn.isClosed_apply`,
  `HasClosedGraphOn.exists_dist_lt_subset`: ambient, sequential, closed-fiber, and
  open-neighborhood upper hemicontinuity properties of closed graphs.
- `exists_isKakutaniFixedPtOn_of_tendsto_dist_zero`,
  `exists_isKakutaniFixedPtOn_of_forall_pos_exists_dist_lt`, `kakutaniFixedPtOfSeq`: sequential
  Kakutani limit preservation and approximate fixed-point convergence.
- `exists_lipschitz_retraction_of_complete_convex`: nonexpansive metric-projection retraction onto
  nonempty complete convex subsets of real inner product spaces.
- `exists_isKakutaniFixedPtOn_of_isCompact_of_convex`, `kakutaniFixedPtOn`: Kakutani's fixed-point
  theorem and canonical selector on nonempty compact convex subsets of finite-dimensional real
  normed spaces.
-/

@[expose] public section

section ClosedGraphCorrespondences

open Filter Topology

variable {X : Type*}

/-- Let $X$ be a type and $K \subseteq X$ be a subset. A point $x \in X$ is a Kakutani fixed point
of a set-valued correspondence $\Phi : X \to \mathcal{P}(X)$ on $K$ if $x \in K$ and
$x \in \Phi(x)$. -/
def IsKakutaniFixedPtOn (K : Set X) (Φ : X → Set X) (x : X) : Prop :=
  x ∈ K ∧ x ∈ Φ x

/-- Definitional unfolding of `IsKakutaniFixedPtOn`. -/
lemma isKakutaniFixedPtOn_def (K : Set X) (Φ : X → Set X) (x : X) :
    IsKakutaniFixedPtOn K Φ x ↔ x ∈ K ∧ x ∈ Φ x :=
  Iff.rfl

/-- A point $x$ satisfies `IsKakutaniFixedPtOn` for $\Phi$ on $K$ if and only if $x \in K$ and
$x \in \Phi(x)$. -/
@[simp, grind =]
lemma isKakutaniFixedPtOn_iff {K : Set X} {Φ : X → Set X} {x : X} :
    IsKakutaniFixedPtOn K Φ x ↔ x ∈ K ∧ x ∈ Φ x :=
  Iff.rfl

/-- Any Kakutani fixed point $x$ of $\Phi$ on $K$ belongs to $K$. -/
lemma IsKakutaniFixedPtOn.mem {K : Set X} {Φ : X → Set X} {x : X}
    (h : IsKakutaniFixedPtOn K Φ x) : x ∈ K :=
  h.1

/-- Any Kakutani fixed point $x$ of $\Phi$ on $K$ satisfies $x \in \Phi(x)$. -/
lemma IsKakutaniFixedPtOn.mem_apply {K : Set X} {Φ : X → Set X} {x : X}
    (h : IsKakutaniFixedPtOn K Φ x) : x ∈ Φ x :=
  h.2

/-- A point $x$ is a Kakutani fixed point of the singleton correspondence $y \mapsto \{f(y)\}$ on
$K$ if and only if $x \in K$ and $f(x) = x$. -/
lemma isKakutaniFixedPtOn_singleton_iff {K : Set X} {f : X → X} {x : X} :
    IsKakutaniFixedPtOn K (fun y ↦ {f y}) x ↔ x ∈ K ∧ Function.IsFixedPt f x := by
  simp [Function.IsFixedPt, eq_comm]

/-- If $K_1 \subseteq K_2$, any Kakutani fixed point of $\Phi$ on $K_1$ is also a Kakutani fixed
point of $\Phi$ on $K_2$. -/
lemma IsKakutaniFixedPtOn.mono_set {K₁ K₂ : Set X} {Φ : X → Set X} {x : X} (hsub : K₁ ⊆ K₂)
    (h : IsKakutaniFixedPtOn K₁ Φ x) : IsKakutaniFixedPtOn K₂ Φ x :=
  ⟨hsub h.1, h.2⟩

/-- If $\Phi_1(y) \subseteq \Phi_2(y)$ for all $y \in K$, any Kakutani fixed point of $\Phi_1$ on
$K$ is also a Kakutani fixed point of $\Phi_2$ on $K$. -/
lemma IsKakutaniFixedPtOn.mono_correspondence {K : Set X} {Φ₁ Φ₂ : X → Set X} {x : X}
    (hΦ : ∀ y ∈ K, Φ₁ y ⊆ Φ₂ y) (h : IsKakutaniFixedPtOn K Φ₁ x) :
    IsKakutaniFixedPtOn K Φ₂ x :=
  ⟨h.1, hΦ x h.1 h.2⟩

/-- On $[0, 1] \subseteq \mathbb{R}$, the interval-valued correspondence $y \mapsto [y / 2, 1]$ has
$1 / 2$ as a Kakutani fixed point. -/
lemma exists_isKakutaniFixedPtOn_Icc_half :
    ∃ x : ℝ, IsKakutaniFixedPtOn (Set.Icc 0 1) (fun y ↦ Set.Icc (y / 2) 1) x :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩

/-- On $[0, 1] \subseteq \mathbb{R}$, the affine singleton correspondence
$y \mapsto \{1 - y / 2\}$ does not have $0$ as a Kakutani fixed point. -/
lemma exists_not_isKakutaniFixedPtOn_Icc_singleton_sub_half :
    ∃ x : ℝ, ¬ IsKakutaniFixedPtOn (Set.Icc 0 1) (fun y ↦ {1 - y / 2}) x :=
  ⟨0, fun h ↦ by norm_num at h⟩

/-- The subspace graph $\{(x, y) \in K \times K \mid y \in \Phi(x)\}$ of a set-valued
correspondence $\Phi : X \to \mathcal{P}(X)$ on $K \subseteq X$, viewed as a subset of the
product subtype $K \times K$. -/
def correspondenceSubspaceGraph (K : Set X) (Φ : X → Set X) : Set (K × K) :=
  {p : K × K | (p.2 : X) ∈ Φ (p.1 : X)}

/-- Definitional unfolding of `correspondenceSubspaceGraph`. -/
lemma correspondenceSubspaceGraph_def (K : Set X) (Φ : X → Set X) :
    correspondenceSubspaceGraph K Φ = {p : K × K | (p.2 : X) ∈ Φ (p.1 : X)} :=
  rfl

/-- A pair $p \in K \times K$ belongs to `correspondenceSubspaceGraph` if and only if
$p_2 \in \Phi(p_1)$. -/
@[simp, grind =]
lemma mem_correspondenceSubspaceGraph_iff {K : Set X} {Φ : X → Set X} {p : K × K} :
    p ∈ correspondenceSubspaceGraph K Φ ↔ (p.2 : X) ∈ Φ (p.1 : X) :=
  Iff.rfl

/-- The ambient graph $\{(x, y) \in X \times X \mid x \in K \wedge y \in K \wedge y \in \Phi(x)\}$
of a correspondence $\Phi : X \to \mathcal{P}(X)$ restricted to $K \times K$, viewed as a subset
of $X \times X$. -/
def correspondenceGraphOn (K : Set X) (Φ : X → Set X) : Set (X × X) :=
  {p : X × X | p.1 ∈ K ∧ p.2 ∈ K ∧ p.2 ∈ Φ p.1}

/-- Definitional unfolding of `correspondenceGraphOn`. -/
lemma correspondenceGraphOn_def (K : Set X) (Φ : X → Set X) :
    correspondenceGraphOn K Φ = {p : X × X | p.1 ∈ K ∧ p.2 ∈ K ∧ p.2 ∈ Φ p.1} :=
  rfl

/-- A pair $p \in X \times X$ belongs to `correspondenceGraphOn` if and only if $p_1 \in K$,
$p_2 \in K$, and $p_2 \in \Phi(p_1)$. -/
@[simp, grind =]
lemma mem_correspondenceGraphOn_iff {K : Set X} {Φ : X → Set X} {p : X × X} :
    p ∈ correspondenceGraphOn K Φ ↔ p.1 ∈ K ∧ p.2 ∈ K ∧ p.2 ∈ Φ p.1 :=
  Iff.rfl

/-- The subspace graph `correspondenceSubspaceGraph` of $\Phi$ on $K$ is the preimage of the
ambient graph `correspondenceGraphOn` under the canonical embedding $K \times K \to X \times X$. -/
lemma correspondenceSubspaceGraph_eq_preimage (K : Set X) (Φ : X → Set X) :
    correspondenceSubspaceGraph K Φ =
      (fun p : K × K ↦ ((p.1 : X), (p.2 : X))) ⁻¹' correspondenceGraphOn K Φ := by
  ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  simp [hx, hy]

/-- Let $X$ be a topological space and $K \subseteq X$. A correspondence
$\Phi : X \to \mathcal{P}(X)$ has a closed graph on $K$ if the set
$\{(x, y) \in K \times K \mid y \in \Phi(x)\}$ is closed in $K \times K$. -/
def HasClosedGraphOn [TopologicalSpace X] (K : Set X) (Φ : X → Set X) : Prop :=
  IsClosed (correspondenceSubspaceGraph K Φ)

/-- Definitional unfolding of `HasClosedGraphOn`. -/
lemma hasClosedGraphOn_def [TopologicalSpace X] (K : Set X) (Φ : X → Set X) :
    HasClosedGraphOn K Φ ↔ IsClosed (correspondenceSubspaceGraph K Φ) :=
  Iff.rfl

/-- A correspondence $\Phi$ satisfies `HasClosedGraphOn` on $K$ if and only if its subspace graph
`correspondenceSubspaceGraph` is closed in $K \times K$. -/
@[simp, grind =]
lemma hasClosedGraphOn_iff [TopologicalSpace X] {K : Set X} {Φ : X → Set X} :
    HasClosedGraphOn K Φ ↔ IsClosed (correspondenceSubspaceGraph K Φ) :=
  Iff.rfl

/-- Any correspondence satisfying `HasClosedGraphOn` on $K$ has a closed subspace graph in
$K \times K$. -/
lemma HasClosedGraphOn.isClosed_correspondenceSubspaceGraph [TopologicalSpace X] {K : Set X}
    {Φ : X → Set X} (hΦ : HasClosedGraphOn K Φ) :
    IsClosed (correspondenceSubspaceGraph K Φ) :=
  hΦ

/-- A closed subspace graph in $K \times K$ witnesses `HasClosedGraphOn` on $K$. -/
lemma HasClosedGraphOn.of_isClosed_correspondenceSubspaceGraph [TopologicalSpace X] {K : Set X}
    {Φ : X → Set X} (h : IsClosed (correspondenceSubspaceGraph K Φ)) :
    HasClosedGraphOn K Φ :=
  h

/-- Let $X$ be a topological space, $K \subseteq X$ be a closed subset, and
$\Phi : X \to \mathcal{P}(X)$ be a correspondence. Then $\Phi$ has a closed graph on $K$ (in the
subspace $K \times K$) if and only if its restricted ambient graph `correspondenceGraphOn` is
closed in $X \times X$. -/
theorem hasClosedGraphOn_iff_isClosed_correspondenceGraphOn [TopologicalSpace X] {K : Set X}
    {Φ : X → Set X} (hK : IsClosed K) :
    HasClosedGraphOn K Φ ↔ IsClosed (correspondenceGraphOn K Φ) := by
  have hemb : Topology.IsClosedEmbedding (fun p : K × K ↦ ((p.1 : X), (p.2 : X))) :=
    hK.isClosedEmbedding_subtypeVal.prodMap hK.isClosedEmbedding_subtypeVal
  constructor
  · intro hclosed
    have himg : (fun p : K × K ↦ ((p.1 : X), (p.2 : X))) '' correspondenceSubspaceGraph K Φ =
        correspondenceGraphOn K Φ := by
      ext ⟨x, y⟩
      simp only [Set.mem_image, mem_correspondenceSubspaceGraph_iff, Prod.exists, Subtype.exists,
        Prod.mk.injEq, mem_correspondenceGraphOn_iff]
      exact ⟨fun ⟨_, ha, _, hb, hab, rfl, rfl⟩ ↦ ⟨ha, hb, hab⟩,
        fun ⟨hx, hy, hxy⟩ ↦ ⟨x, hx, y, hy, hxy, rfl, rfl⟩⟩
    rw [← himg]
    exact hemb.isClosedMap _ hclosed
  · intro hclosed
    rw [hasClosedGraphOn_iff, correspondenceSubspaceGraph_eq_preimage]
    exact hclosed.preimage hemb.continuous

/-- Let $X$ be a topological space, $K \subseteq X$, and $\Phi : X \to \mathcal{P}(X)$ be a
correspondence with a closed graph on $K$. If $x_n, y_n \in K$ are sequences converging to
$x \in K$ and $y \in K$ with $y_n \in \Phi(x_n)$ for all $n \in \mathbb{N}$, then
$y \in \Phi(x)$. -/
theorem HasClosedGraphOn.mem_of_tendsto [TopologicalSpace X] {K : Set X} {Φ : X → Set X}
    (hΦ : HasClosedGraphOn K Φ) {xseq yseq : ℕ → X} {x y : X} (hx : x ∈ K) (hy : y ∈ K)
    (hxseq : ∀ n, xseq n ∈ K) (hyseq : ∀ n, yseq n ∈ K) (hmem : ∀ n, yseq n ∈ Φ (xseq n))
    (htx : Tendsto xseq atTop (𝓝 x)) (hty : Tendsto yseq atTop (𝓝 y)) :
    y ∈ Φ x := by
  let pseq : ℕ → K × K := fun n ↦ (⟨xseq n, hxseq n⟩, ⟨yseq n, hyseq n⟩)
  let p : K × K := (⟨x, hx⟩, ⟨y, hy⟩)
  have htx_sub : Tendsto (fun n ↦ (⟨xseq n, hxseq n⟩ : K)) atTop (𝓝 ⟨x, hx⟩) :=
    tendsto_subtype_rng.mpr htx
  have hty_sub : Tendsto (fun n ↦ (⟨yseq n, hyseq n⟩ : K)) atTop (𝓝 ⟨y, hy⟩) :=
    tendsto_subtype_rng.mpr hty
  have htp : Tendsto pseq atTop (𝓝 p) := htx_sub.prodMk_nhds hty_sub
  have hp_mem : ∀ᶠ n in atTop, pseq n ∈ correspondenceSubspaceGraph K Φ :=
    Eventually.of_forall hmem
  exact mem_correspondenceSubspaceGraph_iff.mp
    (IsClosed.mem_of_tendsto (hasClosedGraphOn_iff.mp hΦ) htp hp_mem)

/-- Let $X$ be a first-countable topological space, $K \subseteq X$, and
$\Phi : X \to \mathcal{P}(X)$ be a correspondence. Then $\Phi$ has a closed graph on $K$ if and
only if for all sequences $x_n \to x$ and $y_n \to y$ in $K$ with $y_n \in \Phi(x_n)$ for all $n$,
one has $y \in \Phi(x)$. -/
theorem hasClosedGraphOn_iff_seq [TopologicalSpace X] [FirstCountableTopology X] {K : Set X}
    {Φ : X → Set X} :
    HasClosedGraphOn K Φ ↔
      ∀ (xseq yseq : ℕ → X) {x y : X}, x ∈ K → y ∈ K →
        (∀ n, xseq n ∈ K) → (∀ n, yseq n ∈ K) → (∀ n, yseq n ∈ Φ (xseq n)) →
        Tendsto xseq atTop (𝓝 x) → Tendsto yseq atTop (𝓝 y) → y ∈ Φ x := by
  constructor
  · intro hΦ xseq yseq x y hx hy hxseq hyseq hmem htx hty
    exact hΦ.mem_of_tendsto hx hy hxseq hyseq hmem htx hty
  · intro hseq
    rw [hasClosedGraphOn_iff, ← isSeqClosed_iff_isClosed]
    intro pseq p hp_mem htp
    have htx : Tendsto (fun n ↦ ((pseq n).1 : X)) atTop (𝓝 (p.1 : X)) :=
      (continuous_subtype_val.comp continuous_fst).tendsto p |>.comp htp
    have hty : Tendsto (fun n ↦ ((pseq n).2 : X)) atTop (𝓝 (p.2 : X)) :=
      (continuous_subtype_val.comp continuous_snd).tendsto p |>.comp htp
    exact hseq (fun n ↦ (pseq n).1) (fun n ↦ (pseq n).2) p.1.2 p.2.2
      (fun n ↦ (pseq n).1.2) (fun n ↦ (pseq n).2.2) hp_mem htx hty

/-- Monotonicity of `HasClosedGraphOn` under restriction to a smaller subset $L \subseteq K$. -/
lemma HasClosedGraphOn.mono [TopologicalSpace X] {K L : Set X} {Φ : X → Set X} (hLK : L ⊆ K)
    (hΦ : HasClosedGraphOn K Φ) : HasClosedGraphOn L Φ := by
  let incl : L × L → K × K := fun p ↦ (Set.inclusion hLK p.1, Set.inclusion hLK p.2)
  have hcont : Continuous incl :=
    (continuous_inclusion hLK).prodMap (continuous_inclusion hLK)
  exact hΦ.preimage hcont

/-- If $X$ is a Hausdorff space and $f : X \to X$ is continuous on $K$, then the singleton
correspondence $x \mapsto \{f(x)\}$ has a closed graph on $K$. -/
lemma hasClosedGraphOn_singleton_of_continuousOn [TopologicalSpace X] [T2Space X] {K : Set X}
    {f : X → X} (hf : ContinuousOn f K) : HasClosedGraphOn K (fun x ↦ {f x}) := by
  have hcont1 : Continuous (fun p : K × K ↦ f p.1.1) :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_fst) (fun p ↦ p.1.2)
  have hcont2 : Continuous (fun p : K × K ↦ (p.2 : X)) :=
    continuous_subtype_val.comp continuous_snd
  have heq : correspondenceSubspaceGraph K (fun x ↦ {f x}) =
      {p : K × K | (p.2 : X) = f p.1.1} := by
    ext p
    simp
  rw [hasClosedGraphOn_iff, heq]
  exact isClosed_eq hcont2 hcont1

/-- On $[0, 1] \subseteq \mathbb{R}$, the reflection singleton correspondence $x \mapsto \{1 - x\}$
has a closed graph. -/
lemma hasClosedGraphOn_Icc_singleton_sub :
    HasClosedGraphOn (Set.Icc (0 : ℝ) 1) (fun x ↦ {1 - x}) :=
  hasClosedGraphOn_singleton_of_continuousOn (continuous_const.sub continuous_id).continuousOn

/-- On $[0, 1] \subseteq \mathbb{R}$, there exists a correspondence having a closed graph. -/
lemma exists_hasClosedGraphOn_Icc :
    ∃ Φ : ℝ → Set ℝ, HasClosedGraphOn (Set.Icc (0 : ℝ) 1) Φ :=
  ⟨fun x ↦ {1 - x}, hasClosedGraphOn_Icc_singleton_sub⟩

/-- On $[0, 1] \subseteq \mathbb{R}$, the constant correspondence mapping $x$ to the open interval
$(0, 1)$ does not have a closed graph. -/
lemma exists_not_hasClosedGraphOn_Icc :
    ∃ Φ : ℝ → Set ℝ, ¬ HasClosedGraphOn (Set.Icc (0 : ℝ) 1) Φ := by
  refine ⟨fun _ ↦ Set.Ioo 0 1, fun hclosed ↦ ?_⟩
  have h_amb : IsClosed (correspondenceGraphOn (Set.Icc (0 : ℝ) 1) (fun _ ↦ Set.Ioo 0 1)) :=
    (hasClosedGraphOn_iff_isClosed_correspondenceGraphOn isClosed_Icc).mp hclosed
  have h_diag : Continuous (fun x : ℝ ↦ (x, x)) := continuous_id.prodMk continuous_id
  have h_pre : (fun x : ℝ ↦ (x, x)) ⁻¹'
      correspondenceGraphOn (Set.Icc (0 : ℝ) 1) (fun _ ↦ Set.Ioo 0 1) = Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, mem_correspondenceGraphOn_iff, and_self_left]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Set.Ioo_subset_Icc_self h, h⟩⟩
  have h_Ioo_closed : IsClosed (Set.Ioo (0 : ℝ) 1) := h_pre ▸ h_amb.preimage h_diag
  have h_cl : closure (Set.Ioo (0 : ℝ) 1) = Set.Ioo (0 : ℝ) 1 := h_Ioo_closed.closure_eq
  rw [closure_Ioo zero_ne_one] at h_cl
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  rw [h_cl] at h0
  exact lt_irrefl 0 h0.1

/-- If $K$ is closed in $X$, $\Phi$ has a closed graph on $K$, and $\Phi(x) \subseteq K$ for all
$x \in K$, then every fiber $\Phi(x)$ for $x \in K$ is closed in $X$. -/
theorem HasClosedGraphOn.isClosed_apply [TopologicalSpace X] {K : Set X} {Φ : X → Set X}
    (hΦ_closed : HasClosedGraphOn K Φ) (hK_closed : IsClosed K)
    (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) {x : X} (hx : x ∈ K) :
    IsClosed (Φ x) := by
  have hG : IsClosed (correspondenceGraphOn K Φ) :=
    (hasClosedGraphOn_iff_isClosed_correspondenceGraphOn hK_closed).mp hΦ_closed
  have hpre : (fun y : X ↦ (x, y)) ⁻¹' correspondenceGraphOn K Φ = Φ x := by
    ext y
    simp only [Set.mem_preimage, mem_correspondenceGraphOn_iff]
    exact ⟨fun h ↦ h.2.2, fun hy ↦ ⟨hx, hΦ_sub x hx hy, hy⟩⟩
  rw [← hpre]
  exact hG.preimage (continuous_const.prodMk continuous_id)

end ClosedGraphCorrespondences

section SequentialKakutaniLimitPreservation

open Filter Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- In a pseudometric space $X$, if a sequence or net $u$ converges to $x^*$ along a filter $l$ and
$d(u_n, v_n) \to 0$ along $l$, then $v$ also converges to $x^*$ along $l$. -/
lemma tendsto_of_tendsto_of_tendsto_dist_zero {α : Type*} {l : Filter α} {u v : α → X}
    {xStar : X} (hu : Tendsto u l (𝓝 xStar))
    (hdist : Tendsto (fun n ↦ dist (u n) (v n)) l (𝓝 0)) :
    Tendsto v l (𝓝 xStar) := by
  rw [Metric.tendsto_nhds] at hu ⊢
  intro ε hε
  have h1 : ∀ᶠ n in l, dist (u n) (v n) < ε / 2 := by
    refine (Metric.tendsto_nhds.mp hdist (ε / 2) (half_pos hε)).mono fun n hn ↦ ?_
    rwa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] at hn
  have h2 : ∀ᶠ n in l, dist (u n) xStar < ε / 2 := hu (ε / 2) (half_pos hε)
  refine (h1.and h2).mono fun n ⟨hn1, hn2⟩ ↦ ?_
  calc
    dist (v n) xStar ≤ dist (v n) (u n) + dist (u n) xStar := dist_triangle (v n) (u n) xStar
    _ = dist (u n) (v n) + dist (u n) xStar := by rw [dist_comm (v n) (u n)]
    _ < ε / 2 + ε / 2 := add_lt_add hn1 hn2
    _ = ε := add_halves ε

/-- Upper hemicontinuity into open neighborhoods for a closed-graph correspondence on a compact
pseudometric subset: if $K \subseteq X$ is compact, $\Phi$ has a closed graph on $K$ with
$\Phi(z) \subseteq K$ for all $z \in K$, and $U \subseteq X$ is an open set containing
$\Phi(\hat{x})$ at $\hat{x} \in K$, then there exists $\delta > 0$ such that
$\Phi(z) \subseteq U$ for all $z \in K$ with $d(z, \hat{x}) < \delta$. -/
theorem HasClosedGraphOn.exists_dist_lt_subset {K : Set X} {Φ : X → Set X}
    (hΦ_closed : HasClosedGraphOn K Φ) (hK_compact : IsCompact K)
    (hΦ_sub : ∀ z ∈ K, Φ z ⊆ K) {xHat : X} (hxHat : xHat ∈ K) {U : Set X}
    (hU_open : IsOpen U) (hΦ_U : Φ xHat ⊆ U) :
    ∃ δ > 0, ∀ z ∈ K, dist z xHat < δ → Φ z ⊆ U := by
  by_contra! H
  have hseq : ∀ m : ℕ, ∃ z ∈ K, dist xHat z < 1 / ((m : ℝ) + 1) ∧ ∃ y ∈ Φ z, y ∉ U := by
    intro m
    rcases H (1 / ((m : ℝ) + 1)) (by positivity) with ⟨z, hzK, hdist, hnot⟩
    rcases Set.not_subset.mp hnot with ⟨y, hyΦ, hyU⟩
    rw [dist_comm] at hdist
    exact ⟨z, hzK, hdist, y, hyΦ, hyU⟩
  choose z hzK hdist y hyΦ hyU using hseq
  have hyK : ∀ m : ℕ, y m ∈ K := fun m ↦ hΦ_sub (z m) (hzK m) (hyΦ m)
  obtain ⟨yStar, hyStarK, ψ, hψ_mono, hy_lim⟩ := hK_compact.tendsto_subseq hyK
  have hz_dist : Tendsto (fun m ↦ dist xHat (z (ψ m))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ (hdist (ψ m)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
  have hz_lim : Tendsto (z ∘ ψ) atTop (𝓝 xHat) :=
    tendsto_of_tendsto_of_tendsto_dist_zero tendsto_const_nhds hz_dist
  have hyStar_Φ : yStar ∈ Φ xHat :=
    hΦ_closed.mem_of_tendsto hxHat hyStarK (fun m ↦ hzK (ψ m)) (fun m ↦ hyK (ψ m))
      (fun m ↦ hyΦ (ψ m)) hz_lim hy_lim
  have hyStar_notU : yStar ∈ Uᶜ :=
    hU_open.isClosed_compl.mem_of_tendsto hy_lim (Eventually.of_forall fun m ↦ hyU (ψ m))
  exact hyStar_notU (hΦ_U hyStar_Φ)

/-- Let $K$ be a compact subset of a pseudometric space $(X, d)$, and let
$\Phi : X \to \mathcal{P}(X)$ be a correspondence whose graph on $K$ is closed. If
$x_n, y_n \in K$ are sequences such that $y_n \in \Phi(x_n)$ for all $n \in \mathbb{N}$ and
$\lim_{n \to \infty} d(x_n, y_n) = 0$, then there exists a Kakutani fixed point $x^* \in K$ such
that $x^* \in \Phi(x^*)$. -/
theorem exists_isKakutaniFixedPtOn_of_tendsto_dist_zero {K : Set X} {Φ : X → Set X}
    (hK : IsCompact K) (hΦ_closed : HasClosedGraphOn K Φ) {x y : ℕ → X}
    (hx : ∀ n, x n ∈ K) (hy : ∀ n, y n ∈ K) (hmem : ∀ n, y n ∈ Φ (x n))
    (hdist : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0)) :
    ∃ xStar : X, IsKakutaniFixedPtOn K Φ xStar := by
  rcases hK.tendsto_subseq hx with ⟨xStar, hxStarK, φ, hφ_mono, htx⟩
  have hdist_sub : Tendsto (fun k ↦ dist (x (φ k)) (y (φ k))) atTop (𝓝 0) :=
    hdist.comp hφ_mono.tendsto_atTop
  have hty : Tendsto (y ∘ φ) atTop (𝓝 xStar) :=
    tendsto_of_tendsto_of_tendsto_dist_zero htx hdist_sub
  refine ⟨xStar, hxStarK, ?_⟩
  exact hΦ_closed.mem_of_tendsto hxStarK hxStarK (fun k ↦ hx (φ k)) (fun k ↦ hy (φ k))
    (fun k ↦ hmem (φ k)) htx hty

/-- Let $K$ be a compact subset of a pseudometric space $(X, d)$, and let
$\Phi : X \to \mathcal{P}(X)$ be a correspondence whose graph on $K$ is closed. If for every
$\varepsilon > 0$ there exist $x, y \in K$ with $y \in \Phi(x)$ and $d(x, y) < \varepsilon$, then
$\Phi$ has a Kakutani fixed point on $K$. -/
theorem exists_isKakutaniFixedPtOn_of_forall_pos_exists_dist_lt {K : Set X} {Φ : X → Set X}
    (hK : IsCompact K) (hΦ_closed : HasClosedGraphOn K Φ)
    (happrox : ∀ ε > 0, ∃ x ∈ K, ∃ y ∈ K, y ∈ Φ x ∧ dist x y < ε) :
    ∃ xStar : X, IsKakutaniFixedPtOn K Φ xStar := by
  rcases exists_seq_strictAnti_tendsto (0 : ℝ) with ⟨δ, _, hδ_pos, hδ_lim⟩
  have hseq_n : ∀ n : ℕ, ∃ x ∈ K, ∃ y ∈ K, y ∈ Φ x ∧ dist x y < δ n :=
    fun n ↦ happrox (δ n) (hδ_pos n)
  choose x hx y hy hmem hlt using hseq_n
  have hdist : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hlt n).le) hδ_lim
  exact exists_isKakutaniFixedPtOn_of_tendsto_dist_zero hK hΦ_closed hx hy hmem hdist

/-- Distinguished Kakutani fixed point in $K$ obtained from approximate fixed-point sequences
$x_n, y_n \in K$ with $y_n \in \Phi(x_n)$ and $d(x_n, y_n) \to 0$. -/
noncomputable def kakutaniFixedPtOfSeq {K : Set X} {Φ : X → Set X}
    (hK : IsCompact K) (hΦ_closed : HasClosedGraphOn K Φ) {x y : ℕ → X}
    (hx : ∀ n, x n ∈ K) (hy : ∀ n, y n ∈ K) (hmem : ∀ n, y n ∈ Φ (x n))
    (hdist : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0)) : X :=
  (exists_isKakutaniFixedPtOn_of_tendsto_dist_zero hK hΦ_closed hx hy hmem hdist).choose

/-- Definitional unfolding of `kakutaniFixedPtOfSeq`. -/
lemma kakutaniFixedPtOfSeq_def {K : Set X} {Φ : X → Set X}
    (hK : IsCompact K) (hΦ_closed : HasClosedGraphOn K Φ) {x y : ℕ → X}
    (hx : ∀ n, x n ∈ K) (hy : ∀ n, y n ∈ K) (hmem : ∀ n, y n ∈ Φ (x n))
    (hdist : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0)) :
    kakutaniFixedPtOfSeq hK hΦ_closed hx hy hmem hdist =
      (exists_isKakutaniFixedPtOn_of_tendsto_dist_zero hK hΦ_closed hx hy hmem hdist).choose :=
  rfl

/-- The chosen point `kakutaniFixedPtOfSeq` satisfies `IsKakutaniFixedPtOn` for $\Phi$ on $K$. -/
lemma isKakutaniFixedPtOn_kakutaniFixedPtOfSeq {K : Set X} {Φ : X → Set X}
    (hK : IsCompact K) (hΦ_closed : HasClosedGraphOn K Φ) {x y : ℕ → X}
    (hx : ∀ n, x n ∈ K) (hy : ∀ n, y n ∈ K) (hmem : ∀ n, y n ∈ Φ (x n))
    (hdist : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0)) :
    IsKakutaniFixedPtOn K Φ (kakutaniFixedPtOfSeq hK hΦ_closed hx hy hmem hdist) :=
  (exists_isKakutaniFixedPtOn_of_tendsto_dist_zero hK hΦ_closed hx hy hmem hdist).choose_spec

/-- The chosen Kakutani fixed point `kakutaniFixedPtOfSeq` belongs to $K$. -/
@[simp]
lemma kakutaniFixedPtOfSeq_mem {K : Set X} {Φ : X → Set X}
    (hK : IsCompact K) (hΦ_closed : HasClosedGraphOn K Φ) {x y : ℕ → X}
    (hx : ∀ n, x n ∈ K) (hy : ∀ n, y n ∈ K) (hmem : ∀ n, y n ∈ Φ (x n))
    (hdist : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0)) :
    kakutaniFixedPtOfSeq hK hΦ_closed hx hy hmem hdist ∈ K :=
  (isKakutaniFixedPtOn_kakutaniFixedPtOfSeq hK hΦ_closed hx hy hmem hdist).mem

/-- The chosen Kakutani fixed point `kakutaniFixedPtOfSeq` belongs to its image under $\Phi$. -/
@[simp]
lemma kakutaniFixedPtOfSeq_mem_apply {K : Set X} {Φ : X → Set X}
    (hK : IsCompact K) (hΦ_closed : HasClosedGraphOn K Φ) {x y : ℕ → X}
    (hx : ∀ n, x n ∈ K) (hy : ∀ n, y n ∈ K) (hmem : ∀ n, y n ∈ Φ (x n))
    (hdist : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0)) :
    kakutaniFixedPtOfSeq hK hΦ_closed hx hy hmem hdist ∈
      Φ (kakutaniFixedPtOfSeq hK hΦ_closed hx hy hmem hdist) :=
  (isKakutaniFixedPtOn_kakutaniFixedPtOfSeq hK hΦ_closed hx hy hmem hdist).mem_apply

end SequentialKakutaniLimitPreservation

section MetricProjectionRetraction

open scoped RealInnerProductSpace

/-- Nonexpansiveness bound from dual variational inequalities in a real inner product space: if
$\langle u_1 - v_1, v_2 - v_1 \rangle_{\mathbb{R}} \le 0$ and
$\langle u_2 - v_2, v_1 - v_2 \rangle_{\mathbb{R}} \le 0$, then
$\lVert v_1 - v_2 \rVert \le \lVert u_1 - u_2 \rVert$. -/
lemma norm_sub_le_of_inner_le_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u₁ u₂ v₁ v₂ : F} (h₁ : ⟪u₁ - v₁, v₂ - v₁⟫ ≤ 0) (h₂ : ⟪u₂ - v₂, v₁ - v₂⟫ ≤ 0) :
    ‖v₁ - v₂‖ ≤ ‖u₁ - u₂‖ := by
  by_cases hzero : ‖v₁ - v₂‖ = 0
  · rw [hzero]
    exact norm_nonneg _
  · have hpos : 0 < ‖v₁ - v₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have h₁' : 0 ≤ ⟪u₁ - v₁, v₁ - v₂⟫ := by
      have hneg : v₂ - v₁ = -(v₁ - v₂) := by abel
      rw [hneg, inner_neg_right] at h₁
      linarith
    have hdiff : 0 ≤ ⟪(u₁ - v₁) - (u₂ - v₂), v₁ - v₂⟫ := by
      rw [inner_sub_left]
      linarith
    have hrew : (u₁ - v₁) - (u₂ - v₂) = (u₁ - u₂) - (v₁ - v₂) := by abel
    rw [hrew, inner_sub_left, real_inner_self_eq_norm_sq] at hdiff
    have hsq : ‖v₁ - v₂‖ * ‖v₁ - v₂‖ ≤ ‖u₁ - u₂‖ * ‖v₁ - v₂‖ := by
      calc ‖v₁ - v₂‖ * ‖v₁ - v₂‖ = ‖v₁ - v₂‖ ^ 2 := (sq _).symm
        _ ≤ ⟪u₁ - u₂, v₁ - v₂⟫ := by linarith
        _ ≤ ‖u₁ - u₂‖ * ‖v₁ - v₂‖ := real_inner_le_norm (u₁ - u₂) (v₁ - v₂)
    exact le_of_mul_le_mul_right hsq hpos

/-- Every nonempty complete convex subset $K$ of a real inner product space $F$ admits a
$1$-Lipschitz retraction $r : F \to F$ onto $K$ via metric projection. -/
theorem exists_lipschitz_retraction_of_complete_convex {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {K : Set F} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) :
    ∃ r : F → F, LipschitzWith 1 r ∧ (∀ u, r u ∈ K) ∧ ∀ x ∈ K, r x = x := by
  have hex := exists_norm_eq_iInf_of_complete_convex hne hcomp hconv
  choose r hr_mem hr_eq using hex
  have hr_inner : ∀ (u : F), ∀ w ∈ K, ⟪u - r u, w - r u⟫ ≤ 0 := fun u ↦
    (norm_eq_iInf_iff_real_inner_le_zero hconv (hr_mem u)).mp (hr_eq u)
  refine ⟨r, LipschitzWith.mk_one fun u₁ u₂ ↦ ?_, hr_mem, fun x hx ↦ ?_⟩
  · simpa only [dist_eq_norm] using
      norm_sub_le_of_inner_le_zero (hr_inner u₁ (r u₂) (hr_mem u₂))
        (hr_inner u₂ (r u₁) (hr_mem u₁))
  · have hle : ‖r x - x‖ ≤ ‖x - x‖ :=
      norm_sub_le_of_inner_le_zero (hr_inner x x hx) (by simp)
    rw [sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end MetricProjectionRetraction

section KakutaniFixedPointTheorem

open Filter Topology

/-- If a finite family of points in a real vector space has nonnegative weights summing to $1$,
and every point with strictly positive weight belongs to a convex set $s$, then the weighted sum
belongs to $s$. -/
lemma convex_sum_mem_of_pos {E ι : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) {t : Finset ι} {w : ι → ℝ} {z : ι → E} (hw0 : ∀ i ∈ t, 0 ≤ w i)
    (hw1 : ∑ i ∈ t, w i = 1) (hz : ∀ i ∈ t, 0 < w i → z i ∈ s) :
    ∑ i ∈ t, w i • z i ∈ s := by
  classical
  have hsum_w : ∑ i ∈ t with 0 < w i, w i = 1 := by
    rw [← hw1]
    exact Finset.sum_filter_of_ne fun i hi hne ↦ lt_of_le_of_ne (hw0 i hi) hne.symm
  have hsum_z : ∑ i ∈ t with 0 < w i, w i • z i = ∑ i ∈ t, w i • z i := by
    refine Finset.sum_filter_of_ne fun i hi hne ↦ ?_
    have hw_ne : w i ≠ 0 := fun h0 ↦ hne (by simp [h0])
    exact lt_of_le_of_ne (hw0 i hi) hw_ne.symm
  rw [← hsum_z]
  exact hs.sum_mem (fun i hi ↦ hw0 i (Finset.mem_filter.mp hi).1) hsum_w fun i hi ↦
    hz i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2

/-- Continuous tent weight $\max(0, \varepsilon - d(x, z))$ centered at $z$ with support radius
$\varepsilon$. -/
def kakutaniTentWeight {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (z x : X) : ℝ :=
  max 0 (ε - dist x z)

/-- Definitional unfolding of `kakutaniTentWeight`. -/
lemma kakutaniTentWeight_def {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (z x : X) :
    kakutaniTentWeight ε z x = max 0 (ε - dist x z) :=
  rfl

/-- The tent weight `kakutaniTentWeight` is always nonnegative. -/
@[simp]
lemma kakutaniTentWeight_nonneg {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (z x : X) :
    0 ≤ kakutaniTentWeight ε z x :=
  le_max_left 0 _

/-- The tent weight `kakutaniTentWeight` is strictly positive if and only if
$d(x, z) < \varepsilon$. -/
@[simp, grind =]
lemma kakutaniTentWeight_pos_iff {X : Type*} [PseudoMetricSpace X] {ε : ℝ} {z x : X} :
    0 < kakutaniTentWeight ε z x ↔ dist x z < ε := by
  simp [kakutaniTentWeight, sub_pos]

/-- The tent weight `kakutaniTentWeight` vanishes if and only if $\varepsilon \le d(x, z)$. -/
@[simp, grind =]
lemma kakutaniTentWeight_eq_zero_iff {X : Type*} [PseudoMetricSpace X] {ε : ℝ} {z x : X} :
    kakutaniTentWeight ε z x = 0 ↔ ε ≤ dist x z := by
  rw [kakutaniTentWeight]
  exact ⟨fun h ↦ sub_nonpos.mp ((le_max_right 0 _).trans_eq h),
    fun h ↦ max_eq_left (sub_nonpos.mpr h)⟩

/-- Continuity of $x \mapsto \mathrm{kakutaniTentWeight}(\varepsilon, z, x)$. -/
lemma continuous_kakutaniTentWeight {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (z : X) :
    Continuous (kakutaniTentWeight ε z) :=
  continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))

/-- Partition-of-unity $\varepsilon$-approximate fixed-point lemma via Brouwer's theorem: on any
nonempty compact convex subset $K$ of a finite-dimensional real normed space $E$, for any
$\varepsilon > 0$ and correspondence $\Phi : E \to \mathcal{P}(E)$ with nonempty values in $K$,
there exists $x_\varepsilon \in K$ belonging to every convex set $U \subseteq E$ that contains
$\Phi(z)$ for all $z \in K$ with $d(x_\varepsilon, z) < \varepsilon$. -/
theorem exists_mem_forall_convex_subset_of_dist_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} {Φ : E → Set E}
    (hne : K.Nonempty) (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty) (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ K, ∀ U : Set E, Convex ℝ U → (∀ z ∈ K, dist x z < ε → Φ z ⊆ U) → x ∈ U := by
  classical
  obtain ⟨t, ht_sub, ht_cov⟩ :=
    hK_compact.elim_nhds_subcover (fun z ↦ Metric.ball z ε) (fun z _ ↦ Metric.ball_mem_nhds z hε)
  let y : E → E := fun z ↦ if hz : z ∈ K then (hΦ_ne z hz).some else 0
  have hy_Φ : ∀ z ∈ K, y z ∈ Φ z := fun z hz ↦ by
    simp only [y, hz, ↓reduceDIte]
    exact (hΦ_ne z hz).some_mem
  let W : E → ℝ := fun x ↦ ∑ z ∈ t, kakutaniTentWeight ε z x
  have hW_cont : Continuous W :=
    continuous_finsetSum _ fun z _ ↦ continuous_kakutaniTentWeight ε z
  have hW_pos : ∀ x ∈ K, 0 < W x := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp (ht_cov hx) with ⟨z₀, hz₀_t, hx_ball⟩
    exact Finset.sum_pos' (fun z _ ↦ kakutaniTentWeight_nonneg ε z x)
      ⟨z₀, hz₀_t, kakutaniTentWeight_pos_iff.mpr (Metric.mem_ball.mp hx_ball)⟩
  let f : E → E := fun x ↦ ∑ z ∈ t, (kakutaniTentWeight ε z x / W x) • y z
  have hf_cont : ContinuousOn f K := continuousOn_finsetSum t fun z _ ↦
    ((continuous_kakutaniTentWeight ε z).continuousOn.div hW_cont.continuousOn
      fun x hx ↦ (hW_pos x hx).ne').smul continuousOn_const
  have hw_nonneg : ∀ x ∈ K, ∀ z ∈ t, 0 ≤ kakutaniTentWeight ε z x / W x :=
    fun x hx z _ ↦ div_nonneg (kakutaniTentWeight_nonneg ε z x) (hW_pos x hx).le
  have hw_sum : ∀ x ∈ K, ∑ z ∈ t, kakutaniTentWeight ε z x / W x = 1 := fun x hx ↦ by
    rw [← Finset.sum_div]
    exact div_self (hW_pos x hx).ne'
  have hf_maps : Set.MapsTo f K K := fun x hx ↦
    convex_sum_mem_of_pos hK_convex (hw_nonneg x hx) (hw_sum x hx)
      fun z hzt _ ↦ hΦ_sub z (ht_sub z hzt) (hy_Φ z (ht_sub z hzt))
  obtain ⟨x_ε, hx_ε_K, hfix⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex_continuousOn hK_compact hK_convex hne hf_cont hf_maps
  refine ⟨x_ε, hx_ε_K, fun U hU_conv hU_sub ↦ ?_⟩
  rw [← hfix.eq]
  refine convex_sum_mem_of_pos hU_conv (hw_nonneg x_ε hx_ε_K) (hw_sum x_ε hx_ε_K)
    fun z hzt hw_pos ↦ ?_
  have htent_pos : 0 < kakutaniTentWeight ε z x_ε :=
    (div_pos_iff_of_pos_right (hW_pos x_ε hx_ε_K)).mp hw_pos
  exact hU_sub z (ht_sub z hzt) (kakutaniTentWeight_pos_iff.mp htent_pos) (hy_Φ z (ht_sub z hzt))

/-- Kakutani's fixed-point theorem: let $K$ be a nonempty, compact, and convex subset of a
finite-dimensional real normed space $E$, and let $\Phi : E \to \mathcal{P}(E)$ be a correspondence
with a closed graph on $K$ (`HasClosedGraphOn`) such that $\Phi(x)$ is nonempty, convex, and
contained in $K$ for all $x \in K$. Then there exists $x^* \in K$ with $x^* \in \Phi(x^*)$. -/
theorem exists_isKakutaniFixedPtOn_of_isCompact_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} {Φ : E → Set E}
    (hne : K.Nonempty) (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hΦ_closed : HasClosedGraphOn K Φ) (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty)
    (hΦ_convex : ∀ x ∈ K, Convex ℝ (Φ x)) (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) :
    ∃ xStar : E, IsKakutaniFixedPtOn K Φ xStar := by
  have hseq : ∀ k : ℕ, ∃ x ∈ K, ∀ U : Set E, Convex ℝ U →
      (∀ z ∈ K, dist x z < 1 / ((k : ℝ) + 1) → Φ z ⊆ U) → x ∈ U :=
    fun k ↦ exists_mem_forall_convex_subset_of_dist_lt hne hK_compact hK_convex hΦ_ne hΦ_sub
      (by positivity)
  choose xSeq hxSeq_K hxSeq_conv using hseq
  obtain ⟨xStar, hxStar_K, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hxSeq_K
  refine ⟨xStar, hxStar_K, ?_⟩
  by_contra hxStar_notMem
  have hΦxStar_closed : IsClosed (Φ xStar) :=
    hΦ_closed.isClosed_apply hK_compact.isClosed hΦ_sub hxStar_K
  obtain ⟨l, c, hlc_lt, hlc_gt⟩ :=
    geometric_hahn_banach_point_closed (hΦ_convex xStar hxStar_K) hΦxStar_closed hxStar_notMem
  let U : Set E := {y : E | c < l y}
  have hU_open : IsOpen U := isOpen_lt continuous_const l.continuous
  have hU_convex : Convex ℝ U := (convex_Ioi c).linear_preimage l.toLinearMap
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    hΦ_closed.exists_dist_lt_subset hK_compact hΦ_sub hxStar_K hU_open hlc_gt
  have h1 : ∀ᶠ k in atTop, dist (xSeq (φ k)) xStar < δ / 2 :=
    Metric.tendsto_nhds.mp hφ_lim (δ / 2) (half_pos hδ_pos)
  have h2 : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < δ / 2 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
      (gt_mem_nhds (half_pos hδ_pos))
  have h3 : ∀ᶠ k in atTop, l (xSeq (φ k)) < c :=
    ((l.continuous.tendsto xStar).comp hφ_lim).eventually (gt_mem_nhds hlc_lt)
  obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and h3)).exists
  have hx_in_U : xSeq (φ k) ∈ U := by
    refine hxSeq_conv (φ k) U hU_convex fun z hzK hdist ↦ hδ_sub z hzK ?_
    calc dist z xStar ≤ dist z (xSeq (φ k)) + dist (xSeq (φ k)) xStar := dist_triangle _ _ _
      _ = dist (xSeq (φ k)) z + dist (xSeq (φ k)) xStar := by rw [dist_comm z]
      _ < 1 / ((φ k : ℝ) + 1) + δ / 2 := add_lt_add hdist hk1
      _ < δ / 2 + δ / 2 := add_lt_add_left hk2 (δ / 2)
      _ = δ := add_halves δ
  exact lt_irrefl c (lt_trans hx_in_U hk3)

/-- Distinguished Kakutani fixed point of $\Phi$ on a subset $K$ of a space $E$ with $0$,
returning a Kakutani fixed point when one exists and $0$ otherwise. -/
noncomputable def kakutaniFixedPtOn {E : Type*} [Zero E] (K : Set E) (Φ : E → Set E) : E := by
  classical
  exact if h : ∃ xStar, IsKakutaniFixedPtOn K Φ xStar then Classical.choose h else 0

/-- Definitional unfolding of `kakutaniFixedPtOn`. -/
lemma kakutaniFixedPtOn_def {E : Type*} [Zero E] (K : Set E) (Φ : E → Set E) :
    kakutaniFixedPtOn K Φ = by
      classical
      exact if h : ∃ xStar, IsKakutaniFixedPtOn K Φ xStar then Classical.choose h else 0 :=
  rfl

/-- The chosen point `kakutaniFixedPtOn K Φ` satisfies `IsKakutaniFixedPtOn` for $\Phi$ on $K$
if and only if $\Phi$ admits a Kakutani fixed point on $K$. -/
lemma isKakutaniFixedPtOn_kakutaniFixedPtOn_iff {E : Type*} [Zero E] {K : Set E}
    {Φ : E → Set E} :
    IsKakutaniFixedPtOn K Φ (kakutaniFixedPtOn K Φ) ↔
      ∃ xStar, IsKakutaniFixedPtOn K Φ xStar := by
  classical
  refine ⟨fun h ↦ ⟨kakutaniFixedPtOn K Φ, h⟩, fun h ↦ ?_⟩
  simp only [kakutaniFixedPtOn, h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- When $\Phi$ admits no Kakutani fixed point on $K$, `kakutaniFixedPtOn` returns $0$. -/
lemma kakutaniFixedPtOn_of_not_exists {E : Type*} [Zero E] {K : Set E} {Φ : E → Set E}
    (h : ¬ ∃ xStar, IsKakutaniFixedPtOn K Φ xStar) :
    kakutaniFixedPtOn K Φ = 0 := by
  classical
  rw [kakutaniFixedPtOn_def, dite_eq_right_of_eq_false (eq_false h)]

/-- On the empty set, `kakutaniFixedPtOn` returns $0$. -/
@[simp]
lemma kakutaniFixedPtOn_empty {E : Type*} [Zero E] (Φ : E → Set E) :
    kakutaniFixedPtOn (∅ : Set E) Φ = 0 := by
  classical
  simp [kakutaniFixedPtOn]

/-- On the singleton $\{0\}$, `kakutaniFixedPtOn` always returns $0$. -/
@[simp]
lemma kakutaniFixedPtOn_singleton_zero {E : Type*} [Zero E] (Φ : E → Set E) :
    kakutaniFixedPtOn ({0} : Set E) Φ = 0 := by
  classical
  rw [kakutaniFixedPtOn]
  split_ifs with h
  · exact Set.mem_singleton_iff.mp (Classical.choose_spec h).1
  · rfl

/-- For any nonempty compact convex subset $K$ of a finite-dimensional real normed space $E$ and
correspondence $\Phi$ with a closed graph on $K$ and nonempty convex values in $K$,
`kakutaniFixedPtOn` satisfies `IsKakutaniFixedPtOn` for $\Phi$ on $K$. -/
lemma isKakutaniFixedPtOn_kakutaniFixedPtOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} {Φ : E → Set E}
    (hne : K.Nonempty) (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hΦ_closed : HasClosedGraphOn K Φ) (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty)
    (hΦ_convex : ∀ x ∈ K, Convex ℝ (Φ x)) (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) :
    IsKakutaniFixedPtOn K Φ (kakutaniFixedPtOn K Φ) :=
  isKakutaniFixedPtOn_kakutaniFixedPtOn_iff.mpr
    (exists_isKakutaniFixedPtOn_of_isCompact_of_convex hne hK_compact hK_convex
      hΦ_closed hΦ_ne hΦ_convex hΦ_sub)

/-- For any nonempty compact convex subset $K$ of a finite-dimensional real normed space $E$ and
correspondence $\Phi$ with a closed graph on $K$ and nonempty convex values in $K$,
`kakutaniFixedPtOn` belongs to $K$. -/
lemma kakutaniFixedPtOn_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} {Φ : E → Set E}
    (hne : K.Nonempty) (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hΦ_closed : HasClosedGraphOn K Φ) (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty)
    (hΦ_convex : ∀ x ∈ K, Convex ℝ (Φ x)) (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) :
    kakutaniFixedPtOn K Φ ∈ K :=
  (isKakutaniFixedPtOn_kakutaniFixedPtOn hne hK_compact hK_convex hΦ_closed hΦ_ne hΦ_convex
    hΦ_sub).mem

/-- For any nonempty compact convex subset $K$ of a finite-dimensional real normed space $E$ and
correspondence $\Phi$ with a closed graph on $K$ and nonempty convex values in $K$,
`kakutaniFixedPtOn` belongs to its image under $\Phi$. -/
lemma kakutaniFixedPtOn_mem_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} {Φ : E → Set E}
    (hne : K.Nonempty) (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hΦ_closed : HasClosedGraphOn K Φ) (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty)
    (hΦ_convex : ∀ x ∈ K, Convex ℝ (Φ x)) (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) :
    kakutaniFixedPtOn K Φ ∈ Φ (kakutaniFixedPtOn K Φ) :=
  (isKakutaniFixedPtOn_kakutaniFixedPtOn hne hK_compact hK_convex hΦ_closed hΦ_ne hΦ_convex
    hΦ_sub).mem_apply

end KakutaniFixedPointTheorem
