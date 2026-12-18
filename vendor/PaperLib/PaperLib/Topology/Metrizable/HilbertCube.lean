module

public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Topology.Metrizable.Urysohn

/-!
# The Hilbert Cube and Urysohn's Embedding Theorem

This module develops the product topological, uniform, metrizable, and Polish space structures of
the Hilbert cube $[0, 1]^{\mathbb{N}}$, Urysohn's explicit truncated-distance embedding for
separable pseudo-metrizable and metrizable spaces, and the Polishness of compact Hausdorff
second-countable spaces.

## Main declarations

- `TopologicalSpace.HilbertCube`: the Hilbert cube $\mathbb{N} \to [0, 1]$ equipped with its
  canonical product topological, uniform, metrizable, and Polish space structures.
- `TopologicalSpace.hilbertCubeZero`, `TopologicalSpace.hilbertCubeOne`,
  `TopologicalSpace.instNontrivialHilbertCube`, `TopologicalSpace.nontrivial_hilbertCube`:
  canonical constant zero and one sequences witnessing nontriviality of the Hilbert cube.
- `TopologicalSpace.urysohnHilbertCubeCoord`, `TopologicalSpace.urysohnHilbertCubeMap`:
  explicit Urysohn truncated-distance map
  $x \mapsto (\min(\mathrm{dist}(x, d(n)), 1))_{n \in \mathbb{N}}$
  into `TopologicalSpace.HilbertCube`.
- `TopologicalSpace.continuous_urysohnHilbertCubeMap`,
  `TopologicalSpace.isInducing_urysohnHilbertCubeMap`,
  `TopologicalSpace.injective_urysohnHilbertCubeMap`,
  `TopologicalSpace.isEmbedding_urysohnHilbertCubeMap`: continuity, topological inducing property,
  injectivity, and topological embedding property of `TopologicalSpace.urysohnHilbertCubeMap`
  associated with a dense sequence.
- `TopologicalSpace.secondCountable_of_separable_pseudoMetrizable`,
  `TopologicalSpace.secondCountable_of_separable_metrizable`,
  `TopologicalSpace.exists_isInducing_hilbertCube`,
  `TopologicalSpace.exists_isEmbedding_hilbertCube`: second-countability and Urysohn's Hilbert cube
  inducing and embedding theorems for separable pseudo-metrizable and metrizable spaces.
- `TopologicalSpace.polishSpace_of_compact_t2_secondCountable`,
  `TopologicalSpace.polishSpace_hilbertCube`: Polishness of compact Hausdorff second-countable
  spaces and of the Hilbert cube.
- `TopologicalSpace.exists_isEmbedding_hilbertCube_real`,
  `TopologicalSpace.not_exists_isEmbedding_hilbertCube_discrete_set_nat`: domain-authentic
  nontrivial positive and negative embedding witnesses on $\mathbb{R}$ and discrete
  $\mathcal{P}(\mathbb{N})$.

## Source correspondence

- `\label{sec:hilbert_cube_embedding}`:
  `TopologicalSpace.HilbertCube`,
  `TopologicalSpace.urysohnHilbertCubeMap`,
  `TopologicalSpace.exists_isInducing_hilbertCube`,
  `TopologicalSpace.exists_isEmbedding_hilbertCube`,
  `TopologicalSpace.polishSpace_hilbertCube`
- `\label{def:hilbert_cube_and_urysohn_map}`:
  `TopologicalSpace.HilbertCube`,
  `TopologicalSpace.hilbertCubeZero`,
  `TopologicalSpace.hilbertCubeZero_def`,
  `TopologicalSpace.hilbertCubeZero_apply`,
  `TopologicalSpace.coe_hilbertCubeZero_apply`,
  `TopologicalSpace.hilbertCubeOne`,
  `TopologicalSpace.hilbertCubeOne_def`,
  `TopologicalSpace.hilbertCubeOne_apply`,
  `TopologicalSpace.coe_hilbertCubeOne_apply`,
  `TopologicalSpace.hilbertCubeZero_ne_hilbertCubeOne`,
  `TopologicalSpace.instNontrivialHilbertCube`,
  `TopologicalSpace.nontrivial_hilbertCube`,
  `TopologicalSpace.urysohnHilbertCubeCoord`,
  `TopologicalSpace.urysohnHilbertCubeCoord_def`,
  `TopologicalSpace.coe_urysohnHilbertCubeCoord`,
  `TopologicalSpace.urysohnHilbertCubeCoord_self`,
  `TopologicalSpace.urysohnHilbertCubeMap`,
  `TopologicalSpace.urysohnHilbertCubeMap_def`,
  `TopologicalSpace.urysohnHilbertCubeMap_apply`,
  `TopologicalSpace.coe_urysohnHilbertCubeMap_apply`
- `\label{thm:urysohn_hilbert_cube_embedding}`:
  `TopologicalSpace.continuous_urysohnHilbertCubeMap`,
  `TopologicalSpace.isInducing_urysohnHilbertCubeMap`,
  `TopologicalSpace.injective_urysohnHilbertCubeMap`,
  `TopologicalSpace.isEmbedding_urysohnHilbertCubeMap`,
  `TopologicalSpace.secondCountable_of_separable_pseudoMetrizable`,
  `TopologicalSpace.secondCountable_of_separable_metrizable`,
  `TopologicalSpace.exists_isInducing_hilbertCube`,
  `TopologicalSpace.exists_isEmbedding_hilbertCube`,
  `TopologicalSpace.polishSpace_of_compact_t2_secondCountable`,
  `TopologicalSpace.polishSpace_hilbertCube`,
  `TopologicalSpace.exists_isEmbedding_hilbertCube_real`,
  `TopologicalSpace.not_exists_isEmbedding_hilbertCube_discrete_set_nat`
-/

@[expose] public section

open Function Metric Set Topology

namespace TopologicalSpace

/-- The Hilbert cube $\mathbb{N} \to [0, 1]$, equipped with the product topology and canonical
product uniform, metrizable, and Polish space structures. -/
abbrev HilbertCube : Type := ℕ → Set.Icc (0 : ℝ) 1

/-- The constant zero sequence $n \mapsto 0$ in the Hilbert cube $\mathbb{N} \to [0, 1]$. -/
def hilbertCubeZero : HilbertCube :=
  fun _ ↦ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

/-- Definitional unfolding of `TopologicalSpace.hilbertCubeZero`. -/
lemma hilbertCubeZero_def :
    hilbertCubeZero = fun _ ↦ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ :=
  rfl

/-- For every $n \in \mathbb{N}$, the $n$-th coordinate of `TopologicalSpace.hilbertCubeZero`
in $[0, 1]$ is $0$. -/
@[simp, grind =]
lemma hilbertCubeZero_apply (n : ℕ) :
    hilbertCubeZero n = ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ :=
  rfl

/-- For every $n \in \mathbb{N}$, the real coercion of the $n$-th coordinate of
`TopologicalSpace.hilbertCubeZero` equals $0 \in \mathbb{R}$. -/
@[grind =]
lemma coe_hilbertCubeZero_apply (n : ℕ) : (hilbertCubeZero n : ℝ) = 0 :=
  rfl

/-- The constant one sequence $n \mapsto 1$ in the Hilbert cube $\mathbb{N} \to [0, 1]$. -/
def hilbertCubeOne : HilbertCube :=
  fun _ ↦ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩

/-- Definitional unfolding of `TopologicalSpace.hilbertCubeOne`. -/
lemma hilbertCubeOne_def :
    hilbertCubeOne = fun _ ↦ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ :=
  rfl

/-- For every $n \in \mathbb{N}$, the $n$-th coordinate of `TopologicalSpace.hilbertCubeOne`
in $[0, 1]$ is $1$. -/
@[simp, grind =]
lemma hilbertCubeOne_apply (n : ℕ) :
    hilbertCubeOne n = ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ :=
  rfl

/-- For every $n \in \mathbb{N}$, the real coercion of the $n$-th coordinate of
`TopologicalSpace.hilbertCubeOne` equals $1 \in \mathbb{R}$. -/
@[grind =]
lemma coe_hilbertCubeOne_apply (n : ℕ) : (hilbertCubeOne n : ℝ) = 1 :=
  rfl

/-- The constant zero and constant one sequences in the Hilbert cube are distinct. -/
@[simp]
lemma hilbertCubeZero_ne_hilbertCubeOne : hilbertCubeZero ≠ hilbertCubeOne :=
  fun h ↦ zero_ne_one (congrArg (fun f ↦ (f 0 : ℝ)) h)

/-- Canonical `Nontrivial` instance on `TopologicalSpace.HilbertCube` witnessed by the constant
zero and constant one sequences. -/
instance instNontrivialHilbertCube : Nontrivial HilbertCube :=
  ⟨⟨hilbertCubeZero, hilbertCubeOne, hilbertCubeZero_ne_hilbertCubeOne⟩⟩

/-- The Hilbert cube $\mathbb{N} \to [0, 1]$ is a nontrivial type. -/
theorem nontrivial_hilbertCube : Nontrivial HilbertCube :=
  instNontrivialHilbertCube

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- Given a sequence $d : \mathbb{N} \to X$ in a pseudo-metric space $X$, a point $x \in X$, and
an index $n \in \mathbb{N}$, `TopologicalSpace.urysohnHilbertCubeCoord` is the truncated distance
$\min(\mathrm{dist}(x, d(n)), 1) \in [0, 1]$. -/
def urysohnHilbertCubeCoord (d : ℕ → X) (x : X) (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨min (dist x (d n)) 1, le_min dist_nonneg zero_le_one, min_le_right _ _⟩

/-- Definitional unfolding of `TopologicalSpace.urysohnHilbertCubeCoord`. -/
lemma urysohnHilbertCubeCoord_def (d : ℕ → X) (x : X) (n : ℕ) :
    urysohnHilbertCubeCoord d x n =
      ⟨min (dist x (d n)) 1, le_min dist_nonneg zero_le_one, min_le_right _ _⟩ :=
  rfl

/-- For a sequence $d : \mathbb{N} \to X$ in a pseudo-metric space $X$, a point $x \in X$, and an
index $n \in \mathbb{N}$, the coercion to $\mathbb{R}$ of
`TopologicalSpace.urysohnHilbertCubeCoord` at $(d, x, n)$ equals $\min(\mathrm{dist}(x, d(n)), 1)$.
-/
@[simp, grind =]
lemma coe_urysohnHilbertCubeCoord (d : ℕ → X) (x : X) (n : ℕ) :
    (urysohnHilbertCubeCoord d x n : ℝ) = min (dist x (d n)) 1 :=
  rfl

/-- Evaluating `TopologicalSpace.urysohnHilbertCubeCoord` at the sequence point $x = d(n)$ itself
yields $0 \in [0, 1]$. -/
@[simp, grind =]
lemma urysohnHilbertCubeCoord_self (d : ℕ → X) (n : ℕ) :
    urysohnHilbertCubeCoord d (d n) n = ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := by
  ext
  rw [coe_urysohnHilbertCubeCoord, dist_self, min_eq_left zero_le_one]

/-- Given a sequence $d : \mathbb{N} \to X$ in a pseudo-metric space $X$ and a point $x \in X$,
`TopologicalSpace.urysohnHilbertCubeMap` maps $x$ to the sequence
$(\min(\mathrm{dist}(x, d(n)), 1))_{n \in \mathbb{N}}$ in `TopologicalSpace.HilbertCube`. -/
def urysohnHilbertCubeMap (d : ℕ → X) (x : X) : HilbertCube :=
  fun n ↦ urysohnHilbertCubeCoord d x n

/-- Definitional unfolding of `TopologicalSpace.urysohnHilbertCubeMap`. -/
lemma urysohnHilbertCubeMap_def (d : ℕ → X) (x : X) :
    urysohnHilbertCubeMap d x = fun n ↦ urysohnHilbertCubeCoord d x n :=
  rfl

/-- For a sequence $d : \mathbb{N} \to X$ in a pseudo-metric space $X$, a point $x \in X$, and an
index $n \in \mathbb{N}$, the $n$-th coordinate of `TopologicalSpace.urysohnHilbertCubeMap` at
$(d, x)$ equals `TopologicalSpace.urysohnHilbertCubeCoord` at $(d, x, n)$. -/
@[simp, grind =]
lemma urysohnHilbertCubeMap_apply (d : ℕ → X) (x : X) (n : ℕ) :
    urysohnHilbertCubeMap d x n = urysohnHilbertCubeCoord d x n :=
  rfl

/-- For a sequence $d : \mathbb{N} \to X$ in a pseudo-metric space $X$, a point $x \in X$, and an
index $n \in \mathbb{N}$, the coercion to $\mathbb{R}$ of the $n$-th coordinate of
`TopologicalSpace.urysohnHilbertCubeMap` at $(d, x)$ equals $\min(\mathrm{dist}(x, d(n)), 1)$. -/
@[grind =]
lemma coe_urysohnHilbertCubeMap_apply (d : ℕ → X) (x : X) (n : ℕ) :
    (urysohnHilbertCubeMap d x n : ℝ) = min (dist x (d n)) 1 :=
  rfl

/-- For any sequence $d : \mathbb{N} \to X$ in a pseudo-metric space $X$, the Urysohn distance map
`TopologicalSpace.urysohnHilbertCubeMap` associated with $d$ is continuous into
`TopologicalSpace.HilbertCube`. -/
theorem continuous_urysohnHilbertCubeMap (d : ℕ → X) :
    Continuous (urysohnHilbertCubeMap d) :=
  continuous_pi fun _ ↦
    ((continuous_id.dist continuous_const).min continuous_const).subtype_mk _

/-- If a sequence $d : \mathbb{N} \to X$ has dense range in a pseudo-metric space $X$, then the
Urysohn distance map `TopologicalSpace.urysohnHilbertCubeMap` associated with $d$ is a topological
inducing map into `TopologicalSpace.HilbertCube`. -/
theorem isInducing_urysohnHilbertCubeMap {d : ℕ → X} (hd : DenseRange d) :
    IsInducing (urysohnHilbertCubeMap d) := by
  rw [isInducing_iff_nhds]
  intro x
  refine le_antisymm ((continuous_urysohnHilbertCubeMap d).tendsto x).le_comap ?_
  rw [nhds_basis_ball.ge_iff]
  intro r hr
  set δ := min (r / 3) (1 / 3)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨n, hn⟩ := hd.mem_nhds (ball_mem_nhds x hδ)
  rw [mem_ball, dist_comm] at hn
  refine ⟨(fun z : HilbertCube ↦ z n) ⁻¹' ball (urysohnHilbertCubeMap d x n) δ,
    (continuous_apply n).continuousAt (ball_mem_nhds _ hδ), fun x' hx' ↦ ?_⟩
  rw [Set.mem_preimage, Set.mem_preimage, mem_ball, Subtype.dist_eq, Real.dist_eq,
    coe_urysohnHilbertCubeMap_apply, coe_urysohnHilbertCubeMap_apply] at hx'
  have h1 : min (dist x' (d n)) 1 < 2 * δ := by
    linarith [(abs_lt.mp hx').2, min_le_left (dist x (d n)) 1]
  have h2 : dist x' (d n) < 2 * δ :=
    (min_lt_iff.mp h1).resolve_right (by linarith [min_le_right (r / 3) (1 / 3)])
  rw [mem_ball]
  linarith [dist_comm (d n) x ▸ dist_triangle x' (d n) x, min_le_left (r / 3) (1 / 3)]

end PseudoMetricSpace

section MetricSpace

variable {X : Type*} [MetricSpace X]

/-- If a sequence $d : \mathbb{N} \to X$ has dense range in a metric space $X$, then the Urysohn
distance map `TopologicalSpace.urysohnHilbertCubeMap` associated with $d$ is injective. -/
theorem injective_urysohnHilbertCubeMap {d : ℕ → X} (hd : DenseRange d) :
    Function.Injective (urysohnHilbertCubeMap d) :=
  (isInducing_urysohnHilbertCubeMap hd).injective

/-- If a sequence $d : \mathbb{N} \to X$ has dense range in a metric space $X$, then the Urysohn
distance map `TopologicalSpace.urysohnHilbertCubeMap` associated with $d$ is a topological
embedding into `TopologicalSpace.HilbertCube`. -/
theorem isEmbedding_urysohnHilbertCubeMap {d : ℕ → X} (hd : DenseRange d) :
    IsEmbedding (urysohnHilbertCubeMap d) :=
  (isInducing_urysohnHilbertCubeMap hd).isEmbedding

end MetricSpace

/-- Every separable pseudo-metrizable topological space is second-countable. -/
theorem secondCountable_of_separable_pseudoMetrizable (X : Type*) [TopologicalSpace X]
    [SeparableSpace X] [PseudoMetrizableSpace X] : SecondCountableTopology X := by
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  exact UniformSpace.secondCountable_of_separable X

/-- Every separable metrizable topological space is second-countable. -/
theorem secondCountable_of_separable_metrizable (X : Type*) [TopologicalSpace X]
    [SeparableSpace X] [MetrizableSpace X] : SecondCountableTopology X :=
  secondCountable_of_separable_pseudoMetrizable X

/-- Every separable pseudo-metrizable topological space $X$ admits a topological inducing map into
the Hilbert cube $\mathbb{N} \to [0, 1]$. -/
theorem exists_isInducing_hilbertCube (X : Type*) [TopologicalSpace X]
    [SeparableSpace X] [PseudoMetrizableSpace X] :
    ∃ j : X → HilbertCube, IsInducing j := by
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  rcases isEmpty_or_nonempty X with h | _
  · exact ⟨h.elim, isInducing_iff_nhds.mpr h.elim⟩
  · obtain ⟨d, hd⟩ := exists_dense_seq X
    exact ⟨urysohnHilbertCubeMap d, isInducing_urysohnHilbertCubeMap hd⟩

/-- **Urysohn's Hilbert cube embedding**: every separable metrizable topological space $X$ admits a
topological embedding into the Hilbert cube $\mathbb{N} \to [0, 1]$. -/
theorem exists_isEmbedding_hilbertCube (X : Type*) [TopologicalSpace X]
    [SeparableSpace X] [MetrizableSpace X] :
    ∃ j : X → HilbertCube, IsEmbedding j :=
  let ⟨j, hj⟩ := exists_isInducing_hilbertCube X
  ⟨j, hj.isEmbedding⟩

/-- Every compact Hausdorff second-countable topological space is a Polish space. -/
theorem polishSpace_of_compact_t2_secondCountable (Z : Type*) [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z] : PolishSpace Z := by
  have : MetrizableSpace Z := metrizableSpace_of_t3_secondCountable Z
  let : MetricSpace Z := metrizableSpaceMetric Z
  have : CompleteSpace Z := complete_of_compact
  exact ⟨⟩

/-- The Hilbert cube $\mathbb{N} \to [0, 1]$ is a Polish space. -/
theorem polishSpace_hilbertCube : PolishSpace HilbertCube :=
  polishSpace_of_compact_t2_secondCountable HilbertCube

/-- Non-vacuity positive witness: the real line $\mathbb{R}$ is a nontrivial separable metrizable
space admitting a topological embedding into `TopologicalSpace.HilbertCube`. -/
theorem exists_isEmbedding_hilbertCube_real : ∃ j : ℝ → HilbertCube, IsEmbedding j :=
  exists_isEmbedding_hilbertCube ℝ

/-- Non-vacuity negative witness: the uncountable nontrivial power set $\mathcal{P}(\mathbb{N})$
equipped with the discrete topology $\bot$ admits no topological embedding into
`TopologicalSpace.HilbertCube`, because `TopologicalSpace.HilbertCube` is second-countable. -/
theorem not_exists_isEmbedding_hilbertCube_discrete_set_nat :
    ¬ ∃ j : Set ℕ → HilbertCube, @IsEmbedding (Set ℕ) HilbertCube ⊥ inferInstance j := by
  rintro ⟨j, hj⟩
  let : TopologicalSpace (Set ℕ) := ⊥
  have : DiscreteTopology (Set ℕ) := ⟨rfl⟩
  have : SecondCountableTopology (Set ℕ) := hj.secondCountableTopology
  have : Countable (Set ℕ) := separableSpace_iff_countable.mp inferInstance
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

end TopologicalSpace
