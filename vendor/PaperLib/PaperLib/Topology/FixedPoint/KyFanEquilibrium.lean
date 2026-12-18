module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Semicontinuity.Defs

import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Knaster–Kuratowski–Mazurkiewicz Theorem and Ky Fan's Minimax Inequality

This module formalizes Knaster–Kuratowski–Mazurkiewicz (KKM) covering families, the finite and
compact KKM intersection theorems in arbitrary real topological vector spaces, and Ky Fan's
minimax equilibrium inequality on nonempty compact convex sets.

## Main declarations

- `IsKKMMapOn`, `IsKKMMapOn.self_mem`, `IsKKMMapOn.mono`: KKM covering families and elementary
  stability properties.
- `exists_mem_kkmSimplex_forall_mem_of_isClosed`,
  `IsKKMMapOn.nonempty_iInter_inter_convexHull_range`,
  `IsKKMMapOn.nonempty_biInter_inter_convexHull`,
  `IsKKMMapOn.exists_mem_forall_mem_of_isCompact`: simplex closed-cover intersection and the KKM
  theorem in real topological vector spaces.
- `kyFanLevelSet`, `kyFanPosSet`, `IsKyFanEquilibriumPtOn`, `isKKMMapOn_kyFanLevelSet`: Ky Fan
  sublevel sets, strict upper sections, equilibrium points, and the level-set KKM property.
- `exists_isKyFanEquilibriumPtOn`, `kyFanEquilibriumPtOn`,
  `exists_isKyFanEquilibriumPtOn_of_concaveOn`, `exists_mem_forall_le_of_concaveOn`,
  `exists_isKyFanEquilibriumPtOn_Icc`: unconditional Ky Fan minimax equilibrium theorems in general
  real topological vector spaces and real intervals.
-/

@[expose] public section

section KKMCoveringFamilies

variable {E : Type*}

/-- Let $E$ be a real module and $X \subseteq E$. A family of subsets $(F(x))_{x \in X}$ of $E$ is
a Knaster–Kuratowski–Mazurkiewicz (KKM) map on $X$ if for every finite nonempty subset
$A \subseteq X$, the convex hull $\mathrm{conv}(A)$ is covered by $\bigcup_{x \in A} F(x)$. -/
def IsKKMMapOn [AddCommMonoid E] [Module ℝ E] (X : Set E) (F : E → Set E) : Prop :=
  ∀ A ⊆ X, A.Finite → A.Nonempty → convexHull ℝ A ⊆ ⋃ x ∈ A, F x

/-- Definitional unfolding of `IsKKMMapOn`. -/
lemma isKKMMapOn_def [AddCommMonoid E] [Module ℝ E] (X : Set E) (F : E → Set E) :
    IsKKMMapOn X F ↔ ∀ A ⊆ X, A.Finite → A.Nonempty → convexHull ℝ A ⊆ ⋃ x ∈ A, F x :=
  Iff.rfl

/-- Unfolding characterization of `IsKKMMapOn`: every finite nonempty subset $A \subseteq X$ has
its real convex hull covered by $\bigcup_{x \in A} F(x)$. -/
@[grind =]
lemma isKKMMapOn_iff [AddCommMonoid E] [Module ℝ E] {X : Set E} {F : E → Set E} :
    IsKKMMapOn X F ↔ ∀ A ⊆ X, A.Finite → A.Nonempty → convexHull ℝ A ⊆ ⋃ x ∈ A, F x :=
  Iff.rfl

/-- Let $E$ be a real module, $X \subseteq E$, and $F : E \to \mathcal{P}(E)$. Then `IsKKMMapOn`
holds for $F$ on $X$ if and only if for every nonempty finite set $A$ (`Finset`) in $E$ with
$(A : \mathrm{Set}\,E) \subseteq X$, the convex hull $\mathrm{conv}(A)$ is contained in
$\bigcup_{x \in A} F(x)$. -/
lemma isKKMMapOn_iff_finset [AddCommMonoid E] [Module ℝ E] {X : Set E} {F : E → Set E} :
    IsKKMMapOn X F ↔
      ∀ A : Finset E, (A : Set E) ⊆ X → A.Nonempty →
        convexHull ℝ (A : Set E) ⊆ ⋃ x ∈ A, F x := by
  constructor
  · intro hF A hAX hAne
    exact hF (A : Set E) hAX A.finite_toSet hAne
  · intro hF A hAX hAfin hAne
    simpa using hF hAfin.toFinset (by simpa using hAX) (by simpa using hAne)

/-- Pointwise enlargement of a KKM map on $X$ remains a KKM map on $X$. -/
lemma IsKKMMapOn.mono_correspondence [AddCommMonoid E] [Module ℝ E] {X : Set E} {F G : E → Set E}
    (hF : IsKKMMapOn X F) (hFG : ∀ x ∈ X, F x ⊆ G x) : IsKKMMapOn X G := by
  intro A hAX hAfin hAne
  exact (hF A hAX hAfin hAne).trans (Set.iUnion₂_mono fun x hx ↦ hFG x (hAX hx))

/-- If $(F(x))_{x \in X}$ is a KKM map on $X \subseteq E$, then $x \in F(x)$ for every
$x \in X$. -/
theorem IsKKMMapOn.self_mem [AddCommMonoid E] [Module ℝ E] {X : Set E} {F : E → Set E}
    (hF : IsKKMMapOn X F) {x : E} (hx : x ∈ X) : x ∈ F x := by
  have hcov := hF {x} (Set.singleton_subset_iff.mpr hx) (Set.finite_singleton x)
    (Set.singleton_nonempty x) (subset_convexHull ℝ {x} (Set.mem_singleton x))
  simpa using hcov

/-- If $(F(x))_{x \in X}$ is a KKM map on $X \subseteq E$ and $Y \subseteq X$, then the
restriction $(F(y))_{y \in Y}$ is a KKM map on $Y$. -/
theorem IsKKMMapOn.mono [AddCommMonoid E] [Module ℝ E] {X Y : Set E} {F : E → Set E}
    (hF : IsKKMMapOn X F) (hYX : Y ⊆ X) : IsKKMMapOn Y F :=
  fun A hAY hAfin hAne ↦ hF A (hAY.trans hYX) hAfin hAne

/-- On $[0, 1] \subseteq \mathbb{R}$, the non-constant family $x \mapsto (-\infty, x]$ is a KKM
map. -/
lemma isKKMMapOn_Icc_Iic :
    IsKKMMapOn (Set.Icc (0 : ℝ) 1) Set.Iic := by
  intro A _ _ _ y hy
  by_contra hy_notMem
  have hA_lt : A ⊆ Set.Iio y := fun x hxA ↦
    lt_of_not_ge fun hxy ↦ hy_notMem (Set.mem_biUnion hxA hxy)
  exact lt_irrefl y (convexHull_min hA_lt (convex_Iio y) hy)

/-- On $[0, 1] \subseteq \mathbb{R}$, there exists a KKM covering family. -/
lemma exists_isKKMMapOn_Icc :
    ∃ F : ℝ → Set ℝ, IsKKMMapOn (Set.Icc (0 : ℝ) 1) F :=
  ⟨Set.Iic, isKKMMapOn_Icc_Iic⟩

/-- On $[0, 1] \subseteq \mathbb{R}$, the nonempty singleton family $x \mapsto \{1 - x / 2\}$ is
not a KKM map. -/
lemma exists_not_isKKMMapOn_Icc_singleton_sub_half :
    ∃ F : ℝ → Set ℝ, ¬ IsKKMMapOn (Set.Icc (0 : ℝ) 1) F := by
  refine ⟨fun x ↦ {1 - x / 2}, fun hF ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ ({1 - (0 : ℝ) / 2} : Set ℝ) :=
    hF.self_mem (Set.left_mem_Icc.mpr zero_le_one)
  simp only [Set.mem_singleton_iff] at h0
  linarith

/-- Let $E$ be a topological space, $K \subseteq E$ be a nonempty compact set, $X \subseteq E$, and
$F : E \to \mathcal{P}(E)$ be a family of subsets such that each $F(x)$ has closed preimage in $K$
for $x \in X$ and every finite nonempty subset $A \subseteq X$ satisfies
$\bigcap_{x \in A} (F(x) \cap K) \ne \emptyset$. Then there exists $y \in K$ such that
$y \in F(x)$ for all $x \in X$. -/
theorem exists_mem_forall_mem_of_isCompact_of_fip [TopologicalSpace E] {X K : Set E}
    {F : E → Set E} (hK_ne : K.Nonempty) (hK : IsCompact K)
    (hclosed : ∀ x ∈ X, IsClosed (((↑) : K → E) ⁻¹' F x))
    (hfip : ∀ A ⊆ X, A.Finite → A.Nonempty → (⋂ x ∈ A, (F x ∩ K)).Nonempty) :
    ∃ y ∈ K, ∀ x ∈ X, y ∈ F x := by
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · rcases hK_ne with ⟨y₀, hy₀⟩
    exact ⟨y₀, hy₀, fun _ hx ↦ False.elim hx⟩
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let S : X → Set K := fun x ↦ ((↑) : K → E) ⁻¹' F x.1
    have hS_closed : ∀ x : X, IsClosed (S x) := fun x ↦ hclosed x.1 x.2
    have hS_fip : ∀ t : Finset X, (⋂ x ∈ t, S x).Nonempty := by
      intro t
      rcases t.eq_empty_or_nonempty with rfl | ht_ne
      · rcases hK_ne with ⟨y₀, hy₀⟩
        exact ⟨⟨y₀, hy₀⟩, by simp⟩
      · classical
        let A : Set E := (↑) '' (t : Set X)
        have hAX : A ⊆ X := by
          rintro z ⟨x, -, rfl⟩
          exact x.2
        rcases hfip A hAX (t.finite_toSet.image Subtype.val)
          ((Finset.coe_nonempty.mpr ht_ne).image Subtype.val) with ⟨y, hy⟩
        rcases ht_ne with ⟨x₀, hx₀⟩
        have hyK : y ∈ K := (Set.mem_iInter₂.mp hy x₀.1 ⟨x₀, hx₀, rfl⟩).2
        exact ⟨⟨y, hyK⟩,
          Set.mem_iInter₂.mpr fun x hx ↦ (Set.mem_iInter₂.mp hy x.1 ⟨x, hx, rfl⟩).1⟩
    have : Nonempty X := hX_ne.to_subtype
    rcases CompactSpace.iInter_nonempty hS_closed hS_fip with ⟨⟨y, hyK⟩, hyS⟩
    exact ⟨y, hyK, fun x hx ↦ Set.mem_iInter.mp hyS ⟨x, hx⟩⟩

/-- Let $E$ be a nonempty topological space, $K \subseteq E$ be compact, $X \subseteq E$, and
$F : E \to \mathcal{P}(E)$ be a family of subsets such that each $F(x)$ has closed preimage in $K$
for $x \in X$ and every finite nonempty subset $A \subseteq X$ satisfies
$\bigcap_{x \in A} (F(x) \cap K) \ne \emptyset$. Then
$\bigcap_{x \in X} (F(x) \cap K) \ne \emptyset$. -/
theorem nonempty_biInter_inter_of_isCompact_of_fip [TopologicalSpace E] [Nonempty E] {X K : Set E}
    {F : E → Set E} (hK : IsCompact K) (hclosed : ∀ x ∈ X, IsClosed (((↑) : K → E) ⁻¹' F x))
    (hfip : ∀ A ⊆ X, A.Finite → A.Nonempty → (⋂ x ∈ A, (F x ∩ K)).Nonempty) :
    (⋂ x ∈ X, (F x ∩ K)).Nonempty := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [Set.univ_nonempty]
  · rcases hfip {x₀} (Set.singleton_subset_iff.mpr hx₀) (Set.finite_singleton x₀)
      (Set.singleton_nonempty x₀) with ⟨y₀, hy₀⟩
    have hy₀K : y₀ ∈ K := (Set.mem_iInter₂.mp hy₀ x₀ (Set.mem_singleton x₀)).2
    rcases exists_mem_forall_mem_of_isCompact_of_fip ⟨y₀, hy₀K⟩ hK hclosed hfip with ⟨y, hyK, hyF⟩
    exact ⟨y, Set.mem_iInter₂.mpr fun x hx ↦ ⟨hyF x hx, hyK⟩⟩

end KKMCoveringFamilies

section KKMIntersectionTheorem

/-- The standard unit probability simplex $\Delta_\iota := \{w : \iota \to \mathbb{R} \mid
(\forall i,\, 0 \le w_i) \land \sum_i w_i = 1\}$ on a finite index type $\iota$. -/
def kkmSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

/-- Definitional unfolding of `kkmSimplex`. -/
lemma kkmSimplex_def (ι : Type*) [Fintype ι] :
    kkmSimplex ι = {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} :=
  rfl

/-- A weight vector $w : \iota \to \mathbb{R}$ belongs to `kkmSimplex` if and only if all its
coordinates are nonnegative and sum to $1$. -/
@[simp, grind =]
lemma mem_kkmSimplex_iff {ι : Type*} [Fintype ι] {w : ι → ℝ} :
    w ∈ kkmSimplex ι ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 :=
  Iff.rfl

/-- For any nonempty finite index type $\iota$, the unit probability simplex `kkmSimplex` is
nonempty. -/
lemma kkmSimplex_nonempty (ι : Type*) [Fintype ι] [Nonempty ι] :
    (kkmSimplex ι).Nonempty := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨fun i ↦ if i = i₀ then 1 else 0, fun i ↦ ?_, by simp⟩
  by_cases hi : i = i₀ <;> simp [hi]

/-- For any finite index type $\iota$, the unit probability simplex `kkmSimplex` is compact in
$\iota \to \mathbb{R}$. -/
lemma isCompact_kkmSimplex (ι : Type*) [Fintype ι] :
    IsCompact (kkmSimplex ι) := by
  have hsub : kkmSimplex ι ⊆ Set.Icc (0 : ι → ℝ) 1 := fun w hw ↦
    ⟨hw.1, fun i ↦ (Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)).trans_eq hw.2⟩
  have hclosed : IsClosed (kkmSimplex ι) := by
    have heq : kkmSimplex ι = (⋂ i : ι, {w : ι → ℝ | 0 ≤ w i}) ∩ {w : ι → ℝ | ∑ i, w i = 1} := by
      ext w
      simp [kkmSimplex]
    rw [heq]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

/-- For any finite index type $\iota$, the unit probability simplex `kkmSimplex` is convex over
$\mathbb{R}$. -/
lemma convex_kkmSimplex (ι : Type*) [Fintype ι] :
    Convex ℝ (kkmSimplex ι) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hw₁.2, hw₂.2, mul_one, hab]

/-- Closed-cover intersection on the standard simplex: let $(C_i)_{i \in \iota}$ be a family of
nonempty closed subsets of $\iota \to \mathbb{R}$ indexed by a nonempty finite type $\iota$. If for
every $w \in \Delta_\iota$ there exists $i \in \iota$ with $w_i > 0$ and $w \in C_i$, then there
exists $w \in \Delta_\iota$ such that $w \in C_i$ for every $i \in \iota$. -/
theorem exists_mem_kkmSimplex_forall_mem_of_isClosed {ι : Type*} [Fintype ι] [Nonempty ι]
    {C : ι → Set (ι → ℝ)} (hclosed : ∀ i, IsClosed (C i)) (hne : ∀ i, (C i).Nonempty)
    (hcov : ∀ w ∈ kkmSimplex ι, ∃ i, 0 < w i ∧ w ∈ C i) :
    ∃ w ∈ kkmSimplex ι, ∀ i, w ∈ C i := by
  let step : (ι → ℝ) → ι → ℝ := fun w i ↦
    (w i + Metric.infDist w (C i)) / (1 + ∑ j, Metric.infDist w (C j))
  have hden_pos : ∀ w : ι → ℝ, 0 < 1 + ∑ j, Metric.infDist w (C j) := fun w ↦ by
    have hnn : 0 ≤ ∑ j, Metric.infDist w (C j) :=
      Finset.sum_nonneg fun j _ ↦ Metric.infDist_nonneg
    linarith
  have hcont : Continuous step := continuous_pi fun i ↦
    ((continuous_apply i).add (Metric.continuous_infDist_pt (C i))).div
      (continuous_const.add (continuous_finsetSum _ fun j _ ↦ Metric.continuous_infDist_pt (C j)))
      fun w ↦ (hden_pos w).ne'
  have hmaps : Set.MapsTo step (kkmSimplex ι) (kkmSimplex ι) := fun w hw ↦ by
    refine ⟨fun i ↦ div_nonneg (add_nonneg (hw.1 i) Metric.infDist_nonneg) (hden_pos w).le, ?_⟩
    simp only [step, ← Finset.sum_div, Finset.sum_add_distrib, hw.2]
    exact div_self (hden_pos w).ne'
  obtain ⟨w, hw, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_kkmSimplex ι) (convex_kkmSimplex ι) (kkmSimplex_nonempty ι)
    hcont.continuousOn hmaps
  obtain ⟨i₀, hwi₀_pos, hwi₀_mem⟩ := hcov w hw
  have hdist_i₀ : Metric.infDist w (C i₀) = 0 :=
    ((hclosed i₀).mem_iff_infDist_zero (hne i₀)).mp hwi₀_mem
  have hstep_i₀ : w i₀ + Metric.infDist w (C i₀) = w i₀ * (1 + ∑ j, Metric.infDist w (C j)) :=
    (div_eq_iff (hden_pos w).ne').mp (congr_fun hfix.eq i₀)
  have hsum_zero : ∑ j, Metric.infDist w (C j) = 0 := by nlinarith [hden_pos w]
  have hall_zero : ∀ i, Metric.infDist w (C i) = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Metric.infDist_nonneg).mp hsum_zero i
      (Finset.mem_univ i)
  exact ⟨w, hw, fun i ↦ ((hclosed i).mem_iff_infDist_zero (hne i)).mpr (hall_zero i)⟩

/-- Given a point $w$ in the standard probability simplex and a family of vectors $v$,
the corresponding convex combination $\sum_i w_i v_i$ belongs to the convex hull of
the vectors $v_i$ for which $w_i > 0$, forming a finite nonempty set of active indices. -/
lemma exists_finset_pos_mem_convexHull_image {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (v : ι → E) {w : ι → ℝ} (hw : w ∈ kkmSimplex ι) :
    ∃ s : Finset ι, s.Nonempty ∧ (∀ i ∈ s, 0 < w i) ∧
      ∑ i, w i • v i ∈ convexHull ℝ (v '' (s : Set ι)) := by
  classical
  let s : Finset ι := Finset.univ.filter fun i ↦ 0 < w i
  have hs_sum : ∑ i ∈ s, w i = 1 := by
    rw [← hw.2, ← Finset.sum_subset (Finset.subset_univ s)]
    intro i _ hi
    exact le_antisymm (not_lt.mp (by simpa [s] using hi)) (hw.1 i)
  have hs_ne : s.Nonempty := Finset.nonempty_of_sum_ne_zero (hs_sum.trans_ne one_ne_zero)
  have hcomb : ∑ i, w i • v i = ∑ i ∈ s, w i • v i := by
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    intro i _ hi
    have hzero : w i = 0 := le_antisymm (not_lt.mp (by simpa [s] using hi)) (hw.1 i)
    simp [hzero]
  refine ⟨s, hs_ne, fun i hi ↦ (Finset.mem_filter.mp hi).2, ?_⟩
  rw [hcomb]
  exact (convex_convexHull ℝ (v '' (s : Set ι))).sum_mem (fun i _ ↦ hw.1 i) hs_sum
    fun i hi ↦ subset_convexHull ℝ (v '' (s : Set ι)) ⟨i, hi, rfl⟩

/-- Knaster–Kuratowski–Mazurkiewicz (KKM) theorem for finite indexed families: let $E$ be a real
topological vector space, let $(F(x))_{x \in X}$ be a KKM map on $X \subseteq E$, and let
$v : \iota \to E$ be a family of points in $X$ indexed by a nonempty finite type $\iota$. If each
$F(v_i)$ has closed preimage in $\mathrm{conv}(v(\iota))$, then
$\bigl(\bigcap_{i \in \iota} F(v_i)\bigr) \cap \mathrm{conv}(v(\iota))$ is nonempty. -/
theorem IsKKMMapOn.nonempty_iInter_inter_convexHull_range {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {X : Set E} {F : E → Set E} (hF : IsKKMMapOn X F)
    {ι : Type*} [Finite ι] [Nonempty ι] {v : ι → E} (hv : ∀ i, v i ∈ X)
    (hclosed : ∀ i, IsClosed (((↑) : convexHull ℝ (Set.range v) → E) ⁻¹' F (v i))) :
    ((⋂ i, F (v i)) ∩ convexHull ℝ (Set.range v)).Nonempty := by
  classical
  cases nonempty_fintype ι
  let H : Set E := convexHull ℝ (Set.range v)
  have hb_mem : ∀ w ∈ kkmSimplex ι, ∑ i, w i • v i ∈ H := fun w hw ↦ by
    obtain ⟨s, -, -, hmem⟩ := exists_finset_pos_mem_convexHull_image v hw
    exact convexHull_mono (Set.image_subset_range v (s : Set ι)) hmem
  let b : kkmSimplex ι → H := fun w ↦ ⟨∑ i, w.1 i • v i, hb_mem w.1 w.2⟩
  have hb_cont : Continuous b := (continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const).subtype_mk _
  have : CompactSpace (kkmSimplex ι) := isCompact_iff_compactSpace.mp (isCompact_kkmSimplex ι)
  let C : ι → Set (ι → ℝ) := fun i ↦ {w | ∃ hw : w ∈ kkmSimplex ι, (b ⟨w, hw⟩ : E) ∈ F (v i)}
  have hC_closed : ∀ i, IsClosed (C i) := fun i ↦ by
    have hC_eq : C i = ((↑) : kkmSimplex ι → ι → ℝ) '' (b ⁻¹' (((↑) : H → E) ⁻¹' F (v i))) := by
      ext w
      simp [C]
    rw [hC_eq]
    exact (((hclosed i).preimage hb_cont).isCompact.image continuous_subtype_val).isClosed
  have hC_ne : ∀ i, (C i).Nonempty := fun i ↦ by
    refine ⟨fun j ↦ if j = i then 1 else 0, ⟨fun j ↦ ?_, by simp⟩, ?_⟩
    · by_cases hj : j = i <;> simp [hj]
    · simpa [b, ite_smul] using hF.self_mem (hv i)
  have hcov : ∀ w ∈ kkmSimplex ι, ∃ i, 0 < w i ∧ w ∈ C i := fun w hw ↦ by
    obtain ⟨s, hs_ne, hs_pos, hmem_A⟩ := exists_finset_pos_mem_convexHull_image v hw
    have hAX : v '' (s : Set ι) ⊆ X := by rintro _ ⟨i, -, rfl⟩; exact hv i
    have hb_union := hF (v '' (s : Set ι)) hAX (s.finite_toSet.image v)
      ((Finset.coe_nonempty.mpr hs_ne).image v) hmem_A
    rcases Set.mem_iUnion₂.mp hb_union with ⟨_, ⟨i, hi_s, rfl⟩, hmem⟩
    exact ⟨i, hs_pos i hi_s, hw, hmem⟩
  obtain ⟨w, hw, hall⟩ := exists_mem_kkmSimplex_forall_mem_of_isClosed hC_closed hC_ne hcov
  exact ⟨(b ⟨w, hw⟩ : E), Set.mem_iInter.mpr fun i ↦ (hall i).choose_spec, (b ⟨w, hw⟩).2⟩

/-- Finite-subset KKM theorem with subspace-closed values: let $E$ be a real topological vector
space, $(F(x))_{x \in X}$ be a KKM map on $X \subseteq E$, and $A \subseteq X$ be a finite nonempty
subset such that each $F(x)$ ($x \in A$) has closed preimage in $\mathrm{conv}(A)$. Then
$\bigl(\bigcap_{x \in A} F(x)\bigr) \cap \mathrm{conv}(A)$ is nonempty. -/
theorem IsKKMMapOn.nonempty_biInter_inter_convexHull_of_isClosed_preimage {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {X : Set E} {F : E → Set E} (hF : IsKKMMapOn X F) {A : Set E} (hAX : A ⊆ X)
    (hAfin : A.Finite) (hAne : A.Nonempty)
    (hclosed : ∀ x ∈ A, IsClosed (((↑) : convexHull ℝ A → E) ⁻¹' F x)) :
    ((⋂ x ∈ A, F x) ∩ convexHull ℝ A).Nonempty := by
  have : Nonempty hAfin.toFinset := (hAfin.toFinset_nonempty.mpr hAne).to_subtype
  have hrange : Set.range ((↑) : hAfin.toFinset → E) = A := by
    ext x
    simp [Set.Finite.mem_toFinset]
  have hclosed' : ∀ i : hAfin.toFinset,
      IsClosed (((↑) : convexHull ℝ (Set.range ((↑) : hAfin.toFinset → E)) → E) ⁻¹' F i.1) := by
    intro i
    rw [hrange]
    exact hclosed i.1 (hAfin.mem_toFinset.mp i.2)
  obtain ⟨y, hy_inter, hy_hull⟩ := hF.nonempty_iInter_inter_convexHull_range
    (fun i : hAfin.toFinset ↦ hAX (hAfin.mem_toFinset.mp i.2)) hclosed'
  rw [hrange] at hy_hull
  refine ⟨y, Set.mem_iInter₂.mpr fun x hxA ↦ ?_, hy_hull⟩
  exact Set.mem_iInter.mp hy_inter ⟨x, hAfin.mem_toFinset.mpr hxA⟩

/-- Finite-subset KKM theorem for closed sets: let $E$ be a real topological vector space,
$(F(x))_{x \in X}$ be a KKM map on $X \subseteq E$, and $A \subseteq X$ be a finite nonempty subset
such that $F(x)$ is closed in $E$ for every $x \in A$. Then
$\bigl(\bigcap_{x \in A} F(x)\bigr) \cap \mathrm{conv}(A)$ is nonempty. -/
theorem IsKKMMapOn.nonempty_biInter_inter_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {X : Set E} {F : E → Set E}
    (hF : IsKKMMapOn X F) {A : Set E} (hAX : A ⊆ X) (hAfin : A.Finite) (hAne : A.Nonempty)
    (hclosed : ∀ x ∈ A, IsClosed (F x)) :
    ((⋂ x ∈ A, F x) ∩ convexHull ℝ A).Nonempty :=
  hF.nonempty_biInter_inter_convexHull_of_isClosed_preimage hAX hAfin hAne fun x hx ↦
    (hclosed x hx).preimage continuous_subtype_val

/-- Let $E$ be a real topological vector space, $K \subseteq E$ be convex, $X \subseteq K$, and
$(F(x))_{x \in X}$ be a KKM map on $X$ such that each $F(x)$ ($x \in X$) has closed preimage in $K$.
Then for every finite nonempty subset $A \subseteq X$, $\bigcap_{x \in A} (F(x) \cap K)$ is
nonempty. -/
theorem IsKKMMapOn.nonempty_biInter_inter_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {X K : Set E} {F : E → Set E}
    (hF : IsKKMMapOn X F) (hXK : X ⊆ K) (hK_conv : Convex ℝ K)
    (hclosed : ∀ x ∈ X, IsClosed (((↑) : K → E) ⁻¹' F x)) {A : Set E} (hAX : A ⊆ X)
    (hAfin : A.Finite) (hAne : A.Nonempty) :
    (⋂ x ∈ A, (F x ∩ K)).Nonempty := by
  have hsub : convexHull ℝ A ⊆ K := convexHull_min (hAX.trans hXK) hK_conv
  have hclosed_hull : ∀ x ∈ A, IsClosed (((↑) : convexHull ℝ A → E) ⁻¹' F x) := fun x hxA ↦ by
    have hpre : ((↑) : convexHull ℝ A → E) ⁻¹' F x =
        Set.inclusion hsub ⁻¹' (((↑) : K → E) ⁻¹' F x) := rfl
    rw [hpre]
    exact (hclosed x (hAX hxA)).preimage (continuous_inclusion hsub)
  obtain ⟨y, hyF, hy_hull⟩ :=
    hF.nonempty_biInter_inter_convexHull_of_isClosed_preimage hAX hAfin hAne hclosed_hull
  exact ⟨y, Set.mem_iInter₂.mpr fun x hxA ↦ ⟨Set.mem_iInter₂.mp hyF x hxA, hsub hy_hull⟩⟩

/-- Global compact KKM intersection theorem: let $K$ be a nonempty, compact, and convex subset of a
real topological vector space $E$, let $X \subseteq K$, and let $(F(x))_{x \in X}$ be a KKM map on
$X$ such that each $F(x)$ ($x \in X$) has closed preimage in $K$. Then there exists $y \in K$ such
that $y \in F(x)$ for every $x \in X$. -/
theorem IsKKMMapOn.exists_mem_forall_mem_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {X K : Set E} {F : E → Set E}
    (hF : IsKKMMapOn X F) (hXK : X ⊆ K) (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hclosed : ∀ x ∈ X, IsClosed (((↑) : K → E) ⁻¹' F x)) :
    ∃ y ∈ K, ∀ x ∈ X, y ∈ F x :=
  exists_mem_forall_mem_of_isCompact_of_fip hK_ne hK_comp hclosed fun _ hAX hAfin hAne ↦
    hF.nonempty_biInter_inter_of_convex hXK hK_conv hclosed hAX hAfin hAne

/-- One-dimensional KKM intersection theorem on $[a, b] \subseteq \mathbb{R}$: for any $a \le b$ and
KKM map $F$ on $[a, b]$ with closed values, there exists $y \in [a, b]$ belonging to $F(x)$ for all
$x \in [a, b]$. -/
theorem IsKKMMapOn.exists_mem_Icc_forall_mem {a b : ℝ} (hab : a ≤ b) {F : ℝ → Set ℝ}
    (hF : IsKKMMapOn (Set.Icc a b) F) (hclosed : ∀ x ∈ Set.Icc a b, IsClosed (F x)) :
    ∃ y ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, y ∈ F x :=
  hF.exists_mem_forall_mem_of_isCompact Set.Subset.rfl (Set.nonempty_Icc.mpr hab) isCompact_Icc
    (convex_Icc a b) fun x hx ↦ (hclosed x hx).preimage continuous_subtype_val

end KKMIntersectionTheorem

section KyFanMinimaxInequality

variable {E : Type*}

/-- Given a subset $K \subseteq E$ and a bifunction $\varphi : E \to E \to \mathbb{R}$, the Ky Fan
sublevel set on $K$ at $x \in E$ is $L_{K, \varphi}(x) := \{y \in K \mid \varphi(x, y) \le 0\}$. -/
def kyFanLevelSet (K : Set E) (φ : E → E → ℝ) (x : E) : Set E :=
  {y : E | y ∈ K ∧ φ x y ≤ 0}

/-- Definitional unfolding of `kyFanLevelSet`. -/
lemma kyFanLevelSet_def (K : Set E) (φ : E → E → ℝ) (x : E) :
    kyFanLevelSet K φ x = {y : E | y ∈ K ∧ φ x y ≤ 0} :=
  rfl

/-- A point $y \in E$ belongs to `kyFanLevelSet` on $K$ at $x$ if and only if $y \in K$ and
$\varphi(x, y) \le 0$. -/
@[simp, grind =]
lemma mem_kyFanLevelSet_iff {K : Set E} {φ : E → E → ℝ} {x y : E} :
    y ∈ kyFanLevelSet K φ x ↔ y ∈ K ∧ φ x y ≤ 0 :=
  Iff.rfl

/-- Every Ky Fan sublevel set `kyFanLevelSet` on $K$ is contained in $K$. -/
lemma kyFanLevelSet_subset (K : Set E) (φ : E → E → ℝ) (x : E) :
    kyFanLevelSet K φ x ⊆ K :=
  fun _ hy ↦ hy.1

/-- Intersecting `kyFanLevelSet` on $K$ with $K$ leaves it unchanged. -/
@[simp]
lemma kyFanLevelSet_inter_self (K : Set E) (φ : E → E → ℝ) (x : E) :
    kyFanLevelSet K φ x ∩ K = kyFanLevelSet K φ x :=
  Set.inter_eq_self_of_subset_left (kyFanLevelSet_subset K φ x)

/-- If $y \mapsto \varphi(x, y)$ is lower semicontinuous on $K \subseteq E$, then the Ky Fan
sublevel set `kyFanLevelSet` at $x$ has closed preimage in the subspace $K$. -/
lemma isClosed_preimage_kyFanLevelSet_of_lowerSemicontinuousOn [TopologicalSpace E] {K : Set E}
    {φ : E → E → ℝ} {x : E} (h : LowerSemicontinuousOn (φ x) K) :
    IsClosed (((↑) : K → E) ⁻¹' kyFanLevelSet K φ x) := by
  have heq : ((↑) : K → E) ⁻¹' kyFanLevelSet K φ x = (K.domRestrict (φ x)) ⁻¹' Set.Iic 0 := by
    ext y
    exact ⟨fun hy ↦ hy.2, fun hy ↦ ⟨y.2, hy⟩⟩
  rw [heq]
  exact (lowerSemicontinuous_restrict_iff.mpr h).isClosed_preimage 0

/-- Given a subset $K \subseteq E$ and a bifunction $\varphi : E \to E \to \mathbb{R}$, the Ky Fan
strict positive section at $y \in E$ is
$P_{K, \varphi}(y) := \{x \in K \mid \varphi(x, y) > 0\}$. -/
def kyFanPosSet (K : Set E) (φ : E → E → ℝ) (y : E) : Set E :=
  {x : E | x ∈ K ∧ 0 < φ x y}

/-- Definitional unfolding of `kyFanPosSet`. -/
lemma kyFanPosSet_def (K : Set E) (φ : E → E → ℝ) (y : E) :
    kyFanPosSet K φ y = {x : E | x ∈ K ∧ 0 < φ x y} :=
  rfl

/-- A point $x \in E$ belongs to `kyFanPosSet` on $K$ at $y$ if and only if $x \in K$ and
$\varphi(x, y) > 0$. -/
@[simp, grind =]
lemma mem_kyFanPosSet_iff {K : Set E} {φ : E → E → ℝ} {y x : E} :
    x ∈ kyFanPosSet K φ y ↔ x ∈ K ∧ 0 < φ x y :=
  Iff.rfl

/-- Every Ky Fan strict positive section `kyFanPosSet` on $K$ is contained in $K$. -/
lemma kyFanPosSet_subset (K : Set E) (φ : E → E → ℝ) (y : E) :
    kyFanPosSet K φ y ⊆ K :=
  fun _ hx ↦ hx.1

/-- If $x \mapsto \varphi(x, y)$ is concave on $K \subseteq E$, then the strict positive section
`kyFanPosSet` at $y$ is convex. -/
lemma convex_kyFanPosSet_of_concaveOn [AddCommMonoid E] [Module ℝ E] {K : Set E} {φ : E → E → ℝ}
    {y : E} (h : ConcaveOn ℝ K (fun x ↦ φ x y)) :
    Convex ℝ (kyFanPosSet K φ y) :=
  h.convex_gt 0

/-- For $x, y \in K$, $y$ does not belong to `kyFanLevelSet` at $x$ if and only if $x$ belongs to
`kyFanPosSet` at $y$. -/
lemma notMem_kyFanLevelSet_iff_mem_kyFanPosSet {K : Set E} {φ : E → E → ℝ} {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) :
    y ∉ kyFanLevelSet K φ x ↔ x ∈ kyFanPosSet K φ y := by
  simp [hx, hy, not_le]

/-- Let $K \subseteq E$ and $\varphi : E \to E \to \mathbb{R}$ be a bifunction. A point
$y^* \in E$ is a Ky Fan equilibrium point of $\varphi$ on $K$ if $y^* \in K$ and
$\varphi(x, y^*) \le 0$ for all $x \in K$. -/
def IsKyFanEquilibriumPtOn (K : Set E) (φ : E → E → ℝ) (yStar : E) : Prop :=
  yStar ∈ K ∧ ∀ x ∈ K, φ x yStar ≤ 0

/-- Definitional unfolding of `IsKyFanEquilibriumPtOn`. -/
lemma isKyFanEquilibriumPtOn_def (K : Set E) (φ : E → E → ℝ) (yStar : E) :
    IsKyFanEquilibriumPtOn K φ yStar ↔ yStar ∈ K ∧ ∀ x ∈ K, φ x yStar ≤ 0 :=
  Iff.rfl

/-- A point $y^*$ satisfies `IsKyFanEquilibriumPtOn` for $\varphi$ on $K$ if and only if
$y^* \in K$ and $\varphi(x, y^*) \le 0$ for all $x \in K$. -/
@[grind =]
lemma isKyFanEquilibriumPtOn_iff {K : Set E} {φ : E → E → ℝ} {yStar : E} :
    IsKyFanEquilibriumPtOn K φ yStar ↔ yStar ∈ K ∧ ∀ x ∈ K, φ x yStar ≤ 0 :=
  Iff.rfl

/-- Any Ky Fan equilibrium point $y^*$ of $\varphi$ on $K$ belongs to $K$. -/
lemma IsKyFanEquilibriumPtOn.mem {K : Set E} {φ : E → E → ℝ} {yStar : E}
    (h : IsKyFanEquilibriumPtOn K φ yStar) : yStar ∈ K :=
  h.1

/-- If $y^*$ is a Ky Fan equilibrium point of $\varphi$ on $K$, then $\varphi(x, y^*) \le 0$ for
every $x \in K$. -/
lemma IsKyFanEquilibriumPtOn.le_zero {K : Set E} {φ : E → E → ℝ} {yStar : E}
    (h : IsKyFanEquilibriumPtOn K φ yStar) {x : E} (hx : x ∈ K) : φ x yStar ≤ 0 :=
  h.2 x hx

/-- When $K$ is nonempty, $y^*$ is a Ky Fan equilibrium point of $\varphi$ on $K$ if and only if
$y^*$ belongs to the intersection of `kyFanLevelSet` over all $x \in K$. -/
lemma isKyFanEquilibriumPtOn_iff_mem_biInter_kyFanLevelSet {K : Set E} {φ : E → E → ℝ}
    (hK_ne : K.Nonempty) {yStar : E} :
    IsKyFanEquilibriumPtOn K φ yStar ↔ yStar ∈ ⋂ x ∈ K, kyFanLevelSet K φ x := by
  rw [isKyFanEquilibriumPtOn_iff, Set.mem_iInter₂]
  constructor
  · rintro ⟨hyK, hle⟩ x hx
    exact ⟨hyK, hle x hx⟩
  · intro h
    rcases hK_ne with ⟨x₀, hx₀⟩
    exact ⟨(h x₀ hx₀).1, fun x hx ↦ (h x hx).2⟩

/-- On $[0, 1] \subseteq \mathbb{R}$, the bifunction $\varphi(x, y) = y - x$ has $0$ as a Ky Fan
equilibrium point. -/
lemma exists_isKyFanEquilibriumPtOn_Icc_sub :
    ∃ yStar : ℝ, IsKyFanEquilibriumPtOn (Set.Icc 0 1) (fun x y ↦ y - x) yStar :=
  ⟨0, ⟨Set.left_mem_Icc.mpr zero_le_one, fun _ hx ↦ by linarith [hx.1]⟩⟩

/-- On $[0, 1] \subseteq \mathbb{R}$, the constant positive bifunction $\varphi(x, y) = 1$ fails
`IsKyFanEquilibriumPtOn` at $0$. -/
lemma exists_not_isKyFanEquilibriumPtOn_Icc_const_one :
    ∃ yStar : ℝ, ¬ IsKyFanEquilibriumPtOn (Set.Icc 0 1) (fun _ _ ↦ 1) yStar :=
  ⟨0, fun h ↦ by linarith [h.le_zero (Set.left_mem_Icc.mpr zero_le_one)]⟩

/-- Ky Fan's level-set KKM property: let $K \subseteq E$ be a convex subset of a real module $E$,
and let $\varphi : E \to E \to \mathbb{R}$ be a bifunction such that $\varphi(y, y) \le 0$ for all
$y \in K$ and the strict positive section $\{x \in K \mid \varphi(x, y) > 0\}$ is convex for all
$y \in K$. Then the sublevel family $x \mapsto \{y \in K \mid \varphi(x, y) \le 0\}$ is a KKM map
on $K$. -/
theorem isKKMMapOn_kyFanLevelSet [AddCommMonoid E] [Module ℝ E] {K : Set E} {φ : E → E → ℝ}
    (hK_conv : Convex ℝ K) (hdiag : ∀ y ∈ K, φ y y ≤ 0)
    (hpos_conv : ∀ y ∈ K, Convex ℝ (kyFanPosSet K φ y)) :
    IsKKMMapOn K (kyFanLevelSet K φ) := by
  intro A hAK _ _ y hy
  have hyK : y ∈ K := convexHull_min hAK hK_conv hy
  by_contra hy_notMem
  have hA_pos : A ⊆ kyFanPosSet K φ y := fun x hxA ↦
    (notMem_kyFanLevelSet_iff_mem_kyFanPosSet (hAK hxA) hyK).mp
      fun hyFx ↦ hy_notMem (Set.mem_biUnion hxA hyFx)
  have hy_pos : y ∈ kyFanPosSet K φ y :=
    convexHull_min hA_pos (hpos_conv y hyK) hy
  exact not_lt_of_ge (hdiag y hyK) hy_pos.2

/-- Ky Fan's minimax equilibrium inequality: let $K$ be a nonempty, compact, and convex subset of a
real topological vector space $E$, and let $\varphi : E \to E \to \mathbb{R}$ be a bifunction such
that $\varphi(y, y) \le 0$ for all $y \in K$, the strict positive section
$\{x \in K \mid \varphi(x, y) > 0\}$ is convex for all $y \in K$, and the sublevel set
$\{y \in K \mid \varphi(x, y) \le 0\}$ has closed preimage in $K$ for all $x \in K$. Then there
exists a Ky Fan equilibrium point $y^* \in K$ satisfying $\varphi(x, y^*) \le 0$ for all
$x \in K$. -/
theorem exists_isKyFanEquilibriumPtOn [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E} {φ : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hdiag : ∀ y ∈ K, φ y y ≤ 0) (hpos_conv : ∀ y ∈ K, Convex ℝ (kyFanPosSet K φ y))
    (hclosed : ∀ x ∈ K, IsClosed (((↑) : K → E) ⁻¹' kyFanLevelSet K φ x)) :
    ∃ yStar : E, IsKyFanEquilibriumPtOn K φ yStar := by
  have hKKM : IsKKMMapOn K (kyFanLevelSet K φ) :=
    isKKMMapOn_kyFanLevelSet hK_conv hdiag hpos_conv
  obtain ⟨yStar, hyK, hyF⟩ :=
    hKKM.exists_mem_forall_mem_of_isCompact Set.Subset.rfl hK_ne hK_comp hK_conv hclosed
  exact ⟨yStar, hyK, fun x hx ↦ (hyF x hx).2⟩

/-- Distinguished Ky Fan equilibrium point of $\varphi$ on a subset $K$ of a space $E$ with $0$,
returning a Ky Fan equilibrium point when one exists and $0$ otherwise. -/
noncomputable def kyFanEquilibriumPtOn [Zero E] (K : Set E) (φ : E → E → ℝ) : E := by
  classical
  exact if h : ∃ yStar, IsKyFanEquilibriumPtOn K φ yStar then Classical.choose h else 0

/-- Definitional unfolding of `kyFanEquilibriumPtOn`. -/
lemma kyFanEquilibriumPtOn_def [Zero E] (K : Set E) (φ : E → E → ℝ) :
    kyFanEquilibriumPtOn K φ = by
      classical
      exact if h : ∃ yStar, IsKyFanEquilibriumPtOn K φ yStar then Classical.choose h else 0 :=
  rfl

/-- `kyFanEquilibriumPtOn` satisfies `IsKyFanEquilibriumPtOn` if and only if an equilibrium point
exists on $K$. -/
lemma isKyFanEquilibriumPtOn_kyFanEquilibriumPtOn_iff [Zero E] {K : Set E} {φ : E → E → ℝ} :
    IsKyFanEquilibriumPtOn K φ (kyFanEquilibriumPtOn K φ) ↔
      ∃ yStar, IsKyFanEquilibriumPtOn K φ yStar := by
  classical
  refine ⟨fun h ↦ ⟨kyFanEquilibriumPtOn K φ, h⟩, fun h ↦ ?_⟩
  simp only [kyFanEquilibriumPtOn, h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- When no Ky Fan equilibrium point exists on $K$, `kyFanEquilibriumPtOn` returns $0$. -/
lemma kyFanEquilibriumPtOn_of_not_exists [Zero E] {K : Set E} {φ : E → E → ℝ}
    (h : ¬ ∃ yStar, IsKyFanEquilibriumPtOn K φ yStar) :
    kyFanEquilibriumPtOn K φ = 0 := by
  classical
  rw [kyFanEquilibriumPtOn_def, dite_eq_right_of_eq_false (eq_false h)]

/-- On the empty set, `kyFanEquilibriumPtOn` returns $0$. -/
@[simp]
lemma kyFanEquilibriumPtOn_empty [Zero E] (φ : E → E → ℝ) :
    kyFanEquilibriumPtOn (∅ : Set E) φ = 0 := by
  classical
  simp [kyFanEquilibriumPtOn, isKyFanEquilibriumPtOn_iff]

/-- For any nonempty compact convex subset $K$ of a real topological vector space $E$ and
bifunction $\varphi$ satisfying Ky Fan's diagonal, quasiconcavity, and closed-sublevel hypotheses,
`kyFanEquilibriumPtOn` satisfies `IsKyFanEquilibriumPtOn` on $K$. -/
lemma isKyFanEquilibriumPtOn_kyFanEquilibriumPtOn [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E} {φ : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hdiag : ∀ y ∈ K, φ y y ≤ 0) (hpos_conv : ∀ y ∈ K, Convex ℝ (kyFanPosSet K φ y))
    (hclosed : ∀ x ∈ K, IsClosed (((↑) : K → E) ⁻¹' kyFanLevelSet K φ x)) :
    IsKyFanEquilibriumPtOn K φ (kyFanEquilibriumPtOn K φ) :=
  isKyFanEquilibriumPtOn_kyFanEquilibriumPtOn_iff.mpr
    (exists_isKyFanEquilibriumPtOn hK_ne hK_comp hK_conv hdiag hpos_conv hclosed)

/-- Under Ky Fan's hypotheses on a nonempty compact convex set $K \subseteq E$,
`kyFanEquilibriumPtOn` belongs to $K$. -/
lemma kyFanEquilibriumPtOn_mem [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E} {φ : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hdiag : ∀ y ∈ K, φ y y ≤ 0) (hpos_conv : ∀ y ∈ K, Convex ℝ (kyFanPosSet K φ y))
    (hclosed : ∀ x ∈ K, IsClosed (((↑) : K → E) ⁻¹' kyFanLevelSet K φ x)) :
    kyFanEquilibriumPtOn K φ ∈ K :=
  (isKyFanEquilibriumPtOn_kyFanEquilibriumPtOn hK_ne hK_comp hK_conv hdiag hpos_conv hclosed).mem

/-- Under Ky Fan's hypotheses on a nonempty compact convex set $K \subseteq E$,
$\varphi(x, \mathrm{kyFanEquilibriumPtOn}(K, \varphi)) \le 0$ for every $x \in K$. -/
lemma kyFanEquilibriumPtOn_le_zero [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E} {φ : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hdiag : ∀ y ∈ K, φ y y ≤ 0) (hpos_conv : ∀ y ∈ K, Convex ℝ (kyFanPosSet K φ y))
    (hclosed : ∀ x ∈ K, IsClosed (((↑) : K → E) ⁻¹' kyFanLevelSet K φ x)) {x : E} (hx : x ∈ K) :
    φ x (kyFanEquilibriumPtOn K φ) ≤ 0 :=
  (isKyFanEquilibriumPtOn_kyFanEquilibriumPtOn hK_ne hK_comp hK_conv hdiag hpos_conv
    hclosed).le_zero hx

/-- Analytic Ky Fan minimax equilibrium theorem: let $K$ be a nonempty, compact, and convex subset
of a real topological vector space $E$, and let $\varphi : E \to E \to \mathbb{R}$ satisfy
$\varphi(y, y) \le 0$ for all $y \in K$, concavity of $x \mapsto \varphi(x, y)$ on $K$ for all
$y \in K$, and lower semicontinuity of $y \mapsto \varphi(x, y)$ on $K$ for all $x \in K$. Then
there exists $y^* \in K$ with $\varphi(x, y^*) \le 0$ for all $x \in K$. -/
theorem exists_isKyFanEquilibriumPtOn_of_concaveOn [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E} {φ : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hdiag : ∀ y ∈ K, φ y y ≤ 0) (hconc : ∀ y ∈ K, ConcaveOn ℝ K (fun x ↦ φ x y))
    (hlsc : ∀ x ∈ K, LowerSemicontinuousOn (φ x) K) :
    ∃ yStar : E, IsKyFanEquilibriumPtOn K φ yStar :=
  exists_isKyFanEquilibriumPtOn hK_ne hK_comp hK_conv hdiag
    (fun y hy ↦ convex_kyFanPosSet_of_concaveOn (hconc y hy))
    fun x hx ↦ isClosed_preimage_kyFanLevelSet_of_lowerSemicontinuousOn (hlsc x hx)

/-- Scalar Ky Fan minimax inequality: let $K$ be a nonempty, compact, and convex subset of a real
topological vector space $E$, $c \in \mathbb{R}$, and $f : E \to E \to \mathbb{R}$ satisfy
$f(y, y) \le c$ for all $y \in K$, concavity of $x \mapsto f(x, y)$ on $K$ for all $y \in K$, and
lower semicontinuity of $y \mapsto f(x, y)$ on $K$ for all $x \in K$. Then there exists
$y^* \in K$ such that $f(x, y^*) \le c$ for all $x \in K$. -/
theorem exists_mem_forall_le_of_concaveOn [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E} {f : E → E → ℝ} {c : ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hdiag : ∀ y ∈ K, f y y ≤ c) (hconc : ∀ y ∈ K, ConcaveOn ℝ K (fun x ↦ f x y))
    (hlsc : ∀ x ∈ K, LowerSemicontinuousOn (f x) K) :
    ∃ yStar ∈ K, ∀ x ∈ K, f x yStar ≤ c := by
  let φ : E → E → ℝ := fun x y ↦ f x y - c
  have hpos : ∀ y ∈ K, Convex ℝ (kyFanPosSet K φ y) := fun y hy ↦ by
    have heq : kyFanPosSet K φ y = {x ∈ K | c < f x y} := by
      ext x
      simp [kyFanPosSet, φ, sub_pos]
    rw [heq]
    exact (hconc y hy).convex_gt c
  have hclosed : ∀ x ∈ K, IsClosed (((↑) : K → E) ⁻¹' kyFanLevelSet K φ x) := fun x hx ↦ by
    have heq : ((↑) : K → E) ⁻¹' kyFanLevelSet K φ x = (K.domRestrict (f x)) ⁻¹' Set.Iic c := by
      ext y
      simp [kyFanLevelSet, φ]
    rw [heq]
    exact (lowerSemicontinuous_restrict_iff.mpr (hlsc x hx)).isClosed_preimage c
  obtain ⟨yStar, hyK, hle⟩ := exists_isKyFanEquilibriumPtOn hK_ne hK_comp hK_conv
    (fun y hy ↦ sub_nonpos.mpr (hdiag y hy)) hpos hclosed
  exact ⟨yStar, hyK, fun x hx ↦ sub_nonpos.mp (hle x hx)⟩

/-- One-dimensional Ky Fan minimax equilibrium theorem on $[a, b] \subseteq \mathbb{R}$: for any
$a \le b$ and bifunction $\varphi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ such that
$\varphi(y, y) \le 0$ for all $y \in [a, b]$, the strict positive section
$P_{[a, b], \varphi}(y)$ is convex for every $y \in [a, b]$, and the sublevel set
$L_{[a, b], \varphi}(x)$ is closed for every $x \in [a, b]$, there exists a Ky Fan equilibrium
point $y^* \in [a, b]$. -/
theorem exists_isKyFanEquilibriumPtOn_Icc {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ → ℝ}
    (hdiag : ∀ y ∈ Set.Icc a b, φ y y ≤ 0)
    (hpos_conv : ∀ y ∈ Set.Icc a b, Convex ℝ (kyFanPosSet (Set.Icc a b) φ y))
    (hclosed : ∀ x ∈ Set.Icc a b, IsClosed (kyFanLevelSet (Set.Icc a b) φ x)) :
    ∃ yStar : ℝ, IsKyFanEquilibriumPtOn (Set.Icc a b) φ yStar :=
  exists_isKyFanEquilibriumPtOn (Set.nonempty_Icc.mpr hab) isCompact_Icc (convex_Icc a b) hdiag
    hpos_conv fun x hx ↦ (hclosed x hx).preimage continuous_subtype_val

end KyFanMinimaxInequality
