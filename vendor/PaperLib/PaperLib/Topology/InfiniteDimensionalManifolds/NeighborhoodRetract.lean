module

public import PaperLib.Topology.Covering.FiberProduct
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric

/-!
# Bounded-Lipschitz Normed Embeddings, Metrizable ANRs, and Hanner's Theorem

Theory (under standard Lean axioms) of bounded-Lipschitz free normed spaces, closed normed
embeddings
of metrizable
spaces, metrizable absolute neighborhood retracts ($\mathrm{ANR}(\mathfrak{M})$) and extensors
($\mathrm{ANE}(\mathfrak{M})$), Borsuk's closed gluing and finite simplicial realizations, Hanner's
local-ANR theorem, covering/pullback/finite-free quotient transfers, and witnesses.

## Main declarations

- `TopologicalSpace.BoundedLipschitzFree`, `TopologicalSpace.boundedLipschitzEmbedding`,
  `TopologicalSpace.dist_boundedLipschitzEmbedding`,
  `TopologicalSpace.isClosedEmbedding_boundedLipschitzEmbedding`,
  `TopologicalSpace.exists_isClosedEmbedding_normedSpace`
- `TopologicalSpace.IsAbsoluteNeighborhoodExtensorForMetrizable`,
  `TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable`,
  `TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable.exists_extension`,
  `TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_iff_exists_normedSpace_retract`
- `TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_of_isClosed_union`,
  `AbstractSimplicialComplex.isAbsoluteNeighborhoodRetractForMetrizable_realization`,
  `AbstractSimplicialComplex.isAbsoluteRetractForMetrizable_realization`
- `TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_iff_forall_exists_isOpen`,
  `IsCoveringMap.isAbsoluteNeighborhoodRetractForMetrizable_pullback`,
  `TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_orbitRelQuotient_iff_of_free`,
  `TopologicalSpace.not_isAbsoluteNeighborhoodRetractForMetrizable_harmonicCompactum`
-/

@[expose] public section

open Filter Function Metric Set Topology

universe u v w

namespace TopologicalSpace

/-! ### 1. Bounded-Lipschitz Free Normed Space and Closed Normed-Space Embedding -/

/-- Bounded-Lipschitz free real vector space on $Y$, wrapping $Y \to_0 \mathbb{R}$. -/
structure BoundedLipschitzFree (Y : Type u) where
  /-- Construct an element of `BoundedLipschitzFree Y` from a finitely supported function. -/
  ofFinsupp ::
  /-- Underlying finitely supported formal linear combination on $Y$. -/
  toFinsupp : Y →₀ ℝ

namespace BoundedLipschitzFree

section Algebraic

variable {Y : Type u}

@[ext] theorem ext {μ ν : BoundedLipschitzFree Y} (h : μ.toFinsupp = ν.toFinsupp) : μ = ν := by
  cases μ; cases ν; congr

/-- Bijection between `BoundedLipschitzFree Y` and `Y →₀ ℝ`. -/
def toFinsuppEquiv : BoundedLipschitzFree Y ≃ (Y →₀ ℝ) :=
  ⟨toFinsupp, ofFinsupp, fun μ ↦ by cases μ; rfl, fun _ ↦ rfl⟩

@[simp] lemma toFinsupp_ofFinsupp (μ : Y →₀ ℝ) : (ofFinsupp μ).toFinsupp = μ := rfl

noncomputable instance : AddCommGroup (BoundedLipschitzFree Y) :=
  fast_instance% toFinsuppEquiv.addCommGroup
noncomputable instance : Module ℝ (BoundedLipschitzFree Y) :=
  fast_instance% toFinsuppEquiv.addEquiv.module ℝ

@[simp, grind =] lemma toFinsupp_zero : (0 : BoundedLipschitzFree Y).toFinsupp = 0 := rfl
@[simp, grind =] lemma toFinsupp_add (μ ν : BoundedLipschitzFree Y) :
    (μ + ν).toFinsupp = μ.toFinsupp + ν.toFinsupp := rfl
@[simp, grind =] lemma toFinsupp_neg (μ : BoundedLipschitzFree Y) :
    (-μ).toFinsupp = -μ.toFinsupp := rfl
@[simp, grind =] lemma toFinsupp_sub (μ ν : BoundedLipschitzFree Y) :
    (μ - ν).toFinsupp = μ.toFinsupp - ν.toFinsupp := rfl
@[simp, grind =] lemma toFinsupp_smul (c : ℝ) (μ : BoundedLipschitzFree Y) :
    (c • μ).toFinsupp = c • μ.toFinsupp := rfl

/-- Pairing of $\mu \in \mathrm{BLF}(Y)$ with $f : Y \to \mathbb{R}$. -/
noncomputable def pair (μ : BoundedLipschitzFree Y) (f : Y → ℝ) : ℝ :=
  μ.toFinsupp.sum fun y c ↦ c * f y

lemma pair_def (μ : BoundedLipschitzFree Y) (f : Y → ℝ) :
    μ.pair f = μ.toFinsupp.sum (fun y c ↦ c * f y) := rfl
@[simp, grind =] lemma pair_zero (f : Y → ℝ) : (0 : BoundedLipschitzFree Y).pair f = 0 := by
  simp [pair_def]
@[simp, grind =] lemma pair_add (μ ν : BoundedLipschitzFree Y) (f : Y → ℝ) :
    (μ + ν).pair f = μ.pair f + ν.pair f :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
@[simp, grind =] lemma pair_neg (μ : BoundedLipschitzFree Y) (f : Y → ℝ) :
    (-μ).pair f = -μ.pair f := by
  rw [pair_def, pair_def, toFinsupp_neg, Finsupp.sum_neg_index (fun _ ↦ zero_mul _)]
  simp [Finsupp.sum, neg_mul, Finset.sum_neg_distrib]
@[simp, grind =] lemma pair_sub (μ ν : BoundedLipschitzFree Y) (f : Y → ℝ) :
    (μ - ν).pair f = μ.pair f - ν.pair f := by
  rw [sub_eq_add_neg, pair_add, pair_neg, ← sub_eq_add_neg]
@[simp, grind =] lemma pair_smul (c : ℝ) (μ : BoundedLipschitzFree Y) (f : Y → ℝ) :
    (c • μ).pair f = c * μ.pair f := by
  rw [pair_def, pair_def, toFinsupp_smul, Finsupp.sum_smul_index (fun _ ↦ zero_mul _)]
  simp [Finsupp.sum, mul_assoc, Finset.mul_sum]
@[simp, grind =] lemma pair_single (x : Y) (c : ℝ) (f : Y → ℝ) :
    (ofFinsupp (Finsupp.single x c)).pair f = c * f x := by simp [pair_def]

end Algebraic

section Metric

variable {Y : Type u} [MetricSpace Y]

/-- Set of absolute bounded-Lipschitz pairings defining the norm of $\mu$. -/
def normSet (μ : BoundedLipschitzFree Y) : Set ℝ :=
  {0} ∪ {r : ℝ | ∃ f : Y → ℝ, LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧ r = |μ.pair f|}

lemma normSet_def (μ : BoundedLipschitzFree Y) :
    μ.normSet =
      {0} ∪ {r : ℝ | ∃ f : Y → ℝ, LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧ r = |μ.pair f|} := rfl

private lemma bddAbove_normSet (μ : BoundedLipschitzFree Y) : BddAbove μ.normSet := by
  refine ⟨∑ y ∈ μ.toFinsupp.support, |μ.toFinsupp y|, ?_⟩
  rintro r (hr | ⟨f, -, hb, rfl⟩)
  · exact mem_singleton_iff.mp hr ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · rw [pair_def, Finsupp.sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun y _ ↦ by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _)).trans_eq (mul_one _)

/-- Bounded-Lipschitz norm on `BoundedLipschitzFree Y`. -/
noncomputable def blNorm (μ : BoundedLipschitzFree Y) : ℝ := sSup μ.normSet

lemma abs_pair_le_blNorm (μ : BoundedLipschitzFree Y) {f : Y → ℝ}
    (hl : LipschitzWith 1 f) (hb : ∀ y, |f y| ≤ 1) : |μ.pair f| ≤ μ.blNorm :=
  le_csSup μ.bddAbove_normSet (mem_union_right _ ⟨f, hl, hb, rfl⟩)

lemma blNorm_nonneg (μ : BoundedLipschitzFree Y) : 0 ≤ μ.blNorm :=
  le_csSup μ.bddAbove_normSet (mem_union_left _ (mem_singleton 0))

lemma blNorm_le_iff {μ : BoundedLipschitzFree Y} {C : ℝ} (hC : 0 ≤ C) :
    μ.blNorm ≤ C ↔ ∀ f : Y → ℝ, LipschitzWith 1 f → (∀ y, |f y| ≤ 1) → |μ.pair f| ≤ C := by
  refine ⟨fun h f hl hb ↦ (μ.abs_pair_le_blNorm hl hb).trans h, fun h ↦
    csSup_le ⟨0, mem_union_left _ (mem_singleton 0)⟩ ?_⟩
  rintro r (hr | ⟨f, hl, hb, rfl⟩); · exact mem_singleton_iff.mp hr ▸ hC
  exact h f hl hb

private lemma lipschitzWith_finset_inf_dist {S : Finset Y} (hS : S.Nonempty) :
    LipschitzWith 1 (fun z : Y ↦ S.inf' hS (dist z)) := by
  induction S using Finset.cons_induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | cons a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using LipschitzWith.dist_left a
    · rw [show (fun z : Y ↦ (Finset.cons a s ha).inf' hS (dist z)) =
        fun z : Y ↦ min (dist z a) (s.inf' hs (dist z)) from funext fun _ ↦ Finset.inf'_cons hs _]
      simpa using (LipschitzWith.dist_left a).min (ih hs)

/-- Separation of points for the bounded-Lipschitz norm on `BoundedLipschitzFree Y`. -/
theorem eq_zero_of_blNorm_eq_zero {μ : BoundedLipschitzFree Y} (h : μ.blNorm = 0) : μ = 0 := by
  classical
  ext y₀; simp only [toFinsupp_zero, Finsupp.coe_zero, Pi.zero_apply]; by_contra hy₀
  let T : Finset Y := μ.toFinsupp.support.erase y₀
  obtain ⟨r, hr0, hr1, hrT⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ z ∈ T, r ≤ dist y₀ z := by
    rcases T.eq_empty_or_nonempty with hT | hT
    · exact ⟨1, one_pos, le_rfl, fun _ hz ↦ False.elim (by simp [hT] at hz)⟩
    · have hd₀ : 0 < T.inf' hT (dist y₀) := (Finset.lt_inf'_iff _).mpr fun z hz ↦
        dist_pos.mpr (Finset.ne_of_mem_erase hz).symm
      exact ⟨min 1 (T.inf' hT (dist y₀)), lt_min one_pos hd₀, min_le_left _ _, fun z hz ↦
        (min_le_right _ _).trans (Finset.inf'_le (dist y₀) hz)⟩
  let f : Y → ℝ := fun z ↦ max 0 (r - dist y₀ z)
  have hf_lip : LipschitzWith 1 f := by
    have h1 : LipschitzWith 1 (fun z : Y ↦ r - dist y₀ z) := by
      simpa using (LipschitzWith.const r).sub (LipschitzWith.dist_right y₀)
    simpa [f] using (LipschitzWith.const (0 : ℝ)).max h1
  have hf_bdd : ∀ z : Y, |f z| ≤ 1 := fun z ↦ by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [@dist_nonneg _ _ y₀ z, hr1])
  have hpair : μ.pair f = μ.toFinsupp y₀ * r := by
    rw [pair_def, Finsupp.sum, ← Finset.insert_erase (Finsupp.mem_support_iff.mpr hy₀),
      Finset.sum_insert (Finset.notMem_erase _ _), Finset.sum_eq_zero fun x hx ↦ by
        rw [show f x = 0 from max_eq_left (sub_nonpos.mpr (hrT x hx)), mul_zero],
      add_zero, show f y₀ = r by simp [f, max_eq_right hr0.le]]
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp (hpair ▸ h ▸ μ.abs_pair_le_blNorm hf_lip hf_bdd))).elim
    hy₀ (ne_of_gt hr0)

/-- Bundled additive group norm on `BoundedLipschitzFree Y`. -/
noncomputable def blAddGroupNorm : AddGroupNorm (BoundedLipschitzFree Y) where
  toFun := blNorm
  map_zero' := le_antisymm ((blNorm_le_iff le_rfl).mpr fun _ _ _ ↦ by simp) (blNorm_nonneg 0)
  add_le' μ ν := (blNorm_le_iff (add_nonneg (blNorm_nonneg μ) (blNorm_nonneg ν))).mpr
    fun f hl hb ↦ by
      rw [pair_add]; exact (abs_add_le _ _).trans
        (add_le_add (μ.abs_pair_le_blNorm hl hb) (ν.abs_pair_le_blNorm hl hb))
  neg' μ := le_antisymm
    ((blNorm_le_iff (blNorm_nonneg μ)).mpr fun f hl hb ↦ by
      rw [pair_neg, abs_neg]; exact μ.abs_pair_le_blNorm hl hb)
    ((blNorm_le_iff (blNorm_nonneg (-μ))).mpr fun f hl hb ↦ by
      simpa [pair_neg, abs_neg] using (-μ).abs_pair_le_blNorm hl hb)
  eq_zero_of_map_eq_zero' _ := eq_zero_of_blNorm_eq_zero

noncomputable instance : NormedAddCommGroup (BoundedLipschitzFree Y) :=
  blAddGroupNorm.toNormedAddCommGroup

lemma norm_def (μ : BoundedLipschitzFree Y) : ‖μ‖ = sSup μ.normSet := rfl
lemma abs_pair_le_norm (μ : BoundedLipschitzFree Y) {f : Y → ℝ}
    (hl : LipschitzWith 1 f) (hb : ∀ y, |f y| ≤ 1) : |μ.pair f| ≤ ‖μ‖ := μ.abs_pair_le_blNorm hl hb
lemma norm_le_iff {μ : BoundedLipschitzFree Y} {C : ℝ} (hC : 0 ≤ C) :
    ‖μ‖ ≤ C ↔ ∀ f : Y → ℝ, LipschitzWith 1 f → (∀ y, |f y| ≤ 1) → |μ.pair f| ≤ C := blNorm_le_iff hC

noncomputable instance : NormedSpace ℝ (BoundedLipschitzFree Y) where
  norm_smul_le c μ := (norm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg μ))).mpr
    fun f hl hb ↦ by
      rw [pair_smul, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (μ.abs_pair_le_norm hl hb) (abs_nonneg c)

@[simp, grind =] theorem norm_single (x : Y) (c : ℝ) : ‖ofFinsupp (Finsupp.single x c)‖ = |c| := by
  refine le_antisymm ((norm_le_iff (abs_nonneg c)).mpr fun f _ hb ↦ ?_) ?_
  · rw [pair_single, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)).trans (mul_one |c|).le
  · simpa using (ofFinsupp (Finsupp.single x c)).abs_pair_le_norm
      ((LipschitzWith.const (1 : ℝ)).weaken zero_le_one) (fun _ ↦ by norm_num)

end Metric

end BoundedLipschitzFree

/-- Canonical Dirac bounded-Lipschitz embedding $x \mapsto \delta_x$ into
`BoundedLipschitzFree Y`. -/
noncomputable def boundedLipschitzEmbedding {Y : Type u} (x : Y) : BoundedLipschitzFree Y :=
  BoundedLipschitzFree.ofFinsupp (Finsupp.single x 1)

lemma boundedLipschitzEmbedding_def {Y : Type u} (x : Y) :
    boundedLipschitzEmbedding x = BoundedLipschitzFree.ofFinsupp (Finsupp.single x 1) := rfl
@[simp, grind =] lemma toFinsupp_boundedLipschitzEmbedding {Y : Type u} (x : Y) :
    (boundedLipschitzEmbedding x).toFinsupp = Finsupp.single x 1 := rfl
@[simp, grind =] theorem norm_boundedLipschitzEmbedding {Y : Type u} [MetricSpace Y] (x : Y) :
    ‖boundedLipschitzEmbedding x‖ = 1 := by simp [boundedLipschitzEmbedding_def]

/-- Exact bounded-Lipschitz distance: $\|\delta_x - \delta_y\|_{\mathrm{BL}} = \min(2, d(x, y))$. -/
@[simp, grind =] theorem dist_boundedLipschitzEmbedding {Y : Type u} [MetricSpace Y] (x y : Y) :
    dist (boundedLipschitzEmbedding x) (boundedLipschitzEmbedding y) = min 2 (dist x y) := by
  rw [dist_eq_norm]
  refine le_antisymm ((BoundedLipschitzFree.norm_le_iff (le_min (by norm_num) dist_nonneg)).mpr
    fun f hl hb ↦ ?_) ?_
  · rw [show (boundedLipschitzEmbedding x - boundedLipschitzEmbedding y).pair f = f x - f y by
      simp [boundedLipschitzEmbedding_def], le_min_iff]
    exact ⟨(abs_sub _ _).trans (by linarith [hb x, hb y]),
      by simpa [Real.dist_eq] using hl.dist_le_mul x y⟩
  · let r : ℝ := min 1 (dist x y / 2)
    have hr0 : 0 ≤ r := le_min zero_le_one (by positivity)
    let f : Y → ℝ := fun z ↦ r - min (2 * r) (dist x z)
    have hf_lip : LipschitzWith 1 f := by
      simpa [f] using (LipschitzWith.const r).sub ((LipschitzWith.dist_right x).const_min (2 * r))
    have hf_bdd : ∀ z : Y, |f z| ≤ 1 := fun z ↦ by
      rw [abs_le]; constructor <;> linarith [min_le_left 1 (dist x y / 2),
        le_min (by positivity : 0 ≤ 2 * r) (@dist_nonneg _ _ x z), min_le_left (2 * r) (dist x z)]
    have hfx : f x = r := by simp [f, min_eq_right (by positivity : 0 ≤ 2 * r)]
    have hfy : f y = -r := by
      simp only [f, min_eq_left (by linarith [min_le_right 1 (dist x y / 2)] : 2 * r ≤ dist x y)]
      ring
    have hle := (boundedLipschitzEmbedding x - boundedLipschitzEmbedding y).abs_pair_le_norm
      hf_lip hf_bdd
    have h2r_eq : 2 * r = min 2 (dist x y) := by
      rcases le_total 1 (dist x y / 2) with h | h
      · rw [show r = 1 from min_eq_left h, min_eq_left (by linarith)]; norm_num
      · rw [show r = dist x y / 2 from min_eq_right h, min_eq_right (by linarith)]; ring
    rwa [show (boundedLipschitzEmbedding x - boundedLipschitzEmbedding y).pair f = 2 * r by
        simp [boundedLipschitzEmbedding_def, hfx, hfy]; ring,
      abs_of_nonneg (by positivity), h2r_eq] at hle

/-- **Closed normed-space embedding theorem**: `boundedLipschitzEmbedding` is a closed topological
embedding of any metric space $Y$ into `BoundedLipschitzFree Y`. -/
theorem isClosedEmbedding_boundedLipschitzEmbedding {Y : Type u} [MetricSpace Y] :
    Topology.IsClosedEmbedding (boundedLipschitzEmbedding (Y := Y)) := by
  classical
  have h_lip : LipschitzWith 1 (boundedLipschitzEmbedding (Y := Y)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simp
  have h_ind : Topology.IsInducing (boundedLipschitzEmbedding (Y := Y)) := by
    rw [isInducing_iff_nhds]; intro x
    refine le_antisymm (h_lip.continuous.tendsto x).le_comap ?_
    rw [(Metric.nhds_basis_ball.comap _).le_basis_iff Metric.nhds_basis_ball]; intro ε hε
    refine ⟨min 1 ε, lt_min one_pos hε, fun y hy ↦ ?_⟩
    simp only [mem_preimage, mem_ball, dist_comm, dist_boundedLipschitzEmbedding] at hy ⊢
    have hlt2 : min 2 (dist x y) < 2 := lt_of_lt_of_le hy ((min_le_left 1 ε).trans (by norm_num))
    rcases le_total 2 (dist x y) with h2 | h2
    · rw [min_eq_left h2] at hlt2; linarith
    · exact ((min_eq_right h2) ▸ hy).trans_le (min_le_right 1 ε)
  have h_inj : Function.Injective (boundedLipschitzEmbedding (Y := Y)) := fun x y hxy ↦ by
    have hd : min 2 (dist x y) = 0 := by rw [← dist_boundedLipschitzEmbedding, hxy, dist_self]
    exact dist_eq_zero.mp (le_antisymm (by
      by_contra! hp; linarith [lt_min (by norm_num : (0 : ℝ) < 2) hp]) dist_nonneg)
  refine ⟨⟨h_ind, h_inj⟩, closure_subset_iff_isClosed.mp fun μ hμ ↦ ?_⟩
  let S : Finset Y := μ.toFinsupp.support
  rcases S.eq_empty_or_nonempty with hS0 | hS_ne
  · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp hμ (1 / 2) (by norm_num)
    have hμ0 : μ = 0 := BoundedLipschitzFree.ext (Finsupp.support_eq_empty.mp hS0)
    rw [hμ0, dist_zero_left, norm_boundedLipschitzEmbedding] at hx; linarith
  · by_cases hex : ∃ s ∈ S, ∀ ε > 0, ∃ x : Y,
        dist μ (boundedLipschitzEmbedding x) < ε ∧ dist x s < ε
    · obtain ⟨s, -, hs⟩ := hex; refine ⟨s, (eq_of_forall_dist_le fun ε hε ↦ ?_).symm⟩
      obtain ⟨x, hx1, hx2⟩ := hs (ε / 2) (half_pos hε)
      have htri := dist_triangle μ (boundedLipschitzEmbedding x) (boundedLipschitzEmbedding s)
      rw [dist_boundedLipschitzEmbedding] at htri; linarith [min_le_right 2 (dist x s)]
    · push Not at hex; choose ε hε_pos hε_sep using fun s : S ↦ hex s.1 s.2
      let r₀ : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.mpr hS_ne) fun s ↦ ε s
      have hr_pos : 0 < min 1 r₀ := lt_min one_pos ((Finset.lt_inf'_iff _).mpr fun s _ ↦ hε_pos s)
      obtain ⟨_, ⟨x, rfl⟩, hx_dist⟩ := Metric.mem_closure_iff.mp hμ (min 1 r₀ / 2) (half_pos hr_pos)
      have hx_sep : ∀ s ∈ S, min 1 r₀ ≤ dist x s := fun s hs ↦ by
        have hr_le : min 1 r₀ ≤ ε ⟨s, hs⟩ :=
          (min_le_right 1 r₀).trans (Finset.inf'_le _ (Finset.mem_attach _ ⟨s, hs⟩))
        exact hr_le.trans (hε_sep ⟨s, hs⟩ x (hx_dist.trans_le ((half_le_self hr_pos.le).trans
          hr_le)))
      let f : Y → ℝ := fun z ↦ min (min 1 r₀) (S.inf' hS_ne (dist z))
      have hf_bdd : ∀ z : Y, |f z| ≤ 1 := fun z ↦ by
        rw [abs_of_nonneg (le_min hr_pos.le
          ((Finset.le_inf'_iff hS_ne (dist z)).mpr fun _ _ ↦ dist_nonneg))]
        exact (min_le_left _ _).trans (min_le_left 1 r₀)
      have hμ_pair : μ.pair f = 0 := by
        rw [BoundedLipschitzFree.pair_def, Finsupp.sum]; refine Finset.sum_eq_zero fun s hs ↦ ?_
        have h0 : S.inf' hS_ne (dist s) = 0 := le_antisymm
          ((Finset.inf'_le (dist s) hs).trans_eq (dist_self s))
          ((Finset.le_inf'_iff hS_ne (dist s)).mpr fun _ _ ↦ dist_nonneg)
        simp [f, h0, min_eq_right hr_pos.le]
      have hle := (boundedLipschitzEmbedding x - μ).abs_pair_le_norm
        ((BoundedLipschitzFree.lipschitzWith_finset_inf_dist hS_ne).const_min _) hf_bdd
      rw [show (boundedLipschitzEmbedding x - μ).pair f = min 1 r₀ by
          simp [boundedLipschitzEmbedding_def, hμ_pair, f,
            min_eq_left ((Finset.le_inf'_iff hS_ne (dist x)).mpr hx_sep)],
        abs_of_pos hr_pos, ← dist_eq_norm, dist_comm] at hle; linarith

/-- Every metrizable space $X$ in `Type u` admits a closed embedding into a real normed space in
`Type u`. -/
theorem exists_isClosedEmbedding_normedSpace (X : Type u) [TopologicalSpace X]
    [MetrizableSpace X] :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (e : X → E),
      Topology.IsClosedEmbedding e := by
  let : MetricSpace X := metrizableSpaceMetric X
  exact ⟨BoundedLipschitzFree X, inferInstance, inferInstance,
    boundedLipschitzEmbedding (Y := X), isClosedEmbedding_boundedLipschitzEmbedding⟩

/-! ### 2. Absolute Neighborhood Extensors and Absolute Neighborhood Retracts -/

/-- Neighborhood extension property $\mathrm{ANE}(\mathfrak{M})$ for closed subsets of metrizable
spaces in `Type u`. -/
def IsAbsoluteNeighborhoodExtensorForMetrizable (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ ⦃Z : Type u⦄ [TopologicalSpace Z] [MetrizableSpace Z] ⦃A : Set Z⦄,
    IsClosed A → ∀ f : C(A, Y),
      ∃ (U : Set Z) (_ : IsOpen U) (hAU : A ⊆ U) (F : C(U, Y)), ∀ x : A, F ⟨x.1, hAU x.2⟩ = f x

/-- Definitional characterization of `IsAbsoluteNeighborhoodExtensorForMetrizable`. -/
@[grind =]
lemma isAbsoluteNeighborhoodExtensorForMetrizable_iff (Y : Type u) [TopologicalSpace Y] :
    IsAbsoluteNeighborhoodExtensorForMetrizable Y ↔
      ∀ ⦃Z : Type u⦄ [TopologicalSpace Z] [MetrizableSpace Z] ⦃A : Set Z⦄,
        IsClosed A → ∀ f : C(A, Y),
          ∃ (U : Set Z) (_ : IsOpen U) (hAU : A ⊆ U) (F : C(U, Y)),
            ∀ x : A, F ⟨x.1, hAU x.2⟩ = f x := Iff.rfl

/-- Borsuk's canonical definition of $\mathrm{ANR}(\mathfrak{M})$: $Y$ is metrizable and every
closed embedding into a metrizable space in `Type u` is a neighborhood retract. -/
def IsAbsoluteNeighborhoodRetractForMetrizable (Y : Type u) [TopologicalSpace Y] : Prop :=
  MetrizableSpace Y ∧
    ∀ ⦃Z : Type u⦄ [TopologicalSpace Z] [MetrizableSpace Z] ⦃e : Y → Z⦄,
      Topology.IsClosedEmbedding e →
        ∃ (U : Set Z) (_ : IsOpen U) (he : Set.range e ⊆ U) (r : C(U, Y)),
          ∀ y : Y, r ⟨e y, he ⟨y, rfl⟩⟩ = y

/-- Definitional characterization of `IsAbsoluteNeighborhoodRetractForMetrizable`. -/
@[grind =]
lemma isAbsoluteNeighborhoodRetractForMetrizable_iff (Y : Type u) [TopologicalSpace Y] :
    IsAbsoluteNeighborhoodRetractForMetrizable Y ↔
      MetrizableSpace Y ∧
        ∀ ⦃Z : Type u⦄ [TopologicalSpace Z] [MetrizableSpace Z] ⦃e : Y → Z⦄,
          Topology.IsClosedEmbedding e →
            ∃ (U : Set Z) (_ : IsOpen U) (he : Set.range e ⊆ U) (r : C(U, Y)),
              ∀ y : Y, r ⟨e y, he ⟨y, rfl⟩⟩ = y := Iff.rfl

/-- Every absolute neighborhood retract for metrizable spaces is metrizable. -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.metrizableSpace {Y : Type u}
    [TopologicalSpace Y] (hY : IsAbsoluteNeighborhoodRetractForMetrizable Y) :
    MetrizableSpace Y := hY.1

/-- Every empty topological space is in $\mathrm{ANE}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodExtensorForMetrizable_of_isEmpty (Y : Type u) [TopologicalSpace Y]
    [IsEmpty Y] : IsAbsoluteNeighborhoodExtensorForMetrizable Y :=
  fun _ _ _ _ _ f ↦ ⟨∅, isOpen_empty, fun z hz ↦ isEmptyElim (f ⟨z, hz⟩),
    ⟨fun x ↦ False.elim x.2, continuous_of_discreteTopology⟩, fun x ↦ isEmptyElim (f x)⟩

/-- Every empty topological space is in $\mathrm{ANR}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_of_isEmpty (Y : Type u) [TopologicalSpace Y]
    [IsEmpty Y] : IsAbsoluteNeighborhoodRetractForMetrizable Y := by
  have : DiscreteTopology Y := Subsingleton.discreteTopology
  exact ⟨inferInstance, fun _ _ _ _ _ ↦ ⟨∅, isOpen_empty, by rintro _ ⟨y, _⟩; exact isEmptyElim y,
    ⟨fun x ↦ False.elim x.2, continuous_of_discreteTopology⟩, fun y ↦ isEmptyElim y⟩⟩

/-- Every metrizable space in $\mathrm{ANE}(\mathfrak{M})$ is in $\mathrm{ANR}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_of_metrizableSpace_of_extensor {Y : Type u}
    [TopologicalSpace Y] [MetrizableSpace Y]
    (hY : IsAbsoluteNeighborhoodExtensorForMetrizable Y) :
    IsAbsoluteNeighborhoodRetractForMetrizable Y := by
  refine ⟨inferInstance, fun _ _ _ e he ↦ ?_⟩
  let eh : Y ≃ₜ Set.range e := he.isEmbedding.toHomeomorph
  obtain ⟨U, hU, hrangeU, r, hr⟩ := hY he.isClosed_range (eh.symm : C(Set.range e, Y))
  exact ⟨U, hU, hrangeU, r, fun y ↦ (hr (eh y)).trans (eh.symm_apply_apply y)⟩

private lemma exists_extension_of_normedSpace_retract {Y : Type u} [TopologicalSpace Y]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Set E} (hN : IsOpen N)
    {ι : Y → E} (hι : Topology.IsClosedEmbedding ι) (hrange : Set.range ι ⊆ N) (r : C(N, Y))
    (hr : ∀ y : Y, r ⟨ι y, hrange ⟨y, rfl⟩⟩ = y)
    {Z : Type v} [TopologicalSpace Z] [MetrizableSpace Z] {A : Set Z} (hA : IsClosed A)
    (f : C(A, Y)) :
    ∃ (U : Set Z) (_ : IsOpen U) (hAU : A ⊆ U) (F : C(U, Y)),
      ∀ x : A, F ⟨x.1, hAU x.2⟩ = f x := by
  rcases isEmpty_or_nonempty A with _ | _
  · exact ⟨∅, isOpen_empty, (Set.eq_empty_of_isEmpty A).le,
      ⟨fun x ↦ False.elim x.2, continuous_of_discreteTopology⟩, fun x ↦ isEmptyElim x⟩
  · obtain ⟨G, hG, -⟩ := dugundji_extension_space hA (ContinuousMap.comp ⟨ι, hι.continuous⟩ f)
    have hAU : A ⊆ G ⁻¹' N := fun z hz ↦ by
      change G z ∈ N; exact congr($(hG) ⟨z, hz⟩) ▸ hrange ⟨f ⟨z, hz⟩, rfl⟩
    let G_U : C(G ⁻¹' N, N) :=
      ⟨fun u ↦ ⟨G u.1, u.2⟩, (G.continuous.comp continuous_subtype_val).subtype_mk _⟩
    exact ⟨G ⁻¹' N, hN.preimage G.continuous, hAU, r.comp G_U, fun x ↦
      (congrArg r (Subtype.ext congr($(hG) x) : G_U ⟨x.1, hAU x.2⟩ =
        ⟨ι (f x), hrange ⟨f x, rfl⟩⟩)).trans (hr (f x))⟩

/-- **Borsuk–Dugundji cross-universe neighborhood extension**: every continuous map from a closed
subset of a metrizable space (`Type v`) into an $\mathrm{ANR}(\mathfrak{M})$ (`Type u`) extends to
an open neighborhood. -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.exists_extension {Y : Type u}
    [TopologicalSpace Y] (hY : IsAbsoluteNeighborhoodRetractForMetrizable Y) {Z : Type v}
    [TopologicalSpace Z] [MetrizableSpace Z] {A : Set Z} (hA : IsClosed A) (f : C(A, Y)) :
    ∃ (U : Set Z) (_ : IsOpen U) (hAU : A ⊆ U) (F : C(U, Y)),
      ∀ x : A, F ⟨x.1, hAU x.2⟩ = f x := by
  have : MetrizableSpace Y := hY.metrizableSpace
  obtain ⟨E, _, _, ι, hι⟩ := exists_isClosedEmbedding_normedSpace Y
  obtain ⟨N, hN, hrange, r, hr⟩ := hY.2 hι
  exact exists_extension_of_normedSpace_retract hN hι hrange r hr hA f

/-- **Borsuk–Dugundji characterization of $\mathrm{ANR}(\mathfrak{M})$**:
$Y \in \mathrm{ANR}(\mathfrak{M}) \iff$ $Y$ is metrizable and $Y \in \mathrm{ANE}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_iff_extensor
    (Y : Type u) [TopologicalSpace Y] :
    IsAbsoluteNeighborhoodRetractForMetrizable Y ↔
      MetrizableSpace Y ∧ IsAbsoluteNeighborhoodExtensorForMetrizable Y :=
  ⟨fun hY ↦ ⟨hY.metrizableSpace, fun _ _ _ _ hA f ↦ hY.exists_extension hA f⟩,
   fun ⟨hm, he⟩ ↦ @isAbsoluteNeighborhoodRetractForMetrizable_of_metrizableSpace_of_extensor Y _ hm
     he⟩

/-- **Normed-space neighborhood-retract characterization** (bundled `C(N, Y)`, valid for empty and
nonempty $Y$). -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_iff_exists_cMap_retract
    (Y : Type u) [TopologicalSpace Y] :
    IsAbsoluteNeighborhoodRetractForMetrizable Y ↔
      ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
        (N : Set E) (_ : IsOpen N) (ι : Y → E) (_ : Topology.IsClosedEmbedding ι)
        (hrange : Set.range ι ⊆ N) (r : C(N, Y)),
        ∀ y : Y, r ⟨ι y, hrange ⟨y, rfl⟩⟩ = y := by
  refine ⟨fun hY ↦ ?_, fun ⟨E, _, _, N, hN, ι, hι, hrange, r, hr⟩ ↦ ?_⟩
  · have : MetrizableSpace Y := hY.metrizableSpace
    obtain ⟨E, _, _, ι, hι⟩ := exists_isClosedEmbedding_normedSpace Y
    obtain ⟨N, hN, hrange, r, hr⟩ := hY.2 hι
    exact ⟨E, inferInstance, inferInstance, N, hN, ι, hι, hrange, r, hr⟩
  · have : MetrizableSpace Y := hι.isEmbedding.metrizableSpace
    exact isAbsoluteNeighborhoodRetractForMetrizable_of_metrizableSpace_of_extensor
      fun _ _ _ _ hA f ↦ exists_extension_of_normedSpace_retract hN hι hrange r hr hA f

/-- **Normed-space neighborhood-retract characterization** for nonempty $Y$ (with ambient map
$r : E \to Y$ satisfying `ContinuousOn r N`). -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_iff_exists_normedSpace_retract
    (Y : Type u) [TopologicalSpace Y] [Nonempty Y] :
    IsAbsoluteNeighborhoodRetractForMetrizable Y ↔
      ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
        (N : Set E) (ι : Y → E) (r : E → Y),
        IsOpen N ∧ Topology.IsClosedEmbedding ι ∧ Set.range ι ⊆ N ∧
          ContinuousOn r N ∧ ∀ y : Y, r (ι y) = y := by
  classical
  rw [isAbsoluteNeighborhoodRetractForMetrizable_iff_exists_cMap_retract]
  refine ⟨fun ⟨E, _, _, N, hN, ι, hι, hrange, r, hr⟩ ↦ ?_,
    fun ⟨E, _, _, N, ι, r, hN, hι, hrange, hr_cont, hr⟩ ↦ ?_⟩
  · obtain ⟨y₀⟩ := ‹Nonempty Y›
    let r_ext : E → Y := fun x ↦ if hx : x ∈ N then r ⟨x, hx⟩ else y₀
    have hr_mem : ∀ x (hx : x ∈ N), r_ext x = r ⟨x, hx⟩ := fun _ hx ↦ dite_eq_left hx
    exact ⟨E, inferInstance, inferInstance, N, ι, r_ext, hN, hι, hrange,
      continuousOn_iff_continuous_domRestrict.mpr
        (r.continuous.congr fun ⟨x, hx⟩ ↦ (hr_mem x hx).symm),
      fun y ↦ (hr_mem (ι y) (hrange ⟨y, rfl⟩)).trans (hr y)⟩
  · exact ⟨E, inferInstance, inferInstance, N, hN, ι, hι, hrange,
      ⟨N.domRestrict r, continuousOn_iff_continuous_domRestrict.mp hr_cont⟩, fun y ↦ hr y⟩

/-! ### 3. Permanence, Contractible ANRs, Closed Gluing, and Simplicial Realizations -/

private def subtypePreimageHomeomorph {X : Type*} [TopologicalSpace X] {S T : Set X} (hTS : T ⊆ S) :
    ↥((Subtype.val : ↥S → X) ⁻¹' T) ≃ₜ ↥T :=
  { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, hTS y.2⟩, y.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

/-- Every absolute retract for metrizable spaces is in $\mathrm{ANR}(\mathfrak{M})$. -/
theorem IsAbsoluteRetractForMetrizable.isAbsoluteNeighborhoodRetractForMetrizable {Y : Type u}
    [TopologicalSpace Y] (hY : IsAbsoluteRetractForMetrizable Y) :
    IsAbsoluteNeighborhoodRetractForMetrizable Y :=
  ⟨hY.metrizableSpace, fun Z _ _ e he ↦
    let ⟨r, hr⟩ := hY.2 Z e he
    ⟨Set.univ, isOpen_univ, subset_univ _, r.comp ⟨Subtype.val, continuous_subtype_val⟩, hr⟩⟩

/-- Every metrizable convex subset of a locally convex real TVS (empty or nonempty) is in
$\mathrm{ANR}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_of_convex {E : Type u} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {C : Set E} [MetrizableSpace ↥C] (hC : Convex ℝ C) :
    IsAbsoluteNeighborhoodRetractForMetrizable ↥C := by
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · exact isAbsoluteNeighborhoodRetractForMetrizable_of_isEmpty _
  · exact
      (isAbsoluteRetractForMetrizable_of_convex hC_ne hC).isAbsoluteNeighborhoodRetractForMetrizable

/-- Cross-universe retract stability of `IsAbsoluteNeighborhoodRetractForMetrizable`. -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.of_retract {X : Type v} [TopologicalSpace X]
    {Y : Type u} [TopologicalSpace Y] (hY : IsAbsoluteNeighborhoodRetractForMetrizable Y)
    (hXY : IsRetract X Y) : IsAbsoluteNeighborhoodRetractForMetrizable X := by
  have : MetrizableSpace Y := hY.metrizableSpace
  have : MetrizableSpace X := hXY.metrizableSpace
  obtain ⟨i, r, hri⟩ := hXY
  refine isAbsoluteNeighborhoodRetractForMetrizable_of_metrizableSpace_of_extensor fun _ _ _ _ hA
    f ↦ ?_
  obtain ⟨U, hU, hAU, G, hG⟩ := hY.exists_extension hA (i.comp f)
  exact ⟨U, hU, hAU, r.comp G, fun x ↦ (congrArg r (hG x)).trans congr($(hri) (f x))⟩

/-- Cross-universe homeomorphism transfer for `IsAbsoluteNeighborhoodRetractForMetrizable`. -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.of_homeomorph {X : Type u} [TopologicalSpace X]
    {Y : Type v} [TopologicalSpace Y] (hX : IsAbsoluteNeighborhoodRetractForMetrizable X)
    (e : X ≃ₜ Y) : IsAbsoluteNeighborhoodRetractForMetrizable Y :=
  hX.of_retract (IsRetract.of_homeomorph e.symm)

/-- Homeomorphism invariance of `IsAbsoluteNeighborhoodRetractForMetrizable` across universes. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_congr {X : Type u} [TopologicalSpace X]
    {Y : Type v} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsAbsoluteNeighborhoodRetractForMetrizable X ↔ IsAbsoluteNeighborhoodRetractForMetrizable Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- Binary Cartesian products preserve `IsAbsoluteNeighborhoodRetractForMetrizable`. -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.prod {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsAbsoluteNeighborhoodRetractForMetrizable X)
    (hY : IsAbsoluteNeighborhoodRetractForMetrizable Y) :
    IsAbsoluteNeighborhoodRetractForMetrizable (X × Y) := by
  have : MetrizableSpace X := hX.metrizableSpace
  have : MetrizableSpace Y := hY.metrizableSpace
  refine isAbsoluteNeighborhoodRetractForMetrizable_of_metrizableSpace_of_extensor fun _ _ _ _ hA
    f ↦ ?_
  obtain ⟨U₁, hU₁, hAU₁, F₁, hF₁⟩ := hX.exists_extension hA (ContinuousMap.fst.comp f)
  obtain ⟨U₂, hU₂, hAU₂, F₂, hF₂⟩ := hY.exists_extension hA (ContinuousMap.snd.comp f)
  let j₁ : C(↥(U₁ ∩ U₂), U₁) := ⟨fun u ↦ ⟨u.1, u.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let j₂ : C(↥(U₁ ∩ U₂), U₂) := ⟨fun u ↦ ⟨u.1, u.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, subset_inter hAU₁ hAU₂, (F₁.comp j₁).prodMk (F₂.comp j₂),
    fun x ↦ Prod.ext (hF₁ x) (hF₂ x)⟩

/-- Every open subset of an $\mathrm{ANR}(\mathfrak{M})$ is an $\mathrm{ANR}(\mathfrak{M})$. -/
theorem _root_.IsOpen.isAbsoluteNeighborhoodRetractForMetrizable {Y : Type u} [TopologicalSpace Y]
    {W : Set Y} (hW : IsOpen W) (hY : IsAbsoluteNeighborhoodRetractForMetrizable Y) :
    IsAbsoluteNeighborhoodRetractForMetrizable ↥W := by
  have : MetrizableSpace Y := hY.metrizableSpace
  refine isAbsoluteNeighborhoodRetractForMetrizable_of_metrizableSpace_of_extensor fun Z _ _ A hA
    f ↦ ?_
  obtain ⟨U, hU, hAU, F, hF⟩ :=
    hY.exists_extension hA (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ f)
  let V : Set Z := Subtype.val '' (F ⁻¹' W)
  have hAV : A ⊆ V := fun z hz ↦
    ⟨⟨z, hAU hz⟩, by change F ⟨z, hAU hz⟩ ∈ W; rw [hF ⟨z, hz⟩]; exact (f ⟨z, hz⟩).2, rfl⟩
  have hVU : V ⊆ U := by rintro _ ⟨u, -, rfl⟩; exact u.2
  have hFV : ∀ v : V, F ⟨v.1, hVU v.2⟩ ∈ W := by rintro ⟨_, ⟨_, hu, rfl⟩⟩; exact hu
  exact ⟨V, hU.isOpenMap_subtype_val _ (hW.preimage F.continuous), hAV,
    ⟨fun v ↦ ⟨F ⟨v.1, hVU v.2⟩, hFV v⟩,
      (F.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩,
    fun x ↦ Subtype.ext (hF x)⟩

private lemma isOpen_anr_of_subset {X : Type u} [TopologicalSpace X] {S T : Set X}
    (hT : IsOpen T) (hTS : T ⊆ S) (hS : IsAbsoluteNeighborhoodRetractForMetrizable ↥S) :
    IsAbsoluteNeighborhoodRetractForMetrizable ↥T :=
  ((hT.preimage continuous_subtype_val).isAbsoluteNeighborhoodRetractForMetrizable hS).of_homeomorph
    (subtypePreimageHomeomorph hTS)

private lemma continuous_pasting_of_isClosed {W Y : Type*} [TopologicalSpace W]
    [TopologicalSpace Y] {C₁ C₂ : Set W} (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    (hcov : C₁ ∪ C₂ = Set.univ) (g₁ : C(C₁, Y)) (g₂ : C(C₂, Y))
    (h_agree : ∀ w (h₁ : w ∈ C₁) (h₂ : w ∈ C₂), g₁ ⟨w, h₁⟩ = g₂ ⟨w, h₂⟩) :
    ∃ g : C(W, Y),
      (∀ w (hw : w ∈ C₁), g w = g₁ ⟨w, hw⟩) ∧ (∀ w (hw : w ∈ C₂), g w = g₂ ⟨w, hw⟩) := by
  classical
  have hcov_mem : ∀ w : W, w ∈ C₁ ∨ w ∈ C₂ := fun w ↦ by
    have hw : w ∈ Set.univ := mem_univ w; rwa [← hcov] at hw
  let g_fun : W → Y := fun w ↦
    if hw₁ : w ∈ C₁ then g₁ ⟨w, hw₁⟩ else g₂ ⟨w, (hcov_mem w).resolve_left hw₁⟩
  have hg₁ : ∀ w (hw : w ∈ C₁), g_fun w = g₁ ⟨w, hw⟩ := fun _ hw ↦ dite_eq_left hw
  have hg₂ : ∀ w (hw : w ∈ C₂), g_fun w = g₂ ⟨w, hw⟩ := fun w hw₂ ↦ by
    by_cases hw₁ : w ∈ C₁
    · exact (dite_eq_left hw₁).trans (h_agree w hw₁ hw₂)
    · exact dite_eq_right hw₁
  have hc₁ : ContinuousOn g_fun C₁ := continuousOn_iff_continuous_domRestrict.mpr
    (g₁.continuous.congr fun ⟨w, hw⟩ ↦ (hg₁ w hw).symm)
  have hc₂ : ContinuousOn g_fun C₂ := continuousOn_iff_continuous_domRestrict.mpr
    (g₂.continuous.congr fun ⟨w, hw⟩ ↦ (hg₂ w hw).symm)
  exact ⟨⟨g_fun, continuousOn_univ.mp (hcov ▸ hc₁.union_of_isClosed hc₂ hC₁ hC₂)⟩, hg₁, hg₂⟩

/-- **Every absolute retract for metrizable spaces is contractible**. -/
theorem IsAbsoluteRetractForMetrizable.contractibleSpace {Y : Type u} [TopologicalSpace Y]
    (hY : IsAbsoluteRetractForMetrizable Y) : ContractibleSpace Y := by
  have : MetrizableSpace Y := hY.metrizableSpace
  obtain ⟨E, _, _, ι, hι⟩ := exists_isClosedEmbedding_normedSpace Y
  obtain ⟨r, hr⟩ := hY.2 E ι hι
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨r 0, ⟨{
    toFun := fun p ↦ r ((1 - (p.1 : ℝ)) • ι p.2)
    continuous_toFun := r.continuous.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hι.continuous.comp continuous_snd)))
    map_zero_left := fun y ↦ by simp [hr y]
    map_one_left := fun y ↦ by simp }⟩⟩

/-- **Every contractible metrizable ANR is an AR**. -/
theorem
    IsAbsoluteNeighborhoodRetractForMetrizable.isAbsoluteRetractForMetrizable_of_contractibleSpace
    {Y : Type u} [TopologicalSpace Y] [ContractibleSpace Y]
    (hY : IsAbsoluteNeighborhoodRetractForMetrizable Y) :
    IsAbsoluteRetractForMetrizable Y := by
  have : MetrizableSpace Y := hY.metrizableSpace
  rw [isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable]
  refine ⟨inferInstance, fun Z _ _ A hA f ↦ ?_⟩
  let : MetricSpace Z := metrizableSpaceMetric Z
  obtain ⟨U, hU, hAU, G, hG⟩ := hY.exists_extension hA f
  obtain ⟨V, hV_open, hAV, hclVU⟩ := normal_exists_closure_subset hA hU hAU
  obtain ⟨ψ, hψ_compl, hψA, hψ_Icc⟩ := exists_continuous_zero_one_of_isClosed
    hV_open.isClosed_compl hA (disjoint_compl_left_iff_subset.mpr hAV)
  obtain ⟨y₀, ⟨H, hH0, hH1⟩⟩ := id_nullhomotopic Y
  let τ : C(Z, unitInterval) :=
    ⟨fun z ↦ ⟨1 - ψ z, by constructor <;> linarith [(hψ_Icc z).1, (hψ_Icc z).2]⟩, by fun_prop⟩
  obtain ⟨F, hF_cl, -⟩ := continuous_pasting_of_isClosed isClosed_closure hV_open.isClosed_compl
    (Set.eq_univ_of_forall fun z ↦ (em (z ∈ V)).elim (fun h ↦ Or.inl (subset_closure h)) Or.inr)
    ⟨fun z ↦ H (τ z.1, G ⟨z.1, hclVU z.2⟩), H.continuous.comp
      ((τ.continuous.comp continuous_subtype_val).prodMk
        (G.continuous.comp (continuous_subtype_val.subtype_mk _)))⟩
    (ContinuousMap.const _ y₀) fun z hcl hnV ↦ by
      change H (τ z, G ⟨z, hclVU hcl⟩) = y₀
      rw [show τ z = 1 from Subtype.ext (by simp [τ, hψ_compl hnV])]; exact hH1 _
  refine ⟨F, ContinuousMap.ext fun x ↦ (hF_cl x.1 (subset_closure (hAV x.2))).trans ?_⟩
  change H (τ x.1, G ⟨x.1, hclVU (subset_closure (hAV x.2))⟩) = f x
  rw [show τ x.1 = 0 from Subtype.ext (by simp [τ, hψA x.2])]; exact (hH0 _).trans (hG x)

/-- **Contractible-ANR characterization of metrizable ARs**: a topological space belongs to
$\mathrm{AR}(\mathfrak{M})$ if and only if it is contractible and belongs to
$\mathrm{ANR}(\mathfrak{M})$. -/
theorem isAbsoluteRetractForMetrizable_iff_contractibleSpace_and_anr (Y : Type u)
    [TopologicalSpace Y] :
    IsAbsoluteRetractForMetrizable Y ↔
      ContractibleSpace Y ∧ IsAbsoluteNeighborhoodRetractForMetrizable Y :=
  ⟨fun hY ↦ ⟨hY.contractibleSpace, hY.isAbsoluteNeighborhoodRetractForMetrizable⟩,
    fun ⟨_, hANR⟩ ↦
      have := ‹ContractibleSpace Y›; hANR.isAbsoluteRetractForMetrizable_of_contractibleSpace⟩

private lemma isClosed_diff_subtype_image_of_isOpen {Z : Type*} [TopologicalSpace Z]
    {M : Set Z} (hM : IsClosed M) {W : Set ↥M} (hW : IsOpen W) :
    IsClosed (M \ Subtype.val '' W) := by
  obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp hW
  have h_eq : M \ Subtype.val '' W = M \ O := by
    ext z; simp only [Set.mem_sdiff, mem_image, Subtype.exists, ← hO_eq]
    exact ⟨fun ⟨hzM, hn⟩ ↦ ⟨hzM, fun hzO ↦ hn ⟨z, hzM, hzO, rfl⟩⟩,
      fun ⟨hzM, hzO⟩ ↦ ⟨hzM, fun ⟨_, _, hwW, hwz⟩ ↦ hzO (hwz ▸ hwW)⟩⟩
  exact h_eq ▸ hM.sdiff hO_open

private lemma exists_extension_of_closed_cover {Y : Type u} [TopologicalSpace Y]
    {X₁ X₂ : Set Y} (h₁ : IsAbsoluteNeighborhoodRetractForMetrizable ↥X₁)
    (h₂ : IsAbsoluteNeighborhoodRetractForMetrizable ↥X₂)
    (h₁₂ : IsAbsoluteNeighborhoodRetractForMetrizable ↥(X₁ ∩ X₂))
    {Z : Type v} [TopologicalSpace Z] [MetrizableSpace Z] {A : Set Z} (hA : IsClosed A)
    {M₁ M₂ : Set Z} (hM₁ : IsClosed M₁) (hM₂ : IsClosed M₂) (hMcov : M₁ ∪ M₂ = Set.univ)
    (f : C(A, Y)) (hf₁ : ∀ x : A, x.1 ∈ M₁ → f x ∈ X₁) (hf₂ : ∀ x : A, x.1 ∈ M₂ → f x ∈ X₂) :
    ∃ (U : Set Z) (_ : IsOpen U) (hAU : A ⊆ U) (F : C(U, Y)),
      ∀ x : A, F ⟨x.1, hAU x.2⟩ = f x := by
  let : MetricSpace Z := metrizableSpaceMetric Z
  let M₀ : Set Z := M₁ ∩ M₂
  have hM₀_cl : IsClosed M₀ := hM₁.inter hM₂
  have hA₀_cl : IsClosed ((Subtype.val : ↥M₀ → Z) ⁻¹' A) := hA.preimage continuous_subtype_val
  obtain ⟨U₀, hU₀_open, hAU₀, F₀, hF₀⟩ := h₁₂.exists_extension hA₀_cl
    ⟨fun x ↦ ⟨f ⟨x.1.1, x.2⟩, hf₁ ⟨x.1.1, x.2⟩ x.1.2.1, hf₂ ⟨x.1.1, x.2⟩ x.1.2.2⟩,
      (f.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _)).subtype_mk _⟩
  obtain ⟨V₀, hV₀_open, hAV₀, hclV₀⟩ := normal_exists_closure_subset hA₀_cl hU₀_open hAU₀
  let L : Set Z := Subtype.val '' closure V₀
  have hL_cl : IsClosed L := hM₀_cl.isClosedMap_subtype_val _ isClosed_closure
  have hL_M₀ : ∀ z ∈ L, z ∈ M₀ := by rintro _ ⟨u, -, rfl⟩; exact u.2
  have hL_mem : ∀ (z : Z) (hz : z ∈ M₀), z ∈ L → (⟨z, hz⟩ : ↥M₀) ∈ closure V₀ := by
    rintro z hz ⟨u, hu, hzeq⟩; exact (Subtype.ext hzeq.symm : (⟨z, hz⟩ : ↥M₀) = u) ▸ hu
  have hex_branch : ∀ (M : Set Z) (X' : Set Y), IsClosed M →
      IsAbsoluteNeighborhoodRetractForMetrizable ↥X' →
      (∀ x : A, x.1 ∈ M → f x ∈ X') → (∀ y : ↥(X₁ ∩ X₂), y.1 ∈ X') →
      ∃ (W : Set ↥M) (_ : IsOpen W) (hKW : (Subtype.val : ↥M → Z) ⁻¹' (A ∪ L) ⊆ W)
        (Fm : C(W, ↥X')),
        (∀ (m : ↥M) (hmA : m.1 ∈ A), (Fm ⟨m, hKW (Or.inl hmA)⟩ : Y) = f ⟨m.1, hmA⟩) ∧
        (∀ (m : ↥M) (hmL : m.1 ∈ L), (Fm ⟨m, hKW (Or.inr hmL)⟩ : Y) =
          (F₀ ⟨⟨m.1, hL_M₀ m.1 hmL⟩, hclV₀ (hL_mem m.1 (hL_M₀ m.1 hmL) hmL)⟩).1) :=
    fun M X' _ hX' hfM hsubX' ↦ by
      let K : Set ↥M := (Subtype.val : ↥M → Z) ⁻¹' (A ∪ L)
      let g_A : C((fun k : K ↦ k.1.1) ⁻¹' A, ↥X') :=
        ⟨fun c ↦ ⟨f ⟨c.1.1.1, c.2⟩, hfM ⟨c.1.1.1, c.2⟩ c.1.1.2⟩,
          (f.continuous.comp ((continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _⟩
      let g_L : C((fun k : K ↦ k.1.1) ⁻¹' L, ↥X') :=
        ⟨fun c ↦
          let u : ↥M₀ := ⟨c.1.1.1, hL_M₀ c.1.1.1 c.2⟩
          ⟨(F₀ ⟨u, hclV₀ (hL_mem c.1.1.1 u.2 c.2)⟩).1,
            hsubX' (F₀ ⟨u, hclV₀ (hL_mem c.1.1.1 u.2 c.2)⟩)⟩,
          ((continuous_subtype_val.comp F₀.continuous).comp (((continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk
            _)).subtype_mk _⟩
      obtain ⟨gm, hgm_A, hgm_L⟩ := continuous_pasting_of_isClosed
        (hA.preimage (continuous_subtype_val.comp continuous_subtype_val))
        (hL_cl.preimage (continuous_subtype_val.comp continuous_subtype_val))
        (Set.eq_univ_of_forall fun k ↦ k.2) g_A g_L fun k hkA hkL ↦
          Subtype.ext (congrArg Subtype.val (hF₀ ⟨⟨k.1.1, hL_M₀ k.1.1 hkL⟩, hkA⟩)).symm
      obtain ⟨W, hW_open, hKW, Fm, hFm⟩ :=
        hX'.exists_extension ((hA.union hL_cl).preimage continuous_subtype_val) gm
      exact ⟨W, hW_open, hKW, Fm,
        fun m hmA ↦ (congrArg Subtype.val (hFm ⟨m, Or.inl hmA⟩)).trans
          (congrArg Subtype.val (hgm_A ⟨m, Or.inl hmA⟩ hmA)),
        fun m hmL ↦ (congrArg Subtype.val (hFm ⟨m, Or.inr hmL⟩)).trans
          (congrArg Subtype.val (hgm_L ⟨m, Or.inr hmL⟩ hmL))⟩
  obtain ⟨W₁, hW₁_open, hKW₁, F₁, hF₁_A, hF₁_L⟩ := hex_branch M₁ X₁ hM₁ h₁ hf₁ fun y ↦ y.2.1
  obtain ⟨W₂, hW₂_open, hKW₂, F₂, hF₂_A, hF₂_L⟩ := hex_branch M₂ X₂ hM₂ h₂ hf₂ fun y ↦ y.2.2
  let U : Set Z :=
    (M₁ \ Subtype.val '' W₁)ᶜ ∩ (M₂ \ Subtype.val '' W₂)ᶜ ∩ (M₀ \ Subtype.val '' V₀)ᶜ
  have hU_open : IsOpen U :=
    ((isClosed_diff_subtype_image_of_isOpen hM₁ hW₁_open).isOpen_compl.inter
      (isClosed_diff_subtype_image_of_isOpen hM₂ hW₂_open).isOpen_compl).inter
      (isClosed_diff_subtype_image_of_isOpen hM₀_cl hV₀_open).isOpen_compl
  have hAU : A ⊆ U := fun z hz ↦
    ⟨⟨fun ⟨hz₁, hn⟩ ↦ hn ⟨⟨z, hz₁⟩, hKW₁ (Or.inl hz), rfl⟩,
      fun ⟨hz₂, hn⟩ ↦ hn ⟨⟨z, hz₂⟩, hKW₂ (Or.inl hz), rfl⟩⟩,
     fun ⟨hz₀, hn⟩ ↦ hn ⟨⟨z, hz₀⟩, hAV₀ hz, rfl⟩⟩
  have hU₁ : ∀ (u : U) (h₁ : u.1 ∈ M₁), (⟨u.1, h₁⟩ : ↥M₁) ∈ W₁ := fun u h₁ ↦ by
    by_contra hn
    exact u.2.1.1 ⟨h₁, fun ⟨w, hw, hweq⟩ ↦ hn ((Subtype.ext hweq.symm : ⟨u.1, h₁⟩ = w) ▸ hw)⟩
  have hU₂ : ∀ (u : U) (h₂ : u.1 ∈ M₂), (⟨u.1, h₂⟩ : ↥M₂) ∈ W₂ := fun u h₂ ↦ by
    by_contra hn
    exact u.2.1.2 ⟨h₂, fun ⟨w, hw, hweq⟩ ↦ hn ((Subtype.ext hweq.symm : ⟨u.1, h₂⟩ = w) ▸ hw)⟩
  have hMcov_mem : ∀ z : Z, z ∈ M₁ ∨ z ∈ M₂ := fun z ↦ by
    have hz : z ∈ Set.univ := mem_univ z; rwa [← hMcov] at hz
  let d₁ : C((Subtype.val : U → Z) ⁻¹' M₁, Y) :=
    ⟨fun d ↦ (F₁ ⟨⟨d.1.1, d.2⟩, hU₁ d.1 d.2⟩).1, continuous_subtype_val.comp (F₁.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _))⟩
  let d₂ : C((Subtype.val : U → Z) ⁻¹' M₂, Y) :=
    ⟨fun d ↦ (F₂ ⟨⟨d.1.1, d.2⟩, hU₂ d.1 d.2⟩).1, continuous_subtype_val.comp (F₂.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _))⟩
  obtain ⟨F, hF_l, hF_r⟩ := continuous_pasting_of_isClosed
    (hM₁.preimage continuous_subtype_val) (hM₂.preimage continuous_subtype_val)
    (Set.eq_univ_of_forall fun u ↦ hMcov_mem u.1) d₁ d₂ fun u hu₁ hu₂ ↦ by
      have huV₀ : u.1 ∈ Subtype.val '' V₀ := by by_contra hn; exact u.2.2 ⟨⟨hu₁, hu₂⟩, hn⟩
      exact (hF₁_L ⟨u.1, hu₁⟩ (image_mono subset_closure huV₀)).trans
        (hF₂_L ⟨u.1, hu₂⟩ (image_mono subset_closure huV₀)).symm
  refine ⟨U, hU_open, hAU, F, fun x ↦ ?_⟩
  rcases hMcov_mem x.1 with hx₁ | hx₂
  · exact (hF_l ⟨x.1, hAU x.2⟩ hx₁).trans (hF₁_A ⟨x.1, hx₁⟩ x.2)
  · exact (hF_r ⟨x.1, hAU x.2⟩ hx₂).trans (hF₂_A ⟨x.1, hx₂⟩ x.2)

/-- **Borsuk's closed gluing theorem**: if a metrizable space $X$ is covered by closed subsets
$X_1, X_2$ with $X_1, X_2, X_1 \cap X_2 \in \mathrm{ANR}(\mathfrak{M})$, then
$X \in \mathrm{ANR}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_of_isClosed_union {X : Type u}
    [TopologicalSpace X] [MetrizableSpace X] {X₁ X₂ : Set X} (hX₁_closed : IsClosed X₁)
    (hX₂_closed : IsClosed X₂) (hcov : X₁ ∪ X₂ = Set.univ)
    (h₁ : IsAbsoluteNeighborhoodRetractForMetrizable ↥X₁)
    (h₂ : IsAbsoluteNeighborhoodRetractForMetrizable ↥X₂)
    (h₁₂ : IsAbsoluteNeighborhoodRetractForMetrizable ↥(X₁ ∩ X₂)) :
    IsAbsoluteNeighborhoodRetractForMetrizable X := by
  have hcov_mem : ∀ y : X, y ∈ X₁ ∨ y ∈ X₂ := fun y ↦ by
    have hy : y ∈ Set.univ := mem_univ y; rwa [← hcov] at hy
  refine isAbsoluteNeighborhoodRetractForMetrizable_of_metrizableSpace_of_extensor fun Z _ _ A hA
    f ↦ ?_
  let : MetricSpace Z := metrizableSpaceMetric Z
  let A₁ : Set Z := Subtype.val '' (f ⁻¹' X₁)
  let A₂ : Set Z := Subtype.val '' (f ⁻¹' X₂)
  have hA₁_cl : IsClosed A₁ := hA.isClosedMap_subtype_val _ (hX₁_closed.preimage f.continuous)
  have hA₂_cl : IsClosed A₂ := hA.isClosedMap_subtype_val _ (hX₂_closed.preimage f.continuous)
  rcases A₁.eq_empty_or_nonempty with hA₁0 | hA₁_ne
  · have hf₂ : ∀ x : A, f x ∈ X₂ := fun x ↦ (hcov_mem (f x)).resolve_left fun hx₁ ↦ by
      have hm : x.1 ∈ A₁ := ⟨x, hx₁, rfl⟩; rwa [hA₁0] at hm
    obtain ⟨U, hU, hAU, F₂, hF₂⟩ :=
      h₂.exists_extension hA ⟨fun x ↦ ⟨f x, hf₂ x⟩, f.continuous.subtype_mk _⟩
    exact ⟨U, hU, hAU, ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ F₂,
      fun x ↦ congrArg Subtype.val (hF₂ x)⟩
  · rcases A₂.eq_empty_or_nonempty with hA₂0 | hA₂_ne
    · have hf₁ : ∀ x : A, f x ∈ X₁ := fun x ↦ (hcov_mem (f x)).resolve_right fun hx₂ ↦ by
        have hm : x.1 ∈ A₂ := ⟨x, hx₂, rfl⟩; rwa [hA₂0] at hm
      obtain ⟨U, hU, hAU, F₁, hF₁⟩ :=
        h₁.exists_extension hA ⟨fun x ↦ ⟨f x, hf₁ x⟩, f.continuous.subtype_mk _⟩
      exact ⟨U, hU, hAU, ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ F₁,
        fun x ↦ congrArg Subtype.val (hF₁ x)⟩
    · refine exists_extension_of_closed_cover h₁ h₂ h₁₂ hA
        (isClosed_le (continuous_infDist_pt (s := A₁)) (continuous_infDist_pt (s := A₂)))
        (isClosed_le (continuous_infDist_pt (s := A₂)) (continuous_infDist_pt (s := A₁)))
        (Set.eq_univ_of_forall fun z ↦ le_total (infDist z A₁) (infDist z A₂)) f
        (fun x hxM₁ ↦ by
          by_cases hx₁ : f x ∈ X₁; · exact hx₁
          have hxA₂ : x.1 ∈ A₂ := ⟨x, (hcov_mem (f x)).resolve_left hx₁, rfl⟩
          have hle : infDist x.1 A₁ ≤ infDist x.1 A₂ := hxM₁; rw [infDist_zero_of_mem hxA₂] at hle
          obtain ⟨x', hx'₁, hxeq⟩ := (hA₁_cl.mem_iff_infDist_zero hA₁_ne).mpr
            (le_antisymm hle infDist_nonneg)
          exact (Subtype.ext hxeq : x' = x) ▸ hx'₁)
        (fun x hxM₂ ↦ by
          by_cases hx₂ : f x ∈ X₂; · exact hx₂
          have hxA₁ : x.1 ∈ A₁ := ⟨x, (hcov_mem (f x)).resolve_right hx₂, rfl⟩
          have hle : infDist x.1 A₂ ≤ infDist x.1 A₁ := hxM₂; rw [infDist_zero_of_mem hxA₁] at hle
          obtain ⟨x', hx'₂, hxeq⟩ := (hA₂_cl.mem_iff_infDist_zero hA₂_ne).mpr
            (le_antisymm hle infDist_nonneg)
          exact (Subtype.ext hxeq : x' = x) ▸ hx'₂)

/-- Any finite union of closed convex subsets in a metrizable locally convex real TVS is in
$\mathrm{ANR}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_biUnion_of_isClosed_convex {E : Type u}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [MetrizableSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {ι : Type*} (s : Finset ι) {C : ι → Set E}
    (hC_closed : ∀ i ∈ s, IsClosed (C i)) (hC_conv : ∀ i ∈ s, Convex ℝ (C i)) :
    IsAbsoluteNeighborhoodRetractForMetrizable ↥(⋃ i ∈ s, C i) := by
  classical
  induction s using Finset.cons_induction generalizing C with
  | empty =>
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), C i) := by simp
    exact isAbsoluteNeighborhoodRetractForMetrizable_of_isEmpty _
  | cons a t hat ih =>
    let S : Set E := ⋃ i ∈ Finset.cons a t hat, C i
    let T : Set E := ⋃ i ∈ t, C i
    have hS_eq : S = C a ∪ T := by ext z; simp [S, T]
    have hsub₁ : C a ⊆ S := fun _ hz ↦ hS_eq.symm ▸ Or.inl hz
    have hsub₂ : T ⊆ S := fun _ hz ↦ hS_eq.symm ▸ Or.inr hz
    have ha_mem : a ∈ Finset.cons a t hat := Finset.mem_cons_self a t
    have h_inter_eq : ⋃ i ∈ t, (C a ∩ C i) = C a ∩ T := by ext z; simp [T]
    exact isAbsoluteNeighborhoodRetractForMetrizable_of_isClosed_union
      ((hC_closed a ha_mem).preimage continuous_subtype_val)
      ((isClosed_biUnion_finset fun i hi ↦ hC_closed i (Finset.mem_cons_of_mem hi)).preimage
        continuous_subtype_val)
      (Set.eq_univ_of_forall fun x ↦ (hS_eq ▸ x.2 : x.1 ∈ C a ∪ T))
      ((isAbsoluteNeighborhoodRetractForMetrizable_of_convex (hC_conv a ha_mem)).of_homeomorph
        (subtypePreimageHomeomorph hsub₁).symm)
      ((ih (fun i hi ↦ hC_closed i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hC_conv i (Finset.mem_cons_of_mem hi))).of_homeomorph
        (subtypePreimageHomeomorph hsub₂).symm)
      (((ih (C := fun i ↦ C a ∩ C i)
        (fun i hi ↦ (hC_closed a ha_mem).inter (hC_closed i (Finset.mem_cons_of_mem hi)))
        (fun i hi ↦ (hC_conv a ha_mem).inter (hC_conv i (Finset.mem_cons_of_mem hi)))).of_homeomorph
        (Homeomorph.setCongr h_inter_eq)).of_homeomorph
        (subtypePreimageHomeomorph (inter_subset_left.trans hsub₁)).symm)

/-- **Every finite simplicial realization is a metrizable ANR**. -/
theorem _root_.AbstractSimplicialComplex.isAbsoluteNeighborhoodRetractForMetrizable_realization
    {ι : Type u} [Finite ι] (K : AbstractSimplicialComplex ι) :
    IsAbsoluteNeighborhoodRetractForMetrizable K.Realization := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfin : K.faces.Finite := Set.toFinite K.faces
  let c : (ι →₀ ℝ) →ₗ[ℝ] (ι → ℝ) := Finsupp.lcoeFun
  let C : Finset ι → Set (ι → ℝ) := fun s ↦
    c '' convexHull ℝ (s.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ))
  have hC_closed : ∀ s ∈ hfin.toFinset, IsClosed (C s) := fun s _ ↦ by
    change IsClosed (c '' convexHull ℝ _); rw [c.image_convexHull]
    exact (((s.image fun v ↦ Finsupp.single v (1 : ℝ)).finite_toSet.image c).isCompact_convexHull
      ℝ).isClosed
  have h_range_eq : Set.range (fun x : K.Realization ↦ (x.1 : ι → ℝ)) =
      ⋃ s ∈ hfin.toFinset, C s := by
    ext y; simp only [Set.mem_range, Set.mem_iUnion]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨s, hs, hxh⟩ := (AbstractSimplicialComplex.mem_realization_iff (K := K)).mp hx
      exact ⟨s, hfin.mem_toFinset.mpr hs, x, hxh, rfl⟩
    · rintro ⟨s, hs, x, hxh, hcx⟩
      exact ⟨⟨x, (AbstractSimplicialComplex.mem_realization_iff (K := K)).mpr
        ⟨s, hfin.mem_toFinset.mp hs, hxh⟩⟩, hcx⟩
  exact ((isAbsoluteNeighborhoodRetractForMetrizable_biUnion_of_isClosed_convex hfin.toFinset
    hC_closed fun _ _ ↦ (convex_convexHull ℝ _).linear_image c).of_homeomorph
    (Homeomorph.setCongr h_range_eq).symm).of_homeomorph (K.realizationHomeomorphRange hfin).symm

/-- **Every contractible finite simplicial realization is a metrizable AR**. -/
theorem _root_.AbstractSimplicialComplex.isAbsoluteRetractForMetrizable_realization
    {ι : Type u} [Finite ι] (K : AbstractSimplicialComplex ι) [ContractibleSpace K.Realization] :
    IsAbsoluteRetractForMetrizable K.Realization :=
  K.isAbsoluteNeighborhoodRetractForMetrizable_realization
    |>.isAbsoluteRetractForMetrizable_of_contractibleSpace

/-! ### 4. Hanner's Local-ANR Theorem, Coverings, Pullbacks, and Finite Free Quotients -/

/-- Binary open union theorem for $\mathrm{ANR}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_of_isOpen_union {X : Type u}
    [TopologicalSpace X] [MetrizableSpace X] {U₁ U₂ : Set X} (hU₁_open : IsOpen U₁)
    (hU₂_open : IsOpen U₂) (hcov : U₁ ∪ U₂ = Set.univ)
    (h₁ : IsAbsoluteNeighborhoodRetractForMetrizable ↥U₁)
    (h₂ : IsAbsoluteNeighborhoodRetractForMetrizable ↥U₂) :
    IsAbsoluteNeighborhoodRetractForMetrizable X := by
  have hcov_mem : ∀ x : X, x ∈ U₁ ∨ x ∈ U₂ := fun x ↦ by
    have hx : x ∈ Set.univ := mem_univ x; rwa [← hcov] at hx
  refine isAbsoluteNeighborhoodRetractForMetrizable_of_metrizableSpace_of_extensor fun Z _ _ A hA
    f ↦ ?_
  let : MetricSpace Z := metrizableSpaceMetric Z
  have hdisj : Disjoint (Subtype.val '' (f ⁻¹' U₁ᶜ)) (Subtype.val '' (f ⁻¹' U₂ᶜ)) := by
    rw [disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hxeq⟩
    exact (hcov_mem (f x₁)).elim hx₁ ((Subtype.ext hxeq : x₂ = x₁) ▸ hx₂)
  obtain ⟨φ, hφ₁, hφ₂, -⟩ := exists_continuous_zero_one_of_isClosed
    (hA.isClosedMap_subtype_val _ (hU₁_open.isClosed_compl.preimage f.continuous))
    (hA.isClosedMap_subtype_val _ (hU₂_open.isClosed_compl.preimage f.continuous)) hdisj
  exact exists_extension_of_closed_cover h₁ h₂
    (isOpen_anr_of_subset (hU₁_open.inter hU₂_open) inter_subset_left h₁) hA
    (isClosed_le continuous_const φ.continuous) (isClosed_le φ.continuous continuous_const)
    (Set.eq_univ_of_forall fun z ↦ le_total (1 / 2 : ℝ) (φ z)) f
    (fun x hxM₁ ↦ by
      by_contra hx₁; have h0 : φ x.1 = 0 := hφ₁ ⟨x, hx₁, rfl⟩
      change (1 / 2 : ℝ) ≤ φ x.1 at hxM₁; linarith)
    (fun x hxM₂ ↦ by
      by_contra hx₂; have h1 : φ x.1 = 1 := hφ₂ ⟨x, hx₂, rfl⟩
      change φ x.1 ≤ 1 / 2 at hxM₂; linarith)

/-- Pairwise-disjoint open union theorem for $\mathrm{ANR}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_of_pairwise_disjoint_isOpen_iUnion
    {X : Type u} [TopologicalSpace X] [MetrizableSpace X] {ι : Type*} {U : ι → Set X}
    (hU_open : ∀ i, IsOpen (U i)) (hdisj : Pairwise (Disjoint on U))
    (hcov : (⋃ i, U i) = Set.univ)
    (h_anr : ∀ i, IsAbsoluteNeighborhoodRetractForMetrizable ↥(U i)) :
    IsAbsoluteNeighborhoodRetractForMetrizable X := by
  classical
  have hcov_mem : ∀ x : X, ∃ i, x ∈ U i := fun x ↦
    mem_iUnion.mp (by have hx : x ∈ Set.univ := mem_univ x; rwa [← hcov] at hx)
  refine isAbsoluteNeighborhoodRetractForMetrizable_of_metrizableSpace_of_extensor fun Z _ _ A hA
    f ↦ ?_
  let : MetricSpace Z := metrizableSpaceMetric Z
  let B : ι → Set Z := fun i ↦ Subtype.val '' (f ⁻¹' (U i)ᶜ)
  have hB_cl : ∀ i, IsClosed (B i) := fun i ↦
    hA.isClosedMap_subtype_val _ ((hU_open i).isClosed_compl.preimage f.continuous)
  let r_s : ι → Z → ℝ := fun i z ↦ if (B i).Nonempty then infDist z (B i) / 2 else 1
  let V : ι → Set Z := fun i ↦ ⋃ (x : A) (_ : f x ∈ U i), ball x.1 (r_s i x.1)
  have hV_open : ∀ i, IsOpen (V i) := fun _ ↦
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball
  have hAV : ∀ (i : ι) (x : A), f x ∈ U i → x.1 ∈ V i := fun i x hx ↦
    mem_iUnion₂.mpr ⟨x, hx, mem_ball_self <| by
      dsimp [r_s]; split_ifs with hne
      · refine half_pos (((hB_cl i).notMem_iff_infDist_pos hne).mp fun ⟨x', hx', hxeq⟩ ↦ ?_)
        exact hx' ((Subtype.ext hxeq : x' = x).symm ▸ hx)
      · exact one_pos⟩
  have hV_disj : Pairwise (Disjoint on V) := fun i j hij ↦
    disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      obtain ⟨x₁, hx₁, hz₁⟩ := mem_iUnion₂.mp hw₁
      obtain ⟨x₂, hx₂, hz₂⟩ := mem_iUnion₂.mp hw₂
      have hx₁_B₂ : x₁.1 ∈ B j := ⟨x₁, disjoint_left.mp (hdisj hij) hx₁, rfl⟩
      have hx₂_B₁ : x₂.1 ∈ B i := ⟨x₂, disjoint_left.mp (hdisj hij).symm hx₂, rfl⟩
      have hd₁ : dist w x₁.1 < infDist x₁.1 (B i) / 2 := by
        simpa [r_s, show (B i).Nonempty from ⟨x₂.1, hx₂_B₁⟩] using hz₁
      have hd₂ : dist w x₂.1 < infDist x₂.1 (B j) / 2 := by
        simpa [r_s, show (B j).Nonempty from ⟨x₁.1, hx₁_B₂⟩] using hz₂
      have hle₁ : infDist x₁.1 (B i) ≤ dist x₁.1 x₂.1 := infDist_le_dist_of_mem hx₂_B₁
      have hle₂ : infDist x₂.1 (B j) ≤ dist x₁.1 x₂.1 :=
        dist_comm x₂.1 x₁.1 ▸ infDist_le_dist_of_mem hx₁_B₂
      linarith [dist_comm w x₁.1 ▸ dist_triangle x₁.1 w x₂.1]
  let Ai : ∀ i, Set (V i) := fun i ↦ (Subtype.val : V i → Z) ⁻¹' A
  have hfi : ∀ (i : ι) (x : Ai i), f ⟨x.1.1, x.2⟩ ∈ U i := fun i x ↦ by
    obtain ⟨j, hj⟩ := hcov_mem (f ⟨x.1.1, x.2⟩)
    rcases eq_or_ne i j with rfl | hij; · exact hj
    exact False.elim (disjoint_left.mp (hV_disj hij) x.1.2 (hAV j ⟨x.1.1, x.2⟩ hj))
  have hex_i : ∀ i, ∃ (W : Set (V i)) (_ : IsOpen W) (hAW : Ai i ⊆ W) (F : C(W, ↥(U i))),
      ∀ x : Ai i, (F ⟨x.1, hAW x.2⟩ : X) = f ⟨x.1.1, x.2⟩ := fun i ↦ by
    obtain ⟨W, hW_open, hAW, F, hF⟩ := (h_anr i).exists_extension
      (hA.preimage continuous_subtype_val) ⟨fun x ↦ ⟨f ⟨x.1.1, x.2⟩, hfi i x⟩,
        (f.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          _)).subtype_mk _⟩
    exact ⟨W, hW_open, hAW, F, fun x ↦ congrArg Subtype.val (hF x)⟩
  choose W hW_open hAW F_i hF_i using hex_i
  let O : ι → Set Z := fun i ↦ Subtype.val '' W i
  have hO_open : ∀ i, IsOpen (O i) := fun i ↦ (hV_open i).isOpenMap_subtype_val _ (hW_open i)
  have hO_disj : Pairwise (Disjoint on O) := fun i j hij ↦
    (hV_disj hij).mono (by rintro _ ⟨v, -, rfl⟩; exact v.2) (by rintro _ ⟨v, -, rfl⟩; exact v.2)
  let O_tot : Set Z := ⋃ i, O i
  have hAO : A ⊆ O_tot := fun z hz ↦ by
    obtain ⟨i, hi⟩ := hcov_mem (f ⟨z, hz⟩)
    exact mem_iUnion.mpr ⟨i, ⟨z, hAV i ⟨z, hz⟩ hi⟩, hAW i hz, rfl⟩
  choose idx hidx using fun u : O_tot ↦ mem_iUnion.mp u.2
  have h_mem_W : ∀ (u : Z) (i : ι), u ∈ O i → ∃ (hv : u ∈ V i), (⟨u, hv⟩ : V i) ∈ W i := by
    rintro _ _ ⟨⟨_, hv⟩, hw, rfl⟩; exact ⟨hv, hw⟩
  let g_i : ∀ i, O i → X := fun i u ↦
    (F_i i ⟨⟨u.1, (h_mem_W u.1 i u.2).choose⟩, (h_mem_W u.1 i u.2).choose_spec⟩).1
  have hg_cont : ∀ i, Continuous (g_i i) := fun i ↦ continuous_subtype_val.comp
    ((F_i i).continuous.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _))
  let F_fun : O_tot → X := fun u ↦ g_i (idx u) ⟨u.1, hidx u⟩
  have hF_eq : ∀ (i : ι) (u : O_tot) (hu : u.1 ∈ O i), F_fun u = g_i i ⟨u.1, hu⟩ := fun i u hu ↦ by
    have hi : idx u = i := by by_contra hne; exact disjoint_left.mp (hO_disj hne) (hidx u) hu
    subst hi; rfl
  have hF_cont : Continuous F_fun := continuous_of_continuousOn_iUnion_of_isOpen
    (s := fun i ↦ (Subtype.val : O_tot → Z) ⁻¹' O i)
    (fun i ↦ continuousOn_iff_continuous_domRestrict.mpr
      (((hg_cont i).comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        fun v ↦ v.2)).congr fun ⟨v, hv⟩ ↦ (hF_eq i v hv).symm))
    (fun i ↦ (hO_open i).preimage continuous_subtype_val)
    (Set.eq_univ_of_forall fun u ↦ mem_iUnion.mpr ⟨idx u, hidx u⟩)
  refine ⟨O_tot, isOpen_iUnion hO_open, hAO, ⟨F_fun, hF_cont⟩, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hcov_mem (f x)
  have hxOi : x.1 ∈ O i := ⟨⟨x.1, hAV i x hi⟩, hAW i x.2, rfl⟩
  exact (hF_eq i ⟨x.1, hAO x.2⟩ hxOi).trans (hF_i i ⟨⟨x.1, (h_mem_W x.1 i hxOi).choose⟩, x.2⟩)

/-- Countable open union theorem for $\mathrm{ANR}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_of_nat_isOpen_iUnion {X : Type u}
    [TopologicalSpace X] [MetrizableSpace X] {W : ℕ → Set X} (hW_open : ∀ n, IsOpen (W n))
    (hcov : (⋃ n, W n) = Set.univ)
    (h_anr : ∀ n, IsAbsoluteNeighborhoodRetractForMetrizable ↥(W n)) :
    IsAbsoluteNeighborhoodRetractForMetrizable X := by
  classical
  let : MetricSpace X := metrizableSpaceMetric X
  have hcov_mem : ∀ x : X, ∃ n, x ∈ W n := fun x ↦
    mem_iUnion.mp (by have hx : x ∈ Set.univ := mem_univ x; rwa [← hcov] at hx)
  let U : ℕ → Set X := fun n ↦ ⋃ k ≤ n, W k
  have hU_open : ∀ n, IsOpen (U n) := fun _ ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hW_open k
  have hU_mono : Monotone U := fun _ _ hmn _ hx ↦ by
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx; exact mem_iUnion₂.mpr ⟨k, hk.trans hmn, hxk⟩
  have hU_anr : ∀ n, IsAbsoluteNeighborhoodRetractForMetrizable ↥(U n) := fun n ↦ by
    induction n with
    | zero => exact (h_anr 0).of_homeomorph (Homeomorph.setCongr (by ext x; simp [U])).symm
    | succ n ih =>
      have hUs : U (n + 1) = U n ∪ W (n + 1) := by
        ext x; simp only [U, mem_iUnion, mem_union, Nat.le_add_one_iff]
        exact ⟨fun ⟨k, hk, hxk⟩ ↦ hk.elim (fun h ↦ Or.inl ⟨k, h, hxk⟩) (fun h ↦ Or.inr (h ▸ hxk)),
          fun h ↦ h.elim (fun ⟨k, hk, hxk⟩ ↦ ⟨k, Or.inl hk, hxk⟩) (fun h ↦ ⟨n + 1, Or.inr rfl, h⟩)⟩
      have hsub₂ : W (n + 1) ⊆ U (n + 1) := fun _ hz ↦ mem_iUnion₂.mpr ⟨n + 1, le_rfl, hz⟩
      exact isAbsoluteNeighborhoodRetractForMetrizable_of_isOpen_union
        ((hU_open n).preimage continuous_subtype_val)
        ((hW_open (n + 1)).preimage continuous_subtype_val)
        (Set.eq_univ_of_forall fun x ↦ (hUs ▸ x.2 : x.1 ∈ U n ∪ W (n + 1)))
        (ih.of_homeomorph (subtypePreimageHomeomorph (hU_mono (Nat.le_succ n))).symm)
        ((h_anr (n + 1)).of_homeomorph (subtypePreimageHomeomorph hsub₂).symm)
  by_cases hex_univ : ∃ n, U n = Set.univ
  · obtain ⟨n, hn⟩ := hex_univ
    exact (hU_anr n).of_homeomorph ((Homeomorph.setCongr hn).trans (Homeomorph.Set.univ X))
  · push Not at hex_univ
    have hcompl_ne : ∀ n, (U n)ᶜ.Nonempty := fun n ↦ nonempty_compl.mpr (hex_univ n)
    let F : ℕ → Set X := fun n ↦ if n = 0 then ∅ else {x : X | 1 / (n : ℝ) ≤ infDist x (U n)ᶜ}
    have hF_closed : ∀ n, IsClosed (F n) := fun n ↦ by
      dsimp [F]; split_ifs; · exact isClosed_empty
      exact isClosed_le continuous_const (continuous_infDist_pt (s := (U n)ᶜ))
    have hF_sub_U : ∀ n, F n ⊆ U n := fun n x hx ↦ by
      dsimp [F] at hx; split_ifs at hx with hn0; · exact False.elim hx
      have hd_pos : 0 < infDist x (U n)ᶜ :=
        (by have := Nat.pos_of_ne_zero hn0; positivity : (0 : ℝ) < 1 / n).trans_le hx
      by_contra hx_not; linarith [infDist_zero_of_mem (mem_compl hx_not)]
    have hF_sub_int_succ : ∀ n, F n ⊆ interior (F (n + 1)) := fun n x hx ↦ by
      dsimp [F] at hx; split_ifs at hx with hn0; · exact False.elim hx
      refine interior_maximal
        (fun y hy ↦ by simp only [F, Nat.add_one_ne_zero, ↓reduceIte, mem_ofPred_eq]; exact hy.le)
        (isOpen_lt continuous_const (continuous_infDist_pt (s := (U (n + 1))ᶜ))) ?_
      change (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < infDist x (U (n + 1))ᶜ
      exact (one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
        (by exact_mod_cast Nat.lt_succ_self n)).trans_le (hx.trans
        (infDist_le_infDist_of_subset (compl_subset_compl.mpr (hU_mono (Nat.le_succ n)))
          (hcompl_ne (n + 1))))
    have hF_mono : Monotone F :=
      monotone_nat_of_le_succ fun n ↦ (hF_sub_int_succ n).trans interior_subset
    have hex_F : ∀ x : X, ∃ k, x ∈ F k := fun x ↦ by
      obtain ⟨k, hxk⟩ := hcov_mem x
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt
        (((hU_open k).isClosed_compl.notMem_iff_infDist_pos (hcompl_ne k)).mp
          (not_notMem.mpr (mem_iUnion₂.mpr ⟨k, le_rfl, hxk⟩)))
      let m := max (k + 1) (N + 1)
      refine ⟨m, ?_⟩; simp only [F, Nat.ne_of_gt (by omega : 0 < m), ↓reduceIte, mem_ofPred_eq]
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (le_max_right (k + 1) (N + 1) : N + 1 ≤ m))).trans
        (hN.le.trans (infDist_le_infDist_of_subset
          (compl_subset_compl.mpr (hU_mono (by omega : k ≤ m))) (hcompl_ne m)))
    let S_p : Fin 2 → ℕ → Set X := fun p j ↦ interior (F (2 * j + p.1 + 2)) \ F (2 * j + p.1)
    have hS_open : ∀ p j, IsOpen (S_p p j) := fun p j ↦
      isOpen_interior.sdiff (hF_closed (2 * j + p.1))
    have hS_disj : ∀ p, Pairwise (Disjoint on S_p p) := fun p ↦ by
      have hlt : ∀ ⦃i j : ℕ⦄, i < j → Disjoint (S_p p i) (S_p p j) := fun i j hij ↦
        disjoint_left.mpr fun _ hxi hxj ↦
          hxj.2 (hF_mono (by omega : 2 * i + p.1 + 2 ≤ 2 * j + p.1) (interior_subset hxi.1))
      exact fun i j hij ↦ (lt_or_gt_of_ne hij).elim (fun h ↦ hlt h) fun h ↦ (hlt h).symm
    have hS_anr : ∀ p, IsAbsoluteNeighborhoodRetractForMetrizable ↥(⋃ j, S_p p j) := fun p ↦
      isAbsoluteNeighborhoodRetractForMetrizable_of_pairwise_disjoint_isOpen_iUnion
        (fun j ↦ (hS_open p j).preimage continuous_subtype_val)
        (fun _ _ hij ↦ (hS_disj p hij).preimage _)
        (Set.eq_univ_of_forall fun x ↦ by
          obtain ⟨j, hj⟩ := mem_iUnion.mp x.2; exact mem_iUnion.mpr ⟨j, hj⟩)
        fun j ↦ (isOpen_anr_of_subset (hS_open p j)
          (sdiff_subset.trans (interior_subset.trans (hF_sub_U (2 * j + p.1 + 2))))
          (hU_anr (2 * j + p.1 + 2))).of_homeomorph
          (subtypePreimageHomeomorph (subset_iUnion (S_p p) j)).symm
    refine isAbsoluteNeighborhoodRetractForMetrizable_of_isOpen_union
      (isOpen_iUnion (hS_open 0)) (isOpen_iUnion (hS_open 1))
      (Set.eq_univ_of_forall fun x ↦ ?_) (hS_anr 0) (hS_anr 1)
    let k := Nat.find (hex_F x)
    have hk_mem : x ∈ F k := Nat.find_spec (hex_F x)
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0, F] at hk_mem
    have hk_int : x ∈ interior (F (k + 1)) := hF_sub_int_succ k hk_mem
    have hk_not : x ∉ F (k - 1) := Nat.find_min (hex_F x) (by omega)
    rcases Nat.even_or_odd (k - 1) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have h1 : k + 1 = 2 * j + (0 : Fin 2).1 + 2 := by change k + 1 = 2 * j + 0 + 2; omega
      have h2 : k - 1 = 2 * j + (0 : Fin 2).1 := by change k - 1 = 2 * j + 0; omega
      exact Or.inl <| mem_iUnion.mpr ⟨j, h1 ▸ hk_int, h2 ▸ hk_not⟩
    · have h1 : k + 1 = 2 * j + (1 : Fin 2).1 + 2 := by change k + 1 = 2 * j + 1 + 2; omega
      have h2 : k - 1 = 2 * j + (1 : Fin 2).1 := by change k - 1 = 2 * j + 1; omega
      exact Or.inr <| mem_iUnion.mpr ⟨j, h1 ▸ hk_int, h2 ▸ hk_not⟩

/-- **Hanner's theorem**: a metrizable space $X$ is in $\mathrm{ANR}(\mathfrak{M})$ if and only if
every point of $X$ admits an open neighborhood in $\mathrm{ANR}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_iff_forall_exists_isOpen {X : Type u}
    [TopologicalSpace X] [MetrizableSpace X] :
    IsAbsoluteNeighborhoodRetractForMetrizable X ↔
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsAbsoluteNeighborhoodRetractForMetrizable ↥U := by
  classical
  refine ⟨fun hX x ↦ ⟨Set.univ, isOpen_univ, mem_univ x,
      hX.of_homeomorph (Homeomorph.Set.univ X).symm⟩, fun hloc ↦ ?_⟩
  let : MetricSpace X := metrizableSpaceMetric X
  choose U hU_open hxU hU_anr using hloc
  obtain ⟨_, _⟩ := exists_wellFoundedLT X
  have hcov_U : ∀ x : X, {i : X | x ∈ U i}.Nonempty := fun x ↦ ⟨x, hxU x⟩
  let D : ℕ → X → Set X := fun n i ↦
    {x : X | ball x (3 * (2⁻¹ : ℝ) ^ n) ⊆ U i ∧ ∀ j, j < i → x ∉ U j}
  let V : ℕ → X → Set X := fun n i ↦ ⋃ x ∈ D n i, ball x ((2⁻¹ : ℝ) ^ n)
  have hV_open : ∀ n i, IsOpen (V n i) := fun _ _ ↦ isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hV_sub : ∀ n i, V n i ⊆ U i := fun n i y hy ↦ by
    obtain ⟨x, ⟨hball, -⟩, hyx⟩ := mem_iUnion₂.mp hy
    have hpow : (0 : ℝ) < (2⁻¹ : ℝ) ^ n := by positivity
    exact hball (mem_ball.mpr ((mem_ball.mp hyx).trans (by linarith)))
  have hV_disj : ∀ n, Pairwise (Disjoint on V n) := fun n ↦ by
    have hlt : ∀ ⦃i j : X⦄, i < j → Disjoint (V n i) (V n j) := fun i j hij ↦
      disjoint_left.mpr fun z hzi hzj ↦ by
        obtain ⟨x₁, ⟨hball₁, -⟩, hzx₁⟩ := mem_iUnion₂.mp hzi
        obtain ⟨x₂, ⟨-, hmin₂⟩, hzx₂⟩ := mem_iUnion₂.mp hzj
        refine hmin₂ i hij (hball₁ (mem_ball.mpr ?_))
        have hpow : (0 : ℝ) < (2⁻¹ : ℝ) ^ n := by positivity
        linarith [mem_ball.mp hzx₁, mem_ball.mp hzx₂, dist_comm z x₂ ▸ dist_triangle x₂ z x₁]
    exact fun i j hij ↦ (lt_or_gt_of_ne hij).elim (fun h ↦ hlt h) fun h ↦ (hlt h).symm
  have hW_cov : (⋃ n, ⋃ i, V n i) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    let i₀ : X := wellFounded_lt.min {i : X | x ∈ U i} (hcov_U x)
    obtain ⟨ε, hε_pos, hball_ε⟩ := Metric.isOpen_iff.mp (hU_open i₀) x
      (wellFounded_lt.min_mem {i : X | x ∈ U i} (hcov_U x))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε_pos (by norm_num : (0 : ℝ) < 3))
      (by norm_num : (2⁻¹ : ℝ) < 1)
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨i₀, mem_iUnion₂.mpr ⟨x,
      ⟨(ball_subset_ball (by linarith)).trans hball_ε,
        fun j hj hxj ↦ wellFounded_lt.not_lt_min {i : X | x ∈ U i} hxj hj⟩,
      mem_ball_self (by positivity)⟩⟩⟩
  refine isAbsoluteNeighborhoodRetractForMetrizable_of_nat_isOpen_iUnion
    (fun n ↦ isOpen_iUnion (hV_open n)) hW_cov fun n ↦
    isAbsoluteNeighborhoodRetractForMetrizable_of_pairwise_disjoint_isOpen_iUnion
      (fun i ↦ (hV_open n i).preimage continuous_subtype_val)
      (fun _ _ hij ↦ (hV_disj n hij).preimage _)
      (Set.eq_univ_of_forall fun z ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp z.2; exact mem_iUnion.mpr ⟨i, hi⟩)
      fun i ↦ (isOpen_anr_of_subset (hV_open n i) (hV_sub n i) (hU_anr i)).of_homeomorph
        (subtypePreimageHomeomorph (subset_iUnion (V n) i)).symm

/-- Arbitrary open union theorem for $\mathrm{ANR}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_of_isOpen_iUnion {X : Type u}
    [TopologicalSpace X] [MetrizableSpace X] {ι : Type*} {U : ι → Set X}
    (hU_open : ∀ i, IsOpen (U i)) (hcov : (⋃ i, U i) = Set.univ)
    (h_anr : ∀ i, IsAbsoluteNeighborhoodRetractForMetrizable ↥(U i)) :
    IsAbsoluteNeighborhoodRetractForMetrizable X :=
  isAbsoluteNeighborhoodRetractForMetrizable_iff_forall_exists_isOpen.mpr fun x ↦
    let ⟨i, hi⟩ := mem_iUnion.mp (by have hx : x ∈ Set.univ := mem_univ x; rwa [← hcov] at hx)
    ⟨U i, hU_open i, hi, h_anr i⟩

/-- Local homeomorphism pullback of $\mathrm{ANR}(\mathfrak{M})$. -/
theorem _root_.IsLocalHomeomorph.isAbsoluteNeighborhoodRetractForMetrizable {X : Type u}
    {Y : Type v} [TopologicalSpace X] [MetrizableSpace X] [TopologicalSpace Y] {p : X → Y}
    (hp : IsLocalHomeomorph p) (hY : IsAbsoluteNeighborhoodRetractForMetrizable Y) :
    IsAbsoluteNeighborhoodRetractForMetrizable X :=
  isAbsoluteNeighborhoodRetractForMetrizable_iff_forall_exists_isOpen.mpr fun x ↦ by
    obtain ⟨e, hx, rfl⟩ := hp x
    exact ⟨e.source, e.open_source, hx,
      (e.open_target.isAbsoluteNeighborhoodRetractForMetrizable hY).of_homeomorph
        e.toHomeomorphSourceTarget.symm⟩

/-- Surjective local homeomorphism invariance of $\mathrm{ANR}(\mathfrak{M})$ between metrizable
spaces. -/
theorem _root_.IsLocalHomeomorph.isAbsoluteNeighborhoodRetractForMetrizable_iff_of_surjective
    {X : Type u} {Y : Type v} [TopologicalSpace X] [MetrizableSpace X] [TopologicalSpace Y]
    [MetrizableSpace Y] {p : X → Y} (hp : IsLocalHomeomorph p) (hsurj : Function.Surjective p) :
    IsAbsoluteNeighborhoodRetractForMetrizable X ↔
      IsAbsoluteNeighborhoodRetractForMetrizable Y := by
  refine ⟨fun hX ↦ isAbsoluteNeighborhoodRetractForMetrizable_iff_forall_exists_isOpen.mpr
    fun y ↦ ?_, hp.isAbsoluteNeighborhoodRetractForMetrizable⟩
  obtain ⟨x, rfl⟩ := hsurj y; obtain ⟨e, hx, rfl⟩ := hp x
  exact ⟨e.target, e.open_target, e.map_source hx,
    (e.open_source.isAbsoluteNeighborhoodRetractForMetrizable hX).of_homeomorph
      e.toHomeomorphSourceTarget⟩

/-- Covering map pullback of $\mathrm{ANR}(\mathfrak{M})$ on metrizable total spaces. -/
theorem _root_.IsCoveringMap.isAbsoluteNeighborhoodRetractForMetrizable {E : Type u} {B : Type v}
    [TopologicalSpace E] [MetrizableSpace E] [TopologicalSpace B] {π : E → B}
    (hπ : IsCoveringMap π) (hB : IsAbsoluteNeighborhoodRetractForMetrizable B) :
    IsAbsoluteNeighborhoodRetractForMetrizable E :=
  hπ.isLocalHomeomorph.isAbsoluteNeighborhoodRetractForMetrizable hB

/-- Surjective covering map invariance of $\mathrm{ANR}(\mathfrak{M})$ between metrizable spaces. -/
theorem _root_.IsCoveringMap.isAbsoluteNeighborhoodRetractForMetrizable_iff_of_surjective
    {E : Type u} {B : Type v} [TopologicalSpace E] [MetrizableSpace E] [TopologicalSpace B]
    [MetrizableSpace B] {π : E → B} (hπ : IsCoveringMap π) (hsurj : Function.Surjective π) :
    IsAbsoluteNeighborhoodRetractForMetrizable E ↔ IsAbsoluteNeighborhoodRetractForMetrizable B :=
  hπ.isLocalHomeomorph.isAbsoluteNeighborhoodRetractForMetrizable_iff_of_surjective hsurj

/-- **Pullback covering stability of $\mathrm{ANR}(\mathfrak{M})$**: if $\pi : A \to B$ is a
covering map with metrizable $A$, $r : N \to B$ is continuous, and
$N \in \mathrm{ANR}(\mathfrak{M})$, then `Function.Pullback π r` is in
$\mathrm{ANR}(\mathfrak{M})$. -/
theorem _root_.IsCoveringMap.isAbsoluteNeighborhoodRetractForMetrizable_pullback {A : Type u}
    {B : Type v} {N : Type w} [TopologicalSpace A] [MetrizableSpace A] [TopologicalSpace B]
    [TopologicalSpace N] {π : A → B} {r : N → B} (hπ : IsCoveringMap π) (hr : Continuous r)
    (hN : IsAbsoluteNeighborhoodRetractForMetrizable N) :
    IsAbsoluteNeighborhoodRetractForMetrizable (Function.Pullback π r) := by
  have : MetrizableSpace N := hN.metrizableSpace
  have : MetrizableSpace (Function.Pullback π r) := IsEmbedding.subtypeVal.metrizableSpace
  exact (hπ.pullback_snd hr).isAbsoluteNeighborhoodRetractForMetrizable hN

/-- Every free action of a finite group $G$ by continuous transformations on a Hausdorff space $A$
makes `Quotient.mk'' : A → MulAction.orbitRel.Quotient G A` a quotient covering map. -/
theorem isQuotientCoveringMap_orbitRelQuotient_of_free {G : Type u} {A : Type v} [Group G]
    [Finite G] [TopologicalSpace A] [T2Space A] [MulAction G A] [ContinuousConstSMul G A]
    (hfree : ∀ (g : G) (x : A), g • x = x → g = 1) :
    IsQuotientCoveringMap (Quotient.mk'' : A → MulAction.orbitRel.Quotient G A) G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint e := by
    classical
    let _ : Fintype G := Fintype.ofFinite G
    let S : Finset G := Finset.univ.filter fun g : G ↦ g ≠ 1
    choose U_sep V_sep hU_sep hV_sep heU hgV hUV_disj using fun g : S ↦
      t2_separation (fun hge ↦ (Finset.mem_filter.mp g.2).2 (hfree g.1 e hge.symm))
    let W : Set A := ⋂ g : S, U_sep g ∩ (g.1 • ·) ⁻¹' V_sep g
    refine ⟨W, (isOpen_iInter_of_finite fun g ↦
      (hU_sep g).inter ((hV_sep g).preimage (continuous_const_smul g.1))).mem_nhds
      (mem_iInter.mpr fun g ↦ ⟨heU g, hgV g⟩), fun g hne ↦ ?_⟩
    by_contra hg1
    let gs : S := ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg1⟩⟩
    obtain ⟨_, ⟨x, hxW, rfl⟩, hgxW⟩ := hne
    exact disjoint_left.mp (hUV_disj gs) (mem_iInter.mp hgxW gs).1 (mem_iInter.mp hxW gs).2

/-- Every free continuous action of a finite group $G$ on a Hausdorff space $A$ makes
`Quotient.mk'' : A → MulAction.orbitRel.Quotient G A` a covering map. -/
theorem isCoveringMap_orbitRelQuotient_of_free {G : Type u} {A : Type v} [Group G] [Finite G]
    [TopologicalSpace A] [T2Space A] [MulAction G A] [ContinuousConstSMul G A]
    (hfree : ∀ (g : G) (x : A), g • x = x → g = 1) :
    IsCoveringMap (Quotient.mk'' : A → MulAction.orbitRel.Quotient G A) :=
  (isQuotientCoveringMap_orbitRelQuotient_of_free hfree).isCoveringMap

/-- Orbit space of a metrizable space under a continuous finite-group action is metrizable. -/
theorem metrizableSpace_orbitRelQuotient_of_finite (G : Type u) {A : Type v} [Group G] [Finite G]
    [TopologicalSpace A] [MetrizableSpace A] [MulAction G A] [ContinuousConstSMul G A] :
    MetrizableSpace (MulAction.orbitRel.Quotient G A) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G A :=
    ⟨continuous_prod_of_discrete_left.mpr fun g ↦ continuous_const_smul g⟩
  exact PaperLib.MulAction.metrizableSpace_orbitRelQuotient

/-- **Finite free group quotient theorem for $\mathrm{ANR}(\mathfrak{M})$**. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_orbitRelQuotient_iff_of_free {G : Type u}
    {A : Type v} [Group G] [Finite G] [TopologicalSpace A] [MetrizableSpace A] [MulAction G A]
    [ContinuousConstSMul G A] (hfree : ∀ (g : G) (x : A), g • x = x → g = 1) :
    IsAbsoluteNeighborhoodRetractForMetrizable (MulAction.orbitRel.Quotient G A) ↔
      IsAbsoluteNeighborhoodRetractForMetrizable A := by
  have : MetrizableSpace (MulAction.orbitRel.Quotient G A) :=
    metrizableSpace_orbitRelQuotient_of_finite G
  exact ((isCoveringMap_orbitRelQuotient_of_free
    hfree).isAbsoluteNeighborhoodRetractForMetrizable_iff_of_surjective
      Quotient.mk''_surjective).symm

/-- Orbit quotient of an $\mathrm{ANR}(\mathfrak{M})$ by a free continuous finite-group action is in
$\mathrm{ANR}(\mathfrak{M})$. -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.orbitRelQuotient_of_free {G : Type u}
    {A : Type v} [Group G] [Finite G] [TopologicalSpace A] [MulAction G A]
    [ContinuousConstSMul G A] (hA : IsAbsoluteNeighborhoodRetractForMetrizable A)
    (hfree : ∀ (g : G) (x : A), g • x = x → g = 1) :
    IsAbsoluteNeighborhoodRetractForMetrizable (MulAction.orbitRel.Quotient G A) := by
  have : MetrizableSpace A := hA.metrizableSpace
  exact (isAbsoluteNeighborhoodRetractForMetrizable_orbitRelQuotient_iff_of_free hfree).mpr hA

/-! ### 5. Domain-Authentic Nontrivial Positive and Negative Witnesses -/

/-- Every discrete space is in $\mathrm{ANR}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_of_discrete (X : Type u)
    [TopologicalSpace X] [DiscreteTopology X] :
    IsAbsoluteNeighborhoodRetractForMetrizable X :=
  isAbsoluteNeighborhoodRetractForMetrizable_iff_forall_exists_isOpen.mpr fun x ↦
    ⟨{x}, isOpen_discrete {x}, mem_singleton x,
      (isAbsoluteNeighborhoodRetractForMetrizable_of_convex
        (convex_singleton (0 : ℝ))).of_homeomorph
        { toFun := fun _ ↦ ⟨x, mem_singleton x⟩, invFun := fun _ ↦ ⟨0, mem_singleton 0⟩
          left_inv := fun y ↦ Subtype.ext (mem_singleton_iff.mp y.2).symm
          right_inv := fun y ↦ Subtype.ext (mem_singleton_iff.mp y.2).symm
          continuous_toFun := continuous_const, continuous_invFun := continuous_const }⟩

/-- The discrete two-point space `Bool` is in $\mathrm{ANR}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_bool :
    IsAbsoluteNeighborhoodRetractForMetrizable Bool :=
  isAbsoluteNeighborhoodRetractForMetrizable_of_discrete Bool

/-- Nontrivial positive witness separating $\mathrm{ANR}(\mathfrak{M})$ from
$\mathrm{AR}(\mathfrak{M})$. -/
theorem exists_nontrivial_isAbsoluteNeighborhoodRetractForMetrizable_not_ar :
    ∃ (Y : Type) (tY : TopologicalSpace Y),
      Nontrivial Y ∧ @IsAbsoluteNeighborhoodRetractForMetrizable Y tY ∧
        ¬ @IsAbsoluteRetractForMetrizable Y tY :=
  ⟨Bool, inferInstance, inferInstance,
    isAbsoluteNeighborhoodRetractForMetrizable_bool, not_isAbsoluteRetractForMetrizable_bool⟩

/-- The harmonic compactum $\{0\} \cup \{1 / (n + 1) : n \in \mathbb{N}\} \subseteq \mathbb{R}$. -/
noncomputable def harmonicCompactum : Set ℝ :=
  insert 0 (Set.range fun n : ℕ ↦ (1 : ℝ) / (n + 1))

lemma harmonicCompactum_def :
    harmonicCompactum = insert 0 (Set.range fun n : ℕ ↦ (1 : ℝ) / (n + 1)) := rfl

@[simp, grind =] lemma mem_harmonicCompactum_iff (x : ℝ) :
    x ∈ harmonicCompactum ↔ x = 0 ∨ ∃ n : ℕ, (1 : ℝ) / (n + 1) = x := by
  simp [harmonicCompactum_def]

instance instNontrivialHarmonicCompactum : Nontrivial ↥harmonicCompactum :=
  ⟨⟨0, Or.inl rfl⟩, ⟨1, Or.inr ⟨0, by norm_num⟩⟩, fun h ↦ by
    have : (0 : ℝ) = 1 := congrArg Subtype.val h; norm_num at this⟩

/-- `harmonicCompactum` is a compact subset of $\mathbb{R}$. -/
theorem isCompact_harmonicCompactum : IsCompact harmonicCompactum :=
  tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range

/-- `harmonicCompactum` is a closed subset of $\mathbb{R}$. -/
theorem isClosed_harmonicCompactum : IsClosed harmonicCompactum :=
  isCompact_harmonicCompactum.isClosed

/-- **Concrete negative theorem**: `harmonicCompactum` is a compact metrizable space not in
$\mathrm{ANR}(\mathfrak{M})$. -/
theorem not_isAbsoluteNeighborhoodRetractForMetrizable_harmonicCompactum :
    ¬ IsAbsoluteNeighborhoodRetractForMetrizable ↥harmonicCompactum := by
  classical
  intro h_anr
  obtain ⟨U, hU_open, hrangeU, r, hr⟩ :=
    h_anr.2 isClosed_harmonicCompactum.isClosedEmbedding_subtypeVal
  obtain ⟨ε, hε_pos, hballU⟩ := Metric.isOpen_iff.mp hU_open 0 (hrangeU ⟨⟨0, Or.inl rfl⟩, rfl⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε_pos
  let a : ℝ := 1 / ((n + 2 : ℕ) : ℝ)
  let b : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := by positivity
  have hab : a < b :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.lt_succ_self (n + 1))
  have hb_lt_ε : b < ε := by simpa [b, Nat.cast_add, Nat.cast_one] using hn
  have hIcc_U : Set.Icc a b ⊆ U := fun t ht ↦ hballU <| mem_ball.mpr <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos.trans_le ht.1)]; exact ht.2.trans_lt hb_lt_ε
  let g : ℝ → ℝ := fun t ↦ if ht : t ∈ U then (r ⟨t, ht⟩).1 else 0
  have hg_mem : ∀ t (ht : t ∈ U), g t = (r ⟨t, ht⟩).1 := fun _ ht ↦ dite_eq_left ht
  have hg_u : ContinuousOn g U := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp r.continuous).congr fun ⟨t, ht⟩ ↦ (hg_mem t ht).symm)
  have hga : g a = a := (hg_mem a (hIcc_U ⟨le_rfl, hab.le⟩)).trans <| congrArg Subtype.val <|
    hr ⟨a, Or.inr ⟨n + 1, by simp [a, Nat.cast_add, Nat.cast_one, add_assoc]; norm_num⟩⟩
  have hgb : g b = b := (hg_mem b (hIcc_U ⟨hab.le, le_rfl⟩)).trans <| congrArg Subtype.val <|
    hr ⟨b, Or.inr ⟨n, by simp [b, Nat.cast_add, Nat.cast_one]⟩⟩
  let m : ℝ := (a + b) / 2
  have hm_eq : m = (a + b) / 2 := rfl
  have ha_lt_m : a < m := by linarith
  have hm_lt_b : m < b := by linarith
  obtain ⟨c, hc_Icc, hgc⟩ := intermediate_value_Icc hab.le (hg_u.mono hIcc_U)
    (by rw [hga, hgb]; exact ⟨ha_lt_m.le, hm_lt_b.le⟩)
  have hm_mem : m ∈ harmonicCompactum :=
    ((hg_mem c (hIcc_U hc_Icc)).symm.trans hgc) ▸ (r ⟨c, hIcc_U hc_Icc⟩).2
  rcases (mem_harmonicCompactum_iff m).mp hm_mem with hm0 | ⟨k, hk⟩
  · linarith
  · rw [← hk] at ha_lt_m hm_lt_b
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk1 : k + 1 < n + 2 := by
      exact_mod_cast (one_div_lt_one_div (by positivity) hk_pos).mp ha_lt_m
    have hk2 : n + 1 < k + 1 := by
      exact_mod_cast (one_div_lt_one_div hk_pos (by positivity)).mp hm_lt_b
    omega

/-- Nontrivial compact metrizable negative witness for
`TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable`. -/
theorem exists_nontrivial_not_isAbsoluteNeighborhoodRetractForMetrizable :
    ∃ (Y : Type) (tY : TopologicalSpace Y),
      Nontrivial Y ∧ @MetrizableSpace Y tY ∧ @CompactSpace Y tY ∧
        ¬ @IsAbsoluteNeighborhoodRetractForMetrizable Y tY :=
  ⟨↥harmonicCompactum, inferInstance, inferInstance, inferInstance,
    isCompact_iff_compactSpace.mp isCompact_harmonicCompactum,
    not_isAbsoluteNeighborhoodRetractForMetrizable_harmonicCompactum⟩

end TopologicalSpace
