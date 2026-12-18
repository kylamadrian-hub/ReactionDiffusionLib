module

public import PaperLib.Analysis.Holder.BoundaryRescaling

import TauCeti.Topology.MetricSpace.Holder

/-!
# Two-Boundary Splitting and Gluing on Perforated `C^{1,α}` Domains

This module builds continuous linear splitting and gluing equivalences between
`frontier (Ωo \ closure Ωi)` and `frontier Ωo × frontier Ωi` on `TauCeti.HolderSpace` and
`HolderPotential.BoundaryC1Holder` whenever `closure Ωi ⊆ Ωo` for bounded `C^1` / `C^{1,α}` domains.

## Main declarations

* `HolderPotential.frontier_outer_subset`, `HolderPotential.frontier_inner_subset`:
  inclusions of `frontier Ωo` and `frontier Ωi` into `frontier (Ωo \ closure Ωi)`.
* `HolderPotential.holderTwoBoundaryCLE`: continuous linear equivalence
  `HolderSpace α (frontier (Ωo \ closure Ωi)) Y ≃L[ℝ] HolderSpace α (frontier Ωo) Y × ...`.
* `HolderPotential.BoundaryC1Holder.twoBoundaryCLE`: continuous linear equivalence
  `BoundaryC1Holder α (Ωo \ closure Ωi) ≃L[ℝ] BoundaryC1Holder α Ωo × BoundaryC1Holder α Ωi`.
* `HolderPotential.exists_nontrivial_twoBoundary_and_rescaled_ball`: non-degenerate witness on
  nested concentric balls `ball 0 1 ⊆ ball 0 2`.

## Source correspondence

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapter 6.
-/

public section

noncomputable section

namespace HolderPotential

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

section TwoBoundaryGluing

/-- When `closure Ωi ⊆ Ωo` for `C^1` domains, `frontier Ωo ⊆ frontier (Ωo \ closure Ωi)`. -/
theorem frontier_outer_subset {n : ℕ} {hn : 0 < n}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo : TauCeti.PDE.IsC1Domain hn Ωo)
    (hΩi : TauCeti.PDE.IsC1Domain hn Ωi) (hcl : closure Ωi ⊆ Ωo) :
    frontier Ωo ⊆ frontier (Ωo \ closure Ωi) := by
  rw [frontier_sdiff_closure_of_isC1Domain hΩo hΩi hcl]; exact subset_union_left

/-- When `closure Ωi ⊆ Ωo` for `C^1` domains, `frontier Ωi ⊆ frontier (Ωo \ closure Ωi)`. -/
theorem frontier_inner_subset {n : ℕ} {hn : 0 < n}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo : TauCeti.PDE.IsC1Domain hn Ωo)
    (hΩi : TauCeti.PDE.IsC1Domain hn Ωi) (hcl : closure Ωi ⊆ Ωo) :
    frontier Ωi ⊆ frontier (Ωo \ closure Ωi) := by
  rw [frontier_sdiff_closure_of_isC1Domain hΩo hΩi hcl]; exact subset_union_right

private lemma mem_frontier_sdiff_closure_iff {n : ℕ} {hn : 0 < n}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo : TauCeti.PDE.IsC1Domain hn Ωo)
    (hΩi : TauCeti.PDE.IsC1Domain hn Ωi) (hcl : closure Ωi ⊆ Ωo)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ frontier (Ωo \ closure Ωi) ↔ x ∈ frontier Ωo ∨ x ∈ frontier Ωi := by
  rw [frontier_sdiff_closure_of_isC1Domain hΩo hΩi hcl, mem_union]

private lemma lipschitzWith_inclusion {X : Type*} [PseudoMetricSpace X] {s t : Set X}
    (hst : s ⊆ t) : LipschitzWith 1 (Set.inclusion hst) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by change dist a.1 b.1 ≤ 1 * dist a.1 b.1; rw [one_mul]

private def twoBoundaryGlueFun {n : ℕ} {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (Ωo Ωi : Set (EuclideanSpace ℝ (Fin n)))
    (p : TauCeti.HolderSpace α (frontier Ωo) Y × TauCeti.HolderSpace α (frontier Ωi) Y)
    (x : frontier (Ωo \ closure Ωi)) : Y := by
  classical
  exact if hx : x.1 ∈ frontier Ωo then p.1 ⟨x.1, hx⟩ else
    if hx' : x.1 ∈ frontier Ωi then p.2 ⟨x.1, hx'⟩ else 0

private lemma twoBoundaryGlueFun_of_outer {n : ℕ} {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (p : TauCeti.HolderSpace α (frontier Ωo) Y × TauCeti.HolderSpace α (frontier Ωi) Y)
    {x : frontier (Ωo \ closure Ωi)} (hx : x.1 ∈ frontier Ωo) :
    twoBoundaryGlueFun Ωo Ωi p x = p.1 ⟨x.1, hx⟩ := by
  classical dsimp only [twoBoundaryGlueFun]; simp [hx]

private lemma twoBoundaryGlueFun_of_inner {n : ℕ} {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hΩo : TauCeti.PDE.IsC1Domain hn Ωo) (hcl : closure Ωi ⊆ Ωo)
    (p : TauCeti.HolderSpace α (frontier Ωo) Y × TauCeti.HolderSpace α (frontier Ωi) Y)
    {x : frontier (Ωo \ closure Ωi)} (hx : x.1 ∈ frontier Ωi) :
    twoBoundaryGlueFun Ωo Ωi p x = p.2 ⟨x.1, hx⟩ := by
  have hno : x.1 ∉ frontier Ωo :=
    fun ho ↦ (disjoint_frontier_of_closure_subset_open hΩo.isOpen hcl).le_bot ⟨ho, hx⟩
  classical dsimp only [twoBoundaryGlueFun]; simp [hno, hx]

private lemma norm_twoBoundaryGlueFun_le {n : ℕ} {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hΩo : TauCeti.PDE.IsC1Domain hn Ωo) (hΩi : TauCeti.PDE.IsC1Domain hn Ωi)
    (hcl : closure Ωi ⊆ Ωo)
    (p : TauCeti.HolderSpace α (frontier Ωo) Y × TauCeti.HolderSpace α (frontier Ωi) Y)
    (x : frontier (Ωo \ closure Ωi)) :
    ‖twoBoundaryGlueFun Ωo Ωi p x‖ ≤ ‖p‖ := by
  rcases (mem_frontier_sdiff_closure_iff hΩo hΩi hcl).mp x.2 with hxo | hxi
  · rw [twoBoundaryGlueFun_of_outer p hxo]
    exact (p.1.norm_apply_le ⟨x.1, hxo⟩).trans (le_max_left _ _)
  · rw [twoBoundaryGlueFun_of_inner hn hΩo hcl p hxi]
    exact (p.2.norm_apply_le ⟨x.1, hxi⟩).trans (le_max_right _ _)

private lemma continuous_twoBoundaryGlueFun {n : ℕ} {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hΩo : TauCeti.PDE.IsC1Domain hn Ωo) (hΩi : TauCeti.PDE.IsC1Domain hn Ωi)
    (hcl : closure Ωi ⊆ Ωo) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ frontier Ωo, ∀ y ∈ frontier Ωi, δ ≤ dist x y)
    (p : TauCeti.HolderSpace α (frontier Ωo) Y × TauCeti.HolderSpace α (frontier Ωi) Y) :
    Continuous (twoBoundaryGlueFun Ωo Ωi p) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases (mem_frontier_sdiff_closure_iff hΩo hΩi hcl).mp x.2 with hxo | hxi
  · obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp p.1.continuous.continuousAt ε hε
    refine ⟨min δ η, lt_min hδ hη, fun {y} hy ↦ ?_⟩
    have hy_ni : y.1 ∉ frontier Ωi := fun hyi ↦
      (not_le_of_gt (hy.trans_le (min_le_left _ _)))
        (by rw [dist_comm]; exact hsep x.1 hxo y.1 hyi)
    have hyo : y.1 ∈ frontier Ωo :=
      ((mem_frontier_sdiff_closure_iff hΩo hΩi hcl).mp y.2).resolve_right hy_ni
    rw [twoBoundaryGlueFun_of_outer p hyo, twoBoundaryGlueFun_of_outer p hxo]
    exact hcont (hy.trans_le (min_le_right _ _))
  · obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp p.2.continuous.continuousAt ε hε
    refine ⟨min δ η, lt_min hδ hη, fun {y} hy ↦ ?_⟩
    have hy_no : y.1 ∉ frontier Ωo := fun hyo ↦
      (not_le_of_gt (hy.trans_le (min_le_left _ _))) (hsep y.1 hyo x.1 hxi)
    have hyi : y.1 ∈ frontier Ωi :=
      ((mem_frontier_sdiff_closure_iff hΩo hΩi hcl).mp y.2).resolve_left hy_no
    rw [twoBoundaryGlueFun_of_inner hn hΩo hcl p hyi,
      twoBoundaryGlueFun_of_inner hn hΩo hcl p hxi]
    exact hcont (hy.trans_le (min_le_right _ _))

private lemma holderWith_twoBoundaryGlueFun {n : ℕ} {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hΩo : TauCeti.PDE.IsC1Domain hn Ωo) (hΩi : TauCeti.PDE.IsC1Domain hn Ωi)
    (hcl : closure Ωi ⊆ Ωo) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ frontier Ωo, ∀ y ∈ frontier Ωi, δ ≤ dist x y)
    (p : TauCeti.HolderSpace α (frontier Ωo) Y × TauCeti.HolderSpace α (frontier Ωi) Y) :
    HolderWith (⟨max 1 (2 / δ ^ (α : ℝ)) * ‖p‖,
      mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (norm_nonneg p)⟩)
      α (twoBoundaryGlueFun Ωo Ωi p) := by
  let M : ℝ := max 1 (2 / δ ^ (α : ℝ))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 2 / δ ^ (α : ℝ) ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  change dist (twoBoundaryGlueFun Ωo Ωi p x) (twoBoundaryGlueFun Ωo Ωi p y) ≤
    M * ‖p‖ * dist x y ^ (α : ℝ)
  have hxy_opp : ∀ {a b : frontier (Ωo \ closure Ωi)},
      a.1 ∈ frontier Ωo → b.1 ∈ frontier Ωi →
      dist (twoBoundaryGlueFun Ωo Ωi p a) (twoBoundaryGlueFun Ωo Ωi p b) ≤
        M * ‖p‖ * dist a b ^ (α : ℝ) := by
    intro a b hao hbi
    have hpow : δ ^ (α : ℝ) ≤ dist a b ^ (α : ℝ) :=
      Real.rpow_le_rpow hδ.le (hsep a.1 hao b.1 hbi) α.coe_nonneg
    have hpow_pos : 0 < δ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ (α : ℝ)
    calc
      dist (twoBoundaryGlueFun Ωo Ωi p a) (twoBoundaryGlueFun Ωo Ωi p b)
        ≤ ‖twoBoundaryGlueFun Ωo Ωi p a‖ + ‖twoBoundaryGlueFun Ωo Ωi p b‖ :=
          dist_le_norm_add_norm _ _
      _ ≤ ‖p‖ + ‖p‖ := add_le_add (norm_twoBoundaryGlueFun_le hn hΩo hΩi hcl p a)
          (norm_twoBoundaryGlueFun_le hn hΩo hΩi hcl p b)
      _ = (2 / δ ^ (α : ℝ)) * ‖p‖ * δ ^ (α : ℝ) := by field_simp [hpow_pos.ne']; ring
      _ ≤ M * ‖p‖ * dist a b ^ (α : ℝ) := by gcongr
  rcases (mem_frontier_sdiff_closure_iff hΩo hΩi hcl).mp x.2 with hxo | hxi <;>
    rcases (mem_frontier_sdiff_closure_iff hΩo hΩi hcl).mp y.2 with hyo | hyi
  · rw [twoBoundaryGlueFun_of_outer p hxo, twoBoundaryGlueFun_of_outer p hyo]
    have h1 := p.1.holderWith_nnnorm.dist_le ⟨x.1, hxo⟩ ⟨y.1, hyo⟩
    change dist (p.1 ⟨x.1, hxo⟩) (p.1 ⟨y.1, hyo⟩) ≤ ‖p.1‖ * dist x y ^ (α : ℝ) at h1
    have hMp : ‖p.1‖ ≤ M * ‖p‖ :=
      (le_max_left ‖p.1‖ ‖p.2‖).trans (le_mul_of_one_le_left (norm_nonneg p) hM1)
    exact h1.trans (mul_le_mul_of_nonneg_right hMp (Real.rpow_nonneg dist_nonneg _))
  · exact hxy_opp hxo hyi
  · rw [dist_comm, dist_comm x y]; exact hxy_opp hyo hxi
  · rw [twoBoundaryGlueFun_of_inner hn hΩo hcl p hxi,
      twoBoundaryGlueFun_of_inner hn hΩo hcl p hyi]
    have h1 := p.2.holderWith_nnnorm.dist_le ⟨x.1, hxi⟩ ⟨y.1, hyi⟩
    change dist (p.2 ⟨x.1, hxi⟩) (p.2 ⟨y.1, hyi⟩) ≤ ‖p.2‖ * dist x y ^ (α : ℝ) at h1
    have hMp : ‖p.2‖ ≤ M * ‖p‖ :=
      (le_max_right ‖p.1‖ ‖p.2‖).trans (le_mul_of_one_le_left (norm_nonneg p) hM1)
    exact h1.trans (mul_le_mul_of_nonneg_right hMp (Real.rpow_nonneg dist_nonneg _))

private def holderGlueBCF {n : ℕ} {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hΩo : TauCeti.PDE.IsC1Domain hn Ωo)
    (hΩi : TauCeti.PDE.IsC1Domain hn Ωi) (hcl : closure Ωi ⊆ Ωo)
    (p : TauCeti.HolderSpace α (frontier Ωo) Y × TauCeti.HolderSpace α (frontier Ωi) Y) :
    BoundedContinuousFunction (frontier (Ωo \ closure Ωi)) Y :=
  let hsep_ex := exists_dist_ge_of_closure_subset_open hΩo.isOpen hΩi.isBounded hcl
  let hCont := continuous_twoBoundaryGlueFun hn hΩo hΩi hcl
    hsep_ex.choose_spec.1 hsep_ex.choose_spec.2 p
  BoundedContinuousFunction.mkOfBound ⟨twoBoundaryGlueFun Ωo Ωi p, hCont⟩ (2 * ‖p‖)
    fun x y ↦ by
      change dist (twoBoundaryGlueFun Ωo Ωi p x) (twoBoundaryGlueFun Ωo Ωi p y) ≤ 2 * ‖p‖
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by
        linarith [norm_twoBoundaryGlueFun_le hn hΩo hΩi hcl p x,
          norm_twoBoundaryGlueFun_le hn hΩo hΩi hcl p y])

private lemma holderGlueBCF_apply {n : ℕ} {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hΩo : TauCeti.PDE.IsC1Domain hn Ωo) (hΩi : TauCeti.PDE.IsC1Domain hn Ωi)
    (hcl : closure Ωi ⊆ Ωo)
    (p : TauCeti.HolderSpace α (frontier Ωo) Y × TauCeti.HolderSpace α (frontier Ωi) Y)
    (x : frontier (Ωo \ closure Ωi)) :
    holderGlueBCF hn hΩo hΩi hcl p x = twoBoundaryGlueFun Ωo Ωi p x := rfl

private def holderGlue {n : ℕ} {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hΩo : TauCeti.PDE.IsC1Domain hn Ωo)
    (hΩi : TauCeti.PDE.IsC1Domain hn Ωi) (hcl : closure Ωi ⊆ Ωo)
    (p : TauCeti.HolderSpace α (frontier Ωo) Y × TauCeti.HolderSpace α (frontier Ωi) Y) :
    TauCeti.HolderSpace α (frontier (Ωo \ closure Ωi)) Y :=
  let hsep_ex := exists_dist_ge_of_closure_subset_open hΩo.isOpen hΩi.isBounded hcl
  let hHold := holderWith_twoBoundaryGlueFun hn hΩo hΩi hcl
    hsep_ex.choose_spec.1 hsep_ex.choose_spec.2 p
  let hf : (holderGlueBCF hn hΩo hΩi hcl p : frontier (Ωo \ closure Ωi) → Y) =
      twoBoundaryGlueFun Ωo Ωi p := funext (holderGlueBCF_apply hn hΩo hΩi hcl p)
  TauCeti.HolderSpace.ofBoundedContinuousFunction (holderGlueBCF hn hΩo hΩi hcl p)
    (hf.symm ▸ hHold.memHolder)

private lemma holderGlue_apply {n : ℕ} {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hΩo : TauCeti.PDE.IsC1Domain hn Ωo) (hΩi : TauCeti.PDE.IsC1Domain hn Ωi)
    (hcl : closure Ωi ⊆ Ωo)
    (p : TauCeti.HolderSpace α (frontier Ωo) Y × TauCeti.HolderSpace α (frontier Ωi) Y)
    (x : frontier (Ωo \ closure Ωi)) :
    holderGlue hn hΩo hΩi hcl p x = twoBoundaryGlueFun Ωo Ωi p x := by
  dsimp only [holderGlue]
  rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply, holderGlueBCF_apply]

private def holderGlueCLM {n : ℕ} {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hΩo : TauCeti.PDE.IsC1Domain hn Ωo) (hΩi : TauCeti.PDE.IsC1Domain hn Ωi)
    (hcl : closure Ωi ⊆ Ωo) :
    TauCeti.HolderSpace α (frontier Ωo) Y × TauCeti.HolderSpace α (frontier Ωi) Y →L[ℝ]
      TauCeti.HolderSpace α (frontier (Ωo \ closure Ωi)) Y :=
  let hsep_ex := exists_dist_ge_of_closure_subset_open hΩo.isOpen hΩi.isBounded hcl
  let δ := hsep_ex.choose
  let hδ : 0 < δ := hsep_ex.choose_spec.1
  let hsep := hsep_ex.choose_spec.2
  let M : ℝ := max 1 (2 / δ ^ (α : ℝ))
  let hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  LinearMap.mkContinuous
    { toFun := holderGlue hn hΩo hΩi hcl
      map_add' := fun p q ↦ by
        apply TauCeti.HolderSpace.ext; intro x
        rw [holderGlue_apply, TauCeti.HolderSpace.add_apply, holderGlue_apply, holderGlue_apply]
        rcases (mem_frontier_sdiff_closure_iff hΩo hΩi hcl).mp x.2 with hxo | hxi
        · simp [twoBoundaryGlueFun_of_outer _ hxo]
        · simp [twoBoundaryGlueFun_of_inner hn hΩo hcl _ hxi]
      map_smul' := fun c p ↦ by
        apply TauCeti.HolderSpace.ext; intro x
        rw [RingHom.id_apply, holderGlue_apply, TauCeti.HolderSpace.smul_apply, holderGlue_apply]
        rcases (mem_frontier_sdiff_closure_iff hΩo hΩi hcl).mp x.2 with hxo | hxi
        · simp [twoBoundaryGlueFun_of_outer _ hxo]
        · simp [twoBoundaryGlueFun_of_inner hn hΩo hcl _ hxi] }
    (1 + M) fun p ↦ by
      let K : ℝ≥0 := ⟨M * ‖p‖, mul_nonneg hM0 (norm_nonneg p)⟩
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith (M := ‖p‖) (K := K)
        (norm_nonneg p) (fun x ↦ ?_) (fun x y ↦ ?_)).trans_eq ?_
      · rw [holderGlue_apply]; exact norm_twoBoundaryGlueFun_le hn hΩo hΩi hcl p x
      · simp only [holderGlue_apply]
        exact holderWith_twoBoundaryGlueFun hn hΩo hΩi hcl hδ hsep p x y
      · change ‖p‖ + M * ‖p‖ = (1 + M) * ‖p‖; ring

/-- Continuous linear splitting and gluing equivalence between Hölder functions on
`frontier (Ωo \ closure Ωi)` and `frontier Ωo × frontier Ωi`. -/
def holderTwoBoundaryCLE {n : ℕ} {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hΩo : TauCeti.PDE.IsC1Domain hn Ωo)
    (hΩi : TauCeti.PDE.IsC1Domain hn Ωi) (hcl : closure Ωi ⊆ Ωo) :
    TauCeti.HolderSpace α (frontier (Ωo \ closure Ωi)) Y ≃L[ℝ]
      TauCeti.HolderSpace α (frontier Ωo) Y × TauCeti.HolderSpace α (frontier Ωi) Y :=
  let ro : TauCeti.HolderSpace α (frontier (Ωo \ closure Ωi)) Y →L[ℝ]
      TauCeti.HolderSpace α (frontier Ωo) Y :=
    TauCeti.HolderSpace.compLipschitzL _
      (lipschitzWith_inclusion (frontier_outer_subset hΩo hΩi hcl))
  let ri : TauCeti.HolderSpace α (frontier (Ωo \ closure Ωi)) Y →L[ℝ]
      TauCeti.HolderSpace α (frontier Ωi) Y :=
    TauCeti.HolderSpace.compLipschitzL _
      (lipschitzWith_inclusion (frontier_inner_subset hΩo hΩi hcl))
  ContinuousLinearEquiv.equivOfInverse
    (ro.prod ri) (holderGlueCLM hn hΩo hΩi hcl)
    (fun f ↦ by
      apply TauCeti.HolderSpace.ext; intro x
      change holderGlue hn hΩo hΩi hcl (ro f, ri f) x = f x
      rw [holderGlue_apply]
      rcases (mem_frontier_sdiff_closure_iff hΩo hΩi hcl).mp x.2 with hxo | hxi
      · rw [twoBoundaryGlueFun_of_outer _ hxo]
        exact TauCeti.HolderSpace.compLipschitzL_apply _ f (⟨x.1, hxo⟩ : frontier Ωo)
      · rw [twoBoundaryGlueFun_of_inner hn hΩo hcl _ hxi]
        exact TauCeti.HolderSpace.compLipschitzL_apply _ f (⟨x.1, hxi⟩ : frontier Ωi))
    (fun p ↦ by
      ext x
      · change ro (holderGlue hn hΩo hΩi hcl p) x = p.1 x
        rw [TauCeti.HolderSpace.compLipschitzL_apply, holderGlue_apply]
        exact twoBoundaryGlueFun_of_outer p x.2
      · change ri (holderGlue hn hΩo hΩi hcl p) x = p.2 x
        rw [TauCeti.HolderSpace.compLipschitzL_apply, holderGlue_apply]
        exact twoBoundaryGlueFun_of_inner hn hΩo hcl p x.2)

@[simp]
theorem holderTwoBoundaryCLE_apply_fst {n : ℕ} {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hΩo : TauCeti.PDE.IsC1Domain hn Ωo) (hΩi : TauCeti.PDE.IsC1Domain hn Ωi)
    (hcl : closure Ωi ⊆ Ωo) (f : TauCeti.HolderSpace α (frontier (Ωo \ closure Ωi)) Y)
    (x : frontier Ωo) :
    (holderTwoBoundaryCLE hn hΩo hΩi hcl f).1 x =
      f ⟨x.1, frontier_outer_subset hΩo hΩi hcl x.2⟩ :=
  TauCeti.HolderSpace.compLipschitzL_apply _ f x

@[simp]
theorem holderTwoBoundaryCLE_apply_snd {n : ℕ} {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hΩo : TauCeti.PDE.IsC1Domain hn Ωo) (hΩi : TauCeti.PDE.IsC1Domain hn Ωi)
    (hcl : closure Ωi ⊆ Ωo) (f : TauCeti.HolderSpace α (frontier (Ωo \ closure Ωi)) Y)
    (x : frontier Ωi) :
    (holderTwoBoundaryCLE hn hΩo hΩi hcl f).2 x =
      f ⟨x.1, frontier_inner_subset hΩo hΩi hcl x.2⟩ :=
  TauCeti.HolderSpace.compLipschitzL_apply _ f x

theorem holderTwoBoundaryCLE_symm_apply_of_outer {n : ℕ} {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hΩo : TauCeti.PDE.IsC1Domain hn Ωo) (hΩi : TauCeti.PDE.IsC1Domain hn Ωi)
    (hcl : closure Ωi ⊆ Ωo) (p : TauCeti.HolderSpace α (frontier Ωo) Y ×
      TauCeti.HolderSpace α (frontier Ωi) Y)
    {x : frontier (Ωo \ closure Ωi)} (hx : x.1 ∈ frontier Ωo) :
    (holderTwoBoundaryCLE hn hΩo hΩi hcl).symm p x = p.1 ⟨x.1, hx⟩ := by
  change holderGlue hn hΩo hΩi hcl p x = _
  rw [holderGlue_apply, twoBoundaryGlueFun_of_outer p hx]

theorem holderTwoBoundaryCLE_symm_apply_of_inner {n : ℕ} {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hΩo : TauCeti.PDE.IsC1Domain hn Ωo) (hΩi : TauCeti.PDE.IsC1Domain hn Ωi)
    (hcl : closure Ωi ⊆ Ωo) (p : TauCeti.HolderSpace α (frontier Ωo) Y ×
      TauCeti.HolderSpace α (frontier Ωi) Y)
    {x : frontier (Ωo \ closure Ωi)} (hx : x.1 ∈ frontier Ωi) :
    (holderTwoBoundaryCLE hn hΩo hΩi hcl).symm p x = p.2 ⟨x.1, hx⟩ := by
  change holderGlue hn hΩo hΩi hcl p x = _
  rw [holderGlue_apply, twoBoundaryGlueFun_of_inner hn hΩo hcl p hx]

namespace BoundaryC1Holder

private lemma nhdsWithin_frontier_sdiff_eq_outer {n : ℕ} {hn : 0 < n}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo : TauCeti.PDE.IsC1Domain hn Ωo)
    (hΩi : TauCeti.PDE.IsC1Domain hn Ωi) (hcl : closure Ωi ⊆ Ωo)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ωo) :
    𝓝[frontier (Ωo \ closure Ωi)] x = 𝓝[frontier Ωo] x := by
  have hfront := frontier_sdiff_closure_of_isC1Domain hΩo hΩi hcl
  have hnx : x ∉ frontier Ωi :=
    fun hi ↦ (disjoint_frontier_of_closure_subset_open hΩo.isOpen hcl).le_bot ⟨hx, hi⟩
  have hmem : (frontier Ωi)ᶜ ∈ 𝓝 x := isClosed_frontier.isOpen_compl.mem_nhds hnx
  have hinter : frontier (Ωo \ closure Ωi) ∩ (frontier Ωi)ᶜ =
      frontier Ωo ∩ (frontier Ωi)ᶜ := by
    rw [hfront]; ext y; simp only [mem_inter_iff, mem_union, mem_compl_iff]; tauto
  calc
    𝓝[frontier (Ωo \ closure Ωi)] x
      = 𝓝[frontier (Ωo \ closure Ωi) ∩ (frontier Ωi)ᶜ] x :=
        (nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hmem)).symm
    _ = 𝓝[frontier Ωo ∩ (frontier Ωi)ᶜ] x := by rw [hinter]
    _ = 𝓝[frontier Ωo] x := nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hmem)

private lemma nhdsWithin_frontier_sdiff_eq_inner {n : ℕ} {hn : 0 < n}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo : TauCeti.PDE.IsC1Domain hn Ωo)
    (hΩi : TauCeti.PDE.IsC1Domain hn Ωi) (hcl : closure Ωi ⊆ Ωo)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ωi) :
    𝓝[frontier (Ωo \ closure Ωi)] x = 𝓝[frontier Ωi] x := by
  have hfront := frontier_sdiff_closure_of_isC1Domain hΩo hΩi hcl
  have hnx : x ∉ frontier Ωo :=
    fun ho ↦ (disjoint_frontier_of_closure_subset_open hΩo.isOpen hcl).le_bot ⟨ho, hx⟩
  have hmem : (frontier Ωo)ᶜ ∈ 𝓝 x := isClosed_frontier.isOpen_compl.mem_nhds hnx
  have hinter : frontier (Ωo \ closure Ωi) ∩ (frontier Ωo)ᶜ =
      frontier Ωi ∩ (frontier Ωo)ᶜ := by
    rw [hfront]; ext y; simp only [mem_inter_iff, mem_union, mem_compl_iff]; tauto
  calc
    𝓝[frontier (Ωo \ closure Ωi)] x
      = 𝓝[frontier (Ωo \ closure Ωi) ∩ (frontier Ωo)ᶜ] x :=
        (nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hmem)).symm
    _ = 𝓝[frontier Ωi ∩ (frontier Ωo)ᶜ] x := by rw [hinter]
    _ = 𝓝[frontier Ωi] x := nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hmem)

private def twoBoundarySplitFun {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo)
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi)
    (hcl : closure Ωi ⊆ Ωo) (u : BoundaryC1Holder α (Ωo \ closure Ωi)) :
    BoundaryC1Holder α Ωo × BoundaryC1Holder α Ωi :=
  let hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩo.two_le_dim
  let hC1o := isC1Domain_of_isBoundedCkHolderDomain hΩo
  let hC1i := isC1Domain_of_isBoundedCkHolderDomain hΩi
  let hΩ := isBoundedCkHolderDomain_sdiff_closure hΩo hΩi hcl
  let E := holderTwoBoundaryCLE (α := α) (Y := ℝ) hn hC1o hC1i hcl
  let Eg := holderTwoBoundaryCLE (α := α) (Y := EuclideanSpace ℝ (Fin n)) hn hC1o hC1i hcl
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    by classical exact if hy : y ∈ frontier (Ωo \ closure Ωi) then u ⟨y, hy⟩ else 0
  have hg : ∀ w : frontier (Ωo \ closure Ωi), g w.1 = u.valHolder w := fun w ↦ by
    dsimp only [g]; rw [BoundaryC1Holder.valHolder_apply]
    classical exact dite_eq_iff'.mpr ⟨fun _ ↦ rfl, fun hnw ↦ (hnw w.2).elim⟩
  let uo : BoundaryC1Holder α Ωo :=
    BoundaryC1Holder.mkOfDomain hΩo (E u.valHolder).1 (Eg u.tangGradHolder).1
      (fun x ↦ by
        rw [holderTwoBoundaryCLE_apply_fst, ← c1OutwardNormal_sdiff_closure_outer hC1o hC1i hcl x.2]
        exact u.tangGradHolder_inner_normal hΩ _)
      (g := g)
      (fun x ↦ by rw [holderTwoBoundaryCLE_apply_fst]; exact (hg _).symm)
      (fun x ↦ by
        have hd := u.hasFDerivWithinAt_frontier hΩ hg
          ⟨x.1, frontier_outer_subset hC1o hC1i hcl x.2⟩
        rw [holderTwoBoundaryCLE_apply_fst]
        refine hd.mono_of_mem_nhdsWithin ?_
        change frontier (Ωo \ closure Ωi) ∈ 𝓝[frontier Ωo] x.1
        rw [← nhdsWithin_frontier_sdiff_eq_outer hC1o hC1i hcl x.2]; exact self_mem_nhdsWithin)
  let ui : BoundaryC1Holder α Ωi :=
    BoundaryC1Holder.mkOfDomain hΩi (E u.valHolder).2 (Eg u.tangGradHolder).2
      (fun x ↦ by
        rw [holderTwoBoundaryCLE_apply_snd]
        have heq := u.tangGradHolder_inner_normal hΩ ⟨x.1, frontier_inner_subset hC1o hC1i hcl x.2⟩
        rwa [c1OutwardNormal_sdiff_closure_inner hC1o hC1i hcl x.2, inner_neg_right, neg_eq_zero]
          at heq)
      (g := g)
      (fun x ↦ by rw [holderTwoBoundaryCLE_apply_snd]; exact (hg _).symm)
      (fun x ↦ by
        have hd := u.hasFDerivWithinAt_frontier hΩ hg
          ⟨x.1, frontier_inner_subset hC1o hC1i hcl x.2⟩
        rw [holderTwoBoundaryCLE_apply_snd]
        refine hd.mono_of_mem_nhdsWithin ?_
        change frontier (Ωo \ closure Ωi) ∈ 𝓝[frontier Ωi] x.1
        rw [← nhdsWithin_frontier_sdiff_eq_inner hC1o hC1i hcl x.2]; exact self_mem_nhdsWithin)
  (uo, ui)

private lemma twoBoundarySplitFun_fst_apply {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo)
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi) (hcl : closure Ωi ⊆ Ωo)
    (u : BoundaryC1Holder α (Ωo \ closure Ωi)) (x : frontier Ωo) :
    (twoBoundarySplitFun hΩo hΩi hcl u).1 x =
      u ⟨x.1, frontier_outer_subset (isC1Domain_of_isBoundedCkHolderDomain hΩo)
        (isC1Domain_of_isBoundedCkHolderDomain hΩi) hcl x.2⟩ := by
  rw [← valHolder_apply, twoBoundarySplitFun, valHolder_mkOfDomain,
    holderTwoBoundaryCLE_apply_fst, valHolder_apply]

private lemma twoBoundarySplitFun_snd_apply {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo)
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi) (hcl : closure Ωi ⊆ Ωo)
    (u : BoundaryC1Holder α (Ωo \ closure Ωi)) (x : frontier Ωi) :
    (twoBoundarySplitFun hΩo hΩi hcl u).2 x =
      u ⟨x.1, frontier_inner_subset (isC1Domain_of_isBoundedCkHolderDomain hΩo)
        (isC1Domain_of_isBoundedCkHolderDomain hΩi) hcl x.2⟩ := by
  rw [← valHolder_apply, twoBoundarySplitFun, valHolder_mkOfDomain,
    holderTwoBoundaryCLE_apply_snd, valHolder_apply]

private def twoBoundaryGlueBoundaryFun {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo)
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi)
    (hcl : closure Ωi ⊆ Ωo) (p : BoundaryC1Holder α Ωo × BoundaryC1Holder α Ωi) :
    BoundaryC1Holder α (Ωo \ closure Ωi) :=
  let hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩo.two_le_dim
  let hC1o := isC1Domain_of_isBoundedCkHolderDomain hΩo
  let hC1i := isC1Domain_of_isBoundedCkHolderDomain hΩi
  let hΩ := isBoundedCkHolderDomain_sdiff_closure hΩo hΩi hcl
  let E := holderTwoBoundaryCLE (α := α) (Y := ℝ) hn hC1o hC1i hcl
  let Eg := holderTwoBoundaryCLE (α := α) (Y := EuclideanSpace ℝ (Fin n)) hn hC1o hC1i hcl
  let valH := E.symm (p.1.valHolder, p.2.valHolder)
  let gradH := Eg.symm (p.1.tangGradHolder, p.2.tangGradHolder)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    by classical exact if hy : y ∈ frontier (Ωo \ closure Ωi) then valH ⟨y, hy⟩ else 0
  BoundaryC1Holder.mkOfDomain hΩ valH gradH
    (fun x ↦ by
      rcases (mem_frontier_sdiff_closure_iff hC1o hC1i hcl).mp x.2 with hxo | hxi
      · dsimp only [gradH]
        rw [holderTwoBoundaryCLE_symm_apply_of_outer hn hC1o hC1i hcl _ hxo,
          c1OutwardNormal_sdiff_closure_outer hC1o hC1i hcl hxo]
        exact p.1.tangGradHolder_inner_normal hΩo ⟨x.1, hxo⟩
      · dsimp only [gradH]
        rw [holderTwoBoundaryCLE_symm_apply_of_inner hn hC1o hC1i hcl _ hxi,
          c1OutwardNormal_sdiff_closure_inner hC1o hC1i hcl hxi, inner_neg_right, neg_eq_zero]
        exact p.2.tangGradHolder_inner_normal hΩi ⟨x.1, hxi⟩)
    (g := g)
    (fun x ↦ by
      dsimp only [g]
      classical exact (dite_eq_iff'.mpr ⟨fun _ ↦ rfl, fun hnx ↦ (hnx x.2).elim⟩).symm)
    (fun x ↦ by
      rcases (mem_frontier_sdiff_closure_iff hC1o hC1i hcl).mp x.2 with hxo | hxi
      · have hdo := p.1.hasFDerivWithinAt_frontier hΩo (g := g) (fun z ↦ by
          dsimp only [g]
          have hz' := frontier_outer_subset hC1o hC1i hcl z.2
          split_ifs
          exact holderTwoBoundaryCLE_symm_apply_of_outer hn hC1o hC1i hcl _ z.2)
          ⟨x.1, hxo⟩
        dsimp only [gradH]
        rw [holderTwoBoundaryCLE_symm_apply_of_outer hn hC1o hC1i hcl _ hxo]
        refine hdo.mono_of_mem_nhdsWithin ?_
        change frontier Ωo ∈ 𝓝[frontier (Ωo \ closure Ωi)] x.1
        rw [nhdsWithin_frontier_sdiff_eq_outer hC1o hC1i hcl hxo]; exact self_mem_nhdsWithin
      · have hdi := p.2.hasFDerivWithinAt_frontier hΩi (g := g) (fun z ↦ by
          dsimp only [g]
          have hz' := frontier_inner_subset hC1o hC1i hcl z.2
          split_ifs
          exact holderTwoBoundaryCLE_symm_apply_of_inner hn hC1o hC1i hcl _ z.2)
          ⟨x.1, hxi⟩
        dsimp only [gradH]
        rw [holderTwoBoundaryCLE_symm_apply_of_inner hn hC1o hC1i hcl _ hxi]
        refine hdi.mono_of_mem_nhdsWithin ?_
        change frontier Ωi ∈ 𝓝[frontier (Ωo \ closure Ωi)] x.1
        rw [nhdsWithin_frontier_sdiff_eq_inner hC1o hC1i hcl hxi]; exact self_mem_nhdsWithin)

private lemma twoBoundaryGlueBoundaryFun_of_outer {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo)
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi) (hcl : closure Ωi ⊆ Ωo)
    (p : BoundaryC1Holder α Ωo × BoundaryC1Holder α Ωi)
    {x : frontier (Ωo \ closure Ωi)} (hx : x.1 ∈ frontier Ωo) :
    twoBoundaryGlueBoundaryFun hΩo hΩi hcl p x = p.1 ⟨x.1, hx⟩ := by
  rw [← valHolder_apply, twoBoundaryGlueBoundaryFun, valHolder_mkOfDomain,
    holderTwoBoundaryCLE_symm_apply_of_outer _ _ _ _ _ hx, valHolder_apply]

private lemma twoBoundaryGlueBoundaryFun_of_inner {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo)
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi) (hcl : closure Ωi ⊆ Ωo)
    (p : BoundaryC1Holder α Ωo × BoundaryC1Holder α Ωi)
    {x : frontier (Ωo \ closure Ωi)} (hx : x.1 ∈ frontier Ωi) :
    twoBoundaryGlueBoundaryFun hΩo hΩi hcl p x = p.2 ⟨x.1, hx⟩ := by
  rw [← valHolder_apply, twoBoundaryGlueBoundaryFun, valHolder_mkOfDomain,
    holderTwoBoundaryCLE_symm_apply_of_inner _ _ _ _ _ hx, valHolder_apply]

private def twoBoundarySplitCLM {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo)
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi)
    (hcl : closure Ωi ⊆ Ωo) :
    BoundaryC1Holder α (Ωo \ closure Ωi) →L[ℝ]
      BoundaryC1Holder α Ωo × BoundaryC1Holder α Ωi :=
  let hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩo.two_le_dim
  let hC1o := isC1Domain_of_isBoundedCkHolderDomain hΩo
  let hC1i := isC1Domain_of_isBoundedCkHolderDomain hΩi
  let E := (holderTwoBoundaryCLE (α := α) (Y := ℝ) hn hC1o hC1i hcl).toContinuousLinearMap
  let Eg :=
    (holderTwoBoundaryCLE (α := α) (Y := EuclideanSpace ℝ (Fin n))
      hn hC1o hC1i hcl).toContinuousLinearMap
  let C : ℝ := max ‖E‖ ‖Eg‖
  LinearMap.mkContinuous
    { toFun := twoBoundarySplitFun hΩo hΩi hcl
      map_add' := fun u v ↦ by
        ext x
        · simp only [twoBoundarySplitFun_fst_apply, Prod.fst_add, add_apply]
        · simp only [twoBoundarySplitFun_snd_apply, Prod.snd_add, add_apply]
      map_smul' := fun c u ↦ by
        ext x
        · simp only [twoBoundarySplitFun_fst_apply, RingHom.id_apply, Prod.smul_fst, smul_apply]
        · simp only [twoBoundarySplitFun_snd_apply, RingHom.id_apply, Prod.smul_snd, smul_apply] }
    C fun u ↦ by
      rw [Prod.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, twoBoundarySplitFun]
      rw [BoundaryC1Holder.norm_def, BoundaryC1Holder.norm_def,
        valHolder_mkOfDomain, tangGradHolder_mkOfDomain,
        valHolder_mkOfDomain, tangGradHolder_mkOfDomain]
      have hC0 : 0 ≤ C := le_trans (norm_nonneg E) (le_max_left _ _)
      have h1 : ‖(E u.valHolder).1‖ ≤ C * ‖u‖ :=
        ((le_max_left _ _).trans (E.le_opNorm u.valHolder)).trans
          (mul_le_mul (le_max_left _ _) u.norm_valHolder_le (norm_nonneg _) hC0)
      have h2 : ‖(Eg u.tangGradHolder).1‖ ≤ C * ‖u‖ :=
        ((le_max_left _ _).trans (Eg.le_opNorm u.tangGradHolder)).trans
          (mul_le_mul (le_max_right _ _) u.norm_tangGradHolder_le (norm_nonneg _) hC0)
      have h3 : ‖(E u.valHolder).2‖ ≤ C * ‖u‖ :=
        ((le_max_right _ _).trans (E.le_opNorm u.valHolder)).trans
          (mul_le_mul (le_max_left _ _) u.norm_valHolder_le (norm_nonneg _) hC0)
      have h4 : ‖(Eg u.tangGradHolder).2‖ ≤ C * ‖u‖ :=
        ((le_max_right _ _).trans (Eg.le_opNorm u.tangGradHolder)).trans
          (mul_le_mul (le_max_right _ _) u.norm_tangGradHolder_le (norm_nonneg _) hC0)
      exact max_le (max_le h1 h2) (max_le h3 h4)

private def twoBoundaryGlueBoundaryCLM {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo)
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi)
    (hcl : closure Ωi ⊆ Ωo) :
    BoundaryC1Holder α Ωo × BoundaryC1Holder α Ωi →L[ℝ]
      BoundaryC1Holder α (Ωo \ closure Ωi) :=
  let hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩo.two_le_dim
  let hC1o := isC1Domain_of_isBoundedCkHolderDomain hΩo
  let hC1i := isC1Domain_of_isBoundedCkHolderDomain hΩi
  let E := (holderTwoBoundaryCLE (α := α) (Y := ℝ) hn hC1o hC1i hcl).symm.toContinuousLinearMap
  let Eg :=
    (holderTwoBoundaryCLE (α := α) (Y := EuclideanSpace ℝ (Fin n))
      hn hC1o hC1i hcl).symm.toContinuousLinearMap
  let C : ℝ := max ‖E‖ ‖Eg‖
  LinearMap.mkContinuous
    { toFun := twoBoundaryGlueBoundaryFun hΩo hΩi hcl
      map_add' := fun p q ↦ by
        apply BoundaryC1Holder.ext; intro x
        rcases (mem_frontier_sdiff_closure_iff hC1o hC1i hcl).mp x.2 with hxo | hxi
        · simp only [add_apply, twoBoundaryGlueBoundaryFun_of_outer hΩo hΩi hcl _ hxo,
            Prod.fst_add]
        · simp only [add_apply, twoBoundaryGlueBoundaryFun_of_inner hΩo hΩi hcl _ hxi,
            Prod.snd_add]
      map_smul' := fun c p ↦ by
        apply BoundaryC1Holder.ext; intro x
        rcases (mem_frontier_sdiff_closure_iff hC1o hC1i hcl).mp x.2 with hxo | hxi
        · simp only [RingHom.id_apply, smul_apply,
            twoBoundaryGlueBoundaryFun_of_outer hΩo hΩi hcl _ hxo, Prod.smul_fst]
        · simp only [RingHom.id_apply, smul_apply,
            twoBoundaryGlueBoundaryFun_of_inner hΩo hΩi hcl _ hxi, Prod.smul_snd] }
    C fun p ↦ by
      rw [BoundaryC1Holder.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, twoBoundaryGlueBoundaryFun]
      rw [valHolder_mkOfDomain, tangGradHolder_mkOfDomain]
      have hC0 : 0 ≤ C := le_trans (norm_nonneg E) (le_max_left _ _)
      have hnv : ‖(p.1.valHolder, p.2.valHolder)‖ ≤ ‖p‖ := by
        rw [Prod.norm_def, Prod.norm_def]
        exact max_le (p.1.norm_valHolder_le.trans (le_max_left _ _))
          (p.2.norm_valHolder_le.trans (le_max_right _ _))
      have hng : ‖(p.1.tangGradHolder, p.2.tangGradHolder)‖ ≤ ‖p‖ := by
        rw [Prod.norm_def, Prod.norm_def]
        exact max_le (p.1.norm_tangGradHolder_le.trans (le_max_left _ _))
          (p.2.norm_tangGradHolder_le.trans (le_max_right _ _))
      exact max_le
        ((E.le_opNorm _).trans (mul_le_mul (le_max_left _ _) hnv (norm_nonneg _) hC0))
        ((Eg.le_opNorm _).trans (mul_le_mul (le_max_right _ _) hng (norm_nonneg _) hC0))

/-- Continuous linear splitting and gluing equivalence between
`BoundaryC1Holder α (Ωo \ closure Ωi)` and `BoundaryC1Holder α Ωo × BoundaryC1Holder α Ωi`
when `closure Ωi ⊆ Ωo`. -/
def twoBoundaryCLE {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo)
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi)
    (hcl : closure Ωi ⊆ Ωo) :
    BoundaryC1Holder α (Ωo \ closure Ωi) ≃L[ℝ]
      BoundaryC1Holder α Ωo × BoundaryC1Holder α Ωi :=
  let hC1o := isC1Domain_of_isBoundedCkHolderDomain hΩo
  let hC1i := isC1Domain_of_isBoundedCkHolderDomain hΩi
  ContinuousLinearEquiv.equivOfInverse
    (twoBoundarySplitCLM hΩo hΩi hcl) (twoBoundaryGlueBoundaryCLM hΩo hΩi hcl)
    (fun u ↦ by
      apply BoundaryC1Holder.ext; intro x
      change twoBoundaryGlueBoundaryFun hΩo hΩi hcl (twoBoundarySplitFun hΩo hΩi hcl u) x = u x
      rcases (mem_frontier_sdiff_closure_iff hC1o hC1i hcl).mp x.2 with hxo | hxi
      · rw [twoBoundaryGlueBoundaryFun_of_outer hΩo hΩi hcl _ hxo, twoBoundarySplitFun_fst_apply]
      · rw [twoBoundaryGlueBoundaryFun_of_inner hΩo hΩi hcl _ hxi, twoBoundarySplitFun_snd_apply])
    (fun p ↦ by
      ext x
      · change (twoBoundarySplitFun hΩo hΩi hcl (twoBoundaryGlueBoundaryFun hΩo hΩi hcl p)).1 x =
          p.1 x
        rw [twoBoundarySplitFun_fst_apply, twoBoundaryGlueBoundaryFun_of_outer hΩo hΩi hcl p x.2]
      · change (twoBoundarySplitFun hΩo hΩi hcl (twoBoundaryGlueBoundaryFun hΩo hΩi hcl p)).2 x =
          p.2 x
        rw [twoBoundarySplitFun_snd_apply, twoBoundaryGlueBoundaryFun_of_inner hΩo hΩi hcl p x.2])

@[simp]
theorem twoBoundaryCLE_apply_fst {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo)
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi)
    (hcl : closure Ωi ⊆ Ωo) (u : BoundaryC1Holder α (Ωo \ closure Ωi))
    (x : frontier Ωo) :
    (twoBoundaryCLE hΩo hΩi hcl u).1 x =
      u ⟨x.1, frontier_outer_subset (isC1Domain_of_isBoundedCkHolderDomain hΩo)
        (isC1Domain_of_isBoundedCkHolderDomain hΩi) hcl x.2⟩ :=
  twoBoundarySplitFun_fst_apply hΩo hΩi hcl u x

@[simp]
theorem twoBoundaryCLE_apply_snd {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo)
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi)
    (hcl : closure Ωi ⊆ Ωo) (u : BoundaryC1Holder α (Ωo \ closure Ωi))
    (x : frontier Ωi) :
    (twoBoundaryCLE hΩo hΩi hcl u).2 x =
      u ⟨x.1, frontier_inner_subset (isC1Domain_of_isBoundedCkHolderDomain hΩo)
        (isC1Domain_of_isBoundedCkHolderDomain hΩi) hcl x.2⟩ :=
  twoBoundarySplitFun_snd_apply hΩo hΩi hcl u x

theorem twoBoundaryCLE_symm_apply_of_outer {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo)
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi)
    (hcl : closure Ωi ⊆ Ωo) (p : BoundaryC1Holder α Ωo × BoundaryC1Holder α Ωi)
    {x : frontier (Ωo \ closure Ωi)} (hx : x.1 ∈ frontier Ωo) :
    (twoBoundaryCLE hΩo hΩi hcl).symm p x = p.1 ⟨x.1, hx⟩ :=
  twoBoundaryGlueBoundaryFun_of_outer hΩo hΩi hcl p hx

theorem twoBoundaryCLE_symm_apply_of_inner {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo)
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωi)
    (hcl : closure Ωi ⊆ Ωo) (p : BoundaryC1Holder α Ωo × BoundaryC1Holder α Ωi)
    {x : frontier (Ωo \ closure Ωi)} (hx : x.1 ∈ frontier Ωi) :
    (twoBoundaryCLE hΩo hΩi hcl).symm p x = p.2 ⟨x.1, hx⟩ :=
  twoBoundaryGlueBoundaryFun_of_inner hΩo hΩi hcl p hx

end BoundaryC1Holder

end TwoBoundaryGluing

section Witnesses

/-- Non-degenerate witness for two-boundary gluing and positive dilation rescaling on nested
concentric balls `ball 0 1 ⊆ ball 0 2 ⊆ ℝⁿ` (`n ≥ 2`): gluing `1` on the outer sphere and `-1` on
the inner sphere yields a `C^{1,α}` boundary function distinguishing the two components, and
dilation rescaling by `1 / 2` preserves non-vanishing on `frontier (ball 0 1)`. -/
theorem exists_nontrivial_twoBoundary_and_rescaled_ball {n : ℕ} (hn : 2 ≤ n) {α : ℝ≥0}
    (hα₀ : 0 ≤ (α : ℝ)) (hα₁ : (α : ℝ) ≤ 1) :
    let Ωo : Set (EuclideanSpace ℝ (Fin n)) := ball 0 2
    let Ωi : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
    ∃ (u : BoundaryC1Holder α (Ωo \ closure Ωi))
      (v : BoundaryC1HolderZero α ((1 / 2 : ℝ) • Ωi)),
      (∀ z : frontier (Ωo \ closure Ωi),
        (z.1 ∈ frontier Ωo → u z = 1) ∧ (z.1 ∈ frontier Ωi → u z = -1)) ∧
      v ≠ 0 := by
  intro Ωo Ωi
  have hΩo := TauCeti.PDE.isBoundedCkHolderDomain_ball hn le_rfl hα₀ hα₁ two_pos 0
  have hΩi := TauCeti.PDE.isBoundedCkHolderDomain_ball hn le_rfl hα₀ hα₁ one_pos 0
  have hcl : closure Ωi ⊆ Ωo := by
    intro x hx
    rw [closure_ball 0 one_ne_zero, mem_closedBall] at hx
    exact mem_ball.mpr (lt_of_le_of_lt hx one_lt_two)
  let E := BoundaryC1Holder.twoBoundaryCLE (α := α) hΩo hΩi hcl
  let u : BoundaryC1Holder α (Ωo \ closure Ωi) :=
    E.symm (BoundaryC1Holder.constCLM 1, BoundaryC1Holder.constCLM (-1))
  obtain ⟨v₀, hv₀_ne, _⟩ := exists_nontrivial_boundaryC1HolderZero_ball (α := α) hn hα₀ hα₁
  let R := BoundaryC1HolderZero.rescalingCLE (α := α) hΩi (r := (1 / 2 : ℝ)) one_half_pos
  refine ⟨u, R.symm v₀, fun z ↦ ⟨fun hzo ↦ ?_, fun hzi ↦ ?_⟩, fun h0 ↦ hv₀_ne ?_⟩
  · dsimp only [u, E]
    rw [BoundaryC1Holder.twoBoundaryCLE_symm_apply_of_outer hΩo hΩi hcl _ hzo,
      BoundaryC1Holder.constCLM_apply]
  · dsimp only [u, E]
    rw [BoundaryC1Holder.twoBoundaryCLE_symm_apply_of_inner hΩo hΩi hcl _ hzi,
      BoundaryC1Holder.constCLM_apply]
  · have := congrArg R (show R.symm v₀ = 0 from h0)
    rwa [R.apply_symm_apply, map_zero] at this

end Witnesses

end HolderPotential

end
