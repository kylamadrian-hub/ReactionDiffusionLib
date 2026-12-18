module

public import PaperLib.Analysis.Holder.CkDomainNormal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Domain Scaling and Perforated-Domain Geometry for `C^{1,\alpha}` Boundaries

This module establishes transformation laws for `C^{k,\alpha}` and `C^1` Euclidean domains under
positive dilations `r • Ω` and perforation `Ωo \ closure Ωi` (`closure Ωi ⊆ Ωo`):

* `HolderPotential.hasCkHolderBoundary_smul`, `HolderPotential.isBoundedCkHolderDomain_smul`,
  `HolderPotential.isC1Domain_smul`, `HolderPotential.c1OutwardNormal_smul`: preservation of
  uniform `C^{k,\alpha}` boundary charts, `C^1` domain structure, and invariance of the unit
  outward normal under positive dilations `x ↦ r • x` (`r > 0`).
* `HolderPotential.euclideanSurfaceMeasure_smul`,
  `HolderPotential.euclideanSurfaceMeasure_smul_integral`: change-of-variables scaling for the
  `(n - 1)`-dimensional Euclidean surface measure under `r • Ω`.
* `HolderPotential.exists_ball_subset_of_closure_subset_open`,
  `HolderPotential.exists_dist_ge_of_closure_subset_open`,
  `HolderPotential.disjoint_frontier_of_closure_subset_open`: uniform separation estimates for
  nested open sets `closure Ωi ⊆ Ωo`.
* `HolderPotential.nonempty_sdiff_closure`,
  `HolderPotential.closure_sdiff_closure_of_isC1Domain`,
  `HolderPotential.frontier_sdiff_closure_of_isC1Domain`,
  `HolderPotential.hasCkHolderBoundary_sdiff_closure`,
  `HolderPotential.isBoundedCkHolderDomain_sdiff_closure`,
  `HolderPotential.isC1Domain_sdiff_closure`,
  `HolderPotential.c1OutwardNormal_sdiff_closure_outer`,
  `HolderPotential.c1OutwardNormal_sdiff_closure_inner`,
  `HolderPotential.euclideanSurfaceMeasure_sdiff_closure`: closure, frontier, uniform
  `C^{1,\alpha}` and `C^1` regularity, outward normal orientation, and additive measure on
  `Ωo \ closure Ωi`.

## Source correspondence

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapter 6.
-/

public section

noncomputable section

namespace HolderPotential

open MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise

section DilationGeometry

private lemma tangentialCoord_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tangentialCoord (c • x) = c • tangentialCoord x := by
  ext i
  simp [tangentialCoord_apply]

private lemma verticalCoord_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    verticalCoord (c • x) = c * verticalCoord x := by
  by_cases hn : 0 < n <;> simp [verticalCoord_def, hn]

private lemma tangentialCoord_neg' {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    tangentialCoord (-x) = -tangentialCoord x := by
  simpa using tangentialCoord_smul (-1 : ℝ) x

private lemma verticalCoord_neg' {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    verticalCoord (-x) = -verticalCoord x := by
  simpa using verticalCoord_smul (-1 : ℝ) x

private lemma mem_smul_iff_inv_smul {n : ℕ} {c : ℝ} (hc : 0 < c)
    {s : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ c • s ↔ c⁻¹ • x ∈ s :=
  ⟨fun ⟨y, hy, heq⟩ ↦ by subst heq; simpa [smul_smul, hc.ne'] using hy,
    fun h ↦ ⟨c⁻¹ • x, h, by simp [smul_smul, hc.ne']⟩⟩

private lemma isOpen_smul_of_pos {n : ℕ} {c : ℝ} (hc : 0 < c)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s) : IsOpen (c • s) :=
  (Homeomorph.smulOfNeZero c hc.ne').isOpen_image.mpr hs

private lemma isBounded_smul_of_pos {n : ℕ} {c : ℝ} (hc : 0 < c)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (c • s) := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  refine isBounded_iff_forall_norm_le.mpr ⟨c * max R 0, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy
  have hnx : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)
  rw [norm_smul, Real.norm_of_nonneg hc.le]
  exact mul_le_mul_of_nonneg_left hnx hc.le

/-- Positive dilation `c • Ω` (`0 < c`) preserves uniform `C^{k,γ}` boundary regularity. -/
theorem hasCkHolderBoundary_smul {n k : ℕ} {γ r₀ M c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : HasCkHolderBoundary k γ r₀ M Ω) (hc : 0 < c) :
    ∃ r₀' M' : ℝ, HasCkHolderBoundary k γ r₀' M' (c • Ω) := by
  rw [hasCkHolderBoundary_iff] at h
  rcases h with ⟨hn, hk, hγ₀, hγ₁, hr₀, hM, hopen, hcharts⟩
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smulOfNeZero c hc.ne'
  have hfront : frontier (c • Ω) = c • frontier Ω := (e.image_frontier Ω).symm
  have hopen' : IsOpen (c • Ω) := isOpen_smul_of_pos hc hopen
  let Kscale : ℝ := c * max 1 (c⁻¹ ^ (k + 1))
  have hKscale_pos : 0 < Kscale := by positivity
  let M' : ℝ := max M (M * Kscale)
  have hM'_pos : 0 < M' := lt_max_iff.mpr (Or.inl hM)
  let r₀' : ℝ := min (c * r₀) (c * (2 * M + 2) * r₀ / (2 * M' + 2))
  have hr₀'_pos : 0 < r₀' := by positivity
  refine ⟨r₀', M', ?_⟩
  rw [hasCkHolderBoundary_iff]
  refine ⟨hn, hk, hγ₀, hγ₁, hr₀'_pos, hM'_pos, hopen', fun z' hz' ↦ ?_⟩
  rw [hfront] at hz'
  obtain ⟨z, hz, rfl⟩ := hz'
  obtain ⟨C, hcent, h0, hcd, hbd, hlip, hmatch⟩ := hcharts z hz
  rw [BoundaryGraphChart.matchesCylinder_iff] at hmatch
  let C' : BoundaryGraphChart n :=
    { center := c • z
      rotation := C.rotation
      profile := fun y' ↦ c * C.profile (c⁻¹ • y') }
  have hpow_le : ∀ m ≤ k, c * (c⁻¹ ^ m) ≤ Kscale := fun m hm ↦ by
    dsimp only [Kscale]
    gcongr
    rcases le_or_gt c⁻¹ 1 with hle | hlt
    · exact le_trans (pow_le_one₀ (by positivity) hle) (le_max_left _ _)
    · exact le_trans (pow_le_pow_right₀ hlt.le (Nat.le_succ_of_le hm)) (le_max_right _ _)
  have hpowγ_le : c * (c⁻¹ ^ k * c⁻¹ ^ γ) ≤ Kscale := by
    dsimp only [Kscale]
    gcongr
    rcases le_or_gt c⁻¹ 1 with hle | hlt
    · have h1 : c⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) hle
      have h2 : c⁻¹ ^ γ ≤ 1 := Real.rpow_le_one (by positivity) hle hγ₀
      exact le_trans (mul_le_mul h1 h2 (by positivity) zero_le_one |>.trans_eq (mul_one 1))
        (le_max_left _ _)
    · have h2 : c⁻¹ ^ γ ≤ c⁻¹ := by
        simpa using Real.rpow_le_rpow_of_exponent_le hlt.le hγ₁
      calc
        c⁻¹ ^ k * c⁻¹ ^ γ ≤ c⁻¹ ^ k * c⁻¹ := by gcongr
        _ = c⁻¹ ^ (k + 1) := by rw [pow_succ]
        _ ≤ max 1 (c⁻¹ ^ (k + 1)) := le_max_right _ _
  have hC'_it : ∀ m : ℕ, m ≤ k → ∀ x : EuclideanSpace ℝ (Fin (n - 1)),
      iteratedFDeriv ℝ m C'.profile x =
        c • (c⁻¹ ^ m • iteratedFDeriv ℝ m C.profile (c⁻¹ • x)) := by
    intro m hm x
    have hcdm : ContDiff ℝ m C.profile := hcd.of_le (by exact_mod_cast hm)
    have hcdm_comp : ContDiffAt ℝ m (fun y ↦ C.profile (c⁻¹ • y)) x :=
      (hcdm.comp (contDiff_id.const_smul c⁻¹)).contDiffAt
    have h1 : iteratedFDeriv ℝ m C'.profile x =
        c • iteratedFDeriv ℝ m (fun y ↦ C.profile (c⁻¹ • y)) x := by
      simpa [C', smul_eq_mul] using iteratedFDeriv_const_smul_apply' (a := c) hcdm_comp
    rw [h1, iteratedFDeriv_comp_const_smul c⁻¹ hcdm]
  refine ⟨C', rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [C', h0]
  · exact contDiff_const.mul (hcd.comp (contDiff_id.const_smul c⁻¹))
  · intro m hm x
    rw [hC'_it m hm x, norm_smul, norm_smul, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hc.le) m), ← mul_assoc]
    calc
      c * c⁻¹ ^ m * ‖iteratedFDeriv ℝ m C.profile (c⁻¹ • x)‖
        ≤ Kscale * M :=
          mul_le_mul (hpow_le m hm) (hbd m hm (c⁻¹ • x)) (norm_nonneg _) hKscale_pos.le
      _ = M * Kscale := mul_comm _ _
      _ ≤ M' := le_max_right _ _
  · intro hγ a b
    rw [hC'_it k le_rfl a, hC'_it k le_rfl b, ← smul_sub, ← smul_sub, norm_smul, norm_smul,
      Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hc.le) k),
      ← mul_assoc]
    have hdiff_le := hlip hγ (c⁻¹ • a) (c⁻¹ • b)
    have hnorm_ab : ‖c⁻¹ • a - c⁻¹ • b‖ ^ γ = c⁻¹ ^ γ * ‖a - b‖ ^ γ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
        Real.mul_rpow (inv_nonneg.mpr hc.le) (norm_nonneg _)]
    rw [hnorm_ab] at hdiff_le
    calc
      c * c⁻¹ ^ k * ‖iteratedFDeriv ℝ k C.profile (c⁻¹ • a) -
          iteratedFDeriv ℝ k C.profile (c⁻¹ • b)‖
        ≤ c * c⁻¹ ^ k * (M * (c⁻¹ ^ γ * ‖a - b‖ ^ γ)) := by gcongr
      _ = (c * (c⁻¹ ^ k * c⁻¹ ^ γ)) * M * ‖a - b‖ ^ γ := by ring
      _ ≤ Kscale * M * ‖a - b‖ ^ γ := by gcongr
      _ = (M * Kscale) * ‖a - b‖ ^ γ := by ring
      _ ≤ M' * ‖a - b‖ ^ γ := by gcongr; exact le_max_right _ _
  · have hcyl_sub : ∀ y : EuclideanSpace ℝ (Fin n),
        y ∈ boundaryCylinder n r₀' M' → c⁻¹ • y ∈ boundaryCylinder n r₀ M := by
      intro y hy
      rw [mem_boundaryCylinder] at hy ⊢
      rw [tangentialCoord_smul, verticalCoord_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hc.le), abs_mul,
        abs_of_pos (inv_pos.mpr hc)]
      have hr1 : r₀' ≤ c * r₀ := min_le_left _ _
      have hr2 : (2 * M' + 2) * r₀' ≤ c * ((2 * M + 2) * r₀) := by
        have hle := min_le_right (c * r₀) (c * (2 * M + 2) * r₀ / (2 * M' + 2))
        change r₀' ≤ _ at hle
        calc
          (2 * M' + 2) * r₀' ≤ (2 * M' + 2) * (c * (2 * M + 2) * r₀ / (2 * M' + 2)) := by gcongr
          _ = c * ((2 * M + 2) * r₀) := by field_simp
      constructor
      · calc
          c⁻¹ * ‖tangentialCoord y‖ < c⁻¹ * r₀' :=
            mul_lt_mul_of_pos_left hy.1 (inv_pos.mpr hc)
          _ ≤ c⁻¹ * (c * r₀) :=
            mul_le_mul_of_nonneg_left hr1 (inv_nonneg.mpr hc.le)
          _ = r₀ := by field_simp
      · calc
          c⁻¹ * |verticalCoord y| < c⁻¹ * ((2 * M' + 2) * r₀') :=
            mul_lt_mul_of_pos_left hy.2 (inv_pos.mpr hc)
          _ ≤ c⁻¹ * (c * ((2 * M + 2) * r₀)) :=
            mul_le_mul_of_nonneg_left hr2 (inv_nonneg.mpr hc.le)
          _ = (2 * M + 2) * r₀ := by field_simp
    have hfrom_smul : ∀ y : EuclideanSpace ℝ (Fin n),
        c⁻¹ • C'.fromCoord y = C.fromCoord (c⁻¹ • y) := by
      intro y
      rw [BoundaryGraphChart.fromCoord_apply, BoundaryGraphChart.fromCoord_apply, hcent,
        smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, map_smul]
    have hprof_iff : ∀ y : EuclideanSpace ℝ (Fin n),
        (C'.profile (tangentialCoord y) < verticalCoord y ↔
          C.profile (tangentialCoord (c⁻¹ • y)) < verticalCoord (c⁻¹ • y)) ∧
        (verticalCoord y = C'.profile (tangentialCoord y) ↔
          verticalCoord (c⁻¹ • y) = C.profile (tangentialCoord (c⁻¹ • y))) := by
      intro y
      simp only [C', tangentialCoord_smul, verticalCoord_smul]
      constructor
      · constructor
        · intro hlt
          have hlt' := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hc)
          rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hlt'
        · intro hlt
          calc
            c * C.profile (c⁻¹ • tangentialCoord y)
              < c * (c⁻¹ * verticalCoord y) := mul_lt_mul_of_pos_left hlt hc
            _ = verticalCoord y := by field_simp
      · constructor
        · intro heq
          calc
            c⁻¹ * verticalCoord y = c⁻¹ * (c * C.profile (c⁻¹ • tangentialCoord y)) := by rw [heq]
            _ = C.profile (c⁻¹ • tangentialCoord y) := by field_simp
        · intro heq
          calc
            verticalCoord y = c * (c⁻¹ * verticalCoord y) := by field_simp
            _ = c * C.profile (c⁻¹ • tangentialCoord y) := by rw [heq]
    rw [BoundaryGraphChart.matchesCylinder_iff]
    constructor
    · ext y
      simp only [mem_inter_iff, BoundaryGraphChart.mem_image_toCoord]
      refine ⟨fun ⟨hy_mem, hy_cyl⟩ ↦ ⟨hy_cyl, ?_⟩, fun ⟨hy_cyl, hlt⟩ ↦ ⟨?_, hy_cyl⟩⟩
      · have hcyl0 : c⁻¹ • y ∈ boundaryCylinder n r₀ M := hcyl_sub y hy_cyl
        have hm0 : c⁻¹ • y ∈ C.toCoord '' Ω ∩ boundaryCylinder n r₀ M := by
          refine ⟨(C.mem_image_toCoord).mpr ?_, hcyl0⟩
          rw [← hfrom_smul]
          exact (mem_smul_iff_inv_smul hc).mp hy_mem
        rw [hmatch.1] at hm0
        exact (hprof_iff y).1.mpr hm0.2
      · have hcyl0 : c⁻¹ • y ∈ boundaryCylinder n r₀ M := hcyl_sub y hy_cyl
        have hm0 : c⁻¹ • y ∈ {w | w ∈ boundaryCylinder n r₀ M ∧
            C.profile (tangentialCoord w) < verticalCoord w} :=
          ⟨hcyl0, (hprof_iff y).1.mp hlt⟩
        rw [← hmatch.1, mem_inter_iff, C.mem_image_toCoord] at hm0
        rw [mem_smul_iff_inv_smul hc, hfrom_smul]
        exact hm0.1
    · ext y
      simp only [mem_inter_iff, BoundaryGraphChart.mem_image_toCoord]
      refine ⟨fun ⟨hy_mem, hy_cyl⟩ ↦ ⟨hy_cyl, ?_⟩, fun ⟨hy_cyl, heq⟩ ↦ ⟨?_, hy_cyl⟩⟩
      · have hcyl0 : c⁻¹ • y ∈ boundaryCylinder n r₀ M := hcyl_sub y hy_cyl
        rw [hfront, mem_smul_iff_inv_smul hc, hfrom_smul] at hy_mem
        have hm0 : c⁻¹ • y ∈ C.toCoord '' frontier Ω ∩ boundaryCylinder n r₀ M :=
          ⟨(C.mem_image_toCoord).mpr hy_mem, hcyl0⟩
        rw [hmatch.2] at hm0
        exact (hprof_iff y).2.mpr hm0.2
      · have hcyl0 : c⁻¹ • y ∈ boundaryCylinder n r₀ M := hcyl_sub y hy_cyl
        have hm0 : c⁻¹ • y ∈ {w | w ∈ boundaryCylinder n r₀ M ∧
            verticalCoord w = C.profile (tangentialCoord w)} :=
          ⟨hcyl0, (hprof_iff y).2.mp heq⟩
        rw [← hmatch.2, mem_inter_iff, C.mem_image_toCoord] at hm0
        rw [hfront, mem_smul_iff_inv_smul hc, hfrom_smul]
        exact hm0.1

/-- Positive dilation `c • Ω` (`0 < c`) preserves `TauCeti.PDE.IsBoundedCkHolderDomain`. -/
theorem isBoundedCkHolderDomain_smul {n k : ℕ} {γ c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain k γ Ω)
    (hc : 0 < c) : TauCeti.PDE.IsBoundedCkHolderDomain k γ (c • Ω) := by
  rw [TauCeti.PDE.isBoundedCkHolderDomain_iff]
  rcases TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ with
    ⟨hn, hbdd, hne, r₀, M, hck⟩
  refine ⟨hn, isBounded_smul_of_pos hc hbdd, ?_, hasCkHolderBoundary_smul hck hc⟩
  obtain ⟨x, hx⟩ := hne
  exact ⟨c • x, Set.smul_mem_smul_set hx⟩

/-- Positive dilation `c • Ω` (`0 < c`) preserves `TauCeti.PDE.IsC1Domain`. -/
theorem isC1Domain_smul {n : ℕ} {hn : 0 < n} {c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsC1Domain hn Ω) (hc : 0 < c) :
    TauCeti.PDE.IsC1Domain hn (c • Ω) := by
  rcases (TauCeti.PDE.isC1Domain_iff hn Ω).mp hΩ with ⟨hopen, hbdd, hne, hcharts⟩
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smulOfNeZero c hc.ne'
  have hfront : frontier (c • Ω) = c • frontier Ω := (e.image_frontier Ω).symm
  rw [TauCeti.PDE.isC1Domain_iff]
  refine ⟨isOpen_smul_of_pos hc hopen, isBounded_smul_of_pos hc hbdd, ?_, fun z' hz' ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨c • x, Set.smul_mem_smul_set hx⟩
  · rw [hfront] at hz'
    obtain ⟨z, hz, rfl⟩ := hz'
    obtain ⟨U₀, V₀, Φ, Ψ, hU₀, hV₀, hzU₀, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ := hcharts z hz
    let Φ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w ↦ c • Φ (c⁻¹ • w)
    let Ψ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ c • Ψ (c⁻¹ • y)
    refine ⟨c • U₀, c • V₀, Φ', Ψ', isOpen_smul_of_pos hc hU₀, isOpen_smul_of_pos hc hV₀,
      Set.smul_mem_smul_set hzU₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [mem_smul_iff_inv_smul hc] at hw ⊢
      simpa [Φ', smul_smul, inv_mul_cancel₀ hc.ne'] using hΦUV hw
    · intro y hy
      rw [mem_smul_iff_inv_smul hc] at hy ⊢
      simpa [Ψ', smul_smul, inv_mul_cancel₀ hc.ne'] using hΨVU hy
    · intro w hw
      rw [mem_smul_iff_inv_smul hc] at hw
      dsimp only [Φ', Ψ']
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, hL hw, smul_smul,
        mul_inv_cancel₀ hc.ne', one_smul]
    · intro y hy
      rw [mem_smul_iff_inv_smul hc] at hy
      dsimp only [Φ', Ψ']
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, hR hy, smul_smul,
        mul_inv_cancel₀ hc.ne', one_smul]
    · have hc_inv : MapsTo (fun w : EuclideanSpace ℝ (Fin n) ↦ c⁻¹ • w) (c • U₀) U₀ :=
        fun w hw ↦ (mem_smul_iff_inv_smul hc).mp hw
      have hsub := hΦcd.comp (contDiff_id.const_smul c⁻¹).contDiffOn hc_inv
      exact (contDiffOn_const (c := c)).smul hsub
    · have hc_inv : MapsTo (fun y : EuclideanSpace ℝ (Fin n) ↦ c⁻¹ • y) (c • V₀) V₀ :=
        fun y hy ↦ (mem_smul_iff_inv_smul hc).mp hy
      have hsub := hΨcd.comp (contDiff_id.const_smul c⁻¹).contDiffOn hc_inv
      exact (contDiffOn_const (c := c)).smul hsub
    · intro w hw
      rw [mem_smul_iff_inv_smul hc] at hw
      rw [mem_smul_iff_inv_smul hc, hchart _ hw]
      simp only [Φ', PiLp.smul_apply, smul_eq_mul]
      exact ⟨fun hpos ↦ mul_pos hc hpos, fun hpos ↦ pos_of_mul_pos_right hpos hc.le⟩

/-- Invariance of the unit outward normal under positive dilation:
`c1OutwardNormal hn (c • Ω) (c • x) = c1OutwardNormal hn Ω x`. -/
theorem c1OutwardNormal_smul {n : ℕ} (hn : 0 < n) {c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsC1Domain hn Ω) (hc : 0 < c)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    TauCeti.PDE.c1OutwardNormal hn (c • Ω) (c • x) = TauCeti.PDE.c1OutwardNormal hn Ω x := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smulOfNeZero c hc.ne'
  have hfront : frontier (c • Ω) = c • frontier Ω := (e.image_frontier Ω).symm
  have hΩ' : TauCeti.PDE.IsC1Domain hn (c • Ω) := isC1Domain_smul hΩ hc
  obtain ⟨U₀, V₀, Φ, Ψ, hU₀, hV₀, hxU₀, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ :=
    ((TauCeti.PDE.isC1Domain_iff hn Ω).mp hΩ).2.2.2 x hx
  let Φ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w ↦ c • Φ (c⁻¹ • w)
  let Ψ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ c • Ψ (c⁻¹ • y)
  have hΦ'UV : MapsTo Φ' (c • U₀) (c • V₀) := fun w hw ↦ by
    rw [mem_smul_iff_inv_smul hc] at hw ⊢
    simpa [Φ', smul_smul, inv_mul_cancel₀ hc.ne'] using hΦUV hw
  have hΨ'VU : MapsTo Ψ' (c • V₀) (c • U₀) := fun y hy ↦ by
    rw [mem_smul_iff_inv_smul hc] at hy ⊢
    simpa [Ψ', smul_smul, inv_mul_cancel₀ hc.ne'] using hΨVU hy
  have hL' : LeftInvOn Ψ' Φ' (c • U₀) := fun w hw ↦ by
    rw [mem_smul_iff_inv_smul hc] at hw
    dsimp only [Φ', Ψ']
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, hL hw, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
  have hR' : RightInvOn Ψ' Φ' (c • V₀) := fun y hy ↦ by
    rw [mem_smul_iff_inv_smul hc] at hy
    dsimp only [Φ', Ψ']
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, hR hy, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
  have hΦ'cd : ContDiffOn ℝ 1 Φ' (c • U₀) := by
    have hc_inv : MapsTo (fun w : EuclideanSpace ℝ (Fin n) ↦ c⁻¹ • w) (c • U₀) U₀ :=
      fun w hw ↦ (mem_smul_iff_inv_smul hc).mp hw
    have hsub := hΦcd.comp (contDiff_id.const_smul c⁻¹).contDiffOn hc_inv
    exact (contDiffOn_const (c := c)).smul hsub
  have hΨ'cd : ContDiffOn ℝ 1 Ψ' (c • V₀) := by
    have hc_inv : MapsTo (fun y : EuclideanSpace ℝ (Fin n) ↦ c⁻¹ • y) (c • V₀) V₀ :=
      fun y hy ↦ (mem_smul_iff_inv_smul hc).mp hy
    have hsub := hΨcd.comp (contDiff_id.const_smul c⁻¹).contDiffOn hc_inv
    exact (contDiffOn_const (c := c)).smul hsub
  have hchart' : ∀ w ∈ c • U₀, w ∈ c • Ω ↔ 0 < Φ' w ⟨0, hn⟩ := by
    intro w hw
    rw [mem_smul_iff_inv_smul hc] at hw
    rw [mem_smul_iff_inv_smul hc, hchart _ hw]
    simp only [Φ', PiLp.smul_apply, smul_eq_mul]
    exact ⟨fun hpos ↦ mul_pos hc hpos, fun hpos ↦ pos_of_mul_pos_right hpos hc.le⟩
  have hcx_front : c • x ∈ frontier (c • Ω) := hfront ▸ Set.smul_mem_smul_set hx
  rw [TauCeti.PDE.c1OutwardNormal_eq_of_chart hΩ'.isOpen (isOpen_smul_of_pos hc hU₀)
      (isOpen_smul_of_pos hc hV₀) hΦ'UV hΨ'VU hL' hR' hΦ'cd hΨ'cd hchart'
      (Set.smul_mem_smul_set hxU₀) hcx_front,
    TauCeti.PDE.c1OutwardNormal_eq_of_chart hΩ.isOpen hU₀ hV₀ hΦUV hΨVU hL hR hΦcd hΨcd hchart
      hxU₀ hx]
  have hdiff_coord : DifferentiableAt ℝ (fun w ↦ Φ w ⟨0, hn⟩) x := by
    have hΦat : DifferentiableAt ℝ Φ x :=
      (hΦcd.contDiffAt (hU₀.mem_nhds hxU₀)).differentiableAt one_ne_zero
    exact (EuclideanSpace.proj ⟨0, hn⟩ :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiableAt.comp x hΦat
  have hderiv_smul : HasFDerivAt (fun w ↦ Φ' w ⟨0, hn⟩)
      (fderiv ℝ (fun w ↦ Φ w ⟨0, hn⟩) x) (c • x) := by
    have hstep1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ c⁻¹ • w)
        (c⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (c • x) :=
      (hasFDerivAt_id (c • x)).const_smul c⁻¹
    have hstep2 : HasFDerivAt (fun w ↦ Φ (c⁻¹ • w) ⟨0, hn⟩)
        ((fderiv ℝ (fun w ↦ Φ w ⟨0, hn⟩) x).comp
          (c⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) (c • x) := by
      have hpt : c⁻¹ • (c • x) = x := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      have hfd : HasFDerivAt (fun w ↦ Φ w ⟨0, hn⟩)
          (fderiv ℝ (fun w ↦ Φ w ⟨0, hn⟩) x) (c⁻¹ • (c • x)) := by
        rw [hpt]
        exact hdiff_coord.hasFDerivAt
      exact hfd.comp (c • x) hstep1
    have hstep3 : HasFDerivAt (fun w ↦ c * Φ (c⁻¹ • w) ⟨0, hn⟩)
        (c • ((fderiv ℝ (fun w ↦ Φ w ⟨0, hn⟩) x).comp
          (c⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) (c • x) :=
      hstep2.const_smul c
    have heq_f : (fun w ↦ Φ' w ⟨0, hn⟩) = fun w ↦ c * Φ (c⁻¹ • w) ⟨0, hn⟩ := by
      ext w; simp [Φ']
    have heq_d : c • ((fderiv ℝ (fun w ↦ Φ w ⟨0, hn⟩) x).comp
        (c⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) =
        fderiv ℝ (fun w ↦ Φ w ⟨0, hn⟩) x := by
      ext v
      simp [smul_smul, mul_inv_cancel₀ hc.ne']
    rw [heq_f]
    exact heq_d ▸ hstep3
  let g0 : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ Φ w ⟨0, hn⟩
  let G := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ g0 x)
  have hg1 : HasGradientAt (fun w ↦ Φ' w ⟨0, hn⟩) G (c • x) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa [G, g0] using hderiv_smul
  have hg0 : HasGradientAt g0 G x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa [G, g0] using hdiff_coord.hasFDerivAt
  have hgrad_eq : gradient (fun w ↦ Φ' w ⟨0, hn⟩) (c • x) = gradient g0 x := by
    rw [hg1.gradient, hg0.gradient]
  rw [hgrad_eq]

/-- Scaling law for the `(n - 1)`-dimensional Euclidean surface measure under positive dilation
`r • Ω` (`0 < r`). -/
theorem euclideanSurfaceMeasure_smul {n : ℕ} {r : ℝ}
    (hr : 0 < r) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    TauCeti.PDE.euclideanSurfaceMeasure (r • Ω) =
      ENNReal.ofReal (r ^ (n - 1)) •
        Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ r • x)
          (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smulOfNeZero r hr.ne'
  have hfront : frontier (r • Ω) = r • frontier Ω := (e.image_frontier Ω).symm
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ r • x) :=
    (continuous_const_smul r).measurable
  ext s hs
  rw [TauCeti.PDE.euclideanSurfaceMeasure_apply (r • Ω) hs, smul_apply,
    Measure.map_apply hm hs, TauCeti.PDE.euclideanSurfaceMeasure_apply Ω (hs.preimage hm)]
  have hset : s ∩ frontier (r • Ω) = r • (((fun x ↦ r • x) ⁻¹' s) ∩ frontier Ω) := by
    rw [hfront]
    ext x
    simp only [mem_inter_iff, mem_smul_iff_inv_smul hr, mem_preimage, smul_smul,
      mul_inv_cancel₀ hr.ne', one_smul]
  rw [hset, Measure.euclideanHausdorffMeasure_smul₀ (n - 1) hr.ne']
  have hcoef : ENNReal.ofReal (r ^ (n - 1)) = ((‖r‖₊ ^ (n - 1) : ℝ≥0) : ℝ≥0∞) := by
    have hrpow : ((‖r‖₊ ^ (n - 1) : ℝ≥0) : ℝ) = r ^ (n - 1) := by
      simp [Real.norm_of_nonneg hr.le]
    rw [← hrpow, ENNReal.ofReal_coe_nnreal]
  rw [ENNReal.smul_def, smul_eq_mul, smul_eq_mul, hcoef]

/-- Change-of-variables formula for integrals over `frontier (r • Ω)` (`0 < r`). -/
theorem euclideanSurfaceMeasure_smul_integral {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ} (hr : 0 < r)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → F) :
    ∫ x, f x ∂(TauCeti.PDE.euclideanSurfaceMeasure (r • Ω)) =
      (r ^ (n - 1)) • ∫ x, f (r • x) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  let e0 : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smulOfNeZero r hr.ne'
  let e := e0.toMeasurableEquiv
  rw [euclideanSurfaceMeasure_smul hr Ω, integral_smul_measure]
  have htoReal : (ENNReal.ofReal (r ^ (n - 1))).toReal = r ^ (n - 1) :=
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)
  have hmap : ∫ x, f x ∂Measure.map (fun x ↦ r • x) (TauCeti.PDE.euclideanSurfaceMeasure Ω) =
      ∫ x, f (r • x) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    change ∫ x, f x ∂Measure.map e (TauCeti.PDE.euclideanSurfaceMeasure Ω) =
      ∫ x, f (e x) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)
    exact integral_map_equiv e f
  rw [htoReal, hmap]

end DilationGeometry

section NestedAndPerforatedDomains

/-- Uniform ball radius separating a compactly contained closure `closure Ωi ⊆ Ωo` from the
complement `(Ωo)ᶜ`. -/
theorem exists_ball_subset_of_closure_subset_open {n : ℕ}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ωo)
    (hΩi_bdd : Bornology.IsBounded Ωi) (hcl : closure Ωi ⊆ Ωo) :
    ∃ δ > 0, ∀ x ∈ closure Ωi, ball x δ ⊆ Ωo := by
  have hcomp : IsCompact (closure Ωi) := hΩi_bdd.isCompact_closure
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric (s := closure Ωi)
    (c := fun _ : Unit ↦ Ωo) hcomp (fun _ ↦ hΩo) (fun x hx ↦ mem_iUnion.mpr ⟨(), hcl hx⟩)
  exact ⟨δ, hδ, fun x hx ↦ let ⟨_, hsub⟩ := hcov x hx; hsub⟩

/-- Uniform positive distance between `frontier Ωo` and `frontier Ωi` when `Ωo` is open,
`Ωi` is bounded, and `closure Ωi ⊆ Ωo`. -/
theorem exists_dist_ge_of_closure_subset_open {n : ℕ}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ωo)
    (hΩi_bdd : Bornology.IsBounded Ωi) (hcl : closure Ωi ⊆ Ωo) :
    ∃ δ > 0, ∀ x ∈ frontier Ωo, ∀ y ∈ frontier Ωi, δ ≤ dist x y := by
  obtain ⟨δ, hδ, hball⟩ := exists_ball_subset_of_closure_subset_open hΩo hΩi_bdd hcl
  refine ⟨δ, hδ, fun x hx y hy ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hx_mem : x ∈ ball y δ := by rwa [mem_ball]
  have hx_in : x ∈ Ωo := hball y (frontier_subset_closure hy) hx_mem
  exact (hΩo.frontier_eq.symm ▸ hx).2 hx_in

/-- For `Ωo` open and `closure Ωi ⊆ Ωo`, the boundaries `frontier Ωo` and `frontier Ωi` are
disjoint. -/
theorem disjoint_frontier_of_closure_subset_open {n : ℕ}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ωo) (hcl : closure Ωi ⊆ Ωo) :
    Disjoint (frontier Ωo) (frontier Ωi) := by
  rw [Set.disjoint_left]
  intro x hxo hxi
  have hx_in : x ∈ Ωo := hcl (frontier_subset_closure hxi)
  exact (hΩo.frontier_eq.symm ▸ hxo).2 hx_in

/-- If `Ωo` is open, bounded, nonempty in `ℝⁿ` (`n > 0`) and `closure Ωi ⊆ Ωo`, then
`Ωo \ closure Ωi` is nonempty. -/
theorem nonempty_sdiff_closure {n : ℕ} (hn : 0 < n)
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo_open : IsOpen Ωo)
    (hΩo_bdd : Bornology.IsBounded Ωo) (hΩo_ne : Ωo.Nonempty) (hcl : closure Ωi ⊆ Ωo) :
    (Ωo \ closure Ωi).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
  have heq : Ωo = closure Ωi := Subset.antisymm hne hcl
  have hclopen : IsClopen Ωo := ⟨by rw [heq]; exact isClosed_closure, hΩo_open⟩
  rcases isClopen_iff.mp hclopen with h0 | huniv
  · exact hΩo_ne.ne_empty h0
  · obtain ⟨R, hR⟩ := hΩo_bdd.subset_closedBall 0
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    let p : EuclideanSpace ℝ (Fin n) := (max R 0 + 1) • e0
    have hp_ball := hR (huniv.symm ▸ mem_univ p)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)] at hp_ball
    have he0 : ‖e0‖ = 1 := by simp [e0]
    rw [he0, mul_one] at hp_ball
    linarith [le_max_left R 0]

private lemma closure_sdiff_closure_aux {n : ℕ}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo_open : IsOpen Ωo) (hΩi_open : IsOpen Ωi)
    (hint_i : interior (closure Ωi) = Ωi) (hcl : closure Ωi ⊆ Ωo) :
    closure (Ωo \ closure Ωi) = closure Ωo \ Ωi := by
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨hx_cl, hx_nmem⟩ ↦ ?_⟩
  · refine ⟨closure_mono sdiff_subset hx, ?_⟩
    have hsub : Ωo \ closure Ωi ⊆ (Ωi)ᶜ := fun y ⟨_, hy⟩ hmem ↦ hy (subset_closure hmem)
    exact (closure_minimal hsub hΩi_open.isClosed_compl) hx
  · by_cases hxc : x ∈ closure Ωi
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩo_open x (hcl hxc)
      have hn_int : x ∉ interior (closure Ωi) := by rwa [hint_i]
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hn_int
      push Not at hn_int
      obtain ⟨y, hy_ball, hy_nmem⟩ := Set.not_subset.mp (hn_int (min ε δ) (lt_min hε hδ))
      refine ⟨y, ⟨hball (mem_ball.mpr ((mem_ball.mp hy_ball).trans_le (min_le_right _ _))),
        hy_nmem⟩, ?_⟩
      rw [dist_comm]
      exact (mem_ball.mp hy_ball).trans_le (min_le_left _ _)
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hxc
      obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx_cl (min ε δ) (lt_min hε hδ)
      refine ⟨y, ⟨hy_mem, hball ?_⟩, hy_dist.trans_le (min_le_left _ _)⟩
      rw [mem_ball, dist_comm]
      exact hy_dist.trans_le (min_le_right _ _)

private lemma frontier_sdiff_closure_aux {n : ℕ}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo_open : IsOpen Ωo) (hΩi_open : IsOpen Ωi)
    (hint_i : interior (closure Ωi) = Ωi) (hcl : closure Ωi ⊆ Ωo) :
    frontier (Ωo \ closure Ωi) = frontier Ωo ∪ frontier Ωi := by
  have hopen : IsOpen (Ωo \ closure Ωi) := hΩo_open.sdiff isClosed_closure
  rw [hopen.frontier_eq, closure_sdiff_closure_aux hΩo_open hΩi_open hint_i hcl,
    hΩo_open.frontier_eq, hΩi_open.frontier_eq]
  ext x
  simp only [mem_sdiff, mem_union, not_and, not_not]
  constructor
  · rintro ⟨⟨hx_cl, hx_ni⟩, hnot⟩
    by_cases hx_o : x ∈ Ωo
    · exact Or.inr ⟨hnot hx_o, hx_ni⟩
    · exact Or.inl ⟨hx_cl, hx_o⟩
  · rintro (⟨hx_cl, hx_no⟩ | ⟨hx_ci, hx_ni⟩)
    · refine ⟨⟨hx_cl, fun hmem ↦ hx_no (hcl (subset_closure hmem))⟩,
        fun hx_o ↦ (hx_no hx_o).elim⟩
    · exact ⟨⟨subset_closure (hcl hx_ci), hx_ni⟩, fun _ ↦ hx_ci⟩

/-- Closure identity `closure (Ωo \ closure Ωi) = closure Ωo \ Ωi` for nested `C^1` domains
`closure Ωi ⊆ Ωo`. -/
theorem closure_sdiff_closure_of_isC1Domain {n : ℕ} {hn : 0 < n}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo : TauCeti.PDE.IsC1Domain hn Ωo)
    (hΩi : TauCeti.PDE.IsC1Domain hn Ωi) (hcl : closure Ωi ⊆ Ωo) :
    closure (Ωo \ closure Ωi) = closure Ωo \ Ωi :=
  closure_sdiff_closure_aux hΩo.isOpen hΩi.isOpen hΩi.interior_closure_eq hcl

/-- Frontier decomposition `frontier (Ωo \ closure Ωi) = frontier Ωo ∪ frontier Ωi` for nested
`C^1` domains `closure Ωi ⊆ Ωo`. -/
theorem frontier_sdiff_closure_of_isC1Domain {n : ℕ} {hn : 0 < n}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo : TauCeti.PDE.IsC1Domain hn Ωo)
    (hΩi : TauCeti.PDE.IsC1Domain hn Ωi) (hcl : closure Ωi ⊆ Ωo) :
    frontier (Ωo \ closure Ωi) = frontier Ωo ∪ frontier Ωi :=
  frontier_sdiff_closure_aux hΩo.isOpen hΩi.isOpen hΩi.interior_closure_eq hcl

/-- Uniform `C^{1,γ}` boundary preservation under removing a compactly contained regular
`C^{1,γ}` inclusion `closure Ωi ⊆ Ωo` with `interior (closure Ωi) = Ωi`. -/
theorem hasCkHolderBoundary_sdiff_closure {n : ℕ} {γ ro Mo ri Mi : ℝ}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : HasCkHolderBoundary 1 γ ro Mo Ωo) (hΩi : HasCkHolderBoundary 1 γ ri Mi Ωi)
    (hΩi_bdd : Bornology.IsBounded Ωi) (hint_i : interior (closure Ωi) = Ωi)
    (hcl : closure Ωi ⊆ Ωo) :
    ∃ r₀ M : ℝ, HasCkHolderBoundary 1 γ r₀ M (Ωo \ closure Ωi) := by
  have hΩo_open : IsOpen Ωo := hΩo.isOpen
  have hΩi_open : IsOpen Ωi := hΩi.isOpen
  obtain ⟨δ, hδ, hball_sub⟩ := exists_ball_subset_of_closure_subset_open hΩo_open hΩi_bdd hcl
  rw [hasCkHolderBoundary_iff] at hΩo hΩi
  rcases hΩo with ⟨hn, hk, hγ₀, hγ₁, hro, hMo, _, hcharts_o⟩
  rcases hΩi with ⟨_, _, _, _, hri, hMi, _, hcharts_i⟩
  let M : ℝ := max Mo Mi
  have hM_pos : 0 < M := lt_max_iff.mpr (Or.inl hMo)
  let r₀ : ℝ := min (min (ro * (2 * Mo + 2) / (2 * M + 2))
    (ri * (2 * Mi + 2) / (2 * M + 2))) (δ / (2 * M + 4))
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_le_o : r₀ ≤ ro := by
    have h1 : r₀ ≤ ro * (2 * Mo + 2) / (2 * M + 2) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : (2 * Mo + 2) / (2 * M + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [le_max_left Mo Mi]
    calc
      r₀ ≤ ro * ((2 * Mo + 2) / (2 * M + 2)) := h1.trans_eq (mul_div_assoc _ _ _)
      _ ≤ ro * 1 := mul_le_mul_of_nonneg_left h2 hro.le
      _ = ro := mul_one ro
  have hr₀_le_i : r₀ ≤ ri := by
    have h1 : r₀ ≤ ri * (2 * Mi + 2) / (2 * M + 2) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : (2 * Mi + 2) / (2 * M + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [le_max_right Mo Mi]
    calc
      r₀ ≤ ri * ((2 * Mi + 2) / (2 * M + 2)) := h1.trans_eq (mul_div_assoc _ _ _)
      _ ≤ ri * 1 := mul_le_mul_of_nonneg_left h2 hri.le
      _ = ri := mul_one ri
  have hcyl_o : boundaryCylinder n r₀ M ⊆ boundaryCylinder n ro Mo := by
    intro y hy
    rw [mem_boundaryCylinder] at hy ⊢
    have h1 : (2 * M + 2) * r₀ ≤ (2 * Mo + 2) * ro := by
      have hle : r₀ ≤ ro * (2 * Mo + 2) / (2 * M + 2) :=
        (min_le_left _ _).trans (min_le_left _ _)
      calc
        (2 * M + 2) * r₀ ≤ (2 * M + 2) * (ro * (2 * Mo + 2) / (2 * M + 2)) := by gcongr
        _ = (2 * Mo + 2) * ro := by field_simp
    exact ⟨hy.1.trans_le hr₀_le_o, hy.2.trans_le h1⟩
  have hcyl_i : boundaryCylinder n r₀ M ⊆ boundaryCylinder n ri Mi := by
    intro y hy
    rw [mem_boundaryCylinder] at hy ⊢
    have h1 : (2 * M + 2) * r₀ ≤ (2 * Mi + 2) * ri := by
      have hle : r₀ ≤ ri * (2 * Mi + 2) / (2 * M + 2) :=
        (min_le_left _ _).trans (min_le_right _ _)
      calc
        (2 * M + 2) * r₀ ≤ (2 * M + 2) * (ri * (2 * Mi + 2) / (2 * M + 2)) := by gcongr
        _ = (2 * Mi + 2) * ri := by field_simp
    exact ⟨hy.1.trans_le hr₀_le_i, hy.2.trans_le h1⟩
  have hcyl_ball : ∀ (C : BoundaryGraphChart n) {y : EuclideanSpace ℝ (Fin n)},
      y ∈ boundaryCylinder n r₀ M → C.fromCoord y ∈ ball C.center δ := by
    intro C y hy
    rw [mem_boundaryCylinder] at hy
    rw [mem_ball, dist_eq_norm, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
      C.rotation.symm.norm_map]
    have hsplit : y = euclideanSplitJoin (tangentialCoord y) (verticalCoord y) :=
      (euclideanSplitJoin_tangentialCoord_verticalCoord y).symm
    have hsq : ‖y‖ ^ 2 = ‖tangentialCoord y‖ ^ 2 + verticalCoord y ^ 2 := by
      conv_lhs => rw [hsplit]
      exact norm_sq_euclideanSplitJoin hn _ _
    have hy_norm : ‖y‖ ≤ ‖tangentialCoord y‖ + |verticalCoord y| := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hsq, add_sq, ← sq_abs (verticalCoord y)]
      linarith [mul_nonneg (norm_nonneg (tangentialCoord y)) (abs_nonneg (verticalCoord y))]
    have hle_δ : (2 * M + 3) * r₀ < δ := by
      have hle : r₀ ≤ δ / (2 * M + 4) := min_le_right _ _
      have hlt : (2 * M + 3) * r₀ < (2 * M + 4) * r₀ := by nlinarith
      calc
        (2 * M + 3) * r₀ < (2 * M + 4) * r₀ := hlt
        _ ≤ (2 * M + 4) * (δ / (2 * M + 4)) := by gcongr
        _ = δ := by field_simp
    linarith [hy.1, hy.2]
  have hfront_eq : frontier (Ωo \ closure Ωi) = frontier Ωo ∪ frontier Ωi :=
    frontier_sdiff_closure_aux hΩo_open hΩi_open hint_i hcl
  refine ⟨r₀, M, ?_⟩
  rw [hasCkHolderBoundary_iff]
  refine ⟨hn, hk, hγ₀, hγ₁, hr₀_pos, hM_pos, hΩo_open.sdiff isClosed_closure, fun z hz ↦ ?_⟩
  rw [hfront_eq] at hz
  rcases hz with hz_o | hz_i
  · obtain ⟨C, hcent, h0, hcd, hbd, hlip, hmatch⟩ := hcharts_o z hz_o
    rw [BoundaryGraphChart.matchesCylinder_iff] at hmatch
    refine ⟨C, hcent, h0, hcd, fun m hm x ↦ (hbd m hm x).trans (le_max_left _ _),
      fun hγ a b ↦ (hlip hγ a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _)), ?_⟩
    have hdisj : ∀ {y : EuclideanSpace ℝ (Fin n)}, y ∈ boundaryCylinder n r₀ M →
        C.fromCoord y ∉ closure Ωi := by
      intro y hy hcl_mem
      have hy_ball : C.fromCoord y ∈ ball C.center δ := hcyl_ball C hy
      have hz_in_ball : z ∈ ball (C.fromCoord y) δ := by
        rw [mem_ball, dist_comm, ← hcent]
        exact hy_ball
      have hz_in_o : z ∈ Ωo := hball_sub (C.fromCoord y) hcl_mem hz_in_ball
      exact (hΩo_open.frontier_eq.symm ▸ hz_o).2 hz_in_o
    rw [BoundaryGraphChart.matchesCylinder_iff]
    constructor
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord]
      refine ⟨fun ⟨hy_mem, hy_cyl⟩ ↦ ⟨hy_cyl, ?_⟩, fun ⟨hy_cyl, hlt⟩ ↦ ⟨?_, hy_cyl⟩⟩
      · have hm0 : y ∈ C.toCoord '' Ωo ∩ boundaryCylinder n ro Mo :=
          ⟨(C.mem_image_toCoord).mpr hy_mem.1, hcyl_o hy_cyl⟩
        rw [hmatch.1] at hm0
        exact hm0.2
      · have hm0 : y ∈ {w | w ∈ boundaryCylinder n ro Mo ∧
            C.profile (tangentialCoord w) < verticalCoord w} := ⟨hcyl_o hy_cyl, hlt⟩
        rw [← hmatch.1, mem_inter_iff, C.mem_image_toCoord] at hm0
        exact ⟨hm0.1, hdisj hy_cyl⟩
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord, hfront_eq, mem_union]
      refine ⟨fun ⟨hy_mem, hy_cyl⟩ ↦ ⟨hy_cyl, ?_⟩, fun ⟨hy_cyl, heq⟩ ↦ ⟨?_, hy_cyl⟩⟩
      · rcases hy_mem with hy_fo | hy_fi
        · have hm0 : y ∈ C.toCoord '' frontier Ωo ∩ boundaryCylinder n ro Mo :=
            ⟨(C.mem_image_toCoord).mpr hy_fo, hcyl_o hy_cyl⟩
          rw [hmatch.2] at hm0
          exact hm0.2
        · exact (hdisj hy_cyl (frontier_subset_closure hy_fi)).elim
      · have hm0 : y ∈ {w | w ∈ boundaryCylinder n ro Mo ∧
            verticalCoord w = C.profile (tangentialCoord w)} := ⟨hcyl_o hy_cyl, heq⟩
        rw [← hmatch.2, mem_inter_iff, C.mem_image_toCoord] at hm0
        exact Or.inl hm0.1
  · obtain ⟨C, hcent, h0, hcd, hbd, hlip, hmatch⟩ := hcharts_i z hz_i
    rw [BoundaryGraphChart.matchesCylinder_iff] at hmatch
    let rotNeg : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun v ↦ -(C.rotation v)
        invFun := fun v ↦ -(C.rotation.symm v)
        left_inv := fun v ↦ by simp
        right_inv := fun v ↦ by simp
        map_add' := fun u v ↦ by simp [add_comm]
        map_smul' := fun r v ↦ by simp [smul_neg]
        norm_map' := fun v ↦ by simp }
    let C' : BoundaryGraphChart n :=
      { center := z
        rotation := rotNeg
        profile := fun y' ↦ -C.profile (-y') }
    have hC'_from : ∀ y : EuclideanSpace ℝ (Fin n), C'.fromCoord y = C.fromCoord (-y) := by
      intro y
      rw [BoundaryGraphChart.fromCoord_apply, BoundaryGraphChart.fromCoord_apply, hcent]
      dsimp only [C', rotNeg]
      rw [map_neg]; rfl
    have hC'_it : ∀ m : ℕ, m ≤ 1 → ∀ x : EuclideanSpace ℝ (Fin (n - 1)),
        iteratedFDeriv ℝ m C'.profile x =
          (-1 : ℝ) • ((-1 : ℝ) ^ m • iteratedFDeriv ℝ m C.profile (-x)) := by
      intro m hm x
      have hcdm : ContDiff ℝ m C.profile := hcd.of_le (by exact_mod_cast hm)
      have hcdm_comp : ContDiffAt ℝ m (fun y ↦ C.profile ((-1 : ℝ) • y)) x :=
        (hcdm.comp (contDiff_id.const_smul (-1 : ℝ))).contDiffAt
      have h1 : iteratedFDeriv ℝ m C'.profile x =
          (-1 : ℝ) • iteratedFDeriv ℝ m (fun y ↦ C.profile ((-1 : ℝ) • y)) x := by
        simpa [C', neg_one_smul] using
          iteratedFDeriv_const_smul_apply' (a := (-1 : ℝ)) hcdm_comp
      rw [h1, iteratedFDeriv_comp_const_smul (-1 : ℝ) hcdm]
      simp
    refine ⟨C', rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [C', h0]
    · exact (hcd.comp contDiff_neg).neg
    · intro m hm x
      rw [hC'_it m hm x, norm_smul, norm_smul, norm_pow]
      simp only [norm_neg, norm_one, one_pow, one_mul]
      exact (hbd m hm (-x)).trans (le_max_right _ _)
    · intro hγ a b
      rw [hC'_it 1 le_rfl a, hC'_it 1 le_rfl b]
      simp only [pow_one, smul_neg, neg_smul, one_smul, neg_neg]
      have hnorm_ab : ‖-a - (-b)‖ = ‖a - b‖ := by rw [← norm_neg (-a - (-b))]; congr 1; abel
      calc
        ‖iteratedFDeriv ℝ 1 C.profile (-a) - iteratedFDeriv ℝ 1 C.profile (-b)‖
          ≤ Mi * ‖-a - (-b)‖ ^ γ := hlip hγ (-a) (-b)
        _ = Mi * ‖a - b‖ ^ γ := by rw [hnorm_ab]
        _ ≤ M * ‖a - b‖ ^ γ := mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (norm_nonneg _) _)
    · have hneg_cyl : ∀ {y : EuclideanSpace ℝ (Fin n)},
          y ∈ boundaryCylinder n r₀ M → -y ∈ boundaryCylinder n r₀ M := by
        intro y hy
        rw [mem_boundaryCylinder] at hy ⊢
        rw [tangentialCoord_neg', verticalCoord_neg', norm_neg, abs_neg]
        exact hy
      have hC'_in_o : ∀ {y : EuclideanSpace ℝ (Fin n)},
          y ∈ boundaryCylinder n r₀ M → C'.fromCoord y ∈ Ωo := by
        intro y hy
        rw [hC'_from]
        have hy_ball := hcyl_ball C (hneg_cyl hy)
        rw [hcent] at hy_ball
        exact hball_sub z (frontier_subset_closure hz_i) hy_ball
      have hC'_not_front_o : ∀ {y : EuclideanSpace ℝ (Fin n)},
          y ∈ boundaryCylinder n r₀ M → C'.fromCoord y ∉ frontier Ωo := by
        intro y hy hfo
        exact (hΩo_open.frontier_eq.symm ▸ hfo).2 (hC'_in_o hy)
      have hcl_open : closure Ωi = Ωi ∪ frontier Ωi := by
        rw [closure_eq_interior_union_frontier, hΩi_open.interior_eq]
      rw [BoundaryGraphChart.matchesCylinder_iff]
      constructor
      · ext y
        simp only [mem_inter_iff, C'.mem_image_toCoord]
        refine ⟨fun ⟨hy_mem, hy_cyl⟩ ↦ ⟨hy_cyl, ?_⟩, fun ⟨hy_cyl, hlt⟩ ↦ ⟨?_, hy_cyl⟩⟩
        · have hy_ncl : C.fromCoord (-y) ∉ closure Ωi := by rw [← hC'_from]; exact hy_mem.2
          rw [hcl_open, mem_union, not_or] at hy_ncl
          have hm1 : ¬(C.profile (tangentialCoord (-y)) < verticalCoord (-y)) := by
            intro hlt_i
            have hm0 : -y ∈ {w | w ∈ boundaryCylinder n ri Mi ∧
                C.profile (tangentialCoord w) < verticalCoord w} :=
              ⟨hcyl_i (hneg_cyl hy_cyl), hlt_i⟩
            rw [← hmatch.1, mem_inter_iff, C.mem_image_toCoord] at hm0
            exact hy_ncl.1 hm0.1
          have hm2 : verticalCoord (-y) ≠ C.profile (tangentialCoord (-y)) := by
            intro heq_i
            have hm0 : -y ∈ {w | w ∈ boundaryCylinder n ri Mi ∧
                verticalCoord w = C.profile (tangentialCoord w)} :=
              ⟨hcyl_i (hneg_cyl hy_cyl), heq_i⟩
            rw [← hmatch.2, mem_inter_iff, C.mem_image_toCoord] at hm0
            exact hy_ncl.2 hm0.1
          have hlt_neg : verticalCoord (-y) < C.profile (tangentialCoord (-y)) :=
            lt_of_le_of_ne (not_lt.mp hm1) hm2
          simp only [C', tangentialCoord_neg', verticalCoord_neg'] at hlt_neg ⊢
          linarith
        · refine ⟨hC'_in_o hy_cyl, fun hcl_mem ↦ ?_⟩
          rw [hC'_from, hcl_open, mem_union] at hcl_mem
          have hlt_neg : verticalCoord (-y) < C.profile (tangentialCoord (-y)) := by
            simp only [C', tangentialCoord_neg', verticalCoord_neg'] at hlt ⊢
            linarith
          rcases hcl_mem with hmem_i | hmem_fi
          · have hm0 : -y ∈ C.toCoord '' Ωi ∩ boundaryCylinder n ri Mi :=
              ⟨(C.mem_image_toCoord).mpr hmem_i, hcyl_i (hneg_cyl hy_cyl)⟩
            rw [hmatch.1] at hm0
            linarith [hm0.2]
          · have hm0 : -y ∈ C.toCoord '' frontier Ωi ∩ boundaryCylinder n ri Mi :=
              ⟨(C.mem_image_toCoord).mpr hmem_fi, hcyl_i (hneg_cyl hy_cyl)⟩
            rw [hmatch.2] at hm0
            linarith [hm0.2]
      · ext y
        simp only [mem_inter_iff, C'.mem_image_toCoord, hfront_eq, mem_union]
        refine ⟨fun ⟨hy_mem, hy_cyl⟩ ↦ ⟨hy_cyl, ?_⟩, fun ⟨hy_cyl, heq⟩ ↦ ⟨?_, hy_cyl⟩⟩
        · rcases hy_mem with hfo | hfi
          · exact (hC'_not_front_o hy_cyl hfo).elim
          · rw [hC'_from] at hfi
            have hm0 : -y ∈ C.toCoord '' frontier Ωi ∩ boundaryCylinder n ri Mi :=
              ⟨(C.mem_image_toCoord).mpr hfi, hcyl_i (hneg_cyl hy_cyl)⟩
            rw [hmatch.2] at hm0
            have hveq := hm0.2
            simp only [C', tangentialCoord_neg', verticalCoord_neg'] at hveq ⊢
            linarith
        · have heq_neg : verticalCoord (-y) = C.profile (tangentialCoord (-y)) := by
            simp only [C', tangentialCoord_neg', verticalCoord_neg'] at heq ⊢
            linarith
          have hm0 : -y ∈ {w | w ∈ boundaryCylinder n ri Mi ∧
              verticalCoord w = C.profile (tangentialCoord w)} :=
            ⟨hcyl_i (hneg_cyl hy_cyl), heq_neg⟩
          rw [← hmatch.2, mem_inter_iff, C.mem_image_toCoord] at hm0
          rw [hC'_from]
          exact Or.inr hm0.1

/-- Perforating a bounded `C^{1,γ}` domain `Ωo` by a compactly contained `C^{1,γ}` domain `Ωi`
(`closure Ωi ⊆ Ωo`) yields a bounded `C^{1,γ}` domain `Ωo \ closure Ωi`. -/
theorem isBoundedCkHolderDomain_sdiff_closure {n : ℕ} {γ : ℝ}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 γ Ωo)
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 γ Ωi)
    (hcl : closure Ωi ⊆ Ωo) :
    TauCeti.PDE.IsBoundedCkHolderDomain 1 γ (Ωo \ closure Ωi) := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩo.two_le_dim
  have hC1i : TauCeti.PDE.IsC1Domain hn Ωi := isC1Domain_of_isBoundedCkHolderDomain hΩi
  rcases TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩo with
    ⟨hn2, hbdd_o, hne_o, ro, Mo, hck_o⟩
  rcases TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩi with
    ⟨_, hbdd_i, _, ri, Mi, hck_i⟩
  rw [TauCeti.PDE.isBoundedCkHolderDomain_iff]
  refine ⟨hn2, hbdd_o.subset sdiff_subset,
    nonempty_sdiff_closure hn hΩo.isOpen hbdd_o hne_o hcl,
    hasCkHolderBoundary_sdiff_closure hck_o hck_i hbdd_i hC1i.interior_closure_eq hcl⟩

/-- Perforating a `C^1` domain `Ωo` by a compactly contained `C^1` domain `Ωi`
(`closure Ωi ⊆ Ωo`) yields a `C^1` domain `Ωo \ closure Ωi`. -/
theorem isC1Domain_sdiff_closure {n : ℕ} {hn : 0 < n}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo : TauCeti.PDE.IsC1Domain hn Ωo)
    (hΩi : TauCeti.PDE.IsC1Domain hn Ωi) (hcl : closure Ωi ⊆ Ωo) :
    TauCeti.PDE.IsC1Domain hn (Ωo \ closure Ωi) := by
  have hfront : frontier (Ωo \ closure Ωi) = frontier Ωo ∪ frontier Ωi :=
    frontier_sdiff_closure_of_isC1Domain hΩo hΩi hcl
  rw [TauCeti.PDE.isC1Domain_iff]
  refine ⟨hΩo.isOpen.sdiff isClosed_closure, hΩo.isBounded.subset sdiff_subset,
    nonempty_sdiff_closure hn hΩo.isOpen hΩo.isBounded hΩo.nonempty hcl, fun z hz ↦ ?_⟩
  rw [hfront] at hz
  rcases hz with hz_o | hz_i
  · obtain ⟨U₀, V₀, Φ, Ψ, hU₀, hV₀, hzU₀, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ :=
      ((TauCeti.PDE.isC1Domain_iff hn Ωo).mp hΩo).2.2.2 z hz_o
    let B : Set (EuclideanSpace ℝ (Fin n)) := (closure Ωi)ᶜ
    have hB_open : IsOpen B := isClosed_closure.isOpen_compl
    have hzB : z ∈ B := fun hmem ↦ (hΩo.isOpen.frontier_eq.symm ▸ hz_o).2 (hcl hmem)
    let U₁ := U₀ ∩ B
    let V₁ := V₀ ∩ Ψ ⁻¹' U₁
    have hU₁ : IsOpen U₁ := hU₀.inter hB_open
    have hV₁ : IsOpen V₁ := hΨcd.continuousOn.isOpen_inter_preimage hV₀ hU₁
    refine ⟨U₁, V₁, Φ, Ψ, hU₁, hV₁, ⟨hzU₀, hzB⟩, ?_, fun y hy ↦ hy.2,
      hL.mono inter_subset_left, hR.mono inter_subset_left,
      hΦcd.mono inter_subset_left, hΨcd.mono inter_subset_left, fun x hx ↦ ?_⟩
    · intro x hx
      refine ⟨hΦUV hx.1, ?_⟩
      change Ψ (Φ x) ∈ U₁
      rwa [hL hx.1]
    · simp only [mem_sdiff]
      have hx_nc : x ∉ closure Ωi := hx.2
      rw [hchart x hx.1]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx_nc⟩⟩
  · obtain ⟨U₀, V₀, Φ, Ψ, hU₀, hV₀, hzU₀, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ :=
      ((TauCeti.PDE.isC1Domain_iff hn Ωi).mp hΩi).2.2.2 z hz_i
    let U₁ := U₀ ∩ Ωo
    let V₁ := (fun w ↦ -w) ⁻¹' (V₀ ∩ Ψ ⁻¹' U₁)
    let Φ₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w ↦ -(Φ w)
    let Ψ₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ Ψ (-y)
    have hU₁ : IsOpen U₁ := hU₀.inter hΩo.isOpen
    have hV₀' : IsOpen (V₀ ∩ Ψ ⁻¹' U₁) := hΨcd.continuousOn.isOpen_inter_preimage hV₀ hU₁
    have hV₁ : IsOpen V₁ := hV₀'.preimage continuous_neg
    have hcl_neg : ∀ x ∈ U₀, x ∉ closure Ωi ↔ 0 < Φ₁ x ⟨0, hn⟩ := by
      intro x hxU₀
      simp only [Φ₁, PiLp.neg_apply, Left.neg_pos_iff]
      constructor
      · intro hx_nc
        have hx_ni : x ∉ Ωi := fun hmem ↦ hx_nc (subset_closure hmem)
        have hle : Φ x ⟨0, hn⟩ ≤ 0 := not_lt.mp (fun hlt ↦ hx_ni ((hchart x hxU₀).mpr hlt))
        refine lt_of_le_of_ne hle fun heq ↦ hx_nc ?_
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hcont : ContinuousAt Ψ (Φ x) :=
          hΨcd.continuousOn.continuousAt (hV₀.mem_nhds (hΦUV hxU₀))
        obtain ⟨ρ, hρ, hΨball⟩ := Metric.continuousAt_iff.mp hcont ε hε
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV₀ (Φ x) (hΦUV hxU₀)
        let s : ℝ := min (ρ / 2) (δ / 2)
        have hs : 0 < s := lt_min (half_pos hρ) (half_pos hδ)
        let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
        let y' := Φ x + s • e0
        have hy'V₀ : y' ∈ V₀ := hball (by
          rw [mem_ball, dist_eq_norm, show y' - Φ x = s • e0 by simp [y'], norm_smul,
            Real.norm_of_nonneg hs.le, show ‖e0‖ = 1 by simp [e0], mul_one]
          exact (min_le_right _ _).trans_lt (half_lt_self hδ))
        have hy'_coord : 0 < y' ⟨0, hn⟩ := by
          simp only [y', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heq, zero_add]
          have he0_0 : e0 ⟨0, hn⟩ = 1 := by simp [e0]
          rw [he0_0, mul_one]
          exact hs
        have hΨy'_in : Ψ y' ∈ Ωi := (hchart (Ψ y') (hΨVU hy'V₀)).mpr (by rwa [hR hy'V₀])
        refine ⟨Ψ y', hΨy'_in, ?_⟩
        rw [← hL hxU₀, dist_comm]
        exact hΨball (by
          rw [dist_eq_norm, show y' - Φ x = s • e0 by simp [y'], norm_smul,
            Real.norm_of_nonneg hs.le, show ‖e0‖ = 1 by simp [e0], mul_one]
          exact (min_le_left _ _).trans_lt (half_lt_self hρ))
      · intro hneg hcl_mem
        let W := U₀ ∩ (fun v ↦ Φ v ⟨0, hn⟩) ⁻¹' Iio 0
        have hW : IsOpen W :=
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp_continuousOn
            hΦcd.continuousOn).isOpen_inter_preimage hU₀ isOpen_Iio
        obtain ⟨v, hvW, hv_i⟩ := _root_.mem_closure_iff.mp hcl_mem W hW ⟨hxU₀, hneg⟩
        exact lt_asymm hvW.2 ((hchart v hvW.1).mp hv_i)
    refine ⟨U₁, V₁, Φ₁, Ψ₁, hU₁, hV₁, ⟨hzU₀, hcl (frontier_subset_closure hz_i)⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      change -(Φ x) ∈ _
      rw [mem_preimage, neg_neg]
      refine ⟨hΦUV hx.1, ?_⟩
      change Ψ (Φ x) ∈ U₁
      rwa [hL hx.1]
    · intro y hy
      rw [mem_preimage] at hy
      exact hy.2
    · intro x hx
      dsimp only [Φ₁, Ψ₁]
      rw [neg_neg]
      exact hL hx.1
    · intro y hy
      rw [mem_preimage] at hy
      dsimp only [Φ₁, Ψ₁]
      rw [hR hy.1, neg_neg]
    · exact (hΦcd.mono inter_subset_left).neg
    · have hmaps : MapsTo (fun y : EuclideanSpace ℝ (Fin n) ↦ -y) V₁ V₀ := fun y hy ↦ by
        rw [mem_preimage] at hy
        exact hy.1
      exact hΨcd.comp contDiff_neg.contDiffOn hmaps
    · intro x hx
      rw [mem_sdiff, and_iff_right hx.2]
      exact hcl_neg x hx.1

/-- On the outer boundary `frontier Ωo` of `Ωo \ closure Ωi`, the outward unit normal agrees with
that of `Ωo`. -/
theorem c1OutwardNormal_sdiff_closure_outer {n : ℕ} {hn : 0 < n}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo : TauCeti.PDE.IsC1Domain hn Ωo)
    (hΩi : TauCeti.PDE.IsC1Domain hn Ωi) (hcl : closure Ωi ⊆ Ωo)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ωo) :
    TauCeti.PDE.c1OutwardNormal hn (Ωo \ closure Ωi) x = TauCeti.PDE.c1OutwardNormal hn Ωo x := by
  have hΩ_c1 : TauCeti.PDE.IsC1Domain hn (Ωo \ closure Ωi) :=
    isC1Domain_sdiff_closure hΩo hΩi hcl
  have hfront_eq : frontier (Ωo \ closure Ωi) = frontier Ωo ∪ frontier Ωi :=
    frontier_sdiff_closure_of_isC1Domain hΩo hΩi hcl
  have hx_front : x ∈ frontier (Ωo \ closure Ωi) := hfront_eq ▸ Or.inl hx
  obtain ⟨U₀, V₀, Φ, Ψ, hU₀, hV₀, hxU₀, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ :=
    ((TauCeti.PDE.isC1Domain_iff hn Ωo).mp hΩo).2.2.2 x hx
  let B : Set (EuclideanSpace ℝ (Fin n)) := (closure Ωi)ᶜ
  have hzB : x ∈ B := fun hmem ↦ (hΩo.isOpen.frontier_eq.symm ▸ hx).2 (hcl hmem)
  let U₁ := U₀ ∩ B
  let V₁ := V₀ ∩ Ψ ⁻¹' U₁
  have hU₁ : IsOpen U₁ := hU₀.inter isClosed_closure.isOpen_compl
  have hV₁ : IsOpen V₁ := hΨcd.continuousOn.isOpen_inter_preimage hV₀ hU₁
  have hΦUV₁ : MapsTo Φ U₁ V₁ := fun w hw ↦ ⟨hΦUV hw.1, by change Ψ (Φ w) ∈ U₁; rwa [hL hw.1]⟩
  have hΨVU₁ : MapsTo Ψ V₁ U₁ := fun y hy ↦ hy.2
  have hchart₁ : ∀ w ∈ U₁, w ∈ Ωo \ closure Ωi ↔ 0 < Φ w ⟨0, hn⟩ := fun w hw ↦ by
    rw [mem_sdiff, and_iff_left (show w ∉ closure Ωi from hw.2)]
    exact hchart w hw.1
  rw [TauCeti.PDE.c1OutwardNormal_eq_of_chart hΩ_c1.isOpen hU₁ hV₁ hΦUV₁ hΨVU₁
      (hL.mono inter_subset_left) (hR.mono inter_subset_left) (hΦcd.mono inter_subset_left)
      (hΨcd.mono inter_subset_left) hchart₁ ⟨hxU₀, hzB⟩ hx_front,
    TauCeti.PDE.c1OutwardNormal_eq_of_chart hΩo.isOpen hU₀ hV₀ hΦUV hΨVU hL hR hΦcd hΨcd hchart
      hxU₀ hx]

/-- On the inner boundary `frontier Ωi` of `Ωo \ closure Ωi`, the outward unit normal is opposite
to that of `Ωi`. -/
theorem c1OutwardNormal_sdiff_closure_inner {n : ℕ} {hn : 0 < n}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo : TauCeti.PDE.IsC1Domain hn Ωo)
    (hΩi : TauCeti.PDE.IsC1Domain hn Ωi) (hcl : closure Ωi ⊆ Ωo)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ωi) :
    TauCeti.PDE.c1OutwardNormal hn (Ωo \ closure Ωi) x = -TauCeti.PDE.c1OutwardNormal hn Ωi x := by
  have hΩ_c1 : TauCeti.PDE.IsC1Domain hn (Ωo \ closure Ωi) :=
    isC1Domain_sdiff_closure hΩo hΩi hcl
  have hfront_eq : frontier (Ωo \ closure Ωi) = frontier Ωo ∪ frontier Ωi :=
    frontier_sdiff_closure_of_isC1Domain hΩo hΩi hcl
  have hx_front : x ∈ frontier (Ωo \ closure Ωi) := hfront_eq ▸ Or.inr hx
  obtain ⟨U₀, V₀, Φ, Ψ, hU₀, hV₀, hxU₀, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ :=
    ((TauCeti.PDE.isC1Domain_iff hn Ωi).mp hΩi).2.2.2 x hx
  let U₁ := U₀ ∩ Ωo
  let V₁ := (fun w ↦ -w) ⁻¹' (V₀ ∩ Ψ ⁻¹' U₁)
  let Φ₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w ↦ -(Φ w)
  let Ψ₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ Ψ (-y)
  have hU₁ : IsOpen U₁ := hU₀.inter hΩo.isOpen
  have hV₁ : IsOpen V₁ :=
    (hΨcd.continuousOn.isOpen_inter_preimage hV₀ hU₁).preimage continuous_neg
  have hΦUV₁ : MapsTo Φ₁ U₁ V₁ := fun w hw ↦ by
    change -(Φ w) ∈ V₁
    dsimp only [V₁]
    rw [mem_preimage, neg_neg]
    refine ⟨hΦUV hw.1, ?_⟩
    change Ψ (Φ w) ∈ U₁
    rwa [hL hw.1]
  have hΨVU₁ : MapsTo Ψ₁ V₁ U₁ := fun y hy ↦ hy.2
  have hL₁ : LeftInvOn Ψ₁ Φ₁ U₁ := fun w hw ↦ by dsimp only [Φ₁, Ψ₁]; rw [neg_neg]; exact hL hw.1
  have hR₁ : RightInvOn Ψ₁ Φ₁ V₁ := fun y hy ↦ by
    dsimp only [Φ₁, Ψ₁]; rw [hR hy.1, neg_neg]
  have hΦcd₁ : ContDiffOn ℝ 1 Φ₁ U₁ := (hΦcd.mono inter_subset_left).neg
  have hΨcd₁ : ContDiffOn ℝ 1 Ψ₁ V₁ :=
    hΨcd.comp contDiff_neg.contDiffOn fun _ hy ↦ hy.1
  have hchart₁ : ∀ w ∈ U₁, w ∈ Ωo \ closure Ωi ↔ 0 < Φ₁ w ⟨0, hn⟩ := fun w hw ↦ by
    rw [mem_sdiff, and_iff_right hw.2]
    simp only [Φ₁, PiLp.neg_apply, Left.neg_pos_iff]
    constructor
    · intro hw_nc
      have hw_ni : w ∉ Ωi := fun hmem ↦ hw_nc (subset_closure hmem)
      have hle : Φ w ⟨0, hn⟩ ≤ 0 := not_lt.mp (fun hlt ↦ hw_ni ((hchart w hw.1).mpr hlt))
      refine lt_of_le_of_ne hle fun heq ↦ hw_nc ?_
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hcont : ContinuousAt Ψ (Φ w) :=
        hΨcd.continuousOn.continuousAt (hV₀.mem_nhds (hΦUV hw.1))
      obtain ⟨ρ, hρ, hΨball⟩ := Metric.continuousAt_iff.mp hcont ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV₀ (Φ w) (hΦUV hw.1)
      let s : ℝ := min (ρ / 2) (δ / 2)
      have hs : 0 < s := lt_min (half_pos hρ) (half_pos hδ)
      let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      let y' := Φ w + s • e0
      have hy'V₀ : y' ∈ V₀ := hball (by
        rw [mem_ball, dist_eq_norm, show y' - Φ w = s • e0 by simp [y'], norm_smul,
          Real.norm_of_nonneg hs.le, show ‖e0‖ = 1 by simp [e0], mul_one]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ))
      have hy'_coord : 0 < y' ⟨0, hn⟩ := by
        simp only [y', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heq, zero_add]
        have he0_0 : e0 ⟨0, hn⟩ = 1 := by simp [e0]
        rw [he0_0, mul_one]
        exact hs
      refine ⟨Ψ y', (hchart (Ψ y') (hΨVU hy'V₀)).mpr (by rwa [hR hy'V₀]), ?_⟩
      rw [← hL hw.1, dist_comm]
      exact hΨball (by
        rw [dist_eq_norm, show y' - Φ w = s • e0 by simp [y'], norm_smul,
          Real.norm_of_nonneg hs.le, show ‖e0‖ = 1 by simp [e0], mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hρ))
    · intro hneg hcl_mem
      let W := U₀ ∩ (fun v ↦ Φ v ⟨0, hn⟩) ⁻¹' Iio 0
      have hW : IsOpen W :=
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp_continuousOn
          hΦcd.continuousOn).isOpen_inter_preimage hU₀ isOpen_Iio
      obtain ⟨v, hvW, hv_i⟩ := _root_.mem_closure_iff.mp hcl_mem W hW ⟨hw.1, hneg⟩
      exact lt_asymm hvW.2 ((hchart v hvW.1).mp hv_i)
  rw [TauCeti.PDE.c1OutwardNormal_eq_of_chart hΩ_c1.isOpen hU₁ hV₁ hΦUV₁ hΨVU₁ hL₁ hR₁
      hΦcd₁ hΨcd₁ hchart₁ ⟨hxU₀, hcl (frontier_subset_closure hx)⟩ hx_front,
    TauCeti.PDE.c1OutwardNormal_eq_of_chart hΩi.isOpen hU₀ hV₀ hΦUV hΨVU hL hR hΦcd hΨcd hchart
      hxU₀ hx]
  have hdiff_coord : DifferentiableAt ℝ (fun w ↦ Φ w ⟨0, hn⟩) x := by
    have hΦat : DifferentiableAt ℝ Φ x :=
      (hΦcd.contDiffAt (hU₀.mem_nhds hxU₀)).differentiableAt one_ne_zero
    exact (EuclideanSpace.proj ⟨0, hn⟩ :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiableAt.comp x hΦat
  let g0 : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ Φ w ⟨0, hn⟩
  let G := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ g0 x)
  have hg0 : HasGradientAt g0 G x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa [G, g0] using hdiff_coord.hasFDerivAt
  have hg1 : HasGradientAt (fun w ↦ Φ₁ w ⟨0, hn⟩) (-G) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hneg_f : (fun w ↦ Φ₁ w ⟨0, hn⟩) = fun w ↦ -(g0 w) := by ext w; simp [Φ₁, g0]
    have heq_dual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-G) =
        -fderiv ℝ g0 x := by
      rw [map_neg]
      simp [G]
    rw [hneg_f, heq_dual]
    exact hdiff_coord.hasFDerivAt.neg
  have hgrad_neg : gradient (fun w ↦ Φ₁ w ⟨0, hn⟩) x = -gradient g0 x := by
    rw [hg1.gradient, hg0.gradient]
  dsimp only [g0] at hgrad_neg
  simp only [hgrad_neg, norm_neg, smul_neg, neg_neg]

/-- Additive decomposition of Euclidean surface measure on `Ωo \ closure Ωi`:
`euclideanSurfaceMeasure (Ωo \ closure Ωi) = euclideanSurfaceMeasure Ωo +
euclideanSurfaceMeasure Ωi`. -/
theorem euclideanSurfaceMeasure_sdiff_closure {n : ℕ} {hn : 0 < n}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo : TauCeti.PDE.IsC1Domain hn Ωo)
    (hΩi : TauCeti.PDE.IsC1Domain hn Ωi) (hcl : closure Ωi ⊆ Ωo) :
    TauCeti.PDE.euclideanSurfaceMeasure (Ωo \ closure Ωi) =
      TauCeti.PDE.euclideanSurfaceMeasure Ωo + TauCeti.PDE.euclideanSurfaceMeasure Ωi := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, TauCeti.PDE.euclideanSurfaceMeasure_def,
    TauCeti.PDE.euclideanSurfaceMeasure_def,
    frontier_sdiff_closure_of_isC1Domain hΩo hΩi hcl]
  exact Measure.restrict_union (disjoint_frontier_of_closure_subset_open hΩo.isOpen hcl)
    isClosed_frontier.measurableSet

end NestedAndPerforatedDomains

end HolderPotential

end
