module

public import PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryLift
public import PaperLib.Analysis.ParabolicEllipticSchauder.ChartAssembly

/-!
# Global $C^{2,\theta}$ Screened Elliptic Neumann Regularity

This module assembles the interior and boundary local $C^{2,\theta}$ Schauder lifts
(`exists_interior_c2Holder_lift`, `ConormalChart.exists_boundary_c2Holder_lift`) together with the
chart-piece $C^{2,\theta}$ estimates (`c2Holder_chart_piece_interior`,
`c2Holder_chart_piece_boundary`) and the weak-to-classical bridge
(`exists_isWeakScreenedNeumannSolution`, `isClassicalScreenedNeumannSolution_of_contDiff_ae_eq`)
via a finite compact cover of $\overline{\Omega}$ and a smooth partition of unity, proving the
Gilbarg–Trudinger screened elliptic Neumann Schauder theorem
(`screenedElliptic_neumann_schauder_proved`).

## Main declarations

* `TauCeti.PDE.screenedElliptic_neumann_schauder_proved`: pure-proof under standard Lean axioms of
  `TauCeti.PDE.screenedElliptic_neumann_schauder`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology Filter TauCeti
open PaperLib.Analysis.ParabolicEllipticSchauder
open scoped ContDiff ENNReal Gradient NNReal

namespace TauCeti.PDE

section GlobalNeumannRegularity

/-- Unified local chart estimate around any point $x \in \overline{\Omega}$: produces an open
neighborhood $U$ and radius $r > 0$ with $\overline{B(x, 2r)} \subseteq U$ such that for every
compactly supported smooth cutoff $\psi$ with $\mathrm{tsupp}\,\psi \subseteq U$, there is a
uniform constant $C_{\mathrm{loc}} \ge 0$ yielding for every weak screened Neumann solution $u$
(with source $g \in C^\theta(\overline{\Omega})$) a local continuous representative $f$ on
$\Omega \cap U$ and global $C^{2,\theta}$ piece $v$ agreeing with $\psi f$ on $\Omega \cap U$ and
vanishing outside $U$. -/
private lemma exists_local_chart_estimate {m : ℕ} {θ lam : ℝ}
    {D : GaussGreenBundle (m + 1)} (hD : IsSmoothNeumannDomain θ D) (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ closure D.interiorSet) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (r : ℝ),
      IsOpen U ∧ 0 < r ∧ closedBall x (2 * r) ⊆ U ∧
      ∀ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ C_loc : ℝ, 0 ≤ C_loc ∧
          ∀ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
            MemSpatialHolder θ D.interiorSet g →
            ∀ u : W1p volume ⟨D.interiorSet, hD.isOpen⟩ 2,
              IsWeakScreenedNeumannSolution lam g u →
              ∃ (f v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
                ContinuousOn f (D.interiorSet ∩ U) ∧
                (W1p.value u =ᵐ[volume.restrict (D.interiorSet ∩ U)] f) ∧
                (∀ y ∈ D.interiorSet ∩ U, v y = ψ y * f y) ∧
                (∀ y ∉ U, v y = 0) ∧
                ContDiff ℝ 2 v ∧
                (∃ F0 : HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
                  (∀ y, v y = F0 y) ∧
                  ‖F0‖ ≤ C_loc * spatialHolderNorm θ D.interiorSet g) ∧
                (∀ i : Fin (m + 1),
                  ∃ F1 : HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
                    (∀ y, gradient v y i = F1 y) ∧
                    ‖F1‖ ≤ C_loc * spatialHolderNorm θ D.interiorSet g) ∧
                (∀ i j : Fin (m + 1),
                  ∃ F2 : HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
                    (∀ y, spatialSecondPartial i j v y = F2 y) ∧
                    ‖F2‖ ≤ C_loc * spatialHolderNorm θ D.interiorSet g) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hθ0 : 0 < θ := hD.theta_pos
  have hθ1 : θ < 1 := hD.theta_lt_one
  by_cases hx_int : x ∈ D.interiorSet
  · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hD.isOpen x hx_int
    let r_int : ℝ := ρ / 5
    have hr_int : 0 < r_int := by dsimp only [r_int]; linarith
    have hball4 : closedBall x (4 * r_int) ⊆ D.interiorSet :=
      (closedBall_subset_ball (by dsimp only [r_int]; linarith)).trans hρ_sub
    let U : Set E := ball x r_int
    let r : ℝ := r_int / 4
    have hr : 0 < r := by dsimp only [r]; linarith
    have hcball : closedBall x (2 * r) ⊆ U :=
      closedBall_subset_ball (by dsimp only [r]; linarith)
    refine ⟨U, r, isOpen_ball, hr, hcball, fun ψ hψ_cd hψ_cpt hψ_tsupp ↦ ?_⟩
    obtain ⟨C1, hC1_nn, hlift⟩ := exists_interior_c2Holder_lift hD hlam hr_int hball4
    obtain ⟨C2, hC2_nn, hpiece⟩ :=
      c2Holder_chart_piece_interior (m := m) hθ0 hθ1 hψ_cd hψ_cpt
    refine ⟨C2 * C1, mul_nonneg hC2_nn hC1_nn, fun g hg u hu ↦ ?_⟩
    obtain ⟨w, hw_norm, hw_ae⟩ := hlift g hg u hu
    obtain ⟨hv_cd2, ⟨F0, hF0_eq, hF0_bd⟩, hF1_ex, hF2_ex⟩ := hpiece w
    refine ⟨(w : E → ℝ), fun y ↦ ψ y * w y, w.contDiff_two.continuous.continuousOn,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hw_ae,
      fun _ _ ↦ rfl, fun y hy ↦ ?_, hv_cd2, ?_, ?_, ?_⟩
    · dsimp only
      rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (hψ_tsupp hm)), zero_mul]
    · refine ⟨F0, hF0_eq, hF0_bd.trans ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hw_norm hC2_nn
    · intro i
      obtain ⟨F1, hF1_eq, hF1_bd⟩ := hF1_ex i
      refine ⟨F1, hF1_eq, hF1_bd.trans ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hw_norm hC2_nn
    · intro i j
      obtain ⟨F2, hF2_eq, hF2_bd⟩ := hF2_ex i j
      refine ⟨F2, hF2_eq, hF2_bd.trans ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hw_norm hC2_nn
  · have hx_fr : x ∈ frontier D.interiorSet := by
      refine ⟨hx, ?_⟩
      rwa [hD.isOpen.interior_eq]
    obtain ⟨r₀, M, hck⟩ := hD.hasCkHolderBoundary
    obtain ⟨χ⟩ := exists_conormalChart hck hθ0 hx_fr
    let U : Set E := χ.homeomorph '' ball (0 : E) (3 / 16 * χ.radius)
    have hB_sub_cball : ball (0 : E) (3 / 16 * χ.radius) ⊆ closedBall (0 : E) χ.radius :=
      ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith [χ.radius_pos]))
    have hB_sub_src : ball (0 : E) (3 / 16 * χ.radius) ⊆ χ.homeomorph.source :=
      hB_sub_cball.trans χ.closedBall_subset_source
    have hU_open : IsOpen U :=
      χ.homeomorph.isOpen_image_of_subset_source isOpen_ball hB_sub_src
    have hU_sub_tgt : U ⊆ χ.homeomorph.target := by
      rintro y ⟨z, hz, rfl⟩
      exact χ.homeomorph.map_source (hB_sub_src hz)
    have hx_U : x ∈ U := by
      refine ⟨0, mem_ball_self (by linarith [χ.radius_pos]), ?_⟩
      have hcoe := congrFun χ.coe_homeomorph 0
      rw [hcoe, χ.map_zero]
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU_open x hx_U
    let r : ℝ := ρ / 3
    have hr : 0 < r := by dsimp only [r]; linarith
    have hcball : closedBall x (2 * r) ⊆ U :=
      (closedBall_subset_ball (by dsimp only [r]; linarith)).trans hρ_sub
    have hΩU_eq : D.interiorSet ∩ U =
        χ.homeomorph '' (ball (0 : E) (3 / 16 * χ.radius) ∩ {y | 0 < verticalCoord y}) := by
      ext z
      constructor
      · rintro ⟨hzΩ, y, hyB, rfl⟩
        have hcoe : χ.homeomorph y = χ.map y := congrFun χ.coe_homeomorph y
        have hpos : 0 < verticalCoord y :=
          (χ.mem_domain_iff y (hB_sub_cball hyB)).mp (hcoe ▸ hzΩ)
        exact ⟨y, ⟨hyB, hpos⟩, rfl⟩
      · rintro ⟨y, ⟨hyB, hpos⟩, rfl⟩
        have hcoe : χ.homeomorph y = χ.map y := congrFun χ.coe_homeomorph y
        have hzΩ : χ.homeomorph y ∈ D.interiorSet := by
          rw [hcoe]
          exact (χ.mem_domain_iff y (hB_sub_cball hyB)).mpr hpos
        exact ⟨hzΩ, y, hyB, rfl⟩
    refine ⟨U, r, hU_open, hr, hcball, fun ψ hψ_cd _hψ_cpt hψ_tsupp ↦ ?_⟩
    obtain ⟨C1, hC1_nn, hlift⟩ := χ.exists_boundary_c2Holder_lift hD hlam
    obtain ⟨C2, hC2_nn, hpiece⟩ :=
      c2Holder_chart_piece_boundary hθ0 hθ1 χ hψ_cd (hψ_tsupp.trans (image_mono hB_sub_cball))
    refine ⟨C2 * C1, mul_nonneg hC2_nn hC1_nn, fun g hg u hu ↦ ?_⟩
    obtain ⟨w, hw_norm, hw_ae⟩ := hlift g hg u hu
    obtain ⟨hv_cd2, ⟨F0, hF0_eq, hF0_bd⟩, hF1_ex, hF2_ex⟩ := hpiece w
    have hcont_f : ContinuousOn (fun y ↦ w (χ.homeomorph.symm y)) (D.interiorSet ∩ U) :=
      w.contDiff_two.continuous.comp_continuousOn
        (χ.homeomorph.continuousOn_symm.mono (inter_subset_right.trans hU_sub_tgt))
    have hae_f : W1p.value u =ᵐ[volume.restrict (D.interiorSet ∩ U)]
        fun y ↦ w (χ.homeomorph.symm y) := by
      rw [hΩU_eq]; exact hw_ae
    refine ⟨fun y ↦ w (χ.homeomorph.symm y), fun y ↦ ψ y * w (χ.homeomorph.symm y),
      hcont_f, hae_f, fun _ _ ↦ rfl, fun y hy ↦ ?_, hv_cd2, ?_, ?_, ?_⟩
    · dsimp only
      rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (hψ_tsupp hm)), zero_mul]
    · refine ⟨F0, hF0_eq, hF0_bd.trans ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hw_norm hC2_nn
    · intro i
      obtain ⟨F1, hF1_eq, hF1_bd⟩ := hF1_ex i
      refine ⟨F1, hF1_eq, hF1_bd.trans ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hw_norm hC2_nn
    · intro i j
      obtain ⟨F2, hF2_eq, hF2_bd⟩ := hF2_ex i j
      refine ⟨F2, hF2_eq, hF2_bd.trans ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hw_norm hC2_nn

/-- Global $C^{2,\theta}$ screened elliptic Neumann Schauder theorem on $\mathbb{R}^{m+1}$. -/
private lemma screenedElliptic_neumann_schauder_succ {m : ℕ} {θ lam : ℝ}
    {D : GaussGreenBundle (m + 1)} (hD : IsSmoothNeumannDomain θ D) (hlam : 0 < lam) :
    ∃ C_ell : ℝ, 0 ≤ C_ell ∧
      ∀ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, MemSpatialHolder θ D.interiorSet g →
        ∃ V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
          MemSpatialC2Holder θ D.interiorSet V ∧
            IsClassicalScreenedNeumannSolution D lam g V ∧
            spatialC2HolderNorm θ D.interiorSet V ≤
              C_ell * spatialHolderNorm θ D.interiorSet g := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hθ0 : 0 < θ := hD.theta_pos
  have hθ1 : θ < 1 := hD.theta_lt_one
  -- Step 1: Compact cover of `closure D.interiorSet` by local chart neighborhoods.
  have hchart_all : ∀ x : closure D.interiorSet,
      ∃ (U : Set E) (r : ℝ),
        IsOpen U ∧ 0 < r ∧ closedBall (x : E) (2 * r) ⊆ U ∧
        ∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
          ∃ C_loc : ℝ, 0 ≤ C_loc ∧
            ∀ (g : E → ℝ), MemSpatialHolder θ D.interiorSet g →
              ∀ u : W1p volume ⟨D.interiorSet, hD.isOpen⟩ 2,
                IsWeakScreenedNeumannSolution lam g u →
                ∃ (f v : E → ℝ),
                  ContinuousOn f (D.interiorSet ∩ U) ∧
                  (W1p.value u =ᵐ[volume.restrict (D.interiorSet ∩ U)] f) ∧
                  (∀ y ∈ D.interiorSet ∩ U, v y = ψ y * f y) ∧
                  (∀ y ∉ U, v y = 0) ∧
                  ContDiff ℝ 2 v ∧
                  (∃ F0 : HolderSpace θ.toNNReal E ℝ,
                    (∀ y, v y = F0 y) ∧
                    ‖F0‖ ≤ C_loc * spatialHolderNorm θ D.interiorSet g) ∧
                  (∀ i : Fin (m + 1),
                    ∃ F1 : HolderSpace θ.toNNReal E ℝ,
                      (∀ y, gradient v y i = F1 y) ∧
                      ‖F1‖ ≤ C_loc * spatialHolderNorm θ D.interiorSet g) ∧
                  (∀ i j : Fin (m + 1),
                    ∃ F2 : HolderSpace θ.toNNReal E ℝ,
                      (∀ y, spatialSecondPartial i j v y = F2 y) ∧
                      ‖F2‖ ≤ C_loc * spatialHolderNorm θ D.interiorSet g) :=
    fun x ↦ exists_local_chart_estimate hD hlam x.2
  choose U r hU_open hr_pos hcball hEst using hchart_all
  have hcover : closure D.interiorSet ⊆ ⋃ x : closure D.interiorSet, ball (x : E) (r x) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr_pos ⟨y, hy⟩)⟩
  obtain ⟨s, hs_cov⟩ :=
    hD.isBounded.isCompact_closure.elim_finite_subcover (fun x : closure D.interiorSet ↦
      ball (x : E) (r x)) (fun _ ↦ isOpen_ball) hcover
  -- Step 2: Smooth partition of unity `{ψ k | k : s}` subordinate to `{U k.1}`.
  let bump : ∀ k : s, ContDiffBump (k.1 : E) := fun k ↦
    { rIn := r k.1, rOut := 2 * r k.1,
      rIn_pos := hr_pos k.1, rIn_lt_rOut := by linarith [hr_pos k.1] }
  let ρ : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let σ : E → ℝ := fun y ↦ ∑ k : s, bump k y
  let denom : E → ℝ := fun y ↦ σ y + ρ (σ y)
  have hσ_nn : ∀ y, 0 ≤ σ y := fun y ↦
    Finset.sum_nonneg fun k _ ↦ (bump k).nonneg
  have hσ_cd : ContDiff ℝ ∞ σ :=
    ContDiff.sum fun k _ ↦ (bump k).contDiff
  have hdenom_cd : ContDiff ℝ ∞ denom :=
    hσ_cd.add (ρ.contDiff.comp hσ_cd)
  have hdenom_pos : ∀ y, 0 < denom y := fun y ↦ by
    dsimp only [denom]
    rcases le_or_gt (σ y) (1 / 4) with hle | hgt
    · have hmem : σ y ∈ closedBall (0 : ℝ) ρ.rIn := by
        rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (hσ_nn y)]
        exact hle
      rw [ρ.one_of_mem_closedBall hmem]
      linarith [hσ_nn y]
    · linarith [ρ.nonneg (x := σ y)]
  let ψ : s → E → ℝ := fun k y ↦ bump k y / denom y
  have hψ_cd : ∀ k : s, ContDiff ℝ ∞ (ψ k) := fun k ↦
    (bump k).contDiff.div hdenom_cd fun y ↦ (hdenom_pos y).ne'
  have hψ_supp_sub : ∀ k : s, Function.support (ψ k) ⊆ Function.support (bump k) := by
    intro k y hy h0
    apply hy
    simp only [ψ, h0, zero_div]
  have hψ_tsupp : ∀ k : s, tsupport (ψ k) ⊆ U k.1 := fun k ↦ by
    have h1 : tsupport (ψ k) ⊆ tsupport (bump k) := closure_mono (hψ_supp_sub k)
    have h2 : tsupport (bump k) = closedBall (k.1 : E) (2 * r k.1) := (bump k).tsupport_eq
    exact h1.trans (h2.symm ▸ hcball k.1)
  have hψ_cpt : ∀ k : s, HasCompactSupport (ψ k) := fun k ↦
    HasCompactSupport.of_support_subset_isCompact (bump k).hasCompactSupport
      ((hψ_supp_sub k).trans (subset_tsupport _))
  have hψ_sum_one : ∀ y ∈ closure D.interiorSet, ∑ k : s, ψ k y = 1 := by
    intro y hy
    have hy_cov := hs_cov hy
    rw [mem_iUnion₂] at hy_cov
    obtain ⟨x₀, hx₀_s, hy_ball⟩ := hy_cov
    let k₀ : s := ⟨x₀, hx₀_s⟩
    have hbk₀ : bump k₀ y = 1 :=
      (bump k₀).one_of_mem_closedBall (ball_subset_closedBall hy_ball)
    have hσ_ge : 1 ≤ σ y := by
      calc (1 : ℝ) = bump k₀ y := hbk₀.symm
        _ ≤ ∑ k : s, bump k y :=
            Finset.single_le_sum (fun k _ ↦ (bump k).nonneg) (Finset.mem_univ k₀)
    have hρ_zero : ρ (σ y) = 0 := by
      apply ρ.zero_of_le_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
      change (1 / 2 : ℝ) ≤ σ y
      linarith
    have hden_eq : denom y = σ y := by simp only [denom, hρ_zero, add_zero]
    have hσ_ne : σ y ≠ 0 := by linarith
    simp only [ψ, hden_eq, ← Finset.sum_div]
    exact div_self hσ_ne
  -- Step 3: Extract uniform chart constants `C_loc k` independent of `g`.
  have hC_all : ∀ k : s, ∃ C_loc : ℝ, 0 ≤ C_loc ∧
      ∀ (g : E → ℝ), MemSpatialHolder θ D.interiorSet g →
        ∀ u : W1p volume ⟨D.interiorSet, hD.isOpen⟩ 2,
          IsWeakScreenedNeumannSolution lam g u →
          ∃ (f v : E → ℝ),
            ContinuousOn f (D.interiorSet ∩ U k.1) ∧
            (W1p.value u =ᵐ[volume.restrict (D.interiorSet ∩ U k.1)] f) ∧
            (∀ y ∈ D.interiorSet ∩ U k.1, v y = ψ k y * f y) ∧
            (∀ y ∉ U k.1, v y = 0) ∧
            ContDiff ℝ 2 v ∧
            (∃ F0 : HolderSpace θ.toNNReal E ℝ,
              (∀ y, v y = F0 y) ∧
              ‖F0‖ ≤ C_loc * spatialHolderNorm θ D.interiorSet g) ∧
            (∀ i : Fin (m + 1),
              ∃ F1 : HolderSpace θ.toNNReal E ℝ,
                (∀ y, gradient v y i = F1 y) ∧
                ‖F1‖ ≤ C_loc * spatialHolderNorm θ D.interiorSet g) ∧
            (∀ i j : Fin (m + 1),
              ∃ F2 : HolderSpace θ.toNNReal E ℝ,
                (∀ y, spatialSecondPartial i j v y = F2 y) ∧
                ‖F2‖ ≤ C_loc * spatialHolderNorm θ D.interiorSet g) :=
    fun k ↦ hEst k.1 (ψ k) (hψ_cd k) (hψ_cpt k) (hψ_tsupp k)
  choose C_loc hC_loc_nn hChart using hC_all
  let C_sum : ℝ := ∑ k : s, C_loc k
  have hC_sum_nn : 0 ≤ C_sum := Finset.sum_nonneg fun k _ ↦ hC_loc_nn k
  let N : ℝ := (m + 1 : ℕ)
  let C_ell : ℝ := 2 * (1 + N + N * N) * C_sum
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  have hC_ell_nn : 0 ≤ C_ell :=
    mul_nonneg (mul_nonneg (by norm_num) (by nlinarith)) hC_sum_nn
  -- Step 4: Given `g ∈ C^θ(closure Ω)`, build weak solution `u` and glue `V = ∑ k, v k`.
  refine ⟨C_ell, hC_ell_nn, fun g hg ↦ ?_⟩
  let Mg : ℝ := spatialHolderNorm θ D.interiorSet g
  have hMg_nn : 0 ≤ Mg := by
    dsimp only [Mg]; rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
  obtain ⟨u, hu_weak, _, _⟩ := exists_isWeakScreenedNeumannSolution hD hlam hg
  have hpieces : ∀ k : s, ∃ (f v : E → ℝ),
      ContinuousOn f (D.interiorSet ∩ U k.1) ∧
      (W1p.value u =ᵐ[volume.restrict (D.interiorSet ∩ U k.1)] f) ∧
      (∀ y ∈ D.interiorSet ∩ U k.1, v y = ψ k y * f y) ∧
      (∀ y ∉ U k.1, v y = 0) ∧
      ContDiff ℝ 2 v ∧
      (∃ F0 : HolderSpace θ.toNNReal E ℝ,
        (∀ y, v y = F0 y) ∧ ‖F0‖ ≤ C_loc k * Mg) ∧
      (∀ i : Fin (m + 1),
        ∃ F1 : HolderSpace θ.toNNReal E ℝ,
          (∀ y, gradient v y i = F1 y) ∧ ‖F1‖ ≤ C_loc k * Mg) ∧
      (∀ i j : Fin (m + 1),
        ∃ F2 : HolderSpace θ.toNNReal E ℝ,
          (∀ y, spatialSecondPartial i j v y = F2 y) ∧ ‖F2‖ ≤ C_loc k * Mg) :=
    fun k ↦ hChart k g hg u hu_weak
  choose f v hf_cont hf_ae hv_in hv_out hv_cd2 hF0_ex hF1_ex hF2_ex using hpieces
  let V : E → ℝ := fun y ↦ ∑ k : s, v k y
  have hV_cd2 : ContDiff ℝ 2 V := ContDiff.sum fun k _ ↦ hv_cd2 k
  -- Step 5: Pairwise agreement on open overlaps implies `W1p.value u =ᵐ[Ω] V`.
  have hoverlap : ∀ k l : s, ∀ y ∈ D.interiorSet ∩ U k.1 ∩ U l.1, f k y = f l y := by
    intro k l
    let W : Set E := D.interiorSet ∩ U k.1 ∩ U l.1
    have hW_open : IsOpen W := (hD.isOpen.inter (hU_open k.1)).inter (hU_open l.1)
    have hW_sub_k : W ⊆ D.interiorSet ∩ U k.1 := inter_subset_left
    have hW_sub_l : W ⊆ D.interiorSet ∩ U l.1 := fun y hy ↦ ⟨hy.1.1, hy.2⟩
    have hae_k : W1p.value u =ᵐ[volume.restrict W] f k :=
      ae_restrict_of_ae_restrict_of_subset hW_sub_k (hf_ae k)
    have hae_l : W1p.value u =ᵐ[volume.restrict W] f l :=
      ae_restrict_of_ae_restrict_of_subset hW_sub_l (hf_ae l)
    exact Measure.eqOn_open_of_ae_eq (hae_k.symm.trans hae_l) hW_open
      ((hf_cont k).mono hW_sub_k) ((hf_cont l).mono hW_sub_l)
  have hV_eq_f : ∀ k : s, ∀ y ∈ D.interiorSet ∩ U k.1, V y = f k y := by
    intro k y hy
    have hterm : ∀ l : s, v l y = ψ l y * f k y := fun l ↦ by
      by_cases hyl : y ∈ U l.1
      · rw [hv_in l y ⟨hy.1, hyl⟩, hoverlap l k y ⟨⟨hy.1, hyl⟩, hy.2⟩]
      · have hψ0 : ψ l y = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm ↦ hyl (hψ_tsupp l hm))
        rw [hv_out l y hyl, hψ0, zero_mul]
    calc V y = ∑ l : s, v l y := rfl
      _ = ∑ l : s, ψ l y * f k y := Finset.sum_congr rfl fun l _ ↦ hterm l
      _ = (∑ l : s, ψ l y) * f k y := (Finset.sum_mul _ _ _).symm
      _ = 1 * f k y := by rw [hψ_sum_one y (subset_closure hy.1)]
      _ = f k y := one_mul _
  have hVu_each : ∀ k : s,
      W1p.value u =ᵐ[volume.restrict (D.interiorSet ∩ U k.1)] V := fun k ↦ by
    have hmeas : MeasurableSet (D.interiorSet ∩ U k.1) :=
      (hD.isOpen.inter (hU_open k.1)).measurableSet
    have hV_ae_f : V =ᵐ[volume.restrict (D.interiorSet ∩ U k.1)] f k :=
      ae_restrict_of_forall_mem hmeas (hV_eq_f k)
    exact (hf_ae k).trans hV_ae_f.symm
  have hΩ_sub_iUnion : D.interiorSet ⊆ ⋃ k : s, (D.interiorSet ∩ U k.1) := by
    intro y hy
    have hy_cov := hs_cov (subset_closure hy)
    rw [mem_iUnion₂] at hy_cov
    obtain ⟨x₀, hx₀_s, hy_ball⟩ := hy_cov
    have hy_U : y ∈ U x₀ :=
      hcball x₀ (ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith [hr_pos x₀]) hy_ball))
    exact mem_iUnion.mpr ⟨⟨x₀, hx₀_s⟩, ⟨hy, hy_U⟩⟩
  have hVu : W1p.value u =ᵐ[volume.restrict D.interiorSet] V := by
    have hiUnion : W1p.value u =ᵐ[volume.restrict (⋃ k : s, (D.interiorSet ∩ U k.1))] V :=
      (ae_restrict_iUnion_iff (fun k : s ↦ D.interiorSet ∩ U k.1)
        (fun y ↦ W1p.value u y = V y)).mpr hVu_each
    exact ae_restrict_of_ae_restrict_of_subset hΩ_sub_iUnion hiUnion
  have hV_sol : IsClassicalScreenedNeumannSolution D lam g V :=
    isClassicalScreenedNeumannSolution_of_contDiff_ae_eq hD
      ((memSpatialHolder_iff.mp hg).2.2.1.mono subset_closure) hu_weak hV_cd2 hVu
  -- Step 6: Global `C^{2,θ}` norm bound from `HolderSpace` representatives.
  choose F0 hF0_eq hF0_bd using hF0_ex
  choose F1 hF1_eq hF1_bd using hF1_ex
  choose F2 hF2_eq hF2_bd using hF2_ex
  have hV_enorm : spatialHolderENorm θ D.interiorSet V ≤ ENNReal.ofReal (2 * (C_sum * Mg)) := by
    let F0_tot : HolderSpace θ.toNNReal E ℝ := ∑ k : s, F0 k
    have hV_eq : ∀ y, V y = F0_tot y := fun y ↦ by
      simp only [V, F0_tot, HolderSpace.sum_apply, hF0_eq]
    have hnorm : ‖F0_tot‖ ≤ C_sum * Mg := by
      calc ‖∑ k : s, F0 k‖ ≤ ∑ k : s, ‖F0 k‖ := norm_sum_le _ _
        _ ≤ ∑ k : s, C_loc k * Mg := Finset.sum_le_sum fun k _ ↦ hF0_bd k
        _ = C_sum * Mg := (Finset.sum_mul _ _ _).symm
    exact (spatialHolderENorm_le_of_holderSpace hθ0 D.interiorSet F0_tot hV_eq).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hgrad_sum : ∀ (i : Fin (m + 1)) (y : E),
      gradient V y i = ∑ k : s, gradient (v k) y i := fun i y ↦ by
    rw [gradient_apply_eq_fderiv]
    have hfd : fderiv ℝ V y = ∑ k : s, fderiv ℝ (v k) y :=
      fderiv_fun_sum fun k _ ↦ (hv_cd2 k).differentiable (by norm_num) y
    rw [hfd, sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ (gradient_apply_eq_fderiv (v k) y i).symm
  have hgrad_enorm : ∀ i : Fin (m + 1),
      spatialHolderENorm θ D.interiorSet (fun y ↦ gradient V y i) ≤
        ENNReal.ofReal (2 * (C_sum * Mg)) := fun i ↦ by
    let F1_tot : HolderSpace θ.toNNReal E ℝ := ∑ k : s, F1 k i
    have h1_eq : ∀ y, gradient V y i = F1_tot y := fun y ↦ by
      rw [hgrad_sum i y]
      simp only [F1_tot, HolderSpace.sum_apply, hF1_eq]
    have hnorm : ‖F1_tot‖ ≤ C_sum * Mg := by
      calc ‖∑ k : s, F1 k i‖ ≤ ∑ k : s, ‖F1 k i‖ := norm_sum_le _ _
        _ ≤ ∑ k : s, C_loc k * Mg := Finset.sum_le_sum fun k _ ↦ hF1_bd k i
        _ = C_sum * Mg := (Finset.sum_mul _ _ _).symm
    exact (spatialHolderENorm_le_of_holderSpace hθ0 D.interiorSet F1_tot h1_eq).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hsec_sum : ∀ (i j : Fin (m + 1)) (y : E),
      spatialSecondPartial i j V y = ∑ k : s, spatialSecondPartial i j (v k) y := fun i j y ↦ by
    rw [spatialSecondPartial_apply]
    have hfun : (fun z ↦ gradient V z j) = fun z ↦ ∑ k : s, gradient (v k) z j :=
      funext (hgrad_sum j)
    rw [hfun]
    have hdiff : ∀ k ∈ (Finset.univ : Finset s),
        DifferentiableAt ℝ (fun z ↦ gradient (v k) z j) y := fun k _ ↦
      ((EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff.comp
        (contDiff_gradient (k := 1) (hv_cd2 k))).differentiable one_ne_zero y
    rw [fderiv_fun_sum hdiff, sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ (spatialSecondPartial_apply i j (v k) y).symm
  have hsec_enorm : ∀ i j : Fin (m + 1),
      spatialHolderENorm θ D.interiorSet (spatialSecondPartial i j V) ≤
        ENNReal.ofReal (2 * (C_sum * Mg)) := fun i j ↦ by
    let F2_tot : HolderSpace θ.toNNReal E ℝ := ∑ k : s, F2 k i j
    have h2_eq : ∀ y, spatialSecondPartial i j V y = F2_tot y := fun y ↦ by
      rw [hsec_sum i j y]
      simp only [F2_tot, HolderSpace.sum_apply, hF2_eq]
    have hnorm : ‖F2_tot‖ ≤ C_sum * Mg := by
      calc ‖∑ k : s, F2 k i j‖ ≤ ∑ k : s, ‖F2 k i j‖ := norm_sum_le _ _
        _ ≤ ∑ k : s, C_loc k * Mg := Finset.sum_le_sum fun k _ ↦ hF2_bd k i j
        _ = C_sum * Mg := (Finset.sum_mul _ _ _).symm
    exact (spatialHolderENorm_le_of_holderSpace hθ0 D.interiorSet F2_tot h2_eq).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  let B : ℝ := 2 * (C_sum * Mg)
  have hB_nn : 0 ≤ B := mul_nonneg (by norm_num) (mul_nonneg hC_sum_nn hMg_nn)
  have hsum1 : (∑ i : Fin (m + 1),
      spatialHolderENorm θ D.interiorSet (fun y ↦ gradient V y i)) ≤
      ENNReal.ofReal (N * B) := by
    calc (∑ i : Fin (m + 1),
            spatialHolderENorm θ D.interiorSet (fun y ↦ gradient V y i))
        ≤ ∑ _i : Fin (m + 1), ENNReal.ofReal B :=
          Finset.sum_le_sum fun i _ ↦ hgrad_enorm i
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal B := by
          simp [Finset.sum_const, Finset.card_univ]
      _ = ENNReal.ofReal (N * B) := by
          rw [ENNReal.ofReal_mul hN_nn, ENNReal.ofReal_natCast]
  have hsum2 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      spatialHolderENorm θ D.interiorSet (spatialSecondPartial i j V)) ≤
      ENNReal.ofReal (N * N * B) := by
    calc (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            spatialHolderENorm θ D.interiorSet (spatialSecondPartial i j V))
        ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), ENNReal.ofReal B :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hsec_enorm i j
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * (((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal B) := by
          simp [Finset.sum_const, Finset.card_univ]
      _ = ENNReal.ofReal (N * N * B) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hN_nn hN_nn), ENNReal.ofReal_mul hN_nn,
            ENNReal.ofReal_natCast, mul_assoc]
  have hC2_enorm : spatialC2HolderENorm θ D.interiorSet V ≤ ENNReal.ofReal (C_ell * Mg) := by
    rw [spatialC2HolderENorm_apply]
    calc spatialHolderENorm θ D.interiorSet V +
          (∑ i : Fin (m + 1), spatialHolderENorm θ D.interiorSet (fun y ↦ gradient V y i)) +
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            spatialHolderENorm θ D.interiorSet (spatialSecondPartial i j V))
        ≤ ENNReal.ofReal B + ENNReal.ofReal (N * B) + ENNReal.ofReal (N * N * B) :=
          add_le_add (add_le_add hV_enorm hsum1) hsum2
      _ = ENNReal.ofReal (B + N * B + N * N * B) := by
          rw [← ENNReal.ofReal_add hB_nn (mul_nonneg hN_nn hB_nn),
            ← ENNReal.ofReal_add (add_nonneg hB_nn (mul_nonneg hN_nn hB_nn))
              (mul_nonneg (mul_nonneg hN_nn hN_nn) hB_nn)]
      _ = ENNReal.ofReal (C_ell * Mg) := by
          congr 1
          dsimp only [C_ell, B]
          ring
  have hV_c2 : MemSpatialC2Holder θ D.interiorSet V :=
    memSpatialC2Holder_iff.mpr ⟨hθ0, hθ1, hV_cd2, hC2_enorm.trans_lt ENNReal.ofReal_lt_top⟩
  have hV_norm : spatialC2HolderNorm θ D.interiorSet V ≤ C_ell * Mg := by
    rw [spatialC2HolderNorm_apply]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC_ell_nn hMg_nn) hC2_enorm
  exact ⟨V, hV_c2, hV_sol, hV_norm⟩

/-- **Gilbarg–Trudinger screened elliptic Neumann Schauder regularity** (pure-proof in Lean with
standard axioms):
on every smooth $C^{2,\theta}$ Neumann domain $D$ in $\mathbb{R}^n$ ($\theta \in (0, 1)$) with
screening parameter $\lambda > 0$, there exists a uniform Schauder constant $C_{\mathrm{ell}} \ge 0$
such that every source $g \in C^\theta(\overline{\Omega})$ admits a classical screened Neumann
solution $V \in C^{2,\theta}(\overline{\Omega})$ satisfying
$\|V\|_{C^{2,\theta}(\overline{\Omega})} \le C_{\mathrm{ell}} \|g\|_{C^\theta(\overline{\Omega})}$.
-/
theorem screenedElliptic_neumann_schauder_proved {n : ℕ} {θ lam : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hlam : 0 < lam) :
    ∃ C_ell : ℝ, 0 ≤ C_ell ∧
      ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, MemSpatialHolder θ D.interiorSet g →
        ∃ V : EuclideanSpace ℝ (Fin n) → ℝ,
          MemSpatialC2Holder θ D.interiorSet V ∧
            IsClassicalScreenedNeumannSolution D lam g V ∧
            spatialC2HolderNorm θ D.interiorSet V ≤
              C_ell * spatialHolderNorm θ D.interiorSet g := by
  have hn : 2 ≤ n := hD.two_le_dim
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm⟩
  exact screenedElliptic_neumann_schauder_succ hD hlam

end GlobalNeumannRegularity

end TauCeti.PDE
