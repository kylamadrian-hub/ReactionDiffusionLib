module

public import PaperLib.Analysis.EllipticPDE.DirichletHolderSpace
public import PaperLib.Analysis.EllipticPDE.DomainGeometry
public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import PaperLib.Analysis.EllipticPDE.SchauderBoundaryPullback
import PaperLib.Analysis.EllipticPDE.ChartBootstrap
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
import TauCeti.Topology.MetricSpace.Holder

/-!
# Global Boundary Schauder `C^{2,α}` Bootstrap and Coercive Estimate

Combines the local boundary chart `C^{2,α}` bootstrap (`ChartBootstrap`) with the scaled interior
Schauder estimate (`TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled`), global `C^{2,α}`
interpolation (`DomainGeometry`), and the non-divergence maximum principle
(`TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence`) to establish:

* `TauCeti.PDE.holderOnWith_of_local_compact`: patching local `α`-Hölder regularity onto any
  compact set.
* `TauCeti.PDE.exists_global_c2alpha_bootstrap_from_c1alpha`: global `C^{2,α}` bootstrap and
  a priori bound from `C^{1,α}` bounds and interior local `C^{2,α}` regularity.
* `TauCeti.PDE.exists_global_dirichlet_c2alpha_estimate`: the coercive global a priori estimate
  `‖u‖ ≤ C * Mf` on `DirichletC2AlphaSpace α hΩ.isOpen`, uniform over all uniformly elliptic
  operators `(a, b, c)` with `C^{0,α}` bounds `M_coeff` and `c ≤ 0`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Metric Set Topology
open scoped NNReal

/-- Patching local `α`-Hölder continuity onto any compact set `K`. -/
theorem holderOnWith_of_local_compact {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] {α : ℝ≥0} (hα : 0 < α) {g : E → F} {K : Set E}
    (hK : IsCompact K) (hloc : ∀ x ∈ K, ∃ T ∈ 𝓝 x, ∃ C : ℝ≥0, HolderOnWith C α g T) :
    ∃ C : ℝ≥0, HolderOnWith C α g K := by
  have hcont : ContinuousOn g K := fun x hx ↦ by
    obtain ⟨T, hT, C, hC⟩ := hloc x hx
    exact ((hC.continuousOn hα).continuousAt hT).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hcont
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hMbdd : ∀ x ∈ K, ‖g x‖ ≤ M := fun x hx ↦ (hM₀ x hx).trans (le_max_left _ _)
  have hball : ∀ x : K, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, HolderOnWith C α g (ball x.1 r) := fun x ↦ by
    obtain ⟨T, hT, C, hC⟩ := hloc x.1 x.2
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hT
    exact ⟨r, hr, C, hC.mono hsub⟩
  choose r_fn hr_fn C_fn hC_fn using hball
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (r_fn x)) (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_fn ⟨x, hx⟩)⟩)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (fun y : {x : K // x ∈ s} ↦ isOpen_ball (x := y.1.1) (ε := r_fn y.1))
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩)
  set C_loc : ℝ≥0 := ∑ y ∈ s, C_fn y
  set C_far : ℝ≥0 := (2 * M / δ ^ (α : ℝ)).toNNReal
  refine ⟨max C_loc C_far, HolderOnWith.of_dist_le fun x hx z hz ↦ ?_⟩
  by_cases hxz : dist x z < δ
  · obtain ⟨⟨y, hy⟩, hsub⟩ := hleb x hx
    have hx' : x ∈ ball y.1 (r_fn y) := hsub (mem_ball_self hδ)
    have hz' : z ∈ ball y.1 (r_fn y) := hsub (by rwa [mem_ball, dist_comm])
    have hd := (hC_fn y).dist_le hx' hz'
    have hCy : (C_fn y : ℝ) ≤ (max C_loc C_far : ℝ≥0) := by
      exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ zero_le) hy).trans (le_max_left _ _)
    exact hd.trans (mul_le_mul_of_nonneg_right hCy (Real.rpow_nonneg dist_nonneg _))
  · push Not at hxz
    have hδα : 0 < δ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ _
    have hpow : δ ^ (α : ℝ) ≤ dist x z ^ (α : ℝ) :=
      Real.rpow_le_rpow hδ.le hxz α.coe_nonneg
    have hfar : 2 * M / δ ^ (α : ℝ) ≤ (max C_loc C_far : ℝ≥0) := by
      have h1 : (C_far : ℝ) ≤ (max C_loc C_far : ℝ≥0) := by exact_mod_cast le_max_right C_loc C_far
      rwa [Real.coe_toNNReal _ (by positivity)] at h1
    calc dist (g x) (g z) = ‖g x - g z‖ := dist_eq_norm _ _
      _ ≤ ‖g x‖ + ‖g z‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hMbdd x hx) (hMbdd z hz)
      _ = (2 * M / δ ^ (α : ℝ)) * δ ^ (α : ℝ) := by field_simp [hδα.ne']; ring
      _ ≤ (max C_loc C_far : ℝ≥0) * dist x z ^ (α : ℝ) :=
          mul_le_mul hfar hpow hδα.le (by positivity)

private lemma norm_fderiv_fderiv_eq_be {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two f x,
    LinearIsometryEquiv.norm_map]

/-- **Global `C^{2,α}` bootstrap from `C^{1,α}` bounds and local interior `C^{2,α}` regularity.**
Given a bounded `C^{2,α}` domain `Ω ⊆ ℝ^{m+1}`, ellipticity constants `0 < lam`, `Lam`, and
coefficient bound `M_coeff ≥ 0`, there exists `C > 0` (depending only on `Ω, m, α, lam, Lam,
M_coeff`) such that every classical solution `u ∈ C⁰(closure Ω) ∩ C²(Ω)` vanishing on
`frontier Ω`, locally `C^{2,α}` inside `Ω`, with `C^{1,α}` bounds `(M₁, K₁)` and `C^{0,α}` forcing
bound `Mf`, satisfies global `C^{2,α}` bounds `‖D²u‖, [D²u]_α ≤ C * (Mf + M₁ + K₁)` on `Ω`. -/
theorem exists_global_c2alpha_bootstrap_from_c1alpha {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {lam Lam M_coeff : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M_coeff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
        {c u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M₁ Mf : ℝ} {K₁ : ℝ≥0},
        UniformlyEllipticOn Ω a lam Lam →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω) →
        ((∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω) →
        ((∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω) →
        (∀ x ∈ Ω, c x ≤ 0) →
        0 ≤ M₁ → 0 ≤ Mf →
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
        (∀ z ∈ frontier Ω, u z = 0) →
        (∀ x ∈ Ω, |u x| ≤ M₁) →
        (∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ M₁) →
        HolderOnWith K₁ α (fderiv ℝ u) Ω →
        (∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) T) →
        (∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (Mf + M₁ + K₁)) ∧
        HolderOnWith (C * (Mf + M₁ + K₁)).toNNReal α (iteratedFDeriv ℝ 2 u) Ω := by
  -- 1. Cover `frontier Ω` with finitely many local boundary bootstrap charts.
  choose ch_fn hch_x₀ using fun z : frontier Ω ↦ exists_c2AlphaChart hΩ z.2
  choose r_fn C_fn hr_fn _ hC_fn hboot_fn using fun z : frontier Ω ↦
    exists_chart_boundary_c2alpha_bootstrap hα hα1 hΩ (ch_fn z) hlam hM
  have hfr_compact : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht⟩ := hfr_compact.elim_finite_subcover
    (fun z : frontier Ω ↦ (ch_fn z).subDomain (r_fn z / 2))
    (fun z ↦ (ch_fn z).isOpen_subDomain (r_fn z / 2))
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, by
      have hmem := (ch_fn ⟨z, hz⟩).mem_subDomain_self (half_pos (hr_fn ⟨z, hz⟩))
      rwa [hch_x₀ ⟨z, hz⟩] at hmem⟩)
  set W_bdry : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    ⋃ z ∈ t, (ch_fn z).subDomain (r_fn z / 2)
  have hW_open : IsOpen W_bdry :=
    isOpen_biUnion fun z _ ↦ (ch_fn z).isOpen_subDomain (r_fn z / 2)
  set C_bdry : ℝ := 1 + ∑ z ∈ t, C_fn z
  have hC_bdry_pos : 0 < C_bdry := by
    have : 0 ≤ ∑ z ∈ t, C_fn z := Finset.sum_nonneg fun z _ ↦ (hC_fn z).le
    linarith
  have hC_fn_le : ∀ z ∈ t, C_fn z ≤ C_bdry := fun z hz ↦ by
    have hle : C_fn z ≤ ∑ w ∈ t, C_fn w :=
      Finset.single_le_sum (fun w _ ↦ (hC_fn w).le) hz
    linarith
  -- 2. Compact interior `K_int = closure Ω \ W_bdry ⊆ Ω` and uniform safety radius `δ_int > 0`.
  set K_int : Set (EuclideanSpace ℝ (Fin (m + 1))) := closure Ω \ W_bdry
  have hK_compact : IsCompact K_int := hΩ.isCompact_closure.diff hW_open
  have hK_sub_Ω : K_int ⊆ Ω := fun x hx ↦ by
    by_contra hxΩ
    exact hx.2 (ht (by rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hx.1, hxΩ⟩))
  have hδ_int_ex : ∃ δ_int : ℝ, 0 < δ_int ∧ ∀ x ∈ K_int, ball x (3 * δ_int) ⊆ Ω := by
    by_cases hKne : K_int.Nonempty
    · obtain ⟨ρ, hρ, hsub⟩ := hK_compact.exists_thickening_subset_open hΩ.isOpen hK_sub_Ω
      refine ⟨ρ / 4, by positivity, fun x hx y hy ↦ hsub ?_⟩
      rw [mem_thickening_iff]
      exact ⟨x, hx, (mem_ball.mp hy).trans (by linarith)⟩
    · rw [not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun x hx ↦ (by rw [hKne] at hx; exact hx.elim)⟩
  obtain ⟨δ_int, hδ_int, hK_ball3⟩ := hδ_int_ex
  set U_int : Set (EuclideanSpace ℝ (Fin (m + 1))) := ⋃ x ∈ K_int, ball x δ_int
  have hU_int_open : IsOpen U_int := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hU_int_ball2 : ∀ w ∈ U_int, ball w (2 * δ_int) ⊆ Ω := fun w hw ↦ by
    obtain ⟨x, hxK, hwx⟩ := mem_iUnion₂.mp hw
    intro y hy
    refine hK_ball3 x hxK ?_
    rw [mem_ball] at hwx hy ⊢
    linarith [dist_triangle y w x]
  -- 3. Lebesgue number for the finite open cover `{subDomain (r_z / 2) | z ∈ t} ∪ {U_int}`.
  let cov : Option {z : frontier Ω // z ∈ t} → Set (EuclideanSpace ℝ (Fin (m + 1)))
    | some z => (ch_fn z.1).subDomain (r_fn z.1 / 2)
    | none => U_int
  have hcov_open : ∀ i, IsOpen (cov i) := fun i ↦ by
    cases i with
    | some z => exact (ch_fn z.1).isOpen_subDomain (r_fn z.1 / 2)
    | none => exact hU_int_open
  have hcov_sub : closure Ω ⊆ ⋃ i, cov i := fun x hx ↦ by
    by_cases hxW : x ∈ W_bdry
    · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hxW
      exact mem_iUnion.mpr ⟨some ⟨z, hz⟩, hxz⟩
    · exact mem_iUnion.mpr ⟨none, mem_iUnion₂.mpr ⟨x, ⟨hx, hxW⟩, mem_ball_self hδ_int⟩⟩
  obtain ⟨δ_leb, hδ_leb, hleb⟩ :=
    lebesgue_number_lemma_of_metric hΩ.isCompact_closure hcov_open hcov_sub
  set δ_cov : ℝ := min δ_leb (δ_int / 2)
  have hδ_cov : 0 < δ_cov := lt_min hδ_leb (half_pos hδ_int)
  -- 4. Interior scaled Schauder constant and global `C¹ → C^{0,α}` constant.
  obtain ⟨C_hol, hC_hol, hhol1⟩ := exists_holderOnWith_of_contDiffOn_one hα1.le hΩ
  set M_sc : ℝ≥0 := (M_coeff * δ_int ^ (α : ℝ)).toNNReal
  obtain ⟨C_sc, hC_sc, hscaled⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      (n := m) hα hα1 lam Lam M_sc
  set C_top : ℝ := 1 + M_coeff * (C_hol + 3)
  have hC_top : 0 < C_top := by positivity
  set C_sc_eff : ℝ := C_sc * (δ_int ^ (-(2 + (α : ℝ))) + C_top)
  have hC_sc_eff : 0 ≤ C_sc_eff := by positivity
  set C_int_sup : ℝ := 8 / δ_int ^ 2 + 3 * C_sc_eff * (δ_int / 2) ^ (α : ℝ)
  have hC_int_sup : 0 < C_int_sup := by positivity
  set C_sup : ℝ := max C_bdry C_int_sup
  have hC_sup_pos : 0 < C_sup := lt_of_lt_of_le hC_bdry_pos (le_max_left _ _)
  set C_hol_gl : ℝ := max (max C_bdry C_sc_eff) (2 * C_sup / δ_cov ^ (α : ℝ))
  set C_final : ℝ := max C_sup C_hol_gl
  have hC_final_pos : 0 < C_final := lt_of_lt_of_le hC_sup_pos (le_max_left _ _)
  refine ⟨C_final, hC_final_pos, fun {a b c u M₁ Mf K₁} hEll ha hb hc hc_nonpos hM₁ hMf
      hu_cont hu_cd hu_fr hu0 hdu0 hdu_hol hu_loc hLu0 hLu_hol ↦ ?_⟩
  set S_tot : ℝ := Mf + M₁ + (K₁ : ℝ)
  have hS_tot : 0 ≤ S_tot := by positivity
  -- Hölder bound for the pure top-order part `L_top u = L u - Du(b) - c * u` on `Ω`.
  have hLtop_hol : HolderOnWith (C_top * S_tot).toNNReal α
      (fun x ↦ ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := by
    have hu_hol : HolderOnWith (C_hol * M₁).toNNReal α u Ω :=
      hhol1 hM₁ (hu_cd.of_le one_le_two)
        (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hu0 x hx) hdu0
    have hcu_hol : HolderOnWith (M_coeff * (C_hol * M₁) + M_coeff * M₁).toNNReal α
        (fun x ↦ c x * u x) Ω :=
      holderOnWith_mul_real_pb hM hM hM₁ (by positivity) hc.1 hc.2 hu0 hu_hol
    have hdu_hol' : HolderOnWith ((K₁ : ℝ)).toNNReal α (fderiv ℝ u) Ω := by
      simpa only [Real.toNNReal_coe] using hdu_hol
    have hdb_hol : HolderOnWith (M₁ * M_coeff + (K₁ : ℝ) * M_coeff).toNNReal α
        (fun x ↦ fderiv ℝ u x (b x)) Ω :=
      holderOnWith_clm_apply_pb hM₁ K₁.coe_nonneg hM hM hdu0 hdu_hol' hb.1 hb.2
    have hsub1 := holderOnWith_sub_pb hMf (by positivity) hLu_hol hdb_hol
    have hsub2 := holderOnWith_sub_pb (by positivity) (by positivity) hsub1 hcu_hol
    have hEq : Set.EqOn
        (fun x ↦ (nonDivergenceOp a b c u x - fderiv ℝ u x (b x)) - c x * u x)
        (fun x ↦ ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := fun x _ ↦ by
      simp only [nonDivergenceOp_apply, smul_eq_mul]
      ring
    have hcongr : HolderOnWith (Mf + (M₁ * M_coeff + (K₁ : ℝ) * M_coeff) +
        (M_coeff * (C_hol * M₁) + M_coeff * M₁)).toNNReal α
        (fun x ↦ ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := by
      intro x hx y hy
      rw [← hEq hx, ← hEq hy]
      exact hsub2 x hx y hy
    refine hcongr.mono_const (Real.toNNReal_mono ?_)
    have hMf_le : Mf ≤ S_tot := by simp only [S_tot]; linarith [K₁.coe_nonneg]
    have hM₁_le : M₁ ≤ S_tot := by simp only [S_tot]; linarith [K₁.coe_nonneg]
    have hK₁_le : (K₁ : ℝ) ≤ S_tot := by simp only [S_tot]; linarith
    calc Mf + (M₁ * M_coeff + (K₁ : ℝ) * M_coeff) + (M_coeff * (C_hol * M₁) + M_coeff * M₁)
        ≤ S_tot + (S_tot * M_coeff + S_tot * M_coeff) +
            (M_coeff * (C_hol * S_tot) + M_coeff * S_tot) := by gcongr
      _ = C_top * S_tot := by simp only [C_top]; ring
  -- Local interior `C^{2,α}` bound on `closedBall w δ_int` for every `w ∈ U_int`.
  have hint_est : ∀ w ∈ U_int,
      HolderOnWith (C_sc_eff * S_tot).toNNReal α (iteratedFDeriv ℝ 2 u) (closedBall w δ_int) ∧
      ‖iteratedFDeriv ℝ 2 u w‖ ≤ C_int_sup * S_tot := fun w hw ↦ by
    have hball_Ω : ball w (2 * δ_int) ⊆ Ω := hU_int_ball2 w hw
    have hsc := hscaled (a := a) (x₀ := w) (r := δ_int) (Ka := M_coeff.toNNReal)
      (Mu := M₁.toNNReal) (K := (C_top * S_tot).toNNReal) (u := u)
      hδ_int (hEll.mono_set hball_Ω) (fun i j ↦ (ha i j).2.mono hball_Ω)
      (by
        simp only [M_sc]
        rw [Real.coe_toNNReal _ hM, Real.coe_toNNReal _ (by positivity)])
      (hu_cd.mono hball_Ω)
      (fun x hx ↦ by rw [Real.coe_toNNReal _ hM₁]; exact hu0 x (hball_Ω hx))
      (fun ρ hρ ↦ by
        exact holderOnWith_of_local_compact hα (isCompact_closedBall w ρ) fun y hy ↦
          hu_loc y (hball_Ω (closedBall_subset_ball hρ hy)))
      (hLtop_hol.mono hball_Ω)
    have hhol_w : HolderOnWith (C_sc_eff * S_tot).toNNReal α
        (iteratedFDeriv ℝ 2 u) (closedBall w δ_int) := by
      refine hsc.mono_const (Real.toNNReal_mono ?_)
      rw [Real.coe_toNNReal _ hM₁, Real.coe_toNNReal _ (by positivity)]
      have hM₁_le : M₁ ≤ S_tot := by simp only [S_tot]; linarith [K₁.coe_nonneg]
      calc C_sc * (δ_int ^ (-(2 + (α : ℝ))) * M₁ + C_top * S_tot)
          ≤ C_sc * (δ_int ^ (-(2 + (α : ℝ))) * S_tot + C_top * S_tot) := by gcongr
        _ = C_sc_eff * S_tot := by simp only [C_sc_eff]; ring
    refine ⟨hhol_w, ?_⟩
    have hcb_sub : closedBall w δ_int ⊆ Ω :=
      (closedBall_subset_ball (by linarith)).trans hball_Ω
    have hinterp := hhol_w.norm_iteratedFDeriv_two_le_of_contDiffOn hΩ.isOpen hu_cd hcb_sub
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hu0 y (hcb_sub hy))
      (half_pos hδ_int) (by rw [mul_div_cancel₀ _ two_ne_zero])
    rw [Real.coe_toNNReal _ (by positivity)] at hinterp
    have hM₁_le : M₁ ≤ S_tot := by simp only [S_tot]; linarith [K₁.coe_nonneg]
    calc ‖iteratedFDeriv ℝ 2 u w‖
        ≤ 2 * M₁ / (δ_int / 2) ^ 2 + 3 * (C_sc_eff * S_tot) * (δ_int / 2) ^ (α : ℝ) := hinterp
      _ = 8 / δ_int ^ 2 * M₁ + 3 * C_sc_eff * (δ_int / 2) ^ (α : ℝ) * S_tot := by
          field_simp [hδ_int.ne']; ring
      _ ≤ 8 / δ_int ^ 2 * S_tot + 3 * C_sc_eff * (δ_int / 2) ^ (α : ℝ) * S_tot := by gcongr
      _ = C_int_sup * S_tot := by simp only [C_int_sup]; ring
  -- Global `L^∞` bound on `D²u` over `Ω`.
  have hsup_Ω : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C_sup * S_tot := fun x hx ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov_sub (subset_closure hx))
    cases i with
    | some z =>
        have hch := (hboot_fn z.1 hEll ha hb hc hc_nonpos hM₁ hMf hu_cont hu_cd hu_fr hu0 hdu0
          hdu_hol hLu0 hLu_hol).1 x ⟨hi, hx⟩
        exact hch.trans (mul_le_mul_of_nonneg_right
          ((hC_fn_le z.1 z.2).trans (le_max_left _ _)) hS_tot)
    | none =>
        exact (hint_est x hi).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hS_tot)
  -- Global `α`-Hölder bound on `D²u` over `Ω`.
  have hhol_Ω : HolderOnWith (C_hol_gl * S_tot).toNNReal α (iteratedFDeriv ℝ 2 u) Ω := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    by_cases hxy : dist x y < δ_cov
    · obtain ⟨i, hi⟩ := hleb x (subset_closure hx)
      have hx_cov : x ∈ cov i := hi (mem_ball_self hδ_leb)
      have hy_cov : y ∈ cov i := hi (by
        rw [mem_ball, dist_comm]
        exact hxy.trans_le (min_le_left _ _))
      cases i with
      | some z =>
          have hch := (hboot_fn z.1 hEll ha hb hc hc_nonpos hM₁ hMf hu_cont hu_cd hu_fr hu0 hdu0
            hdu_hol hLu0 hLu_hol).2
          have hd := hch.dist_le ⟨hx_cov, hx⟩ ⟨hy_cov, hy⟩
          have hCz : 0 ≤ C_fn z.1 := (hC_fn z.1).le
          rw [Real.coe_toNNReal _ (by positivity)] at hd
          have hle : C_fn z.1 ≤ C_hol_gl :=
            (hC_fn_le z.1 z.2).trans ((le_max_left _ _).trans (le_max_left _ _))
          exact hd.trans (by gcongr)
      | none =>
          have hcb_x : x ∈ closedBall x δ_int := mem_closedBall_self hδ_int.le
          have hcb_y : y ∈ closedBall x δ_int := by
            rw [mem_closedBall, dist_comm]
            exact (hxy.trans_le (min_le_right _ _)).le.trans (by linarith)
          have hd := (hint_est x hx_cov).1.dist_le hcb_x hcb_y
          rw [Real.coe_toNNReal _ (by positivity)] at hd
          have hle : C_sc_eff ≤ C_hol_gl :=
            (le_max_right _ _).trans (le_max_left _ _)
          exact hd.trans (by gcongr)
    · push Not at hxy
      have hδα : 0 < δ_cov ^ (α : ℝ) := Real.rpow_pos_of_pos hδ_cov _
      have hpow : δ_cov ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
        Real.rpow_le_rpow hδ_cov.le hxy α.coe_nonneg
      have hfar : 2 * C_sup / δ_cov ^ (α : ℝ) ≤ C_hol_gl := le_max_right _ _
      calc dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y)
          = ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ := dist_eq_norm _ _
        _ ≤ ‖iteratedFDeriv ℝ 2 u x‖ + ‖iteratedFDeriv ℝ 2 u y‖ := norm_sub_le _ _
        _ ≤ C_sup * S_tot + C_sup * S_tot := add_le_add (hsup_Ω x hx) (hsup_Ω y hy)
        _ = (2 * C_sup / δ_cov ^ (α : ℝ)) * S_tot * δ_cov ^ (α : ℝ) := by
            field_simp [hδα.ne']; ring
        _ ≤ C_hol_gl * S_tot * dist x y ^ (α : ℝ) := by gcongr
  refine ⟨fun x hx ↦ (hsup_Ω x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_tot),
    hhol_Ω.mono_const (Real.toNNReal_mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hS_tot))⟩

/-- **Global coercive boundary Schauder `C^{2,α}` a priori estimate on `DirichletC2AlphaSpace`.**
For any bounded `C^{2,α}` domain `Ω ⊆ ℝ^{m+1}` (`0 < α < 1`), ellipticity constants `0 < lam`,
`Lam`, and coefficient bound `M_coeff ≥ 0`, there exists `C > 0` depending only on
`(Ω, m, α, lam, Lam, M_coeff)` such that every `u : DirichletC2AlphaSpace α hΩ.isOpen` satisfies
`‖u‖ ≤ C * Mf` for every uniformly elliptic operator `(a, b, c)` with `C^{0,α}` bounds `M_coeff`
and `c ≤ 0`, where `Mf` bounds `|ℒ_{a,b,c} u|` and `[ℒ_{a,b,c} u]_α` on `Ω`. -/
theorem exists_global_dirichlet_c2alpha_estimate {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {lam Lam M_coeff : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M_coeff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
        {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        (u : DirichletC2AlphaSpace α hΩ.isOpen) {Mf : ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω) →
        ((∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω) →
        ((∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω) →
        (∀ x ∈ Ω, c x ≤ 0) →
        0 ≤ Mf →
        (∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω →
        ‖u‖ ≤ C * Mf := by
  obtain ⟨C_boot, hC_boot, hboot⟩ :=
    exists_global_c2alpha_bootstrap_from_c1alpha hα hα1 hΩ hlam hM
  obtain ⟨C_hol, hC_hol, hhol1⟩ := exists_holderOnWith_of_contDiffOn_one hα1.le hΩ
  set C_glue : ℝ := C_boot * (1 + C_hol)
  have hC_glue : 0 < C_glue := by positivity
  obtain ⟨C_intp, hC_intp, hintp⟩ :=
    exists_global_c2alpha_interpolation hα hα1.le hΩ (ε := 1 / (2 * C_glue)) (by positivity)
  set C_max : ℝ := (Real.exp ((M_coeff / lam + 1) * Metric.diam (closure Ω)) - 1) / lam
  have hC_max : 0 ≤ C_max := div_nonneg (sub_nonneg.mpr (Real.one_le_exp
    (mul_nonneg (by positivity) Metric.diam_nonneg))) hlam.le
  set C₁₂ : ℝ := 1 + (1 + 2 * C_intp) * C_max
  have hC₁₂ : 0 < C₁₂ := by positivity
  set C_hess : ℝ := C₁₂ + C_glue * (1 + C_max + C₁₂)
  set C_all : ℝ := max C_max (max C₁₂ C_hess)
  have hC_all_pos : 0 < C_all :=
    lt_of_lt_of_le hC₁₂ ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨C_all, hC_all_pos, fun {a b c} u {Mf} hEll ha hb hc hc_nonpos hMf hLu0 hLu_hol ↦ ?_⟩
  -- Define seminorms: `M₀ = ‖u.value‖`, `M₁ = ‖u.grad‖`, `M₂ = sup_{Ω} ‖D²u‖`, `M₁₂ = max M₁ M₂`.
  set M₀ : ℝ := ‖u.value‖
  set M₁ : ℝ := ‖u.grad‖
  set S_d2 : Set ℝ := (fun x ↦ ‖iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖) '' Ω
  have hS_ne : S_d2.Nonempty := hΩ.nonempty.image _
  have hS_bdd : BddAbove S_d2 := ⟨‖u‖, by
    rintro _ ⟨x, hx, rfl⟩
    exact u.norm_iteratedFDeriv_two_le_norm hx⟩
  set M₂ : ℝ := sSup S_d2
  have hM₀ : 0 ≤ M₀ := norm_nonneg _
  have hM₁ : 0 ≤ M₁ := norm_nonneg _
  have hM₂ : 0 ≤ M₂ := by
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    exact (norm_nonneg _).trans (le_csSup hS_bdd ⟨x₀, hx₀, rfl⟩)
  set M₁₂ : ℝ := max M₁ M₂
  have hM₁₂ : 0 ≤ M₁₂ := le_trans hM₁ (le_max_left _ _)
  have hu0 : ∀ x ∈ Ω, |(u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x| ≤ M₀ := fun x hx ↦ by
    rw [← Real.norm_eq_abs, ← u.value_apply ⟨x, subset_closure hx⟩]
    exact u.value.norm_coe_le_norm ⟨x, subset_closure hx⟩
  have hdu0 : ∀ x ∈ Ω, ‖fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ≤ M₁ := fun x hx ↦ by
    rw [u.fderiv_eq hx]
    exact u.grad.norm_coe_le_norm ⟨x, hx⟩
  have hd20 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ≤ M₂ :=
    fun x hx ↦ le_csSup hS_bdd ⟨x, hx, rfl⟩
  -- Bound `[Du]_α ≤ C_hol * M₁₂` using `exists_holderOnWith_of_contDiffOn_one`.
  have hdu_hol : HolderOnWith (C_hol * M₁₂).toNNReal α
      (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) Ω :=
    hhol1 hM₁₂ (u.contDiffOn_two.fderiv_of_isOpen hΩ.isOpen (by norm_num))
      (fun x hx ↦ (hdu0 x hx).trans (le_max_left _ _))
      (fun x hx ↦ by
        rw [norm_fderiv_fderiv_eq_be]
        exact (hd20 x hx).trans (le_max_right _ _))
  -- Apply global `C^{2,α}` bootstrap with `M₁' = M₀ + M₁₂` and `K₁ = (C_hol * M₁₂).toNNReal`.
  have hu_loc : ∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
      HolderOnWith K α (iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) T :=
    fun x hx ↦ ⟨Ω, hΩ.isOpen.mem_nhds hx, ‖u.hess‖₊, u.holderOnWith_iteratedFDeriv_two⟩
  have hboot_hol := (hboot hEll ha hb hc hc_nonpos (add_nonneg hM₀ hM₁₂) hMf
    u.continuousOn_closure u.contDiffOn_two (fun z hz ↦ u.eq_zero_of_mem_frontier hz)
    (fun x hx ↦ (hu0 x hx).trans (by linarith))
    (fun x hx ↦ (hdu0 x hx).trans ((le_max_left _ _).trans (by linarith)))
    hdu_hol hu_loc hLu0 hLu_hol).2
  have hH_est : HolderOnWith (C_glue * (Mf + M₀ + M₁₂)).toNNReal α
      (iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) Ω := by
    refine hboot_hol.mono_const (Real.toNNReal_mono ?_)
    rw [Real.coe_toNNReal _ (by positivity)]
    have h1 : Mf + (M₀ + M₁₂) + C_hol * M₁₂ ≤ (1 + C_hol) * (Mf + M₀ + M₁₂) := by
      have : 0 ≤ C_hol * (Mf + M₀) := by positivity
      linarith
    calc C_boot * (Mf + (M₀ + M₁₂) + C_hol * M₁₂)
        ≤ C_boot * ((1 + C_hol) * (Mf + M₀ + M₁₂)) := mul_le_mul_of_nonneg_left h1 hC_boot.le
      _ = C_glue * (Mf + M₀ + M₁₂) := by simp only [C_glue]; ring
  -- Absorb `M₁₂` via global `C^{2,α}` interpolation with `ε = 1 / (2 * C_glue)`.
  have h_abs : ∀ x ∈ Ω,
      ‖fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ≤
        1 / 2 * (Mf + M₀ + M₁₂) + C_intp * M₀ ∧
      ‖iteratedFDeriv ℝ 2 (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ≤
        1 / 2 * (Mf + M₀ + M₁₂) + C_intp * M₀ := fun x hx ↦ by
    have hi := hintp u.contDiffOn_two hu0 hH_est x hx
    rw [Real.coe_toNNReal _ (by positivity)] at hi
    have hcancel : 1 / (2 * C_glue) * (C_glue * (Mf + M₀ + M₁₂)) = 1 / 2 * (Mf + M₀ + M₁₂) := by
      field_simp [hC_glue.ne']
    rwa [hcancel] at hi
  have hM₁_le : M₁ ≤ 1 / 2 * (Mf + M₀ + M₁₂) + C_intp * M₀ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ ?_
    rw [← u.fderiv_eq x.2]
    exact (h_abs x.1 x.2).1
  have hM₂_le : M₂ ≤ 1 / 2 * (Mf + M₀ + M₁₂) + C_intp * M₀ := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (h_abs x hx).2
  have hM₁₂_bound : M₁₂ ≤ Mf + (1 + 2 * C_intp) * M₀ := by
    have hmax : M₁₂ ≤ 1 / 2 * (Mf + M₀ + M₁₂) + C_intp * M₀ := max_le hM₁_le hM₂_le
    linarith
  -- Eliminate `M₀` via the non-divergence maximum principle (since `u = 0` on `frontier Ω`).
  have hfront_cl : frontier (closure Ω) = frontier Ω := by
    rw [frontier, closure_closure, hΩ.interior_closure_eq, frontier, hΩ.isOpen.interior_eq]
  have hu_cl_max : ∀ x ∈ closure Ω,
      |(u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x| ≤ C_max * Mf := fun x hx ↦ by
    have hmp := abs_le_add_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_abs_le_frontier
      (c := -c) hΩ.isCompact_closure hEll.pos
      (fun y hy ξ ↦ hEll.lower_bound (by rwa [hΩ.interior_closure_eq] at hy) ξ)
      (fun y hy ↦ hb.1 y (by rwa [hΩ.interior_closure_eq] at hy))
      (fun y hy ↦ neg_nonneg.mpr (hc_nonpos y (by rwa [hΩ.interior_closure_eq] at hy)))
      hM hMf u.continuousOn_closure
      (fun y hy ↦ u.contDiffOn_two.contDiffAt
        (hΩ.isOpen.mem_nhds (by rwa [hΩ.interior_closure_eq] at hy)))
      (fun y hy ↦ by
        have hyΩ : y ∈ Ω := by rwa [hΩ.interior_closure_eq] at hy
        simpa only [nonDivergenceOp_apply, Pi.neg_apply, neg_mul, sub_neg_eq_add] using hLu0 y hyΩ)
      (fun z hz ↦ by
        rw [u.eq_zero_of_mem_frontier (by rwa [hfront_cl] at hz), abs_zero])
      hx
    simpa only [zero_add, C_max, div_mul_eq_mul_div] using hmp
  have hM₀_bound : M₀ ≤ C_max * Mf := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs, u.value_apply x]
    exact hu_cl_max x.1 x.2
  have hM₁₂_Mf : M₁₂ ≤ C₁₂ * Mf := by
    calc M₁₂ ≤ Mf + (1 + 2 * C_intp) * M₀ := hM₁₂_bound
      _ ≤ Mf + (1 + 2 * C_intp) * (C_max * Mf) := by gcongr
      _ = C₁₂ * Mf := by simp only [C₁₂]; ring
  -- Bound `‖u.hess‖` via `HolderSpace.norm_le_of_norm_le_of_holderWith` and conclude.
  have hhess_bound : ‖u.hess‖ ≤ C_hess * Mf := by
    have hH_ff : HolderOnWith (C_glue * (Mf + M₀ + M₁₂)).toNNReal α
        (fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ))) Ω :=
      (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).mpr hH_est
    have hH_sub : HolderWith (C_glue * (Mf + M₀ + M₁₂)).toNNReal α u.hess := by
      intro x y
      rw [← u.fderiv_fderiv_eq x.2, ← u.fderiv_fderiv_eq y.2]
      exact hH_ff x.1 x.2 y.1 y.2
    have hnorm := HolderSpace.norm_le_of_norm_le_of_holderWith hM₂
      (fun x ↦ by
        rw [← u.fderiv_fderiv_eq x.2, norm_fderiv_fderiv_eq_be]
        exact hd20 x.1 x.2)
      hH_sub
    rw [Real.coe_toNNReal _ (by positivity)] at hnorm
    have hM₂_Mf : M₂ ≤ C₁₂ * Mf := (le_max_right M₁ M₂).trans hM₁₂_Mf
    calc ‖u.hess‖ ≤ M₂ + C_glue * (Mf + M₀ + M₁₂) := hnorm
      _ ≤ C₁₂ * Mf + C_glue * (Mf + C_max * Mf + C₁₂ * Mf) := by gcongr
      _ = C_hess * Mf := by simp only [C_hess]; ring
  rw [u.norm_eq_max]
  refine max_le (hM₀_bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hMf))
    (max_le (((le_max_left M₁ M₂).trans hM₁₂_Mf).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hMf))
      (hhess_bound.trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hMf)))

end TauCeti.PDE
