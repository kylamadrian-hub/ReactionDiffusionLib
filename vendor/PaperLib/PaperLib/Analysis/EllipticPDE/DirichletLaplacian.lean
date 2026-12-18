/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.DirichletHolderSpace
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import PaperLib.Analysis.EllipticPDE.SchauderBoundaryEstimate
import PaperLib.Analysis.EllipticPDE.DomainGeometry
import PaperLib.Analysis.EllipticPDE.LaplacianBoundaryHolder
import PaperLib.Analysis.EllipticPDE.NonDivergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Perron.Poisson
import TauCeti.Topology.MetricSpace.Holder

/-!
# Global `C^{2,α}` Dirichlet solvability for the Euclidean Laplacian

Assembles the Perron Poisson Dirichlet solver (`TauCeti.Analysis.PDE.Perron.Poisson`),
boundary barrier construction (`DomainGeometry`), boundary `C^{1,α}` regularity
(`LaplacianBoundaryHolder`), and the global `C^{2,α}` bootstrap (`BoundaryEstimate`) to prove
that the Euclidean Laplacian is surjective from `DirichletC2AlphaSpace α hΩ.isOpen` onto
`HolderSpace α Ω ℝ` on any bounded `C^{2,α}` domain `Ω ⊆ ℝ^{m+1}` (`0 < α < 1`).

## Main declarations

* `TauCeti.PDE.exists_dirichlet_laplacian_solution`: every `f : HolderSpace α Ω ℝ` admits a
  solution `u : DirichletC2AlphaSpace α hΩ.isOpen` of `Δ u = f` on `Ω`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Metric Set Filter Topology InnerProductSpace Laplacian
open scoped NNReal

/-- Every `f : HolderSpace α Ω ℝ` on a bounded `C^{2,α}` domain `Ω ⊆ ℝ^{m+1}` (`0 < α < 1`)
admits a solution `u : DirichletC2AlphaSpace α hΩ.isOpen` of the homogeneous Dirichlet Poisson
problem `Δ u = f` in `Ω`. -/
theorem exists_dirichlet_laplacian_solution {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    (f : HolderSpace α Ω ℝ) :
    ∃ u : DirichletC2AlphaSpace α hΩ.isOpen,
      ∀ x : Ω, Δ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x.1 = f x := by
  let f0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := extendZero Ω f
  have hf0_eq : ∀ x (hx : x ∈ Ω), f0 x = f ⟨x, hx⟩ := fun x hx ↦ extendZero_of_mem f hx
  have hf0_bdd : ∀ x ∈ Ω, |f0 x| ≤ ‖f‖ := fun x hx ↦ by
    rw [hf0_eq x hx, ← Real.norm_eq_abs]
    exact f.norm_apply_le ⟨x, hx⟩
  have hf0_hol : HolderOnWith ‖f‖.toNNReal α f0 Ω :=
    HolderOnWith.of_dist_le fun x hx y hy ↦ by
      rw [hf0_eq x hx, hf0_eq y hy, Real.coe_toNNReal _ (norm_nonneg f)]
      exact f.holderWith_nnnorm.dist_le ⟨x, hx⟩ ⟨y, hy⟩
  have hfb : Bornology.IsBounded (f0 '' Ω) :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨‖f‖, by
      rintro _ ⟨x, hx, rfl⟩
      simpa only [mem_closedBall, Real.dist_eq, sub_zero] using hf0_bdd x hx⟩
  have hfH : ∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f0 T := fun x hx ↦
    ⟨Ω, hΩ.isOpen.mem_nhds hx, ‖f‖.toNNReal, hf0_hol⟩
  -- 1. Solve `Δ u_raw = f0` in `Ω`, `u_raw = 0` on `frontier Ω` via Perron + Newtonian potential.
  obtain ⟨u_raw, hu_cd, hu_cont, hu_Δ, hu_fr, hu_loc⟩ :=
    exists_contDiffOn_laplacian_eq_continuousOn_closure_eqOn_frontier hα hα1 hΩ.isOpen
      hΩ.isBounded (exists_isBarrier_of_isC2AlphaDomain hΩ) hfb hfH (g := 0) continuousOn_const
  -- 2. Upgrade to global `C^{1,α}(Ω)` bounds via dyadic boundary Taylor decay.
  obtain ⟨⟨M₁, hM₁, hu_bdd0, hu_bdd1⟩, ⟨K₁, hu_hol1⟩⟩ :=
    exists_c1alpha_of_laplacian_eq_zero_frontier hα hα1 hΩ (norm_nonneg f) hu_cont hu_cd
      (fun z hz ↦ hu_fr hz) hu_Δ hf0_bdd hf0_hol hu_loc
  -- 3. Bootstrap to global `C^{2,α}(Ω)` bounds via flattened half-space Schauder regularity.
  obtain ⟨C, -, hboot⟩ :=
    exists_global_c2alpha_bootstrap_from_c1alpha hα hα1 hΩ zero_lt_one zero_le_one
  have ha : ∀ i j : Fin (m + 1),
      (∀ _ ∈ Ω, |(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j| ≤ (1 : ℝ)) ∧
      HolderOnWith (1 : ℝ).toNNReal α
        (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j) Ω := fun i j ↦
    ⟨fun _ _ ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij],
      fun _ _ _ _ ↦ by simp⟩
  have hLu_eq : ∀ x ∈ Ω, nonDivergenceOp (fun _ ↦ 1) 0 0 u_raw x = f0 x := fun x hx ↦ by
    rw [nonDivergenceOp_one_zero_zero_eq_laplacian, hu_Δ x hx]
  obtain ⟨hu_bdd2, hu_hol2⟩ := hboot (a := fun _ ↦ 1) (b := 0) (c := 0)
    (uniformlyEllipticOn_const_one_one Ω) ha
    ⟨fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩ ⟨fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
    (fun _ _ ↦ le_rfl) hM₁ (norm_nonneg f) hu_cont hu_cd (fun z hz ↦ hu_fr hz)
    hu_bdd0 hu_bdd1 hu_hol1 hu_loc
    (fun x hx ↦ by rw [hLu_eq x hx]; exact hf0_bdd x hx)
    (fun x hx y hy ↦ by rw [hLu_eq x hx, hLu_eq y hy]; exact hf0_hol x hx y hy)
  -- 4. Package `u_raw` as an element of `DirichletC2AlphaSpace α hΩ.isOpen`.
  have hu_bdd0_cl : ∀ x ∈ closure Ω, |u_raw x| ≤ M₁ := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact hu_bdd0 x hxΩ
    · have hfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.isOpen.interior_eq]⟩
      rw [hu_fr hfr]
      simpa only [Pi.zero_apply, abs_zero] using hM₁
  let u : DirichletC2AlphaSpace α hΩ.isOpen :=
    DirichletC2AlphaSpace.mkOfContDiffOn hα hu_cont hu_cd (fun z hz ↦ hu_fr hz)
      hu_bdd0_cl hu_bdd1 hu_bdd2 hu_hol2
  refine ⟨u, fun x ↦ ?_⟩
  have hev : (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᶠ[𝓝 x.1] u_raw :=
    Filter.eventually_of_mem (hΩ.isOpen.mem_nhds x.2) fun y hy ↦
      DirichletC2AlphaSpace.mkOfContDiffOn_apply hα hu_cont hu_cd (fun z hz ↦ hu_fr hz)
        hu_bdd0_cl hu_bdd1 hu_bdd2 hu_hol2 (subset_closure hy)
  rw [(laplacian_congr_nhds hev).eq_of_nhds, hu_Δ x.1 x.2, hf0_eq x.1 x.2]

end TauCeti.PDE

end
end
