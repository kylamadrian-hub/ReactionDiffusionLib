module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Meta.Megatheorem
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import PaperLib.Analysis.EllipticPDE.BoundaryFlattening
import PaperLib.Analysis.EllipticPDE.SchauderDirichletExistence
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.HolderNorm
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Interior
import TauCeti.Topology.MetricSpace.Holder

/-!
# Global Boundary Schauder `C^{2,α}` Regularity and Dirichlet Solvability

This module provides the global boundary Schauder `C^{2,α}` a priori estimate and Dirichlet
existence pillars on bounded `C^{2,α}` domains `Ω ⊆ ℝⁿ` (`n ≥ 1`, `0 < α < 1`) for uniformly
elliptic non-divergence operators (`TauCeti.PDE.nonDivergenceOp`), together with coercive,
homogeneous-boundary, uniqueness, harmonic, ball, and Lipschitz stability corollaries, plus (under
standard Lean axioms) base-case witnesses and a sharpness counterexample for `c ≤ 0`.

## Main declarations

* `TauCeti.PDE.dirichlet_ball_quadratic_witness`,
  `TauCeti.PDE.dirichlet_oneDim_Ioo_c2alpha_witness`,
  `TauCeti.PDE.not_unique_dirichlet_positive_zerothOrder`: witnesses under standard Lean axioms
  and sharpness.
* `TauCeti.PDE.schauder_boundary_c2alpha_estimate`,
  `TauCeti.PDE.schauder_boundary_dirichlet_exists`: canonical boundary Schauder megatheorems.
* `TauCeti.PDE.schauder_boundary_c2alpha_coercive_estimate`,
  `TauCeti.PDE.schauder_boundary_c2alpha_zero_boundary_estimate`,
  `TauCeti.PDE.schauder_boundary_dirichlet_exists_and_unique`,
  `TauCeti.PDE.schauder_boundary_dirichlet_harmonic`,
  `TauCeti.PDE.schauder_boundary_dirichlet_ball`,
  `TauCeti.PDE.schauder_boundary_c2alpha_stability`: `@[megatheorem_corollary]` consequences.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Metric Set
open scoped Laplacian NNReal RealInnerProductSpace

/-! ### Private (under standard Lean axioms) analytic helpers -/

section Helpers

private def coordZeroCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
    (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap

private lemma fderiv_fderiv_comp_coordZero {g g' g'' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (x v w : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) x v w =
      g'' (x 0) * v 0 * w 0 := by
  have hf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) =
      fun y ↦ (g' ∘ coordZeroCLM) y • coordZeroCLM :=
    funext fun y ↦ ((hg (coordZeroCLM y)).comp_hasFDerivAt y coordZeroCLM.hasFDerivAt).fderiv
  rw [hf, (((hg' (coordZeroCLM x)).comp_hasFDerivAt x coordZeroCLM.hasFDerivAt).smul_const
    coordZeroCLM).fderiv]
  simp [coordZeroCLM, mul_assoc]

private lemma mem_frontier_Ioo_oneDim {a b : ℝ} {z : EuclideanSpace ℝ (Fin 1)}
    (hz : z ∈ frontier {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b}) :
    z 0 = a ∨ z 0 = b := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} :=
    (isOpen_lt continuous_const coordZeroCLM.continuous).inter
      (isOpen_lt coordZeroCLM.continuous continuous_const)
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} :=
    (isClosed_le continuous_const coordZeroCLM.continuous).inter
      (isClosed_le coordZeroCLM.continuous continuous_const)
  have hsub : {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} ⊆
      {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} := fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩
  have hcl : a ≤ z 0 ∧ z 0 ≤ b := closure_minimal hsub hclosed hz.1
  have hnot : ¬ (a < z 0 ∧ z 0 < b) := by have hmem := hz.2; rwa [hopen.interior_eq] at hmem
  rcases eq_or_lt_of_le hcl.1 with hza | hza
  · exact Or.inl hza.symm
  · rcases eq_or_lt_of_le hcl.2 with hzb | hzb
    · exact Or.inr hzb
    · exact (hnot ⟨hza, hzb⟩).elim

private lemma abs_le_on_closure_of_continuousOn {E : Type*} [TopologicalSpace E]
    {Ω : Set E} {φ : E → ℝ} {M : ℝ} (hcont : ContinuousOn φ (closure Ω))
    (hΩ : ∀ x ∈ Ω, |φ x| ≤ M) : ∀ z ∈ closure Ω, |φ z| ≤ M := fun z hz ↦ by
  have hne : (nhdsWithin z Ω).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  exact le_of_tendsto ((hcont z hz).abs.mono_left (nhdsWithin_mono z subset_closure))
    (eventually_nhdsWithin_of_forall hΩ)

section DomainHelpers

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam M_coeff : ℝ}

private lemma frontier_closure_eq_of_isC2AlphaDomain (hΩ : IsC2AlphaDomain hn Ω α) :
    frontier (closure Ω) = frontier Ω := by
  rw [frontier, closure_closure, hΩ.interior_closure_eq, frontier, hΩ.isOpen.interior_eq]

private lemma abs_le_on_closure_of_nonDivergenceOp (hΩ : IsC2AlphaDomain hn Ω α)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {Mbdry Mf : ℝ}
    (hEll : UniformlyEllipticOn Ω a lam Lam) (hM : 0 ≤ M_coeff) (hb : ∀ x ∈ Ω, ‖b x‖ ≤ M_coeff)
    (hc_nonpos : ∀ x ∈ Ω, c x ≤ 0) (_hMbdry : 0 ≤ Mbdry) (hMf : 0 ≤ Mf)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hLu : ∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf)
    (hbdry : ∀ z ∈ frontier Ω, |u z| ≤ Mbdry) :
    ∀ x ∈ closure Ω, |u x| ≤ Mbdry +
      (Real.exp ((M_coeff / lam + 1) * Metric.diam (closure Ω)) - 1) * Mf / lam := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfront := frontier_closure_eq_of_isC2AlphaDomain hΩ
  refine abs_le_add_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_abs_le_frontier
    (c := -c) hΩ.isCompact_closure hEll.pos
    (fun x hx ξ ↦ hEll.lower_bound (by rwa [hΩ.interior_closure_eq] at hx) ξ)
    (fun x hx ↦ hb x (by rwa [hΩ.interior_closure_eq] at hx))
    (fun x hx ↦ neg_nonneg.mpr (hc_nonpos x (by rwa [hΩ.interior_closure_eq] at hx)))
    hM hMf hu_cont
    (fun x hx ↦ hu_cd.contDiffAt (hΩ.isOpen.mem_nhds (by rwa [hΩ.interior_closure_eq] at hx)))
    (fun x hx ↦ by
      have hxΩ : x ∈ Ω := by rwa [hΩ.interior_closure_eq] at hx
      simpa only [nonDivergenceOp_apply, Pi.neg_apply, neg_mul, sub_neg_eq_add] using hLu x hxΩ)
    (fun z hz ↦ hbdry z (by rwa [hfront] at hz))

private lemma eqOn_closure_of_nonDivergenceOp_eq (hΩ : IsC2AlphaDomain hn Ω α)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hEll : UniformlyEllipticOn Ω a lam Lam) (hb : ∀ x ∈ Ω, ‖b x‖ ≤ M_coeff)
    (hc_nonpos : ∀ x ∈ Ω, c x ≤ 0) (hu₁_cont : ContinuousOn u₁ (closure Ω))
    (hu₂_cont : ContinuousOn u₂ (closure Ω)) (hu₁_cd : ContDiffOn ℝ 2 u₁ Ω)
    (hu₂_cd : ContDiffOn ℝ 2 u₂ Ω)
    (hL : ∀ x ∈ Ω, nonDivergenceOp a b c u₁ x = nonDivergenceOp a b c u₂ x)
    (hbdry : ∀ z ∈ frontier Ω, u₁ z = u₂ z) :
    Set.EqOn u₁ u₂ (closure Ω) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfront := frontier_closure_eq_of_isC2AlphaDomain hΩ
  refine eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_eqOn_frontier
    (c := -c) hΩ.isCompact_closure hEll.pos
    (fun x hx ξ ↦ hEll.lower_bound (by rwa [hΩ.interior_closure_eq] at hx) ξ)
    (fun x hx ↦ hb x (by rwa [hΩ.interior_closure_eq] at hx))
    (fun x hx ↦ neg_nonneg.mpr (hc_nonpos x (by rwa [hΩ.interior_closure_eq] at hx)))
    hu₁_cont hu₂_cont
    (fun x hx ↦ hu₁_cd.contDiffAt (hΩ.isOpen.mem_nhds (by rwa [hΩ.interior_closure_eq] at hx)))
    (fun x hx ↦ hu₂_cd.contDiffAt (hΩ.isOpen.mem_nhds (by rwa [hΩ.interior_closure_eq] at hx)))
    (fun x hx ↦ by
      have hxΩ : x ∈ Ω := by rwa [hΩ.interior_closure_eq] at hx
      simpa only [nonDivergenceOp_apply, Pi.neg_apply, neg_mul, sub_neg_eq_add] using hL x hxΩ)
    (fun z hz ↦ hbdry z (by rwa [hfront] at hz))

end DomainHelpers

private lemma holderOnWith_const {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {C α : ℝ≥0} (c : F) (s : Set E) : HolderOnWith C α (fun _ : E ↦ c) s := fun _ _ _ _ ↦ by simp

private lemma holderOnWith_sub {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F]
    {K₁ K₂ α : ℝ≥0} {f g : E → F} {s : Set E}
    (hf : HolderOnWith K₁ α f s) (hg : HolderOnWith K₂ α g s) :
    HolderOnWith (K₁ + K₂) α (f - g) s := fun x hx y hy ↦ by
  have h1 : edist (f x - g x) (f y - g y) ≤ edist (f x) (f y) + edist (g x) (g y) := by
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [dist_eq_norm, sub_sub_sub_comm] using norm_sub_le (f x - f y) (g x - g y))
  calc edist ((f - g) x) ((f - g) y) ≤ edist (f x) (f y) + edist (g x) (g y) := h1
    _ ≤ K₁ * edist x y ^ (α : ℝ) + K₂ * edist x y ^ (α : ℝ) :=
        add_le_add (hf x hx y hy) (hg x hx y hy)
    _ = ((K₁ + K₂ : ℝ≥0) : ENNReal) * edist x y ^ (α : ℝ) := by rw [ENNReal.coe_add, add_mul]

private lemma holderOnWith_congr {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {C α : ℝ≥0} {f g : E → F} {s : Set E} (hf : HolderOnWith C α f s) (hfg : Set.EqOn f g s) :
    HolderOnWith C α g s := fun x hx y hy ↦ by rw [← hfg hx, ← hfg hy]; exact hf x hx y hy

private theorem lowerOrder_holderOnWith_of_bounds
    {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {C_dom M_coeff N : ℝ} (hCdom : 0 < C_dom) (hM : 0 ≤ M_coeff) (hN : 0 ≤ N)
    (hDom : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : EuclideanSpace ℝ (Fin (m + 1)) → F} {A B : ℝ},
      0 ≤ A → 0 ≤ B → ContDiffOn ℝ 1 g Ω → (∀ x ∈ Ω, ‖g x‖ ≤ A) →
      (∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ B) → HolderOnWith (C_dom * (A + B)).toNNReal α g Ω)
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hb : (∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω)
    (hc : (∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω)
    (hw_cd : ContDiffOn ℝ 2 w Ω)
    (hw_b : ∀ x ∈ Ω, |w x| ≤ N ∧ ‖fderiv ℝ w x‖ ≤ N ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ N) :
    HolderOnWith (2 * (2 * C_dom + 1) * M_coeff * N).toNNReal α
      (fun x ↦ fderiv ℝ w x (b x) + c x * w x) Ω := by
  have hw_hol0 : HolderOnWith (C_dom * (N + N)).toNNReal α w Ω :=
    hDom hN hN (hw_cd.of_le (by norm_num))
      (fun x hx ↦ by simpa [Real.norm_eq_abs] using (hw_b x hx).1)
      (fun x hx ↦ (hw_b x hx).2.1)
  have hDw_hol : HolderOnWith (C_dom * (N + N)).toNNReal α (fderiv ℝ w) Ω :=
    hDom hN hN (hw_cd.fderiv_of_isOpen hΩ.isOpen (by norm_num))
      (fun x hx ↦ (hw_b x hx).2.1)
      (fun x hx ↦ by rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]; exact (hw_b x hx).2.2)
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hdw : |w x - w y| ≤ 2 * C_dom * N * dist x y ^ (α : ℝ) := by
    have h := hw_hol0.dist_le hx hy
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
    exact h.trans_eq (by ring)
  have hdDw : ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ 2 * C_dom * N * dist x y ^ (α : ℝ) := by
    have h := hDw_hol.dist_le hx hy
    rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h
    exact h.trans_eq (by ring)
  have hdb : ‖b x - b y‖ ≤ M_coeff * dist x y ^ (α : ℝ) := by
    simpa [dist_eq_norm, Real.coe_toNNReal _ hM] using hb.2.dist_le hx hy
  have hdc : |c x - c y| ≤ M_coeff * dist x y ^ (α : ℝ) := by
    simpa [Real.dist_eq, Real.coe_toNNReal _ hM] using hc.2.dist_le hx hy
  have hb_term : |fderiv ℝ w x (b x) - fderiv ℝ w y (b y)| ≤
      (2 * C_dom + 1) * M_coeff * N * dist x y ^ (α : ℝ) := by
    have hsp : fderiv ℝ w x (b x) - fderiv ℝ w y (b y) =
        (fderiv ℝ w x - fderiv ℝ w y) (b x) + fderiv ℝ w y (b x - b y) := by
      simp [map_sub]
    rw [hsp]
    have h1 : |(fderiv ℝ w x - fderiv ℝ w y) (b x)| ≤
        2 * C_dom * N * dist x y ^ (α : ℝ) * M_coeff := by
      have h := (fderiv ℝ w x - fderiv ℝ w y).le_opNorm (b x)
      rw [Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul hdDw (hb.1 x hx) (norm_nonneg _) (by positivity))
    have h2 : |fderiv ℝ w y (b x - b y)| ≤ N * (M_coeff * dist x y ^ (α : ℝ)) := by
      have h := (fderiv ℝ w y).le_opNorm (b x - b y)
      rw [Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul (hw_b y hy).2.1 hdb (norm_nonneg _) hN)
    exact (abs_add_le _ _).trans (by linarith)
  have hc_term : |c x * w x - c y * w y| ≤
      (2 * C_dom + 1) * M_coeff * N * dist x y ^ (α : ℝ) := by
    have hsp : c x * w x - c y * w y = (c x - c y) * w x + c y * (w x - w y) := by ring
    rw [hsp]
    have h1 : |(c x - c y) * w x| ≤ M_coeff * dist x y ^ (α : ℝ) * N := by
      rw [abs_mul]
      exact mul_le_mul hdc (hw_b x hx).1 (abs_nonneg _) (by positivity)
    have h2 : |c y * (w x - w y)| ≤ M_coeff * (2 * C_dom * N * dist x y ^ (α : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul (hc.1 y hy) hdw (abs_nonneg _) hM
    exact (abs_add_le _ _).trans (by linarith)
  have hsp : fderiv ℝ w x (b x) + c x * w x - (fderiv ℝ w y (b y) + c y * w y) =
      (fderiv ℝ w x (b x) - fderiv ℝ w y (b y)) + (c x * w x - c y * w y) := by ring
  rw [hsp]
  exact (abs_add_le _ _).trans (by linarith)

private theorem nonDivergenceOp_bounds_of_c2alpha
    {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {C_dom M_coeff Mφ : ℝ} (hCdom : 0 < C_dom) (hM : 0 ≤ M_coeff) (hMφ : 0 ≤ Mφ)
    (hDom : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : EuclideanSpace ℝ (Fin (m + 1)) → F} {A B : ℝ},
      0 ≤ A → 0 ≤ B → ContDiffOn ℝ 1 g Ω → (∀ x ∈ Ω, ‖g x‖ ≤ A) →
      (∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ B) → HolderOnWith (C_dom * (A + B)).toNNReal α g Ω)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (ha : ∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω)
    (hb : (∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω)
    (hc : (∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω)
    (hφ_cd : ContDiffOn ℝ 2 φ Ω)
    (hφ_b : ∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ ∧ ‖iteratedFDeriv ℝ 2 φ x‖ ≤ Mφ)
    (hφ_hol : HolderOnWith Mφ.toNNReal α (iteratedFDeriv ℝ 2 φ) Ω) :
    let C_op : ℝ := 2 * (((m : ℝ) + 1) ^ 2 + 2 * C_dom + 1) * M_coeff
    (∀ x ∈ Ω, |nonDivergenceOp a b c φ x| ≤ C_op * Mφ) ∧
      HolderOnWith (C_op * Mφ).toNNReal α (nonDivergenceOp a b c φ) Ω := by
  intro C_op
  have he_norm : ∀ i : Fin (m + 1), ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := fun i ↦ by simp
  have hbilin : ∀ (T : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) (i j : Fin (m + 1)),
      |T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖T‖ := fun T i j ↦ by
    have h := ((T (EuclideanSpace.single i 1)).le_opNorm (EuclideanSpace.single j 1)).trans
      (mul_le_mul_of_nonneg_right (T.le_opNorm (EuclideanSpace.single i 1)) (norm_nonneg _))
    simpa [Real.norm_eq_abs, he_norm] using h
  have hlo_hol := lowerOrder_holderOnWith_of_bounds hΩ hCdom hM hMφ hDom hb hc hφ_cd hφ_b
  refine ⟨fun x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · rw [nonDivergenceOp_apply]
    have h2 : |∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        ((m : ℝ) + 1) ^ 2 * M_coeff * Mφ := by
      calc |∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
          ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |a x i j * fderiv ℝ (fderiv ℝ φ) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), M_coeff * Mφ := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul ((ha i j).1 x hx) ?_ (abs_nonneg _) hM
            exact (hbilin _ i j).trans (by
              rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]; exact (hφ_b x hx).2.2)
        _ = ((m : ℝ) + 1) ^ 2 * M_coeff * Mφ := by
            simp [Finset.sum_const, Fintype.card_fin]; ring
    have h1 : |fderiv ℝ φ x (b x)| ≤ M_coeff * Mφ := by
      have h := (fderiv ℝ φ x).le_opNorm (b x)
      rw [Real.norm_eq_abs] at h
      exact (h.trans (mul_le_mul (hφ_b x hx).2.1 (hb.1 x hx) (norm_nonneg _) hMφ)).trans_eq
        (mul_comm _ _)
    have h0 : |c x * φ x| ≤ M_coeff * Mφ := by
      rw [abs_mul]
      exact mul_le_mul (hc.1 x hx) (hφ_b x hx).1 (abs_nonneg _) hM
    have htot := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h2 h1)) h0)
    have hfac : ((m : ℝ) + 1) ^ 2 + 2 ≤ 2 * (((m : ℝ) + 1) ^ 2 + 2 * C_dom + 1) := by
      nlinarith
    have hsc : (((m : ℝ) + 1) ^ 2 + 2) * (M_coeff * Mφ) ≤ C_op * Mφ := by
      dsimp only [C_op]
      have hMM : 0 ≤ M_coeff * Mφ := mul_nonneg hM hMφ
      nlinarith
    linarith
  · rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity),
      nonDivergenceOp_apply, nonDivergenceOp_apply]
    have hd2 : ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ ≤
        Mφ * dist x y ^ (α : ℝ) := by
      have h := hφ_hol.dist_le hx hy
      rw [dist_eq_norm, ← TauCeti.norm_fderiv_fderiv_sub, Real.coe_toNNReal _ hMφ] at h
      exact h
    have hpri : |(∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        (∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ φ) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤
        2 * ((m : ℝ) + 1) ^ 2 * M_coeff * Mφ * dist x y ^ (α : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      have hrew : ∀ i : Fin (m + 1),
          (∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) -
          (∑ j, a y i j * fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) =
          ∑ j, (a x i j * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) -
            a y i j * fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) := fun _ ↦ (Finset.sum_sub_distrib _ _).symm
      simp_rw [hrew]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans ?_
      have hterm : ∀ i j : Fin (m + 1),
          |a x i j * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) -
            a y i j * fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)| ≤
          2 * M_coeff * Mφ * dist x y ^ (α : ℝ) := fun i j ↦ by
        have hsp : a x i j * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) -
            a y i j * fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) =
            (a x i j - a y i j) * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) +
            a y i j * (fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          simp only [sub_apply]
          ring
        rw [hsp]
        have hda : |a x i j - a y i j| ≤ M_coeff * dist x y ^ (α : ℝ) := by
          simpa [Real.dist_eq, Real.coe_toNNReal _ hM] using (ha i j).2.dist_le hx hy
        have hA1 : |(a x i j - a y i j) * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)| ≤ M_coeff * dist x y ^ (α : ℝ) * Mφ := by
          rw [abs_mul]
          exact mul_le_mul hda ((hbilin _ i j).trans (by
            rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]; exact (hφ_b x hx).2.2))
            (abs_nonneg _) (by positivity)
        have hA2 : |a y i j * (fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
            M_coeff * (Mφ * dist x y ^ (α : ℝ)) := by
          rw [abs_mul]
          exact mul_le_mul ((ha i j).1 y hy) ((hbilin _ i j).trans hd2) (abs_nonneg _) hM
        exact (abs_add_le _ _).trans (by linarith)
      calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            |a x i j * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) -
              a y i j * fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)|
          ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1),
              2 * M_coeff * Mφ * dist x y ^ (α : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = 2 * ((m : ℝ) + 1) ^ 2 * M_coeff * Mφ * dist x y ^ (α : ℝ) := by
            simp [Finset.sum_const, Fintype.card_fin]; ring
    have hlo : |(fderiv ℝ φ x (b x) + c x * φ x) - (fderiv ℝ φ y (b y) + c y * φ y)| ≤
        2 * (2 * C_dom + 1) * M_coeff * Mφ * dist x y ^ (α : ℝ) := by
      have h := hlo_hol.dist_le hx hy
      rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
      exact h
    have hsp : (∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) + fderiv ℝ φ x (b x) + c x * φ x -
        ((∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) + fderiv ℝ φ y (b y) + c y * φ y) =
        ((∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) -
          (∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))) +
        ((fderiv ℝ φ x (b x) + c x * φ x) - (fderiv ℝ φ y (b y) + c y * φ y)) := by ring
    rw [hsp]
    exact (abs_add_le _ _).trans (by dsimp only [C_op]; linarith)

private theorem exists_global_holder_of_zero_boundary_schauder
    {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {lam Lam M_coeff : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M_coeff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
        {c w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mf N : ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω) →
        ((∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω) →
        ((∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω) →
        0 ≤ Mf → 0 ≤ N →
        ContinuousOn w (closure Ω) → ContDiffOn ℝ 2 w Ω →
        (∃ K_w : ℝ≥0, HolderOnWith K_w α (iteratedFDeriv ℝ 2 w) Ω) →
        (∀ x ∈ Ω, |w x| ≤ N ∧ ‖fderiv ℝ w x‖ ≤ N ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ N) →
        (∀ z ∈ frontier Ω, w z = 0) →
        (∀ x ∈ Ω, |nonDivergenceOp a b c w x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c w) Ω →
        HolderOnWith (C * (Mf + N)).toNNReal α (iteratedFDeriv ℝ 2 w) Ω := by
  have hα_pos : (0 : ℝ) < α := hα
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  obtain ⟨ι_b, _, W_b, C_b, hCb_pos, hWb_open, hfr_sub, hWb_est⟩ :=
    exists_finite_boundary_cover_schauder hα hα1 hΩ hlam hlamLam hM
  obtain ⟨C_dom, hCdom_pos, hDom⟩ :=
    exists_holderOnWith_of_norm_le_of_norm_fderiv_le_on_c2alphaDomain hα1.le hΩ
  let K_int : Set (EuclideanSpace ℝ (Fin (m + 1))) := closure Ω \ ⋃ i, W_b i
  have hKint_comp : IsCompact K_int :=
    hΩ.isCompact_closure.diff (isOpen_iUnion hWb_open)
  have hKint_sub : K_int ⊆ Ω := fun x hx ↦ by
    by_contra hxΩ
    have hxfr : x ∈ frontier Ω := ⟨hx.1, by rwa [hΩ.isOpen.interior_eq]⟩
    exact hx.2 (hfr_sub hxfr)
  obtain ⟨δ_int, hδint_pos, hleb_int⟩ := lebesgue_number_lemma_of_metric hKint_comp
    (c := fun _ : Unit ↦ Ω) (fun _ ↦ hΩ.isOpen) (by rw [iUnion_const]; exact hKint_sub)
  obtain ⟨C₀, hC₀_pos, hInt0⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv
      (n := m) hα hα1
  let κ : ℝ := C₀ * (Lam / lam) ^ (1 + ((m : ℝ) + 1) / 4 + (α : ℝ) / 2)
  let A_sm : ℝ := 2 * κ * ((m : ℝ) + 1) ^ 2 * ((1 + 2 ^ (α : ℝ)) * M_coeff)
  have hA_sm_nonneg : 0 ≤ A_sm := by positivity
  let R_int : ℝ := min (δ_int / 2) ((lam / (A_sm + 1)) ^ ((α : ℝ)⁻¹))
  have hRint_pos : 0 < R_int :=
    lt_min (half_pos hδint_pos) (Real.rpow_pos_of_pos (by positivity) _)
  have hsmall : 2 * (C₀ * (Lam / lam) ^ (1 + ((m : ℝ) + 1) / 4 + (α : ℝ) / 2)) *
      ((m : ℝ) + 1) ^ 2 *
      ((1 + 2 ^ (α : ℝ)) * (M_coeff.toNNReal : ℝ) * R_int ^ (α : ℝ)) ≤ lam := by
    rw [Real.coe_toNNReal M_coeff hM]
    have hRpow : R_int ^ (α : ℝ) ≤ lam / (A_sm + 1) := by
      refine (Real.rpow_le_rpow hRint_pos.le (min_le_right _ _) α.coe_nonneg).trans_eq ?_
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
    calc 2 * (C₀ * (Lam / lam) ^ (1 + ((m : ℝ) + 1) / 4 + (α : ℝ) / 2)) *
          ((m : ℝ) + 1) ^ 2 * ((1 + 2 ^ (α : ℝ)) * M_coeff * R_int ^ (α : ℝ))
        = A_sm * R_int ^ (α : ℝ) := by dsimp only [A_sm, κ]; ring
      _ ≤ A_sm * (lam / (A_sm + 1)) := mul_le_mul_of_nonneg_left hRpow hA_sm_nonneg
      _ ≤ (A_sm + 1) * (lam / (A_sm + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = lam := mul_div_cancel₀ lam (by positivity)
  let ρ_int : ℝ := R_int / 2
  have hρ_pos : 0 < ρ_int := half_pos hRint_pos
  have hρ_lt : ρ_int < R_int := half_lt_self hRint_pos
  obtain ⟨C_int, hInt⟩ := hInt0 (L := M_coeff.toNNReal) (M := M_coeff.toNNReal) (R := R_int)
    hlam hsmall hρ_lt
  let U_cov : ι_b ⊕ K_int → Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    Sum.elim W_b (fun p ↦ ball p.1 ρ_int)
  have hU_open : ∀ j, IsOpen (U_cov j) := fun j ↦ by
    cases j with
    | inl i => exact hWb_open i
    | inr p => exact isOpen_ball
  have hU_cover : closure Ω ⊆ ⋃ j, U_cov j := fun x hx ↦ by
    by_cases hxW : x ∈ ⋃ i, W_b i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hxW
      exact mem_iUnion.2 ⟨Sum.inl i, hi⟩
    · exact mem_iUnion.2 ⟨Sum.inr ⟨x, hx, hxW⟩, mem_ball_self hρ_pos⟩
  obtain ⟨δ_leb, hδleb_pos, hleb⟩ :=
    lebesgue_number_lemma_of_metric hΩ.isCompact_closure hU_open hU_cover
  let C_lo : ℝ := 2 * (2 * C_dom + 1) * M_coeff
  have hClo_nonneg : 0 ≤ C_lo := by positivity
  let C_loc : ℝ := max C_b ((C_int : ℝ) * (C_lo + 1))
  have hCloc_pos : 0 < C_loc := lt_of_lt_of_le hCb_pos (le_max_left _ _)
  let C_glob : ℝ := C_loc + 2 * δ_leb ^ (-(α : ℝ))
  have hCglob_pos : 0 < C_glob := by positivity
  refine ⟨C_glob, hCglob_pos, fun {a b c w Mf N} hEll ha hb hc hMf hN
      hw_cont hw_cd ⟨K_w, hKw⟩ hw_b hw_bdry hLw_b hLw_hol ↦ ?_⟩
  have hlo_hol : HolderOnWith (C_lo * N).toNNReal α
      (fun x ↦ fderiv ℝ w x (b x) + c x * w x) Ω :=
    lowerOrder_holderOnWith_of_bounds hΩ hCdom_pos hM hN hDom hb hc hw_cd hw_b
  have hpri_hol : HolderOnWith (Mf.toNNReal + (C_lo * N).toNNReal) α
      (fun x ↦ ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ w) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := by
    refine holderOnWith_congr (HolderOnWith.sub hLw_hol hlo_hol) fun x _ ↦ ?_
    simp only [Pi.sub_apply, nonDivergenceOp_apply, smul_eq_mul]
    ring
  have hnear : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < (δ_leb.toNNReal : ℝ) →
      dist (iteratedFDeriv ℝ 2 w x) (iteratedFDeriv ℝ 2 w y) ≤
        ((C_loc * (Mf + N)).toNNReal : ℝ) * dist x y ^ (α : ℝ) := by
    intro x hx y hy hxy
    rw [Real.coe_toNNReal _ hδleb_pos.le] at hxy
    rw [Real.coe_toNNReal _ (by positivity)]
    obtain ⟨j, hj⟩ := hleb x (subset_closure hx)
    have hxU : x ∈ U_cov j := hj (mem_ball_self hδleb_pos)
    have hyU : y ∈ U_cov j := hj (by rwa [mem_ball, dist_comm])
    cases j with
    | inl i =>
      have h1 := (hWb_est hEll ha hb hc hMf hN hw_cont hw_cd ⟨K_w, hKw⟩ hw_b hw_bdry
        hLw_b hLw_hol i).dist_le ⟨hxU, hx⟩ ⟨hyU, hy⟩
      rw [Real.coe_toNNReal _ (by positivity)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hMf hN)) (by positivity))
    | inr p =>
      obtain ⟨_, hp_sub⟩ := hleb_int p.1 p.2
      have hcl_sub : closedBall p.1 R_int ⊆ Ω :=
        (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδint_pos))).trans
          hp_sub
      have hball_sub : ball p.1 R_int ⊆ Ω := ball_subset_closedBall.trans hcl_sub
      have hint_est := hInt (a := a) (x₀ := p.1)
        (hEll.lower_bound (hKint_sub p.2))
        (fun ξ ↦ by
          rw [Matrix.toQuadraticForm'_apply]
          exact (le_abs_self _).trans ((hEll.upper_bound (hKint_sub p.2) ξ ξ).trans_eq (by ring)))
        (fun i j ↦ (ha i j).2.mono hcl_sub)
        (fun z hz i j ↦ by rw [Real.coe_toNNReal _ hM]; exact (ha i j).1 z (hcl_sub hz))
        (N := N.toNNReal) (K := Mf.toNNReal + (C_lo * N).toNNReal) (V := K_w)
        (hw_cd.mono hball_sub)
        (fun z hz ↦ by rw [Real.coe_toNNReal _ hN]; exact (hw_b z (hball_sub hz)).1)
        (fun z hz ↦ by rw [Real.coe_toNNReal _ hN]; exact (hw_b z (hball_sub hz)).2.1)
        (fun z hz ↦ by rw [Real.coe_toNNReal _ hN]; exact (hw_b z (hball_sub hz)).2.2)
        (hKw.mono hball_sub) (hpri_hol.mono hball_sub)
      have h1 := hint_est.dist_le (ball_subset_closedBall hxU) (ball_subset_closedBall hyU)
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      push_cast
      rw [Real.coe_toNNReal Mf hMf, Real.coe_toNNReal (C_lo * N) (by positivity),
        Real.coe_toNNReal N hN]
      have hle : (C_int : ℝ) * (Mf + C_lo * N + N) ≤
          ((C_int : ℝ) * (C_lo + 1)) * (Mf + N) := by
        have hCint_nonneg : 0 ≤ (C_int : ℝ) := C_int.coe_nonneg
        have h0 : 0 ≤ (C_int : ℝ) * C_lo * Mf := by positivity
        linarith
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hMf hN))
  have hdiam : ∀ x ∈ Ω, ∀ y ∈ Ω,
      dist (iteratedFDeriv ℝ 2 w x) (iteratedFDeriv ℝ 2 w y) ≤
        ((2 * (Mf + N)).toNNReal : ℝ) := fun x hx y hy ↦ by
    rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact (norm_sub_le _ _).trans (by linarith [(hw_b x hx).2.2, (hw_b y hy).2.2])
  have hhol := HolderOnWith.of_dist_lt_of_dist_le
    (show (0 : ℝ≥0) < δ_leb.toNNReal from Real.toNNReal_pos.2 hδleb_pos) hnear hdiam
  refine hhol.mono_const ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ hδleb_pos.le, Real.coe_toNNReal _ (by positivity)]
  dsimp only [C_glob]
  linarith

end Helpers

/-! ### Part 1: Base-case (under standard Lean axioms) witnesses and sharpness counterexample -/

section Witnesses

/-- Under standard Lean axioms, nontrivial `C^{2,α}` Dirichlet witness on `ball 0 R` (`n ≥ 1`, `R
> 0`, `α ≤ 1`):
`u(x) = R² - ‖x‖²` vanishes on `frontier (ball 0 R)`, solves `Δ u = -2 n`, has constant
(`0`-Hölder) second Fréchet derivative, and satisfies `0 < u 0`. -/
theorem dirichlet_ball_quadratic_witness {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {α : ℝ≥0} (hα : α ≤ 1) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ R ^ 2 - ‖x‖ ^ 2
    IsC2AlphaDomain hn (ball 0 R) α ∧ ContinuousOn u (closure (ball 0 R)) ∧
      ContDiffOn ℝ 2 u (ball 0 R) ∧ (∀ z ∈ frontier (ball 0 R), u z = 0) ∧
      (∀ x ∈ ball 0 R, nonDivergenceOp (fun _ ↦ 1) 0 0 u x = -(2 * (n : ℝ))) ∧
      HolderOnWith 0 α (iteratedFDeriv ℝ 2 u) (ball 0 R) ∧ 0 < u 0 := by
  intro u
  have hu_cd : ContDiff ℝ 2 u := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hu_split : u = (fun _ : EuclideanSpace ℝ (Fin n) ↦ R ^ 2) -
      (2 : ℝ) • fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    ext x; simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hfront : frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R) = sphere 0 R := by
    rw [frontier, closure_ball 0 hR.ne', isOpen_ball.interior_eq, closedBall_sdiff_ball]
  have hf2_const : ∀ x y : EuclideanSpace ℝ (Fin n),
      iteratedFDeriv ℝ 2 u x = iteratedFDeriv ℝ 2 u y := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin n), ∀ m : Fin 2 → EuclideanSpace ℝ (Fin n),
        iteratedFDeriv ℝ 2 u x m = -(2 * ⟪m 0, m 1⟫) := fun x m ↦ by
      have hf1 : fderiv ℝ u = -fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) := by
        ext z v
        have hsub : u = (fun _ ↦ R ^ 2) - fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 := rfl
        rw [hsub, fderiv_sub (differentiableAt_const _)
          ((contDiff_norm_sq ℝ).contDiffAt.differentiableAt two_ne_zero)]
        simp
      rw [iteratedFDeriv_two_apply, hf1, fderiv_neg]
      simp [fderiv_fderiv_norm_sq_apply]
    intro x y; ext m; rw [hpt x m, hpt y m]
  refine ⟨isC2AlphaDomain_ball hn 0 hR hα, hu_cd.continuous.continuousOn, hu_cd.contDiffOn,
    fun z hz ↦ by rw [hfront, mem_sphere, dist_zero_right] at hz; simp [u, hz],
    fun x _ ↦ by
      have hq : ContDiffAt ℝ 2
          ((2 : ℝ) • fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x :=
        (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt.const_smul (2 : ℝ)
      rw [hu_split, nonDivergenceOp_sub _ _ _ contDiffAt_const hq, nonDivergenceOp_const,
        nonDivergenceOp_smul, nonDivergenceOp_one_zero_zero_half_norm_sq]; simp,
    fun x _ y _ ↦ by rw [hf2_const x y, edist_self]; simp,
    by simpa [u] using sq_pos_of_pos hR⟩

/-- standard Lean axioms `1D` `C^{2,α}` Dirichlet base case on `(a, b) ⊆ ℝ¹` (`a < b`, `α ≤
1`): for any
constant forcing `f₀`, `u(x) = (f₀ / 2) (x₀ - a) (x₀ - b)` vanishes on the boundary, solves
`u'' = f₀` on `(a, b)`, and has constant (`0`-Hölder) second Fréchet derivative. -/
theorem dirichlet_oneDim_Ioo_c2alpha_witness {a b : ℝ} (hab : a < b) (f₀ : ℝ)
    {α : ℝ≥0} (hα : α ≤ 1) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | a < x 0 ∧ x 0 < b}
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (f₀ / 2) * (x 0 - a) * (x 0 - b)
    IsC2AlphaDomain zero_lt_one Ω α ∧ ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
      (∀ z ∈ frontier Ω, u z = 0) ∧ (∀ x ∈ Ω, nonDivergenceOp (fun _ ↦ 1) 0 0 u x = f₀) ∧
      HolderOnWith 0 α (iteratedFDeriv ℝ 2 u) Ω := by
  intro Ω u
  let g : ℝ → ℝ := fun t ↦ (f₀ / 2) * (t - a) * (t - b)
  let g' : ℝ → ℝ := fun t ↦ (f₀ / 2) * (2 * t - a - b)
  let g'' : ℝ → ℝ := fun _ ↦ f₀
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t ↦
    ((((hasDerivAt_id t).sub_const a).const_mul (f₀ / 2)).mul
      ((hasDerivAt_id t).sub_const b)).congr_deriv (by simp only [g', id_eq]; ring)
  have hg' : ∀ t, HasDerivAt g' (g'' t) t := fun t ↦
    (((((hasDerivAt_id t).const_mul 2).sub_const a).sub_const b).const_mul (f₀ / 2)).congr_deriv
      (by simp only [g'']; ring)
  have hu_cd : ContDiff ℝ 2 u :=
    (contDiff_const.mul (coordZeroCLM.contDiff.sub contDiff_const)).mul
      (coordZeroCLM.contDiff.sub contDiff_const)
  refine ⟨isC2AlphaDomain_Ioo_oneDim hab hα, hu_cd.continuous.continuousOn, hu_cd.contDiffOn,
    fun z hz ↦ by rcases mem_frontier_Ioo_oneDim hz with hz0 | hz0 <;> simp [u, hz0],
    fun x _ ↦ by
      rw [nonDivergenceOp_apply, Fin.sum_univ_one, Fin.sum_univ_one]
      have h2 := fderiv_fderiv_comp_coordZero hg hg' x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
      simp only [Matrix.one_apply_eq, one_mul, Pi.zero_apply, map_zero, add_zero, zero_mul]
      simpa [u, g, g''] using h2,
    fun x _ y _ ↦ by
      have heq : iteratedFDeriv ℝ 2 u x = iteratedFDeriv ℝ 2 u y := by
        ext m; rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
        simpa [u, g, g''] using (fderiv_fderiv_comp_coordZero hg hg' x (m 0) (m 1)).trans
          (fderiv_fderiv_comp_coordZero hg hg' y (m 0) (m 1)).symm
      rw [heq, edist_self]; simp⟩

/-- Sharpness (under standard Lean axioms) counterexample for `c ≤ 0`: on `Ω = {x | 0 < x₀ < 1} ⊆
  ℝ¹`
with `a = 1`,
`b = 0`, and positive zeroth-order coefficient `c ≡ π² > 0`, `u(x) = sin (π x₀)` vanishes on
`frontier Ω` and solves `u'' + π² u = 0` on `Ω`, yet `u(1/2) = 1 ≠ 0`, so both Dirichlet
uniqueness and the coercive boundary Schauder estimate fail when `c ≤ 0` is dropped. -/
theorem not_unique_dirichlet_positive_zerothOrder {α : ℝ≥0} (hα : α ≤ 1) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < 1}
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (Real.pi * x 0)
    IsC2AlphaDomain zero_lt_one Ω α ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), 0 < (fun _ ↦ Real.pi ^ 2) x) ∧
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧ (∀ z ∈ frontier Ω, u z = 0) ∧
      (∀ x ∈ Ω, nonDivergenceOp (fun _ ↦ 1) 0 (fun _ ↦ Real.pi ^ 2) u x = 0) ∧
      EuclideanSpace.single 0 (1 / 2 : ℝ) ∈ Ω ∧ u (EuclideanSpace.single 0 (1 / 2 : ℝ)) = 1 ∧
      u (EuclideanSpace.single 0 (1 / 2 : ℝ)) ≠ 0 := by
  intro Ω u
  let g : ℝ → ℝ := fun t ↦ Real.sin (Real.pi * t)
  let g' : ℝ → ℝ := fun t ↦ Real.pi * Real.cos (Real.pi * t)
  let g'' : ℝ → ℝ := fun t ↦ -(Real.pi ^ 2) * Real.sin (Real.pi * t)
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t ↦
    ((Real.hasDerivAt_sin (Real.pi * t)).comp t
      ((hasDerivAt_id t).const_mul Real.pi)).congr_deriv (by simp only [g']; ring)
  have hg' : ∀ t, HasDerivAt g' (g'' t) t := fun t ↦
    (((Real.hasDerivAt_cos (Real.pi * t)).comp t
      ((hasDerivAt_id t).const_mul Real.pi)).const_mul Real.pi).congr_deriv
        (by simp only [g'']; ring)
  have hu_cd : ContDiff ℝ 2 u :=
    Real.contDiff_sin.comp (contDiff_const.mul coordZeroCLM.contDiff)
  have hval : u (EuclideanSpace.single 0 (1 / 2 : ℝ)) = 1 := by
    simpa [u, div_eq_mul_inv] using Real.sin_pi_div_two
  refine ⟨isC2AlphaDomain_Ioo_oneDim zero_lt_one hα, fun _ ↦ sq_pos_of_pos Real.pi_pos,
    hu_cd.continuous.continuousOn, hu_cd.contDiffOn,
    fun z hz ↦ by rcases mem_frontier_Ioo_oneDim hz with hz0 | hz0 <;> simp [u, hz0],
    fun x _ ↦ by
      rw [nonDivergenceOp_apply, Fin.sum_univ_one, Fin.sum_univ_one]
      have h2 : fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
          -(Real.pi ^ 2) * Real.sin (Real.pi * x 0) := by
        simpa [u, g, g''] using fderiv_fderiv_comp_coordZero hg hg' x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
      simp only [Matrix.one_apply_eq, one_mul, Pi.zero_apply, map_zero, add_zero, h2, u]; ring,
    by constructor <;> simp; norm_num, hval, by rw [hval]; exact one_ne_zero⟩

end Witnesses

/-! ### Part 2: Canonical boundary Schauder `megatheorem` pillars -/

section Megatheorems

/-- **Global boundary Schauder `C^{2,α}` a priori estimate.** On a bounded `C^{2,α}` domain
`Ω ⊆ ℝⁿ` (`n ≥ 1`, `0 < α < 1`), there exists `C > 0` depending only on `n`, `α`, `Ω`, `λ`, `Λ`,
and `M_coeff` bounding `Du`, `D²u`, and `[D²u]_α` on `Ω` in terms of `‖u‖_{L∞(Ω)}`,
`‖φ‖_{C^{2,α}(Ω)}`, and `‖ℒ_{a,b,c} u‖_{C^{0,α}(Ω)}` for every uniformly elliptic non-divergence
operator with `C^{0,α}(Ω)` coefficients bounded by `M_coeff`. -/
theorem schauder_boundary_c2alpha_estimate
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {lam Lam M_coeff : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M_coeff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u φ : EuclideanSpace ℝ (Fin n) → ℝ} {M₀ Mφ Mf : ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω) →
        ((∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω) →
        ((∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω) →
        0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) →
        (∀ x ∈ Ω, |u x| ≤ M₀) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 2 φ Ω →
        (∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ ∧ ‖iteratedFDeriv ℝ 2 φ x‖ ≤ Mφ) →
        HolderOnWith Mφ.toNNReal α (iteratedFDeriv ℝ 2 φ) Ω →
        (∀ z ∈ frontier Ω, u z = φ z) →
        (∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω →
        (∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ C * (M₀ + Mφ + Mf) ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + Mφ + Mf)) ∧
          HolderOnWith (C * (M₀ + Mφ + Mf)).toNNReal α (iteratedFDeriv ℝ 2 u) Ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨C_glob, hCglob_pos, hGlob⟩ :=
    exists_global_holder_of_zero_boundary_schauder hα hα1 hΩ hlam hlamLam hM
  obtain ⟨C_dom, hCdom_pos, hDom⟩ :=
    exists_holderOnWith_of_norm_le_of_norm_fderiv_le_on_c2alphaDomain hα1.le hΩ
  let ε : ℝ := 1 / (2 * C_glob)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨C_ε, hCε_pos, hInterp⟩ :=
    exists_norm_fderiv_and_iteratedFDeriv_two_le_on_c2alphaDomain hα hΩ hε_pos
  let C_op : ℝ := 2 * (((m : ℝ) + 1) ^ 2 + 2 * C_dom + 1) * M_coeff
  have hCop_nonneg : 0 ≤ C_op := by positivity
  let C_tot : ℝ := max (2 * C_glob * (2 + C_op + C_ε) + 1) (4 + C_op + 2 * C_ε)
  have hCtot_pos : 0 < C_tot := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C_tot, hCtot_pos, fun {a b c u φ M₀ Mφ Mf} hEll ha hb hc hM₀ hMφ hMf
      hu_cont hu_cd ⟨K_u, hKu⟩ hu_sup hφ_cont hφ_cd hφ_bdd hφ_hol hbdry hLu_bdd hLu_hol ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := u - φ
  have hw_cont : ContinuousOn w (closure Ω) := hu_cont.sub hφ_cont
  have hw_cd : ContDiffOn ℝ 2 w Ω := hu_cd.sub hφ_cd
  have hw_bdry : ∀ z ∈ frontier Ω, w z = 0 := fun z hz ↦ by
    simp only [w, Pi.sub_apply, hbdry z hz, sub_self]
  have hw_sup : ∀ x ∈ Ω, |w x| ≤ M₀ + Mφ := fun x hx ↦ by
    simpa only [w, Pi.sub_apply] using (abs_sub (u x) (φ x)).trans
      (add_le_add (hu_sup x hx) (hφ_bdd x hx).1)
  have hw_hol_ex : HolderOnWith (K_u + Mφ.toNNReal) α (iteratedFDeriv ℝ 2 w) Ω :=
    holderOnWith_congr (holderOnWith_sub hKu hφ_hol) fun x hx ↦
      (iteratedFDeriv_sub_apply (hu_cd.contDiffAt (hΩ.isOpen.mem_nhds hx))
        (hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hx))).symm
  obtain ⟨hLφ_bdd, hLφ_hol⟩ :=
    nonDivergenceOp_bounds_of_c2alpha hΩ hCdom_pos hM hMφ hDom ha hb hc hφ_cd hφ_bdd hφ_hol
  have hLw_eq : Set.EqOn (nonDivergenceOp a b c u - nonDivergenceOp a b c φ)
      (nonDivergenceOp a b c w) Ω := fun x hx ↦
    (nonDivergenceOp_sub a b c (hu_cd.contDiffAt (hΩ.isOpen.mem_nhds hx))
      (hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hx))).symm
  let Mf' : ℝ := Mf + C_op * Mφ
  have hMf'_nonneg : 0 ≤ Mf' := by positivity
  have hLw_bdd : ∀ x ∈ Ω, |nonDivergenceOp a b c w x| ≤ Mf' := fun x hx ↦ by
    rw [← hLw_eq hx, Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (hLu_bdd x hx) (hLφ_bdd x hx))
  have hLw_hol : HolderOnWith Mf'.toNNReal α (nonDivergenceOp a b c w) Ω := by
    have h1 := holderOnWith_congr (holderOnWith_sub hLu_hol hLφ_hol) hLw_eq
    refine h1.mono_const ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal Mf hMf, Real.coe_toNNReal (C_op * Mφ) (by positivity),
      Real.coe_toNNReal Mf' hMf'_nonneg]
  have hw_mem : MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 w)) :=
    (show HolderWith (K_u + Mφ.toNNReal) α (Ω.domRestrict (iteratedFDeriv ℝ 2 w)) from
      fun x y ↦ hw_hol_ex x.1 x.2 y.1 y.2).memHolder
  let H_w : ℝ≥0 := nnHolderNorm α (Ω.domRestrict (iteratedFDeriv ℝ 2 w))
  have hw_hol_Hw : HolderOnWith H_w α (iteratedFDeriv ℝ 2 w) Ω :=
    fun x hx y hy ↦ hw_mem.holderWith ⟨x, hx⟩ ⟨y, hy⟩
  let N : ℝ := (1 + C_ε) * (M₀ + Mφ) + ε * (H_w : ℝ)
  have hN_nonneg : 0 ≤ N := by positivity
  have hw_b : ∀ x ∈ Ω, |w x| ≤ N ∧ ‖fderiv ℝ w x‖ ≤ N ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ N := by
    intro x hx
    have hi := hInterp (add_nonneg hM₀ hMφ) hw_cd hw_sup hw_hol_Hw x hx
    refine ⟨?_, ?_, ?_⟩
    · exact (hw_sup x hx).trans (by
        dsimp only [N]
        have h1 : 0 ≤ C_ε * (M₀ + Mφ) := mul_nonneg hCε_pos.le (add_nonneg hM₀ hMφ)
        have h2 : 0 ≤ ε * (H_w : ℝ) := mul_nonneg hε_pos.le H_w.coe_nonneg
        linarith)
    · exact hi.1.trans (by dsimp only [N]; linarith [add_nonneg hM₀ hMφ])
    · exact hi.2.trans (by dsimp only [N]; linarith [add_nonneg hM₀ hMφ])
  have hw_glob := hGlob hEll ha hb hc hMf'_nonneg hN_nonneg hw_cont hw_cd ⟨H_w, hw_hol_Hw⟩
    hw_b hw_bdry hLw_bdd hLw_hol
  have hHw_le : (H_w : ℝ) ≤ C_glob * (Mf' + N) := by
    have h1 : H_w ≤ (C_glob * (Mf' + N)).toNNReal :=
      (show HolderWith (C_glob * (Mf' + N)).toNNReal α
          (Ω.domRestrict (iteratedFDeriv ℝ 2 w)) from fun x y ↦ hw_glob x.1 x.2 y.1 y.2
        ).nnholderNorm_le
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)] at h1
    exact h1
  have hCglob_eps : C_glob * ε = 1 / 2 := by
    dsimp only [ε]
    field_simp
  have hHw_abs : (H_w : ℝ) ≤ 2 * C_glob * (Mf' + (1 + C_ε) * (M₀ + Mφ)) := by
    have h1 : (H_w : ℝ) ≤ C_glob * (Mf' + (1 + C_ε) * (M₀ + Mφ)) +
        (C_glob * ε) * (H_w : ℝ) := by
      calc (H_w : ℝ) ≤ C_glob * (Mf' + N) := hHw_le
        _ = C_glob * (Mf' + (1 + C_ε) * (M₀ + Mφ)) + (C_glob * ε) * (H_w : ℝ) := by
            dsimp only [N]; ring
    rw [hCglob_eps] at h1
    linarith
  have hN_bound : N ≤ Mf' + 2 * (1 + C_ε) * (M₀ + Mφ) := by
    have he2 : ε * (2 * C_glob) = 1 := by
      dsimp only [ε]
      field_simp
    have h1 : ε * (H_w : ℝ) ≤ Mf' + (1 + C_ε) * (M₀ + Mφ) := by
      calc ε * (H_w : ℝ) ≤ ε * (2 * C_glob * (Mf' + (1 + C_ε) * (M₀ + Mφ))) :=
            mul_le_mul_of_nonneg_left hHw_abs hε_pos.le
        _ = (ε * (2 * C_glob)) * (Mf' + (1 + C_ε) * (M₀ + Mφ)) := by ring
        _ = Mf' + (1 + C_ε) * (M₀ + Mφ) := by rw [he2, one_mul]
    dsimp only [N]
    linarith
  have hN_add_Mφ : N + Mφ ≤ C_tot * (M₀ + Mφ + Mf) := by
    have h1 : N + Mφ ≤ (4 + C_op + 2 * C_ε) * (M₀ + Mφ + Mf) := by
      have h2 : Mf' + 2 * (1 + C_ε) * (M₀ + Mφ) + Mφ ≤
          (4 + C_op + 2 * C_ε) * (M₀ + Mφ + Mf) := by
        dsimp only [Mf']
        nlinarith
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have hHw_add_Mφ : (H_w : ℝ) + Mφ ≤ C_tot * (M₀ + Mφ + Mf) := by
    have h1 : Mf' + (1 + C_ε) * (M₀ + Mφ) ≤ (2 + C_op + C_ε) * (M₀ + Mφ + Mf) := by
      dsimp only [Mf']
      nlinarith
    have h2 : (H_w : ℝ) + Mφ ≤ (2 * C_glob * (2 + C_op + C_ε) + 1) * (M₀ + Mφ + Mf) := by
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C_glob)
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hu_eq : u = w + φ := by ext x; simp [w]
  refine ⟨fun x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · have hw_at := hw_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)
    have hφ_at := hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)
    refine ⟨?_, ?_⟩
    · rw [hu_eq, fderiv_add (hw_at.differentiableAt two_ne_zero)
        (hφ_at.differentiableAt two_ne_zero)]
      exact (norm_add_le _ _).trans (by linarith [(hw_b x hx).2.1, (hφ_bdd x hx).2.1])
    · rw [hu_eq, iteratedFDeriv_add_apply hw_at hφ_at]
      exact (norm_add_le _ _).trans (by linarith [(hw_b x hx).2.2, (hφ_bdd x hx).2.2])
  · have hwx := hw_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)
    have hφx := hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)
    have hwy := hw_cd.contDiffAt (hΩ.isOpen.mem_nhds hy)
    have hφy := hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hy)
    rw [hu_eq, iteratedFDeriv_add_apply hwx hφx, iteratedFDeriv_add_apply hwy hφy,
      Real.coe_toNNReal _ (by positivity)]
    have h1 := hw_hol_Hw.dist_le hx hy
    have h2 := hφ_hol.dist_le hx hy
    rw [Real.coe_toNNReal _ hMφ] at h2
    calc dist (iteratedFDeriv ℝ 2 w x + iteratedFDeriv ℝ 2 φ x)
          (iteratedFDeriv ℝ 2 w y + iteratedFDeriv ℝ 2 φ y)
        ≤ dist (iteratedFDeriv ℝ 2 w x) (iteratedFDeriv ℝ 2 w y) +
          dist (iteratedFDeriv ℝ 2 φ x) (iteratedFDeriv ℝ 2 φ y) := dist_add_add_le _ _ _ _
      _ ≤ (H_w : ℝ) * dist x y ^ (α : ℝ) + Mφ * dist x y ^ (α : ℝ) := add_le_add h1 h2
      _ = ((H_w : ℝ) + Mφ) * dist x y ^ (α : ℝ) := by ring
      _ ≤ C_tot * (M₀ + Mφ + Mf) * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right hHw_add_Mφ (by positivity)

/-- **Global `C^{2,α}` Dirichlet solvability for non-divergence elliptic operators.** On a bounded
`C^{2,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`, `0 < α < 1`), every uniformly elliptic non-divergence operator
with `C^{0,α}(Ω)` coefficients and `c ≤ 0`, `C^{0,α}(Ω)` forcing `f`, and
`C(closure Ω) ∩ C^{2,α}(Ω)` boundary data `φ` admits a classical solution
`u ∈ C(closure Ω) ∩ C^{2,α}(Ω)` of `ℒ_{a,b,c} u = f` in `Ω` with `u = φ` on `frontier Ω`. -/
theorem schauder_boundary_dirichlet_exists
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c f φ : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam M_coeff Mf Mφ : ℝ}
    (hEll : UniformlyEllipticOn Ω a lam Lam) (hM : 0 ≤ M_coeff) (hMf : 0 ≤ Mf) (hMφ : 0 ≤ Mφ)
    (ha : ∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω)
    (hb : (∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω)
    (hc : (∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω)
    (hc_nonpos : ∀ x ∈ Ω, c x ≤ 0)
    (hf : (∀ x ∈ Ω, |f x| ≤ Mf) ∧ HolderOnWith Mf.toNNReal α f Ω)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 2 φ Ω)
    (hφ_bdd : ∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ ∧ ‖iteratedFDeriv ℝ 2 φ x‖ ≤ Mφ)
    (hφ_hol : HolderOnWith Mφ.toNNReal α (iteratedFDeriv ℝ 2 φ) Ω) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
      (∃ M_u : ℝ, ∀ x ∈ Ω, |u x| ≤ M_u ∧ ‖fderiv ℝ u x‖ ≤ M_u ∧
        ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_u) ∧
      (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) ∧
      (∀ x ∈ Ω, nonDivergenceOp a b c u x = f x) ∧
      (∀ z ∈ frontier Ω, u z = φ z) :=
  schauder_boundary_dirichlet_exists_aux hn hα hα1 hΩ hEll hM hMf hMφ ha hb hc hc_nonpos hf
    hφ_cont hφ_cd hφ_bdd hφ_hol

end Megatheorems

/-! ### Part 3: Standard `@[megatheorem_corollary]` consequences -/

section Corollaries

variable {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
include hn hα hα1

/-- Coercive global boundary Schauder `C^{2,α}` a priori estimate when `c ≤ 0`, eliminating `M₀`
via the non-divergence maximum principle to bound `u`, `Du`, `D²u`, and `[D²u]_α` by
`C * (Mφ + Mf)`. -/
theorem schauder_boundary_c2alpha_coercive_estimate
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {lam Lam M_coeff : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M_coeff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u φ : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ Mf : ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω) →
        ((∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω) →
        ((∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω) →
        (∀ x ∈ Ω, c x ≤ 0) → 0 ≤ Mφ → 0 ≤ Mf →
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 2 φ Ω →
        (∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ ∧ ‖iteratedFDeriv ℝ 2 φ x‖ ≤ Mφ) →
        HolderOnWith Mφ.toNNReal α (iteratedFDeriv ℝ 2 φ) Ω →
        (∀ z ∈ frontier Ω, u z = φ z) →
        (∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω →
        (∀ x ∈ Ω, |u x| ≤ C * (Mφ + Mf) ∧ ‖fderiv ℝ u x‖ ≤ C * (Mφ + Mf) ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (Mφ + Mf)) ∧
          HolderOnWith (C * (Mφ + Mf)).toNNReal α (iteratedFDeriv ℝ 2 u) Ω := by
  obtain ⟨C₁, _, hC₁⟩ := schauder_boundary_c2alpha_estimate hn hα hα1 hΩ hlam hlamLam hM
  let E := (Real.exp ((M_coeff / lam + 1) * Metric.diam (closure Ω)) - 1) / lam
  have hE : 0 ≤ E := div_nonneg (sub_nonneg.mpr (Real.one_le_exp
    (mul_nonneg (by positivity) Metric.diam_nonneg))) hlam.le
  let D := 1 + E
  have hD : 0 < D := by linarith
  refine ⟨max D (C₁ * (D + 1)), lt_of_lt_of_le hD (le_max_left _ _), ?_⟩
  intro a b c u φ Mφ Mf hEll ha hb hc hc_nonpos hMφ hMf hu_cont hu_cd hu_hol
    hφ_cont hφ_cd hφ_bdd hφ_hol hbdry hLu_bdd hLu_hol
  have hφ_front : ∀ z ∈ frontier Ω, |u z| ≤ Mφ := fun z hz ↦ by
    rw [hbdry z hz]
    exact abs_le_on_closure_of_continuousOn hφ_cont (fun x hx ↦ (hφ_bdd x hx).1)
      z (frontier_subset_closure hz)
  have hu_sup : ∀ x ∈ Ω, |u x| ≤ D * (Mφ + Mf) := fun x hx ↦ by
    have hmax := abs_le_on_closure_of_nonDivergenceOp hΩ hEll hM hb.1 hc_nonpos hMφ hMf
      hu_cont hu_cd hLu_bdd hφ_front x (subset_closure hx)
    rw [show (Real.exp ((M_coeff / lam + 1) * Metric.diam (closure Ω)) - 1) * Mf / lam =
        E * Mf by simp only [E]; ring] at hmax
    exact hmax.trans (by simp only [D]; nlinarith)
  obtain ⟨hderiv, hhol⟩ := hC₁ hEll ha hb hc (mul_nonneg hD.le (add_nonneg hMφ hMf)) hMφ hMf
    hu_cont hu_cd hu_hol hu_sup hφ_cont hφ_cd hφ_bdd hφ_hol hbdry hLu_bdd hLu_hol
  have hscale : C₁ * (D * (Mφ + Mf) + Mφ + Mf) ≤ max D (C₁ * (D + 1)) * (Mφ + Mf) := by
    rw [show C₁ * (D * (Mφ + Mf) + Mφ + Mf) = (C₁ * (D + 1)) * (Mφ + Mf) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hMφ hMf)
  exact ⟨fun x hx ↦ ⟨(hu_sup x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (add_nonneg hMφ hMf)), (hderiv x hx).1.trans hscale, (hderiv x hx).2.trans hscale⟩,
    hhol.mono_const (Real.toNNReal_mono hscale)⟩

/-- Global boundary Schauder `C^{2,α}` a priori estimate for homogeneous Dirichlet boundary data
(`u = 0` on `frontier Ω`) when `c ≤ 0`, bounding `u`, `Du`, `D²u`, and `[D²u]_α` by `C * Mf`. -/
theorem schauder_boundary_c2alpha_zero_boundary_estimate
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {lam Lam M_coeff : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M_coeff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u : EuclideanSpace ℝ (Fin n) → ℝ} {Mf : ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω) →
        ((∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω) →
        ((∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω) →
        (∀ x ∈ Ω, c x ≤ 0) → 0 ≤ Mf →
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) →
        (∀ z ∈ frontier Ω, u z = 0) → (∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω →
        (∀ x ∈ Ω, |u x| ≤ C * Mf ∧ ‖fderiv ℝ u x‖ ≤ C * Mf ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * Mf) ∧
          HolderOnWith (C * Mf).toNNReal α (iteratedFDeriv ℝ 2 u) Ω := by
  obtain ⟨C, hC_pos, hC⟩ :=
    schauder_boundary_c2alpha_coercive_estimate hn hα hα1 hΩ hlam hlamLam hM
  refine ⟨C, hC_pos, ?_⟩
  intro a b c u Mf hEll ha hb hc hc_nonpos hMf hu_cont hu_cd hu_hol hbdry hLu_bdd hLu_hol
  have hφ0_iter : iteratedFDeriv ℝ 2 (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
    ext x m; rw [iteratedFDeriv_two_apply, fderiv_zero, fderiv_zero]; simp
  simpa only [zero_add] using hC (φ := 0) (Mφ := 0) hEll ha hb hc hc_nonpos le_rfl hMf
    hu_cont hu_cd hu_hol continuousOn_const contDiffOn_const
    (fun _ _ ↦ by simp [fderiv_zero, hφ0_iter])
    (by rw [hφ0_iter]; exact holderOnWith_const 0 Ω) hbdry hLu_bdd hLu_hol

/-- Existence and uniqueness on `closure Ω` for the `C^{2,α}` Dirichlet problem on a bounded
`C^{2,α}` domain when `c ≤ 0`. -/
theorem schauder_boundary_dirichlet_exists_and_unique
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c f φ : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam M_coeff Mf Mφ : ℝ}
    (hEll : UniformlyEllipticOn Ω a lam Lam) (hM : 0 ≤ M_coeff) (hMf : 0 ≤ Mf) (hMφ : 0 ≤ Mφ)
    (ha : ∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω)
    (hb : (∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω)
    (hc : (∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω)
    (hc_nonpos : ∀ x ∈ Ω, c x ≤ 0)
    (hf : (∀ x ∈ Ω, |f x| ≤ Mf) ∧ HolderOnWith Mf.toNNReal α f Ω)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 2 φ Ω)
    (hφ_bdd : ∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ ∧ ‖iteratedFDeriv ℝ 2 φ x‖ ≤ Mφ)
    (hφ_hol : HolderOnWith Mφ.toNNReal α (iteratedFDeriv ℝ 2 φ) Ω) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      (ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
        (∃ M_u : ℝ, ∀ x ∈ Ω, |u x| ≤ M_u ∧ ‖fderiv ℝ u x‖ ≤ M_u ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_u) ∧
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) ∧
        (∀ x ∈ Ω, nonDivergenceOp a b c u x = f x) ∧ (∀ z ∈ frontier Ω, u z = φ z)) ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
        (∀ x ∈ Ω, nonDivergenceOp a b c v x = f x) → (∀ z ∈ frontier Ω, v z = φ z) →
        Set.EqOn v u (closure Ω) := by
  obtain ⟨u, hu_cont, hu_cd, hu_bdd, hu_hol, hu_pde, hu_bdry⟩ :=
    schauder_boundary_dirichlet_exists hn hα hα1 hΩ hEll hM hMf hMφ ha hb hc hc_nonpos hf
      hφ_cont hφ_cd hφ_bdd hφ_hol
  refine ⟨u, ⟨hu_cont, hu_cd, hu_bdd, hu_hol, hu_pde, hu_bdry⟩, fun v hv_cont hv_cd hv_pde hv_bdry ↦
    eqOn_closure_of_nonDivergenceOp_eq hΩ hEll hb.1 hc_nonpos hv_cont hu_cont hv_cd hu_cd
      (fun x hx ↦ by rw [hv_pde x hx, hu_pde x hx])
      (fun z hz ↦ by rw [hv_bdry z hz, hu_bdry z hz])⟩

/-- Harmonic Dirichlet problem on a bounded `C^{2,α}` domain: yields a unique classical `C^{2,α}`
harmonic function (`Δ u = 0` on `Ω`) agreeing with `φ` on `frontier Ω`, together with a uniform
`C * Mφ` bound on `u`, `Du`, `D²u`, and `[D²u]_α` depending only on `n`, `α`, and `Ω`. -/
@[megatheorem_corollary]
theorem schauder_boundary_dirichlet_harmonic
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ : ℝ},
        0 ≤ Mφ → ContinuousOn φ (closure Ω) → ContDiffOn ℝ 2 φ Ω →
        (∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ ∧ ‖iteratedFDeriv ℝ 2 φ x‖ ≤ Mφ) →
        HolderOnWith Mφ.toNNReal α (iteratedFDeriv ℝ 2 φ) Ω →
        ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
          ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
          (∀ x ∈ Ω, Δ u x = 0) ∧ (∀ z ∈ frontier Ω, u z = φ z) ∧
          (∀ x ∈ Ω, |u x| ≤ C * Mφ ∧ ‖fderiv ℝ u x‖ ≤ C * Mφ ∧
            ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * Mφ) ∧
          HolderOnWith (C * Mφ).toNNReal α (iteratedFDeriv ℝ 2 u) Ω ∧
          (∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
            ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
            (∀ x ∈ Ω, Δ v x = 0) → (∀ z ∈ frontier Ω, v z = φ z) →
            Set.EqOn v u (closure Ω)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    schauder_boundary_c2alpha_coercive_estimate hn hα hα1 hΩ zero_lt_one le_rfl zero_le_one
  have hEll := uniformlyEllipticOn_const_one_one (n := Fin n) Ω
  have ha : ∀ i j : Fin n, (∀ _ ∈ Ω, |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ (1 : ℝ)) ∧
      HolderOnWith (1 : ℝ).toNNReal α
        (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j) Ω := fun i j ↦
    ⟨fun _ _ ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij], holderOnWith_const _ Ω⟩
  refine ⟨C, hC_pos, fun {φ Mφ} hMφ hφ_cont hφ_cd hφ_bdd hφ_hol ↦ ?_⟩
  obtain ⟨u, ⟨hu_cont, hu_cd, _, hu_hol, hu_pde, hu_bdry⟩, hu_uniq⟩ :=
    schauder_boundary_dirichlet_exists_and_unique (b := 0) (c := 0) (f := 0)
      hn hα hα1 hΩ hEll zero_le_one le_rfl hMφ ha ⟨fun _ _ ↦ by simp, holderOnWith_const 0 Ω⟩
      ⟨fun _ _ ↦ by simp, holderOnWith_const 0 Ω⟩ (fun _ _ ↦ le_rfl)
      ⟨fun _ _ ↦ by simp, holderOnWith_const 0 Ω⟩ hφ_cont hφ_cd hφ_bdd hφ_hol
  obtain ⟨hC_pt, hC_hol⟩ := hC (b := 0) (c := 0) hEll ha ⟨fun _ _ ↦ by simp, holderOnWith_const 0 Ω⟩
    ⟨fun _ _ ↦ by simp, holderOnWith_const 0 Ω⟩ (fun _ _ ↦ le_rfl) hMφ le_rfl
    hu_cont hu_cd hu_hol hφ_cont hφ_cd hφ_bdd hφ_hol hu_bdry (fun x hx ↦ by rw [hu_pde x hx]; simp)
    (holderOnWith_congr (holderOnWith_const 0 Ω) (fun x hx ↦ (hu_pde x hx).symm))
  exact ⟨u, hu_cont, hu_cd, fun x hx ↦ by
      rw [← nonDivergenceOp_one_zero_zero_eq_laplacian]; exact hu_pde x hx, hu_bdry,
    fun x hx ↦ by simpa only [add_zero] using hC_pt x hx, by simpa only [add_zero] using hC_hol,
    fun v hv_cont hv_cd hv_lap hv_bdry ↦ hu_uniq v hv_cont hv_cd (fun x hx ↦ by
      rw [nonDivergenceOp_one_zero_zero_eq_laplacian]; exact hv_lap x hx) hv_bdry⟩

/-- Existence and uniqueness on `closedBall x₀ R` for the `C^{2,α}` Dirichlet problem on any open
Euclidean ball `ball x₀ R` (`n ≥ 1`, `R > 0`, `0 < α < 1`) when `c ≤ 0`. -/
theorem schauder_boundary_dirichlet_ball
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c f φ : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam M_coeff Mf Mφ : ℝ}
    (hEll : UniformlyEllipticOn (ball x₀ R) a lam Lam) (hM : 0 ≤ M_coeff) (hMf : 0 ≤ Mf)
    (hMφ : 0 ≤ Mφ)
    (ha : ∀ i j, (∀ x ∈ ball x₀ R, |a x i j| ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) (ball x₀ R))
    (hb : (∀ x ∈ ball x₀ R, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b (ball x₀ R))
    (hc : (∀ x ∈ ball x₀ R, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c (ball x₀ R))
    (hc_nonpos : ∀ x ∈ ball x₀ R, c x ≤ 0)
    (hf : (∀ x ∈ ball x₀ R, |f x| ≤ Mf) ∧ HolderOnWith Mf.toNNReal α f (ball x₀ R))
    (hφ_cont : ContinuousOn φ (closedBall x₀ R)) (hφ_cd : ContDiffOn ℝ 2 φ (ball x₀ R))
    (hφ_bdd : ∀ x ∈ ball x₀ R, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ ∧ ‖iteratedFDeriv ℝ 2 φ x‖ ≤ Mφ)
    (hφ_hol : HolderOnWith Mφ.toNNReal α (iteratedFDeriv ℝ 2 φ) (ball x₀ R)) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      (ContinuousOn u (closedBall x₀ R) ∧ ContDiffOn ℝ 2 u (ball x₀ R) ∧
        (∃ M_u : ℝ, ∀ x ∈ ball x₀ R, |u x| ≤ M_u ∧ ‖fderiv ℝ u x‖ ≤ M_u ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_u) ∧
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) (ball x₀ R)) ∧
        (∀ x ∈ ball x₀ R, nonDivergenceOp a b c u x = f x) ∧ (∀ z ∈ sphere x₀ R, u z = φ z)) ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContinuousOn v (closedBall x₀ R) → ContDiffOn ℝ 2 v (ball x₀ R) →
        (∀ x ∈ ball x₀ R, nonDivergenceOp a b c v x = f x) → (∀ z ∈ sphere x₀ R, v z = φ z) →
        Set.EqOn v u (closedBall x₀ R) := by
  have hcl := closure_ball x₀ hR.ne'
  have hfr : frontier (ball x₀ R) = sphere x₀ R := by
    rw [frontier, hcl, isOpen_ball.interior_eq, closedBall_sdiff_ball]
  simpa only [hcl, hfr] using schauder_boundary_dirichlet_exists_and_unique hn hα hα1
    (isC2AlphaDomain_ball hn x₀ hR hα1.le) hEll hM hMf hMφ ha hb hc hc_nonpos hf
    (by rwa [hcl]) hφ_cd hφ_bdd hφ_hol

/-- Lipschitz continuous dependence in `C^{2,α}(Ω)` for the difference `u₁ - u₂` of two classical
`C^{2,α}` solutions on a bounded `C^{2,α}` domain when `c ≤ 0`, controlled uniformly by the
boundary difference bound `Mφ` and forcing difference bound `Mf`. -/
theorem schauder_boundary_c2alpha_stability
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {lam Lam M_coeff : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M_coeff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u₁ u₂ φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ Mf : ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω) →
        ((∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω) →
        ((∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω) →
        (∀ x ∈ Ω, c x ≤ 0) → 0 ≤ Mφ → 0 ≤ Mf →
        ContinuousOn u₁ (closure Ω) → ContDiffOn ℝ 2 u₁ Ω →
        (∃ K₁ : ℝ≥0, HolderOnWith K₁ α (iteratedFDeriv ℝ 2 u₁) Ω) →
        ContinuousOn u₂ (closure Ω) → ContDiffOn ℝ 2 u₂ Ω →
        (∃ K₂ : ℝ≥0, HolderOnWith K₂ α (iteratedFDeriv ℝ 2 u₂) Ω) →
        ContinuousOn φ₁ (closure Ω) → ContDiffOn ℝ 2 φ₁ Ω →
        ContinuousOn φ₂ (closure Ω) → ContDiffOn ℝ 2 φ₂ Ω →
        (∀ x ∈ Ω, |(φ₁ - φ₂) x| ≤ Mφ ∧ ‖fderiv ℝ (φ₁ - φ₂) x‖ ≤ Mφ ∧
          ‖iteratedFDeriv ℝ 2 (φ₁ - φ₂) x‖ ≤ Mφ) →
        HolderOnWith Mφ.toNNReal α (iteratedFDeriv ℝ 2 (φ₁ - φ₂)) Ω →
        (∀ z ∈ frontier Ω, u₁ z = φ₁ z) → (∀ z ∈ frontier Ω, u₂ z = φ₂ z) →
        (∀ x ∈ Ω, |nonDivergenceOp a b c u₁ x - nonDivergenceOp a b c u₂ x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α
          (fun x ↦ nonDivergenceOp a b c u₁ x - nonDivergenceOp a b c u₂ x) Ω →
        (∀ x ∈ Ω, |(u₁ - u₂) x| ≤ C * (Mφ + Mf) ∧ ‖fderiv ℝ (u₁ - u₂) x‖ ≤ C * (Mφ + Mf) ∧
          ‖iteratedFDeriv ℝ 2 (u₁ - u₂) x‖ ≤ C * (Mφ + Mf)) ∧
          HolderOnWith (C * (Mφ + Mf)).toNNReal α (iteratedFDeriv ℝ 2 (u₁ - u₂)) Ω := by
  obtain ⟨C, hC_pos, hC⟩ :=
    schauder_boundary_c2alpha_coercive_estimate hn hα hα1 hΩ hlam hlamLam hM
  refine ⟨C, hC_pos, ?_⟩
  intro a b c u₁ u₂ φ₁ φ₂ Mφ Mf hEll ha hb hc hc_nonpos hMφ hMf
    hu₁_cont hu₁_cd ⟨K₁, hK₁⟩ hu₂_cont hu₂_cd ⟨K₂, hK₂⟩
    hφ₁_cont hφ₁_cd hφ₂_cont hφ₂_cd hφ_bdd hφ_hol hbdry₁ hbdry₂ hL_bdd hL_hol
  have hL_eq : Set.EqOn (fun x ↦ nonDivergenceOp a b c u₁ x - nonDivergenceOp a b c u₂ x)
      (nonDivergenceOp a b c (u₁ - u₂)) Ω := fun x hx ↦
    (nonDivergenceOp_sub a b c (hu₁_cd.contDiffAt (hΩ.isOpen.mem_nhds hx))
      (hu₂_cd.contDiffAt (hΩ.isOpen.mem_nhds hx))).symm
  exact hC hEll ha hb hc hc_nonpos hMφ hMf (hu₁_cont.sub hu₂_cont) (hu₁_cd.sub hu₂_cd)
    ⟨K₁ + K₂, holderOnWith_congr (holderOnWith_sub hK₁ hK₂) (fun x hx ↦
      (iteratedFDeriv_sub_apply (hu₁_cd.contDiffAt (hΩ.isOpen.mem_nhds hx))
        (hu₂_cd.contDiffAt (hΩ.isOpen.mem_nhds hx))).symm)⟩
    (hφ₁_cont.sub hφ₂_cont) (hφ₁_cd.sub hφ₂_cd) hφ_bdd hφ_hol
    (fun z hz ↦ by simp only [Pi.sub_apply, hbdry₁ z hz, hbdry₂ z hz])
    (fun x hx ↦ by rw [← hL_eq hx]; exact hL_bdd x hx) (holderOnWith_congr hL_hol hL_eq)

end Corollaries

end TauCeti.PDE
