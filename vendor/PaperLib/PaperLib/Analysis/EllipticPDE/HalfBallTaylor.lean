/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.HalfSpaceGeometry
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import PaperLib.Analysis.EllipticPDE.DomainGeometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Half-ball geometry, Schwarz reflection Taylor bounds, and boundary Lipschitz barrier

Provides the geometric and harmonic analysis building blocks for boundary `C^{1,α}` regularity of
Dirichlet Poisson solutions on bounded `C^{2,α}` domains:
1. Householder linear isometries mapping `e₀` to any unit normal vector `ν`.
2. Soft-thresholding `clampZero` and ray-frontier intersection lemmas.
3. Uniform boundary Lipschitz decay via a singularity-free exponential exterior-sphere barrier.
4. Half-ball closure, interior, exterior-sphere condition, and Schwarz-reflection linear-plus-
   quadratic Taylor estimates for harmonic functions vanishing on the flat boundary.

## Main declarations

* `TauCeti.PDE.householderFrame`: Householder linear isometry mapping `e₀` to `ν`.
* `TauCeti.PDE.clampZero`: continuous soft-thresholding vanishing on `[-E, E]`.
* `TauCeti.PDE.exists_ray_frontier_hit`: line segment from `closure U` to outside `U` hits `∂U`.
* `TauCeti.PDE.laplacian_zero_frontier_boundary_lipschitz`: uniform boundary Lipschitz decay.
* `TauCeti.PDE.halfBall_geometry`: closure, interior, and exterior sphere property of a half-ball.
* `TauCeti.PDE.halfBall_harmonic_quadratic_taylor`: Schwarz reflection quadratic Taylor estimate.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Metric Set Filter Topology Real RealInnerProductSpace InnerProductSpace Laplacian
open scoped NNReal

/-- Householder linear isometry mapping `e₀ = EuclideanSpace.single 0 1` to any unit vector
`ν`. -/
def householderFrame {m : ℕ} (ν : EuclideanSpace ℝ (Fin (m + 1))) (_hν : ‖ν‖ = 1) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  if h : ν = e₀ then
    LinearIsometryEquiv.refl ℝ _
  else
    let w : EuclideanSpace ℝ (Fin (m + 1)) := e₀ - ν
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hw2_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun x ↦ x - (2 * ⟪x, w⟫ / ‖w‖ ^ 2) • w
    { toFun := f
      invFun := f
      map_add' := fun x y ↦ by
        simp only [f, inner_add_left, mul_add, add_div, add_smul]
        abel
      map_smul' := fun c x ↦ by
        simp only [f, inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_sub, smul_smul]
        congr 1
        congr 1
        ring
      left_inv := fun x ↦ by
        have hww : ⟪w, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
        have hin : ⟪f x, w⟫ = -⟪x, w⟫ := by
          simp only [f, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hww]
          field_simp [hw2_pos.ne']
          ring
        simp only [f, hin]
        have hcoef : 2 * -⟪x, w⟫ / ‖w‖ ^ 2 = -(2 * ⟪x, w⟫ / ‖w‖ ^ 2) := by ring
        rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
      right_inv := fun x ↦ by
        have hww : ⟪w, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
        have hin : ⟪f x, w⟫ = -⟪x, w⟫ := by
          simp only [f, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hww]
          field_simp [hw2_pos.ne']
          ring
        simp only [f, hin]
        have hcoef : 2 * -⟪x, w⟫ / ‖w‖ ^ 2 = -(2 * ⟪x, w⟫ / ‖w‖ ^ 2) := by ring
        rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
      norm_map' := fun x ↦ by
        change ‖f x‖ = ‖x‖
        have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
          simp only [f, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs]
          field_simp [hw2_pos.ne']
          ring
        nlinarith [norm_nonneg (f x), norm_nonneg x] }

/-- `householderFrame ν hν` maps the zeroth standard basis vector to `ν`. -/
@[simp]
theorem householderFrame_single_zero {m : ℕ} (ν : EuclideanSpace ℝ (Fin (m + 1)))
    (hν : ‖ν‖ = 1) :
    householderFrame ν hν (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = ν := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  unfold householderFrame
  dsimp only
  split_ifs with h
  · exact h.symm
  · dsimp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hw_ne : e₀ - ν ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hw2_pos : 0 < ‖e₀ - ν‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hw2 : ‖e₀ - ν‖ ^ 2 = 2 - 2 * ⟪e₀, ν⟫ := by
      rw [norm_sub_sq_real, he₀, hν]
      ring
    have hin : ⟪e₀, e₀ - ν⟫ = 1 - ⟪e₀, ν⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, he₀, one_pow]
    have hcoef : 2 * ⟪e₀, e₀ - ν⟫ / ‖e₀ - ν‖ ^ 2 = 1 := by
      rw [hin, hw2, show 2 - 2 * ⟪e₀, ν⟫ = 2 * (1 - ⟪e₀, ν⟫) by ring]
      exact div_self (by linarith)
    rw [hcoef, one_smul, sub_sub_cancel]

/-- Inner product of `householderFrame ν hν y` with `ν` equals the zeroth coordinate `y 0`. -/
theorem inner_householderFrame_single_zero {m : ℕ} (ν : EuclideanSpace ℝ (Fin (m + 1)))
    (hν : ‖ν‖ = 1) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪householderFrame ν hν y, ν⟫ = y 0 := by
  have h := LinearIsometryEquiv.inner_map_map (householderFrame ν hν) y
    (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))
  rw [householderFrame_single_zero] at h
  rw [h]
  simp [EuclideanSpace.inner_single_right]

/-- Soft-thresholding function vanishing on `[-E, E]` and differing from identity by at most `E`. -/
def clampZero (E t : ℝ) : ℝ := max (t - E) 0 + min (t + E) 0

/-- Soft-thresholding at threshold `0` is the identity. -/
@[simp]
theorem clampZero_zero_left (t : ℝ) : clampZero 0 t = t := by
  simp only [clampZero, sub_zero, add_zero]
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, min_eq_left h, zero_add]
  · rw [max_eq_left h, min_eq_right h, add_zero]

/-- Soft-thresholding `clampZero E` is continuous. -/
theorem continuous_clampZero (E : ℝ) : Continuous (clampZero E) :=
  ((continuous_id.sub continuous_const).max continuous_const).add
    ((continuous_id.add continuous_const).min continuous_const)

/-- Soft-thresholding vanishes whenever `|t| ≤ E`. -/
theorem clampZero_eq_zero_of_abs_le {E t : ℝ} (ht : |t| ≤ E) : clampZero E t = 0 := by
  have ⟨h1, h2⟩ := abs_le.mp ht
  simp only [clampZero, max_eq_right (by linarith : t - E ≤ 0),
    min_eq_right (by linarith : 0 ≤ t + E), add_zero]

/-- Soft-thresholding differs from the identity by at most `E`. -/
theorem abs_clampZero_sub_le {E : ℝ} (hE : 0 ≤ E) (t : ℝ) : |clampZero E t - t| ≤ E := by
  rw [abs_le]
  rcases le_total t (-E) with h1 | h1
  · simp only [clampZero, max_eq_right (by linarith : t - E ≤ 0),
      min_eq_left (by linarith : t + E ≤ 0), zero_add]
    constructor <;> linarith
  · rcases le_total t E with h2 | h2
    · rw [clampZero_eq_zero_of_abs_le (abs_le.mpr ⟨h1, h2⟩)]
      constructor <;> linarith
    · simp only [clampZero, max_eq_left (by linarith : 0 ≤ t - E),
        min_eq_right (by linarith : 0 ≤ t + E), add_zero]
      constructor <;> linarith

/-- Soft-thresholding does not increase absolute value. -/
theorem abs_clampZero_le {E : ℝ} (hE : 0 ≤ E) (t : ℝ) : |clampZero E t| ≤ |t| := by
  rcases le_total t (-E) with h1 | h1
  · simp only [clampZero, max_eq_right (by linarith : t - E ≤ 0),
      min_eq_left (by linarith : t + E ≤ 0), zero_add]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total t E with h2 | h2
    · rw [clampZero_eq_zero_of_abs_le (abs_le.mpr ⟨h1, h2⟩), abs_zero]
      exact abs_nonneg t
    · simp only [clampZero, max_eq_left (by linarith : 0 ≤ t - E),
        min_eq_right (by linarith : 0 ≤ t + E), add_zero]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- Any line segment starting in `closure U` and ending outside open `U` hits `frontier U`. -/
theorem exists_ray_frontier_hit {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU : IsOpen U) {x v : EuclideanSpace ℝ (Fin (m + 1))} {T : ℝ} (hT : 0 ≤ T)
    (hx : x ∈ closure U) (hout : x + T • v ∉ U) :
    ∃ t ∈ Icc 0 T, x + t • v ∈ frontier U := by
  by_cases hxU : x ∈ U
  · let S : Set ℝ := {t ∈ Icc 0 T | x + t • v ∉ U}
    have hT_mem : T ∈ S := ⟨⟨hT, le_rfl⟩, hout⟩
    have hS_ne : S.Nonempty := ⟨T, hT_mem⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    have hS_closed : IsClosed S := by
      have hcont : Continuous fun t : ℝ ↦ x + t • v :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact isClosed_Icc.inter (hU.isClosed_compl.preimage hcont)
    set t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_pos : 0 < t₀ := by
      rcases lt_or_eq_of_le ht₀_mem.1.1 with hlt | heq
      · exact hlt
      · exfalso
        have h0 : x + (0 : ℝ) • v ∉ U := by rw [heq]; exact ht₀_mem.2
        rw [zero_smul, add_zero] at h0
        exact h0 hxU
    refine ⟨t₀, ht₀_mem.1, ?_, by rw [hU.interior_eq]; exact ht₀_mem.2⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (t₀ / 2) (ε / (‖v‖ + 1))
    have hδ_pos : 0 < δ := lt_min (half_pos ht₀_pos) (div_pos hε (by positivity))
    have hlt : t₀ - δ < t₀ := by linarith
    have hmem_Icc : t₀ - δ ∈ Icc 0 T :=
      ⟨by linarith [min_le_left (t₀ / 2) (ε / (‖v‖ + 1))],
        by linarith [ht₀_mem.1.2]⟩
    have hnotS : t₀ - δ ∉ S := fun h ↦ not_lt.mpr (csInf_le hS_bdd h) hlt
    have hinU : x + (t₀ - δ) • v ∈ U := by
      by_contra hnot
      exact hnotS ⟨hmem_Icc, hnot⟩
    refine ⟨x + (t₀ - δ) • v, hinU, ?_⟩
    rw [dist_eq_norm,
      show x + t₀ • v - (x + (t₀ - δ) • v) = δ • v by rw [sub_smul]; abel,
      norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hδ_le : δ ≤ ε / (‖v‖ + 1) := min_le_right _ _
    have h1 : δ * ‖v‖ ≤ (ε / (‖v‖ + 1)) * ‖v‖ :=
      mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _)
    have h2 : (ε / (‖v‖ + 1)) * ‖v‖ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    exact h1.trans_lt h2
  · exact ⟨0, ⟨le_rfl, hT⟩, by simpa only [zero_smul, add_zero] using ⟨hx, by
      rwa [hU.interior_eq]⟩⟩

/-! ### Step 4a: Uniform boundary Lipschitz bound via exponential exterior-sphere barrier -/

/-- Uniform boundary Lipschitz decay `|u x| ≤ L₀ ‖x - z‖` for classical solutions of
`Δ u = f` vanishing on `frontier Ω` of a bounded `C^{2,α}` domain. -/
theorem laplacian_zero_frontier_boundary_lipschitz {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mf : ℝ} (hMf : 0 ≤ Mf)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_bdry : ∀ z ∈ frontier Ω, u z = 0)
    (hΔu : ∀ x ∈ Ω, |Δ u x| ≤ Mf) :
    ∃ L₀ : ℝ, 0 ≤ L₀ ∧ (∀ x ∈ closure Ω, |u x| ≤ L₀) ∧
      ∀ z ∈ frontier Ω, ∀ x ∈ closure Ω, |u x| ≤ L₀ * ‖x - z‖ := by
  obtain ⟨r₀, K, hr₀, -, hext⟩ := exists_uniform_exterior_sphere_and_quadratic_trap hΩ
  set D : ℝ := Metric.diam (closure Ω) + r₀ + 1
  have hD : 0 < D := by positivity [Metric.diam_nonneg (s := closure Ω)]
  set c_k : ℝ := (m + 1 : ℝ) / r₀ ^ 2
  have hc_k : 0 < c_k := by positivity
  set η : ℝ := 2 * (m + 1 : ℝ) * c_k * Real.exp (-(c_k * D ^ 2))
  have hη : 0 < η := by positivity
  set M_b : ℝ := Mf / η
  have hM_b : 0 ≤ M_b := div_nonneg hMf hη.le
  set L₀ : ℝ := max M_b (M_b * c_k * (D + r₀))
  have hL₀ : 0 ≤ L₀ := le_trans hM_b (le_max_left _ _)
  have hfront_cl : frontier (closure Ω) = frontier Ω := by
    rw [frontier, closure_closure, hΩ.interior_closure_eq, frontier, hΩ.isOpen.interior_eq]
  -- At any `z ∈ frontier Ω`, build the singularity-free barrier
  -- `B(x) = M_b * (1 - exp((-c_k) * (‖x - y₀‖² - r₀²)))`.
  have hbar : ∀ z ∈ frontier Ω, ∀ x ∈ closure Ω,
      |u x| ≤ M_b ∧ |u x| ≤ M_b * c_k * (D + r₀) * ‖x - z‖ := fun z hz ↦ by
    obtain ⟨ν, hν, hball, -, -, -⟩ := hext z hz
    set y₀ : EuclideanSpace ℝ (Fin (m + 1)) := z - r₀ • ν
    let ρ : ℝ → ℝ := fun t ↦ 1 - Real.exp ((-c_k) * (t - r₀ ^ 2))
    have hρ_cd : ContDiff ℝ 2 ρ :=
      contDiff_const.sub (Real.contDiff_exp.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    have hlin_deriv := fun t : ℝ ↦
      ((hasDerivAt_id t).sub_const (r₀ ^ 2)).const_mul (-c_k)
    have hρ_d1 : ∀ t, deriv ρ t = c_k * Real.exp ((-c_k) * (t - r₀ ^ 2)) := fun t ↦ by
      have h2 := (hasDerivAt_const t (1 : ℝ)).sub (hlin_deriv t).exp
      change deriv ((fun _ ↦ 1) - fun x ↦ Real.exp ((-c_k) * (id x - r₀ ^ 2))) t = _
      rw [h2.deriv]
      simp only [id_eq]
      ring
    have hρ_d2 : ∀ t,
        deriv (deriv ρ) t = -c_k ^ 2 * Real.exp ((-c_k) * (t - r₀ ^ 2)) := fun t ↦ by
      have heq : deriv ρ = fun s ↦ c_k * Real.exp ((-c_k) * (s - r₀ ^ 2)) := funext hρ_d1
      rw [heq]
      have h2 := (hlin_deriv t).exp.const_mul c_k
      change deriv (fun y ↦ c_k * Real.exp ((-c_k) * (id y - r₀ ^ 2))) t = _
      rw [h2.deriv]
      simp only [id_eq]
      ring
    let b : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ ρ (‖x - y₀‖ ^ 2)
    let B : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ M_b * b x
    have hb_cd : ContDiff ℝ 2 b :=
      hρ_cd.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
    have hB_cd : ContDiff ℝ 2 B := contDiff_const.mul hb_cd
    have hdist_zy₀ : ‖z - y₀‖ = r₀ := by
      rw [show z - y₀ = r₀ • ν by simp only [y₀]; abel, norm_smul,
        Real.norm_of_nonneg hr₀.le, hν, mul_one]
    have hnorm_bounds : ∀ x ∈ closure Ω, r₀ ≤ ‖x - y₀‖ ∧ ‖x - y₀‖ ≤ D := by
      intro x hx
      constructor
      · rcases eq_or_ne x z with rfl | hne
        · exact hdist_zy₀.ge
        · rw [← dist_eq_norm]
          exact (hball x hx hne).le
      · have h1 : dist x z ≤ Metric.diam (closure Ω) :=
          Metric.dist_le_diam_of_mem hΩ.isCompact_closure.isBounded hx (frontier_subset_closure hz)
        calc ‖x - y₀‖ = ‖(x - z) + (z - y₀)‖ := by congr 1; abel
          _ ≤ ‖x - z‖ + ‖z - y₀‖ := norm_add_le _ _
          _ = dist x z + r₀ := by rw [dist_eq_norm, hdist_zy₀]
          _ ≤ D := by simp only [D]; linarith
    have hΔB : ∀ x ∈ interior (closure Ω), Δ B x ≤ -Mf := fun x hx ↦ by
      have hxcl : x ∈ closure Ω := interior_subset hx
      obtain ⟨hge, hle⟩ := hnorm_bounds x hxcl
      have hb_eq : b = fun w ↦ (fun y ↦ ρ (‖y‖ ^ 2)) (w + (-y₀)) := by
        ext w; simp only [b, sub_eq_add_neg]
      have hΔb : Δ b x = 4 * ‖x - y₀‖ ^ 2 * deriv (deriv ρ) (‖x - y₀‖ ^ 2) +
          2 * (m + 1 : ℝ) * deriv ρ (‖x - y₀‖ ^ 2) := by
        rw [hb_eq, congrFun (laplacian_comp_add_right (fun y ↦ ρ (‖y‖ ^ 2)) (-y₀)) x,
          hρ_cd.laplacian_comp_norm_sq, finrank_euclideanSpace_fin]
        simp [sub_eq_add_neg]
      rw [hρ_d1, hρ_d2] at hΔb
      have hfac : Δ b x = c_k * Real.exp ((-c_k) * (‖x - y₀‖ ^ 2 - r₀ ^ 2)) *
          (2 * (m + 1 : ℝ) - 4 * c_k * ‖x - y₀‖ ^ 2) := by rw [hΔb]; ring
      have h4ck : 4 * (m + 1 : ℝ) ≤ 4 * c_k * ‖x - y₀‖ ^ 2 := by
        have hsq : r₀ ^ 2 ≤ ‖x - y₀‖ ^ 2 := by nlinarith
        have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * c_k)
        have h2 : 4 * c_k * r₀ ^ 2 = 4 * (m + 1 : ℝ) := by
          simp only [c_k]; field_simp [hr₀.ne']
        linarith
      have hneg : 2 * (m + 1 : ℝ) - 4 * c_k * ‖x - y₀‖ ^ 2 ≤ -(2 * (m + 1 : ℝ)) := by
        linarith
      have hexp :
          Real.exp (-(c_k * D ^ 2)) ≤ Real.exp ((-c_k) * (‖x - y₀‖ ^ 2 - r₀ ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hsq : ‖x - y₀‖ ^ 2 - r₀ ^ 2 ≤ D ^ 2 := by nlinarith [sq_nonneg r₀]
        nlinarith
      have hΔb_le : Δ b x ≤ -η := by
        rw [hfac]
        have h1 : c_k * Real.exp ((-c_k) * (‖x - y₀‖ ^ 2 - r₀ ^ 2)) *
            (2 * (m + 1 : ℝ) - 4 * c_k * ‖x - y₀‖ ^ 2) ≤
            c_k * Real.exp ((-c_k) * (‖x - y₀‖ ^ 2 - r₀ ^ 2)) * (-(2 * (m + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hneg (by positivity)
        have h2 :
            c_k * Real.exp ((-c_k) * (‖x - y₀‖ ^ 2 - r₀ ^ 2)) * (-(2 * (m + 1 : ℝ))) ≤
            c_k * Real.exp (-(c_k * D ^ 2)) * (-(2 * (m + 1 : ℝ))) := by
          have hpos : 0 ≤ c_k * (2 * (m + 1 : ℝ)) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hexp hpos
          linarith
        have h3 : c_k * Real.exp (-(c_k * D ^ 2)) * (-(2 * (m + 1 : ℝ))) = -η := by
          simp only [η]; ring
        linarith
      have hB_smul : B = M_b • b := by ext w; simp [B, Pi.smul_apply]
      rw [hB_smul, laplacian_smul M_b hb_cd.contDiffAt, smul_eq_mul]
      calc M_b * Δ b x ≤ M_b * (-η) := mul_le_mul_of_nonneg_left hΔb_le hM_b
        _ = -Mf := by simp only [M_b]; field_simp [hη.ne']
    have hB_nonneg : ∀ x ∈ closure Ω, 0 ≤ B x := fun x hx ↦ by
      have hge := (hnorm_bounds x hx).1
      have hsq : 0 ≤ ‖x - y₀‖ ^ 2 - r₀ ^ 2 := by nlinarith
      have harg : (-c_k) * (‖x - y₀‖ ^ 2 - r₀ ^ 2) ≤ 0 := by
        rw [neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hc_k.le hsq)
      have hb0 : 0 ≤ b x := by
        simp only [b, ρ]
        linarith [Real.exp_le_one_iff.mpr harg]
      exact mul_nonneg hM_b hb0
    have hu_le_B : ∀ ⦃x⦄, x ∈ closure Ω → u x ≤ B x :=
      le_of_laplacian_le_of_le_frontier hΩ.isCompact_closure hu_cont hB_cd.continuous.continuousOn
        (fun x hx ↦ hu_cd.contDiffAt
          (hΩ.isOpen.mem_nhds (by rwa [hΩ.interior_closure_eq] at hx)))
        (fun x _ ↦ hB_cd.contDiffAt)
        (fun x hx ↦ (hΔB x hx).trans
          (abs_le.mp (hΔu x (by rwa [hΩ.interior_closure_eq] at hx))).1)
        (fun x hx ↦ by
          have hxf : x ∈ frontier Ω := by rwa [hfront_cl] at hx
          rw [hu_bdry x hxf]
          exact hB_nonneg x (frontier_subset_closure hxf))
    have hnegu_le_B : ∀ ⦃x⦄, x ∈ closure Ω → (-u) x ≤ B x :=
      le_of_laplacian_le_of_le_frontier hΩ.isCompact_closure hu_cont.neg
        hB_cd.continuous.continuousOn
        (fun x hx ↦ (hu_cd.contDiffAt
          (hΩ.isOpen.mem_nhds (by rwa [hΩ.interior_closure_eq] at hx))).neg)
        (fun x _ ↦ hB_cd.contDiffAt)
        (fun x hx ↦ by
          rw [congrFun laplacian_neg x, Pi.neg_apply]
          exact (hΔB x hx).trans (by
            linarith [(abs_le.mp (hΔu x (by rwa [hΩ.interior_closure_eq] at hx))).2]))
        (fun x hx ↦ by
          have hxf : x ∈ frontier Ω := by rwa [hfront_cl] at hx
          rw [Pi.neg_apply, hu_bdry x hxf, neg_zero]
          exact hB_nonneg x (frontier_subset_closure hxf))
    intro x hx
    have hneg_le : -u x ≤ B x := by simpa [Pi.neg_apply] using hnegu_le_B hx
    have habs : |u x| ≤ B x := abs_le.mpr ⟨by linarith, hu_le_B hx⟩
    have hb_le1 : b x ≤ 1 := by
      simp only [b, ρ]
      linarith [Real.exp_pos ((-c_k) * (‖x - y₀‖ ^ 2 - r₀ ^ 2))]
    have hb_lin : b x ≤ c_k * (D + r₀) * ‖x - z‖ := by
      have hexp1 : 1 - c_k * (‖x - y₀‖ ^ 2 - r₀ ^ 2) ≤
          Real.exp ((-c_k) * (‖x - y₀‖ ^ 2 - r₀ ^ 2)) := by
        have h1 := Real.add_one_le_exp ((-c_k) * (‖x - y₀‖ ^ 2 - r₀ ^ 2))
        linarith
      have hb_sq : b x ≤ c_k * (‖x - y₀‖ ^ 2 - r₀ ^ 2) := by simp only [b, ρ]; linarith
      have hdiff_le : ‖x - y₀‖ - r₀ ≤ ‖x - z‖ := by
        rw [← hdist_zy₀]
        have htri := norm_sub_norm_le (x - y₀) (z - y₀)
        simpa only [sub_sub_sub_cancel_right] using htri
      have hsum_le : ‖x - y₀‖ + r₀ ≤ D + r₀ := by linarith [(hnorm_bounds x hx).2]
      have hsq_le : ‖x - y₀‖ ^ 2 - r₀ ^ 2 ≤ (D + r₀) * ‖x - z‖ := by
        have hge := (hnorm_bounds x hx).1
        have hfact :
            ‖x - y₀‖ ^ 2 - r₀ ^ 2 = (‖x - y₀‖ + r₀) * (‖x - y₀‖ - r₀) := by ring
        rw [hfact]
        exact mul_le_mul hsum_le hdiff_le (by linarith) (by positivity)
      calc b x ≤ c_k * (‖x - y₀‖ ^ 2 - r₀ ^ 2) := hb_sq
        _ ≤ c_k * ((D + r₀) * ‖x - z‖) := mul_le_mul_of_nonneg_left hsq_le hc_k.le
        _ = c_k * (D + r₀) * ‖x - z‖ := by ring
    exact ⟨habs.trans (mul_le_of_le_one_right hM_b hb_le1),
      habs.trans (by
        calc M_b * b x ≤ M_b * (c_k * (D + r₀) * ‖x - z‖) :=
              mul_le_mul_of_nonneg_left hb_lin hM_b
          _ = M_b * c_k * (D + r₀) * ‖x - z‖ := by ring)⟩
  -- Deduce global sup bound (since `frontier Ω` is nonempty whenever `closure Ω` is nonempty).
  refine ⟨L₀, hL₀, fun x hx ↦ ?_, fun z hz x hx ↦
    (hbar z hz x hx).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  obtain ⟨R, hR_sub⟩ := hΩ.isBounded.subset_ball x
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have hout : x + R' • e₀ ∉ Ω := fun hmem ↦ by
    have hlt : dist (x + R' • e₀) x < R := mem_ball.mp (hR_sub hmem)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR'_pos.le,
      show ‖e₀‖ = 1 by simp [e₀], mul_one] at hlt
    linarith [le_max_left R 1]
  obtain ⟨t, -, ht_fr⟩ := exists_ray_frontier_hit hΩ.isOpen hR'_pos.le hx hout
  exact (hbar _ ht_fr x hx).1.trans (le_max_left _ _)

/-! ### Half-ball geometry, Schwarz reflection, and harmonic quadratic Taylor bound -/

/-- Closure, interior of closure, and exterior-sphere condition for the open half-ball
`D = ball 0 R ∩ HalfSpace m`. -/
theorem halfBall_geometry {m : ℕ} {R : ℝ} (hR : 0 < R) :
    let D : Set (EuclideanSpace ℝ (Fin (m + 1))) := ball 0 R ∩ HalfSpace m
    closure D = closedBall 0 R ∩ {y | 0 ≤ y 0} ∧
    interior (closure D) = D ∧
    ∀ ξ ∈ frontier D,
      ∃ y ≠ ξ, ∀ x ∈ closure D, x ≠ ξ → dist ξ y < dist x y := by
  intro D
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_zero : e₀ 0 = 1 := by simp [e₀]
  have hcont0 : Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hcl : closure D = closedBall 0 R ∩ {y | 0 ≤ y 0} := by
    apply Subset.antisymm
    · refine closure_minimal
        (fun y hy ↦ ⟨ball_subset_closedBall hy.1, (mem_sdHalf.mp hy.2).le⟩)
        (isClosed_closedBall.inter (isClosed_le continuous_const hcont0))
    · intro y ⟨hy_cb, hy0⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := min (1 / 2) (ε / (2 * (‖(R / 2) • e₀ - y‖ + 1)))
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let yt : EuclideanSpace ℝ (Fin (m + 1)) := (1 - t) • y + (t * (R / 2)) • e₀
      refine ⟨yt, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff]
        have hyn : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy_cb
        calc ‖yt‖ ≤ ‖(1 - t) • y‖ + ‖(t * (R / 2)) • e₀‖ := norm_add_le _ _
          _ = (1 - t) * ‖y‖ + t * (R / 2) := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
          _ ≤ (1 - t) * R + t * (R / 2) := by nlinarith
          _ < R := by nlinarith
      · refine mem_sdHalf.mpr ?_
        simp only [yt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀_zero, mul_one]
        have : 0 ≤ (1 - t) * y 0 := mul_nonneg (by linarith) hy0
        nlinarith
      · rw [dist_eq_norm, show y - yt = t • (y - (R / 2) • e₀) by
            simp only [yt]; rw [sub_smul, one_smul, smul_sub, smul_smul]; abel,
          norm_smul, Real.norm_of_nonneg ht_pos.le, norm_sub_rev]
        have ht_le : t ≤ ε / (2 * (‖(R / 2) • e₀ - y‖ + 1)) := min_le_right _ _
        have h1 := mul_le_mul_of_nonneg_right ht_le (norm_nonneg ((R / 2) • e₀ - y))
        have h2 :
            ε / (2 * (‖(R / 2) • e₀ - y‖ + 1)) * ‖(R / 2) • e₀ - y‖ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg ((R / 2) • e₀ - y)]
        exact h1.trans_lt h2
  have hint : interior (closure D) = D := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      have hsub : ball y δ ⊆ closedBall 0 R ∩ {w | 0 ≤ w 0} :=
        hball.trans (interior_subset.trans hcl.subset)
      have hy_pos : 0 < y 0 := by
        have hmem : y - (δ / 2) • e₀ ∈ ball y δ := by
          rw [mem_ball, dist_eq_norm, show y - (δ / 2) • e₀ - y = -((δ / 2) • e₀) by abel,
            norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
          linarith
        have h0 : 0 ≤ (y - (δ / 2) • e₀) 0 := (hsub hmem).2
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀_zero, mul_one] at h0
        linarith
      have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R := by
        rw [mem_ball_zero_iff]
        rcases eq_or_ne y 0 with rfl | hne
        · simpa using hR
        · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hne
          have hmul : δ / (2 * ‖y‖) * ‖y‖ = δ / 2 := by field_simp [hyn.ne']
          let w := y + (δ / (2 * ‖y‖)) • y
          have hw_mem : w ∈ ball y δ := by
            rw [mem_ball, dist_eq_norm, show w - y = (δ / (2 * ‖y‖)) • y by simp [w],
              norm_smul, Real.norm_of_nonneg (by positivity), hmul]
            linarith
          have hw_cb : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp (hsub hw_mem).1
          have hw_eq : w = (1 + δ / (2 * ‖y‖)) • y := by simp only [w, add_smul, one_smul]
          rw [hw_eq, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
            hmul] at hw_cb
          linarith
      exact ⟨hy_ball, mem_sdHalf.mpr hy_pos⟩
    · exact interior_maximal subset_closure (isOpen_ball.inter (isOpen_sdHalf m))
  refine ⟨hcl, hint, fun ξ hξ ↦ ?_⟩
  have hξ_cl : ξ ∈ closedBall 0 R ∩ {y | 0 ≤ y 0} := hcl ▸ hξ.1
  have hξ_notD : ξ ∉ D := by
    have hD_open : IsOpen D := isOpen_ball.inter (isOpen_sdHalf m)
    rw [← hD_open.interior_eq]
    exact hξ.2
  have hξ_norm_le : ‖ξ‖ ≤ R := mem_closedBall_zero_iff.mp hξ_cl.1
  have hξ_zero_ge : 0 ≤ ξ 0 := hξ_cl.2
  by_cases hnorm : ‖ξ‖ = R
  · refine ⟨(2 : ℝ) • ξ, ?_, fun x hx hne ↦ ?_⟩
    · intro h
      have h0 : ξ = 0 := by
        have : (2 : ℝ) • ξ - ξ = 0 := sub_eq_zero.mpr h
        simpa [two_smul] using this
      rw [h0, norm_zero] at hnorm
      linarith
    · have hx_cl : x ∈ closedBall 0 R ∩ {y | 0 ≤ y 0} := hcl ▸ hx
      have hxn : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx_cl.1
      have hdξ : dist ξ ((2 : ℝ) • ξ) = R := by
        rw [dist_eq_norm, show ξ - (2 : ℝ) • ξ = -ξ by rw [two_smul]; abel, norm_neg, hnorm]
      have hsq : ‖x - (2 : ℝ) • ξ‖ ^ 2 - R ^ 2 =
          2 * ‖x - ξ‖ ^ 2 + (R ^ 2 - ‖x‖ ^ 2) := by
        rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hnorm]
        ring
      have hpos : 0 < ‖x - ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have hxn_sq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
      have hgt : R ^ 2 < ‖x - (2 : ℝ) • ξ‖ ^ 2 := by linarith
      rw [hdξ, dist_eq_norm]
      nlinarith [norm_nonneg (x - (2 : ℝ) • ξ)]
  · have hξ0 : ξ 0 = 0 := by
      have hlt : ‖ξ‖ < R := lt_of_le_of_ne hξ_norm_le hnorm
      by_contra hne0
      exact hξ_notD ⟨mem_ball_zero_iff.mpr hlt,
        mem_sdHalf.mpr (lt_of_le_of_ne hξ_zero_ge (Ne.symm hne0))⟩
    refine ⟨ξ - R • e₀, ?_, fun x hx hne ↦ ?_⟩
    · intro h
      have h0 : R • e₀ = 0 := by
        have := sub_eq_zero.mpr h.symm
        simpa using this
      have := congrArg norm h0
      rw [norm_smul, Real.norm_of_nonneg hR.le, he₀_norm, mul_one, norm_zero] at this
      linarith
    · have hx_cl : x ∈ closedBall 0 R ∩ {y | 0 ≤ y 0} := hcl ▸ hx
      have hdξ : dist ξ (ξ - R • e₀) = R := by
        rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hR.le, he₀_norm, mul_one]
      have hsq : ‖x - (ξ - R • e₀)‖ ^ 2 = ‖x - ξ‖ ^ 2 + 2 * R * x 0 + R ^ 2 := by
        rw [show x - (ξ - R • e₀) = (x - ξ) + R • e₀ by abel, norm_add_sq_real,
          inner_smul_right, norm_smul, Real.norm_of_nonneg hR.le, he₀_norm, mul_one]
        have hin : ⟪x - ξ, e₀⟫ = x 0 := by
          simp [e₀, EuclideanSpace.inner_single_right, hξ0]
        rw [hin]
        ring
      have hpos : 0 < ‖x - ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have hx0 : 0 ≤ x 0 := hx_cl.2
      have h2Rx : 0 ≤ 2 * R * x 0 := by positivity
      have hgt : R ^ 2 < ‖x - (ξ - R • e₀)‖ ^ 2 := by linarith
      rw [hdξ, dist_eq_norm]
      nlinarith [norm_nonneg (x - (ξ - R • e₀))]

/-- **Half-ball harmonic linear-plus-quadratic estimate via Schwarz odd reflection.** -/
theorem halfBall_harmonic_quadratic_taylor {m : ℕ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh_harm : HarmonicOnNhd h (ball 0 R ∩ HalfSpace m))
    (hh_cont : ContinuousOn h (closedBall 0 R ∩ {y | 0 ≤ y 0}))
    (hh_zero : ∀ y ∈ closedBall 0 R, y 0 = 0 → h y = 0)
    (hh_bdd : ∀ y ∈ closedBall 0 R ∩ {y | 0 ≤ y 0}, |h y| ≤ M) :
    ∃ β : ℝ,
      |β| ≤ 2 * (2 ^ (m + 1) * (m + 1 : ℝ)) * M / R ∧
      ∀ y ∈ ball 0 (R / 4) ∩ {w | 0 ≤ w 0},
        |h y - β * y 0| ≤
          32 * (m + 1 : ℝ) * (2 ^ (m + 1) * (m + 1 : ℝ)) ^ 2 * M / R ^ 2 * ‖y‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let D : Set E := ball 0 R ∩ HalfSpace m
  obtain ⟨hD_cl, hD_int, -⟩ := halfBall_geometry (m := m) hR
  have hcont0 : Continuous fun y : E ↦ y 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0
  -- Odd extension `H` on `closedBall 0 R`.
  let H : E → ℝ := fun y ↦ if 0 ≤ y 0 then h y else -h (reflectZero m y)
  have hH_odd : ∀ y ∈ closedBall (0 : E) R, H (reflectZero m y) = -H y := fun y hy ↦ by
    have hny : reflectZero m y ∈ closedBall (0 : E) R := by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.mp hy
    rcases lt_trichotomy (y 0) 0 with hlt | heq | hgt
    · simp only [H, reflectZero_apply_zero, not_le.mpr hlt, ↓reduceIte,
        show (0 : ℝ) ≤ -y 0 by linarith, neg_neg]
    · simp only [H, heq, neg_zero, le_rfl, ↓reduceIte,
        reflectZero_eq_self_of_zero heq, hh_zero y hy heq, neg_zero]
    · simp only [H, reflectZero_apply_zero, hgt.le, ↓reduceIte,
        not_le.mpr (show -y 0 < 0 by linarith), reflectZero_involutive]
  have hH_cont : ContinuousOn H (closedBall (0 : E) R) := by
    let A : Set E := closedBall 0 R ∩ {y | 0 ≤ y 0}
    let B : Set E := closedBall 0 R ∩ {y | y 0 ≤ 0}
    have hA_cl : IsClosed A :=
      isClosed_closedBall.inter (isClosed_le continuous_const hcont0)
    have hB_cl : IsClosed B :=
      isClosed_closedBall.inter (isClosed_le hcont0 continuous_const)
    have hAB : closedBall (0 : E) R = A ∪ B := by
      ext y
      simp only [A, B, mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun hy ↦ (le_total 0 (y 0)).elim
          (fun h ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr ⟨hy, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hH_A : ContinuousOn H A := hh_cont.congr fun y hy ↦ by
      have hy0 : 0 ≤ y 0 := hy.2
      simp only [H, hy0, ↓reduceIte]
    have hH_B : ContinuousOn H B := by
      have hmap : MapsTo (reflectZero m) B A := fun y hy ↦
        ⟨by rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
            exact mem_closedBall_zero_iff.mp hy.1,
         by have hy0 : y 0 ≤ 0 := hy.2
            change 0 ≤ reflectZero m y 0
            rw [reflectZero_apply_zero]
            linarith⟩
      have hneg : ContinuousOn (fun y ↦ -h (reflectZero m y)) B :=
        (hh_cont.comp (reflectZero m).continuous.continuousOn hmap).neg
      refine hneg.congr fun y hy ↦ ?_
      have hy0 : y 0 ≤ 0 := hy.2
      rcases lt_or_eq_of_le hy0 with hlt | heq
      · simp only [H, not_le.mpr hlt, ↓reduceIte]
      · simp only [H, heq, le_rfl, ↓reduceIte, reflectZero_eq_self_of_zero heq,
          hh_zero y hy.1 heq, neg_zero]
    rw [hAB]
    exact hH_A.union_of_isClosed hH_B hA_cl hB_cl
  -- Solve the Dirichlet problem on `ball 0 R` with boundary data `H` on `sphere 0 R`.
  obtain ⟨Hhat, hHhat_harm, hHhat_cont, hHhat_eq⟩ :=
    exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (hH_cont.mono sphere_subset_closedBall)
  -- Show `Hhat` is odd on `closedBall 0 R`.
  have hHhat_odd : ∀ y ∈ closedBall (0 : E) R, Hhat (reflectZero m y) = -Hhat y := by
    let G : E → ℝ := fun y ↦ -Hhat (reflectZero m y)
    have hG_harm : HarmonicOnNhd G (interior (closedBall (0 : E) R)) := by
      rw [interior_closedBall 0 hR.ne']
      have hcomp : HarmonicOnNhd (Hhat ∘ reflectZero m) (ball (0 : E) R) := by
        have h :=
          (harmonicOnNhd_comp_linearIsometryEquiv_right_iff (reflectZero m)).2 hHhat_harm
        have hpre : reflectZero m ⁻¹' ball (0 : E) R = ball (0 : E) R := by
          ext y
          simp only [mem_preimage, mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
        rwa [hpre] at h
      exact hcomp.neg
    have hG_cont : ContinuousOn G (closedBall (0 : E) R) := by
      refine (hHhat_cont.comp (reflectZero m).continuous.continuousOn fun y hy ↦ ?_).neg
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.mp hy
    have hEq : EqOn G Hhat (closedBall (0 : E) R) :=
      eqOn_of_harmonicOnNhd_of_eqOn_frontier (isCompact_closedBall 0 R) hG_cont hHhat_cont
        hG_harm (by rwa [interior_closedBall 0 hR.ne']) fun y hy ↦ by
          rw [frontier_closedBall 0 hR.ne'] at hy
          have hry : reflectZero m y ∈ sphere (0 : E) R := by
            rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
            exact mem_sphere_zero_iff_norm.mp hy
          simp only [G, hHhat_eq hry, hHhat_eq hy, hH_odd y (sphere_subset_closedBall hy), neg_neg]
    intro y hy
    have h1 := hEq hy
    simp only [G] at h1
    linarith
  have hHhat_zero : ∀ y ∈ closedBall (0 : E) R, y 0 = 0 → Hhat y = 0 := fun y hy hy0 ↦ by
    have h1 := hHhat_odd y hy
    rw [reflectZero_eq_self_of_zero hy0] at h1
    linarith
  -- Show `Hhat = h` on `closure D`.
  have hHhat_eq_h : EqOn Hhat h (closure D) := by
    refine eqOn_of_harmonicOnNhd_of_eqOn_frontier
      ((isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_closure
        (hD_cl ▸ inter_subset_left))
      (hHhat_cont.mono (hD_cl ▸ inter_subset_left)) (hD_cl ▸ hh_cont)
      (hD_int ▸ hHhat_harm.mono inter_subset_left) (hD_int ▸ hh_harm) fun y hy ↦ ?_
    have hy_cl : y ∈ closedBall (0 : E) R ∩ {w | 0 ≤ w 0} := by
      have h1 : y ∈ closure (closure D) := frontier_subset_closure hy
      rwa [closure_closure, hD_cl] at h1
    have hy_ge : 0 ≤ y 0 := hy_cl.2
    have hy_notD : y ∉ D := by
      have h2 : y ∉ interior (closure D) := hy.2
      rwa [hD_int] at h2
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hy_cl.1) with hnorm | hlt
    · have hys : y ∈ sphere (0 : E) R := mem_sphere_zero_iff_norm.mpr hnorm
      rw [hHhat_eq hys]
      simp only [H, hy_ge, ↓reduceIte]
    · have hy0 : y 0 = 0 := by
        by_contra hne0
        exact hy_notD ⟨mem_ball_zero_iff.mpr hlt,
          mem_sdHalf.mpr (lt_of_le_of_ne hy_ge (Ne.symm hne0))⟩
      rw [hHhat_zero y hy_cl.1 hy0, hh_zero y hy_cl.1 hy0]
  -- Global sup bound `|Hhat y| ≤ M` on `closedBall 0 R`.
  have hHhat_bdd : ∀ y ∈ closedBall (0 : E) R, |Hhat y| ≤ M :=
    abs_le_of_harmonicOnNhd_of_abs_le_frontier (isCompact_closedBall 0 R) hHhat_cont
      (by rwa [interior_closedBall 0 hR.ne']) fun y hy ↦ by
        rw [frontier_closedBall 0 hR.ne'] at hy
        rw [hHhat_eq hy]
        by_cases hy0 : 0 ≤ y 0
        · simp only [H, hy0, ↓reduceIte]
          exact hh_bdd y ⟨sphere_subset_closedBall hy, hy0⟩
        · simp only [H, hy0, ↓reduceIte, abs_neg]
          refine hh_bdd (reflectZero m y) ⟨?_, ?_⟩
          · rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
            exact mem_closedBall_zero_iff.mp (sphere_subset_closedBall hy)
          · change 0 ≤ reflectZero m y 0
            rw [reflectZero_apply_zero]
            linarith
  -- Compute `fderiv ℝ Hhat 0` and prove `fderiv ℝ Hhat 0 y = β * y 0`.
  let e : Fin (m + 1) → E := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he_norm : ∀ i : Fin (m + 1), ‖e i‖ = 1 := fun i ↦ by
    simp [e, E, PiLp.norm_single]
  have hsum_basis : ∀ v : E, v = ∑ i : Fin (m + 1), v i • e i := fun v ↦ by
    ext j
    simp [e, E, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  set β : ℝ := fderiv ℝ Hhat 0 (e 0)
  have hHhat_diff_ball : ∀ w ∈ ball (0 : E) R, DifferentiableAt ℝ Hhat w := fun w hw ↦
    ((hHhat_harm w hw).1).differentiableAt two_ne_zero
  have hdf_zero_other : ∀ i : Fin (m + 1), i ≠ 0 → fderiv ℝ Hhat 0 (e i) = 0 := by
    intro i hi
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (e i)
    have h2 : HasFDerivAt Hhat (fderiv ℝ Hhat 0) ((0 : ℝ) • e i) := by
      rw [zero_smul]
      exact (hHhat_diff_ball 0 (mem_ball_self hR)).hasFDerivAt
    have hcomp := h2.comp_hasDerivAt 0 h1
    simp only [one_smul] at hcomp
    have hev : (Hhat ∘ fun y : ℝ ↦ id y • e i) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with t ht
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
      change Hhat (t • e i) = 0
      refine hHhat_zero (t • e i) ?_ ?_
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, he_norm i, mul_one]
        exact ht.le
      · simp [e, E, PiLp.smul_apply, hi.symm]
    have h0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
    exact hcomp.unique h0
  have hdf_zero_apply : ∀ y : E, fderiv ℝ Hhat 0 y = β * y 0 := fun y ↦ by
    conv_lhs => rw [hsum_basis y]
    rw [map_sum, Finset.sum_eq_single (0 : Fin (m + 1))]
    · rw [map_smul, smul_eq_mul, mul_comm]
    · intro i _ hi
      rw [map_smul, hdf_zero_other i hi, smul_zero]
    · intro h; exact absurd (Finset.mem_univ 0) h
  -- First derivative bound at `0` and on `ball 0 (R / 2)`.
  set C₁ : ℝ := 2 ^ (m + 1) * (m + 1 : ℝ)
  have hβ_bound : |β| ≤ 2 * C₁ * M / R := by
    have hsub : ball (0 : E) (2 * (R / 2)) ⊆ ball (0 : E) R := by
      rw [mul_div_cancel₀ _ two_ne_zero]
    have h1 := (hHhat_harm.mono hsub).norm_fderiv_le_of_norm_le
      (x := 0) (ρ := R / 2) (M := M) (fun w hw ↦ by
        rw [Real.norm_eq_abs]
        exact hHhat_bdd w (ball_subset_closedBall (hsub hw)))
      (half_pos hR)
    have h2 : |β| ≤ ‖fderiv ℝ Hhat 0‖ := by
      rw [← Real.norm_eq_abs]
      have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ Hhat 0) (e 0)
      rw [he_norm 0, mul_one] at hle
      exact hle
    refine h2.trans (h1.trans_eq ?_)
    simp only [C₁, E, finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]
    ring
  have hd1_half : ∀ w ∈ ball (0 : E) (R / 2), ‖fderiv ℝ Hhat w‖ ≤ 4 * C₁ * M / R := by
    intro w hw
    have hsub : ball w (2 * (R / 4)) ⊆ ball (0 : E) R := fun z hz ↦ by
      rw [mem_ball_zero_iff]
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff] at hw
      calc ‖z‖ = ‖(z - w) + w‖ := by congr 1; abel
        _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
        _ < 2 * (R / 4) + R / 2 := add_lt_add hz hw
        _ = R := by ring
    have h1 := (hHhat_harm.mono hsub).norm_fderiv_le_of_norm_le
      (fun z hz ↦ by
        rw [Real.norm_eq_abs]
        exact hHhat_bdd z (ball_subset_closedBall (hsub hz)))
      (by positivity)
    refine h1.trans_eq ?_
    simp only [C₁, E, finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]
    ring
  -- Second derivative bound on `ball 0 (R / 4)` for each partial derivative `g_i`.
  have hd2_qtr : ∀ (i : Fin (m + 1)), ∀ z ∈ ball (0 : E) (R / 4),
      ‖fderiv ℝ (fun w ↦ fderiv ℝ Hhat w (e i)) z‖ ≤ 32 * C₁ ^ 2 * M / R ^ 2 := by
    intro i z hz
    let gi : E → ℝ := fun w ↦ fderiv ℝ Hhat w (e i)
    have hgi_harm : HarmonicOnNhd gi (ball (0 : E) R) := hHhat_harm.fderiv_apply (e i)
    have hsub : ball z (2 * (R / 8)) ⊆ ball (0 : E) (R / 2) := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      rw [mem_ball, dist_eq_norm] at hw
      rw [mem_ball_zero_iff] at hz
      calc ‖w‖ = ‖(w - z) + z‖ := by congr 1; abel
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < 2 * (R / 8) + R / 4 := add_lt_add hw hz
        _ = R / 2 := by ring
    have hsubR : ball z (2 * (R / 8)) ⊆ ball (0 : E) R :=
      hsub.trans (ball_subset_ball (by linarith))
    have hgi_bdd : ∀ w ∈ ball z (2 * (R / 8)), ‖gi w‖ ≤ 4 * C₁ * M / R := by
      intro w hw
      calc ‖gi w‖ ≤ ‖fderiv ℝ Hhat w‖ * ‖e i‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 4 * C₁ * M / R * 1 := by
            rw [he_norm i]
            exact mul_le_mul_of_nonneg_right (hd1_half w (hsub hw)) zero_le_one
        _ = 4 * C₁ * M / R := mul_one _
    have h1 := (hgi_harm.mono hsubR).norm_fderiv_le_of_norm_le hgi_bdd (by positivity)
    refine h1.trans_eq ?_
    simp only [C₁, E, finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]
    field_simp [hR.ne']
    ring
  -- Mean value theorem on `r(y) = Hhat y - fderiv ℝ Hhat 0 y` on `ball 0 (R / 4)`.
  refine ⟨β, hβ_bound, fun y ⟨hy_ball, hy0⟩ ↦ ?_⟩
  have hy_clD : y ∈ closure D := by
    rw [hD_cl]
    exact ⟨ball_subset_closedBall (ball_subset_ball (by linarith) hy_ball), hy0⟩
  rw [← hHhat_eq_h hy_clD, ← hdf_zero_apply y]
  let r : E → ℝ := fun z ↦ Hhat z - fderiv ℝ Hhat 0 z
  have hr0 : r 0 = 0 := by
    simp only [r, map_zero, sub_zero]
    exact hHhat_zero 0 (mem_closedBall_self hR.le) (by simp)
  have hseg : segment ℝ (0 : E) y ⊆ ball (0 : E) (R / 4) :=
    (convex_ball 0 (R / 4)).segment_subset (mem_ball_self (by positivity)) hy_ball
  have hr_diff : ∀ z ∈ segment ℝ (0 : E) y,
      HasFDerivWithinAt r (fderiv ℝ Hhat z - fderiv ℝ Hhat 0) (segment ℝ 0 y) z := by
    intro z hz
    exact ((hHhat_diff_ball z (ball_subset_ball (by linarith) (hseg hz))).hasFDerivAt.sub
      (fderiv ℝ Hhat 0).hasFDerivAt).hasFDerivWithinAt
  have hr_bound : ∀ z ∈ segment ℝ (0 : E) y,
      ‖fderiv ℝ Hhat z - fderiv ℝ Hhat 0‖ ≤
        32 * (m + 1 : ℝ) * C₁ ^ 2 * M / R ^ 2 * ‖y‖ := by
    intro z hz
    have hzn : ‖z‖ ≤ ‖y‖ := by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      simp only [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg y) (by linarith)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    conv_lhs => rw [hsum_basis v, map_sum]
    calc ‖∑ i : Fin (m + 1), (fderiv ℝ Hhat z - fderiv ℝ Hhat 0) (v i • e i)‖
        ≤ ∑ i : Fin (m + 1), ‖(fderiv ℝ Hhat z - fderiv ℝ Hhat 0) (v i • e i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : Fin (m + 1), (32 * C₁ ^ 2 * M / R ^ 2 * ‖y‖ * ‖v‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [map_smul, sub_apply, norm_smul, Real.norm_eq_abs]
          have hgi_mvt := (convex_ball (0 : E) (R / 4)).norm_image_sub_le_of_norm_fderiv_le
            (fun w hw ↦ (((hHhat_harm.fderiv_apply (e i)) w
              (ball_subset_ball (by linarith) hw)).1).differentiableAt two_ne_zero)
            (hd2_qtr i) (mem_ball_self (by positivity)) (hseg hz)
          rw [sub_zero] at hgi_mvt
          have hvi : |v i| ≤ ‖v‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
          calc |v i| * ‖fderiv ℝ Hhat z (e i) - fderiv ℝ Hhat 0 (e i)‖
              ≤ ‖v‖ * (32 * C₁ ^ 2 * M / R ^ 2 * ‖z‖) :=
                mul_le_mul hvi hgi_mvt (norm_nonneg _) (norm_nonneg _)
            _ ≤ ‖v‖ * (32 * C₁ ^ 2 * M / R ^ 2 * ‖y‖) := by gcongr
            _ = 32 * C₁ ^ 2 * M / R ^ 2 * ‖y‖ * ‖v‖ := by ring
      _ = 32 * (m + 1 : ℝ) * C₁ ^ 2 * M / R ^ 2 * ‖y‖ * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hmvt := (convex_segment (0 : E) y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hr_diff hr_bound (left_mem_segment ℝ 0 y) (right_mem_segment ℝ 0 y)
  rw [hr0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (by ring)


end TauCeti.PDE

end
end
