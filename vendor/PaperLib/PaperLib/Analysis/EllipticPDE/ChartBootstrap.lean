module

public import PaperLib.Analysis.EllipticPDE.DomainGeometry
public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import PaperLib.Analysis.EllipticPDE.SchauderBoundaryPullback
import PaperLib.Analysis.EllipticPDE.DirichletHolderSpace
import PaperLib.Analysis.EllipticPDE.HalfSpaceGeometry
import PaperLib.Analysis.EllipticPDE.HalfSpacePerturbation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Topology.MetricSpace.Holder

/-!
# Local Boundary Chart `C^{2,α}` Bootstrap

Combines the boundary chart pullback
(`PaperLib.Analysis.EllipticPDE.SchauderBoundaryPullback`) with the
small-oscillation half-space perturbation bootstrap
(`PaperLib.Analysis.EllipticPDE.HalfSpacePerturbation`) to establish a local `C^{2,α}` a priori
bound and bootstrap from `C^{1,α}` data on every boundary chart.

## Main declarations

* `TauCeti.PDE.exists_chart_boundary_c2alpha_bootstrap`: local `C^{2,α}` boundary chart bootstrap.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Metric Set Topology
open scoped NNReal RealInnerProductSpace

private lemma norm_single_one_cb {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp [PiLp.norm_single]

private lemma norm_fderiv_fderiv_eq_cb {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two f x,
    LinearIsometryEquiv.norm_map]

private lemma abs_clm_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (v : E) : |L v| ≤ ‖L‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact L.le_opNorm v

/-- Step 1: Rescaled and radially retracted coefficients on `HalfSpace m` satisfy uniform
ellipticity, nonpositivity of `c_r`, and smallness / oscillation bounds `≤ δ₀`. -/
private lemma chart_rescaled_coeffs {m : ℕ} {α : ℝ≥0} (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {lam Lam M_pb δ₀ r : ℝ} (hM_pb_pos : 0 < M_pb) (hδ₀ : 0 < δ₀)
    (hr_pos : 0 < r) (hr_le1 : r ≤ 1) (hr_leρ : r ≤ ch.ρ)
    (hr_small : M_pb * (2 * r) ^ (α : ℝ) ≤ δ₀)
    (hEll : UniformlyEllipticOn Ω a lam Lam)
    (hc_nonpos : ∀ x ∈ Ω, c x ≤ 0)
    (ha_pb : ∀ p q, (∀ y ∈ ball 0 (2 * ch.ρ) ∩ HalfSpace m, |pullbackA ch a y p q| ≤ M_pb) ∧
      HolderOnWith M_pb.toNNReal α (fun y ↦ pullbackA ch a y p q)
        (ball 0 (2 * ch.ρ) ∩ HalfSpace m))
    (hb_pb : (∀ y ∈ ball 0 (2 * ch.ρ) ∩ HalfSpace m, ‖pullbackB ch a b y‖ ≤ M_pb) ∧
      HolderOnWith M_pb.toNNReal α (pullbackB ch a b) (ball 0 (2 * ch.ρ) ∩ HalfSpace m))
    (hc_pb : (∀ y ∈ ball 0 (2 * ch.ρ) ∩ HalfSpace m, |pullbackC ch c y| ≤ M_pb) ∧
      HolderOnWith M_pb.toNNReal α (pullbackC ch c) (ball 0 (2 * ch.ρ) ∩ HalfSpace m)) :
    let P : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := radialRetract 0 1
    let a_r := fun z ↦ pullbackA ch a (r • P z)
    let b_r := fun z ↦ r • pullbackB ch a b (r • P z)
    let c_r := fun z ↦ r ^ 2 * pullbackC ch c (r • P z)
    let A₀ := pullbackA ch a (r • EuclideanSpace.single 0 (1 / 2))
    (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      (lam / ch.M ^ 2) * ‖ξ‖ ^ 2 ≤ A₀.toQuadraticForm' ξ.ofLp) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      A₀.toQuadraticForm' ξ.ofLp ≤ (Lam * ch.M ^ 2) * ‖ξ‖ ^ 2) ∧
    UniformlyEllipticOn (HalfSpace m) a_r (lam / ch.M ^ 2) (Lam * ch.M ^ 2) ∧
    (∀ z ∈ HalfSpace m, c_r z ≤ 0) ∧
    (∀ p q, ∀ z ∈ HalfSpace m, |a_r z p q| ≤ M_pb) ∧
    (∀ p q, HolderOnWith (M_pb * (2 * r) ^ (α : ℝ)).toNNReal α
      (fun z ↦ a_r z p q) (HalfSpace m)) ∧
    (∀ z ∈ HalfSpace m, ∀ p q, |a_r z p q - A₀ p q| ≤ δ₀) ∧
    (∀ p q, HolderOnWith δ₀.toNNReal α (fun z ↦ a_r z p q) (HalfSpace m)) ∧
    (∀ z ∈ HalfSpace m, ‖b_r z‖ ≤ r * M_pb) ∧
    (∀ z ∈ HalfSpace m, ‖b_r z‖ ≤ δ₀) ∧
    HolderOnWith (r * M_pb * (2 * r) ^ (α : ℝ)).toNNReal α b_r (HalfSpace m) ∧
    HolderOnWith δ₀.toNNReal α b_r (HalfSpace m) ∧
    (∀ z ∈ HalfSpace m, |c_r z| ≤ δ₀) ∧
    HolderOnWith δ₀.toNNReal α c_r (HalfSpace m) := by
  intro P a_r b_r c_r A₀
  have hEll_pb := pullbackA_uniformlyElliptic ch hEll
  have hP_maps : MapsTo (fun z ↦ r • P z) (HalfSpace m)
      (ball 0 (2 * ch.ρ) ∩ HalfSpace m) := fun z hz ↦ by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      have hPz : ‖P z‖ ≤ 1 := by
        simpa [mem_closedBall, dist_eq_norm] using radialRetract_mem_closedBall 0 zero_le_one z
      calc r * ‖P z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hPz hr_pos.le
        _ = r := mul_one r
        _ < 2 * ch.ρ := by linarith [ch.hρ]
    · rw [mem_sdHalf, PiLp.smul_apply, smul_eq_mul]
      exact mul_pos hr_pos (by simpa [mem_sdHalf] using
        radialRetract_zero_mem_halfSpace zero_lt_one hz)
  have hP_lip : LipschitzWith (2 * r).toNNReal (fun z ↦ r • P z) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
      Real.coe_toNNReal _ (by positivity)]
    have h2 :=
      (lipschitzWith_radialRetract (0 : EuclideanSpace ℝ (Fin (m + 1))) zero_le_one).dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat] at h2
    calc r * ‖P x - P y‖ ≤ r * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left h2 hr_pos.le
      _ = 2 * r * ‖x - y‖ := by ring
  let z₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 / 2)
  have hz₀_mem : r • z₀ ∈ ball 0 (2 * ch.ρ) ∩ HalfSpace m := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      have hz₀n : ‖z₀‖ = 1 / 2 := by simp [z₀, PiLp.norm_single]
      rw [hz₀n]
      linarith [ch.hρ]
    · rw [mem_sdHalf, PiLp.smul_apply, smul_eq_mul]
      have : z₀ 0 = 1 / 2 := by simp [z₀]
      rw [this]; positivity
  have hA₀_lo : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      (lam / ch.M ^ 2) * ‖ξ‖ ^ 2 ≤ A₀.toQuadraticForm' ξ.ofLp :=
    fun ξ ↦ hEll_pb.lower_bound hz₀_mem ξ
  have hA₀_hi : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      A₀.toQuadraticForm' ξ.ofLp ≤ (Lam * ch.M ^ 2) * ‖ξ‖ ^ 2 := fun ξ ↦ by
    have hub := hEll_pb.upper_bound hz₀_mem ξ ξ
    rw [Matrix.toQuadraticForm'_apply]
    exact (le_abs_self _).trans (by simpa [sq, mul_assoc] using hub)
  have hEll_r : UniformlyEllipticOn (HalfSpace m) a_r (lam / ch.M ^ 2) (Lam * ch.M ^ 2) :=
    uniformlyEllipticOn_iff.mpr ⟨hEll_pb.pos, hEll_pb.le, fun z hz ↦
      ⟨fun ξ ↦ hEll_pb.lower_bound (hP_maps hz) ξ,
        fun η ξ ↦ hEll_pb.upper_bound (hP_maps hz) η ξ⟩⟩
  have hc_r_nonpos : ∀ z ∈ HalfSpace m, c_r z ≤ 0 := fun z hz ↦ by
    have hΩz : ch.Ψ (r • P z) ∈ Ω :=
      (ch.mem_Ω_iff_pos (hP_maps hz).1).mpr (by simpa [mem_sdHalf] using (hP_maps hz).2)
    simp only [c_r, pullbackC_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (hc_nonpos _ hΩz)
  have ha_r_bdd : ∀ p q, ∀ z ∈ HalfSpace m, |a_r z p q| ≤ M_pb :=
    fun p q z hz ↦ (ha_pb p q).1 _ (hP_maps hz)
  have ha_r_hol_raw : ∀ p q, HolderOnWith (M_pb * (2 * r) ^ (α : ℝ)).toNNReal α
      (fun z ↦ a_r z p q) (HalfSpace m) := fun p q ↦ by
    have hcomp := (ha_pb p q).2.comp (hP_lip.holderWith.holderOnWith (HalfSpace m)) hP_maps
    have heq : M_pb.toNNReal * (2 * r).toNNReal ^ (α : ℝ) =
        (M_pb * (2 * r) ^ (α : ℝ)).toNNReal := by
      apply NNReal.coe_injective
      push_cast
      rw [Real.coe_toNNReal _ hM_pb_pos.le, Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ (by positivity)]
    have hcomp' : HolderOnWith (M_pb.toNNReal * (2 * r).toNNReal ^ (α : ℝ)) α
        (fun z ↦ a_r z p q) (HalfSpace m) := by
      simpa only [mul_one, Function.comp_def] using hcomp
    rwa [heq] at hcomp'
  have ha_r_osc : ∀ z ∈ HalfSpace m, ∀ p q, |a_r z p q - A₀ p q| ≤ δ₀ := fun z hz p q ↦ by
    have hd := (ha_pb p q).2.dist_le (hP_maps hz) hz₀_mem
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hM_pb_pos.le] at hd
    have hnorm_d : ‖r • P z - r • z₀‖ ≤ 2 * r := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      have hPz : ‖P z‖ ≤ 1 := by
        simpa [mem_closedBall, dist_eq_norm] using radialRetract_mem_closedBall 0 zero_le_one z
      have hz₀n : ‖z₀‖ = 1 / 2 := by simp [z₀, PiLp.norm_single]
      have hsub : ‖P z - z₀‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      calc r * ‖P z - z₀‖ ≤ r * 2 := mul_le_mul_of_nonneg_left hsub hr_pos.le
        _ = 2 * r := by ring
    calc |a_r z p q - A₀ p q| ≤ M_pb * ‖r • P z - r • z₀‖ ^ (α : ℝ) := hd
      _ ≤ M_pb * (2 * r) ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm_d α.coe_nonneg)
            hM_pb_pos.le
      _ ≤ δ₀ := hr_small
  have ha_r_hol : ∀ p q, HolderOnWith δ₀.toNNReal α (fun z ↦ a_r z p q) (HalfSpace m) :=
    fun p q ↦ (ha_r_hol_raw p q).mono_const (Real.toNNReal_mono hr_small)
  have hr_le_rpow : r ≤ (2 * r) ^ (α : ℝ) := by
    have h1 : r ≤ r ^ (α : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (show (α : ℝ) ≤ 1 from hα1.le)
    have h2 : r ^ (α : ℝ) ≤ (2 * r) ^ (α : ℝ) :=
      Real.rpow_le_rpow hr_pos.le (by linarith) α.coe_nonneg
    exact h1.trans h2
  have hb_r_bdd_raw : ∀ z ∈ HalfSpace m, ‖b_r z‖ ≤ r * M_pb := fun z hz ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact mul_le_mul_of_nonneg_left (hb_pb.1 _ (hP_maps hz)) hr_pos.le
  have hb_r_bdd : ∀ z ∈ HalfSpace m, ‖b_r z‖ ≤ δ₀ := fun z hz ↦
    (hb_r_bdd_raw z hz).trans ((mul_le_mul_of_nonneg_right hr_le_rpow hM_pb_pos.le).trans
      (by linarith [hr_small]))
  have hb_r_hol_raw : HolderOnWith (r * M_pb * (2 * r) ^ (α : ℝ)).toNNReal α b_r (HalfSpace m) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
      Real.coe_toNNReal _ (by positivity)]
    have hcomp := hb_pb.2.comp (hP_lip.holderWith.holderOnWith (HalfSpace m)) hP_maps
    have hd := hcomp.dist_le hx hy
    rw [dist_eq_norm, dist_eq_norm] at hd
    push_cast at hd
    rw [Real.coe_toNNReal _ hM_pb_pos.le, Real.coe_toNNReal _ (by positivity), mul_one] at hd
    calc r * ‖pullbackB ch a b (r • P x) - pullbackB ch a b (r • P y)‖
        ≤ r * (M_pb * (2 * r) ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left hd hr_pos.le
      _ = r * M_pb * (2 * r) ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ) := by ring
  have hb_r_hol : HolderOnWith δ₀.toNNReal α b_r (HalfSpace m) :=
    hb_r_hol_raw.mono_const (Real.toNNReal_mono (by
      calc r * M_pb * (2 * r) ^ (α : ℝ) = r * (M_pb * (2 * r) ^ (α : ℝ)) := by ring
        _ ≤ 1 * δ₀ := mul_le_mul hr_le1 hr_small (by positivity) zero_le_one
        _ = δ₀ := one_mul _))
  have hc_r_bdd : ∀ z ∈ HalfSpace m, |c_r z| ≤ δ₀ := fun z hz ↦ by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    have hsq_le : r ^ 2 ≤ r := by nlinarith
    calc r ^ 2 * |pullbackC ch c (r • P z)| ≤ r * M_pb :=
          mul_le_mul hsq_le (hc_pb.1 _ (hP_maps hz)) (abs_nonneg _) hr_pos.le
      _ ≤ (2 * r) ^ (α : ℝ) * M_pb := mul_le_mul_of_nonneg_right hr_le_rpow hM_pb_pos.le
      _ = M_pb * (2 * r) ^ (α : ℝ) := mul_comm _ _
      _ ≤ δ₀ := hr_small
  have hc_r_hol : HolderOnWith δ₀.toNNReal α c_r (HalfSpace m) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hδ₀.le]
    have hcomp := hc_pb.2.comp (hP_lip.holderWith.holderOnWith (HalfSpace m)) hP_maps
    have hd := hcomp.dist_le hx hy
    rw [Real.dist_eq, dist_eq_norm] at hd
    push_cast at hd
    rw [Real.coe_toNNReal _ hM_pb_pos.le, Real.coe_toNNReal _ (by positivity), mul_one] at hd
    have hfac : r ^ 2 * pullbackC ch c (r • P x) - r ^ 2 * pullbackC ch c (r • P y) =
        r ^ 2 * (pullbackC ch c (r • P x) - pullbackC ch c (r • P y)) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg r)]
    have hsq1 : r ^ 2 ≤ 1 := by nlinarith
    calc r ^ 2 * |pullbackC ch c (r • P x) - pullbackC ch c (r • P y)|
        ≤ 1 * (M_pb * (2 * r) ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ)) :=
          mul_le_mul hsq1 hd (abs_nonneg _) zero_le_one
      _ = (M_pb * (2 * r) ^ (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := one_mul _
      _ ≤ δ₀ * ‖x - y‖ ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right hr_small (Real.rpow_nonneg (norm_nonneg _) _)
  exact ⟨hA₀_lo, hA₀_hi, hEll_r, hc_r_nonpos, ha_r_bdd, ha_r_hol_raw, ha_r_osc, ha_r_hol,
    hb_r_bdd_raw, hb_r_bdd, hb_r_hol_raw, hb_r_hol, hc_r_bdd, hc_r_hol⟩

/-- Step 2: Cutoff solution `v(z) = unitBump m z * u (ch.Ψ (r • z))` is `C⁰(closure HalfSpace) ∩
C²(HalfSpace)`, bounded, vanishes on `frontier HalfSpace`, and solves `L_r v - v = g_fun`. -/
private lemma chart_cutoff_pde {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {r M₁ : ℝ}
    (hr_pos : 0 < r) (hr_leρ : r ≤ ch.ρ) (hM₁ : 0 ≤ M₁)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_bdry : ∀ z ∈ frontier Ω, u z = 0) (hu0 : ∀ x ∈ Ω, |u x| ≤ M₁) :
    let P : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := radialRetract 0 1
    let a_r := fun z ↦ pullbackA ch a (r • P z)
    let b_r := fun z ↦ r • pullbackB ch a b (r • P z)
    let c_r := fun z ↦ r ^ 2 * pullbackC ch c (r • P z)
    let ζ := unitBump m
    let w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ u (ch.Ψ (r • z))
    let v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ ζ z * w z
    let g_fun : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
      ζ z * (r ^ 2 * nonDivergenceOp a b c u (ch.Ψ (r • z))) +
        (∑ p, ∑ q, a_r z p q *
          (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single p 1) *
              fderiv ℝ w z (EuclideanSpace.single q 1) +
            fderiv ℝ w z (EuclideanSpace.single p 1) *
              fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single q 1) +
            w z * fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))) +
        w z * fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (b_r z) -
        ζ z * w z
    ContinuousOn v (closure (HalfSpace m)) ∧
    ContDiffOn ℝ 2 v (HalfSpace m) ∧
    (∀ z ∈ frontier (HalfSpace m), v z = 0) ∧
    Bornology.IsBounded (v '' closure (HalfSpace m)) ∧
    (∀ z ∈ HalfSpace m, z ∉ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4) →
      g_fun z = 0) ∧
    (∀ z ∈ HalfSpace m, nonDivergenceOp a_r b_r c_r v z - v z = g_fun z) := by
  intro P a_r b_r c_r ζ w v g_fun
  have hrmap_ball : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      r • z ∈ ball 0 (2 * ch.ρ) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    have hz1 : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
    calc r * ‖z‖ < r * 1 := mul_lt_mul_of_pos_left hz1 hr_pos
      _ = r := mul_one r
      _ < 2 * ch.ρ := by linarith [ch.hρ]
  have hrmap_cl : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ closure (HalfSpace m),
      ch.Ψ (r • z) ∈ closure Ω := fun z hz ↦
    (ch.mem_closure_iff_nonneg (hrmap_ball z hz.1)).mpr (by
      rw [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg hr_pos.le (by simpa [closure_sdHalf] using hz.2))
  have hrmap_open : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ HalfSpace m,
      ch.Ψ (r • z) ∈ Ω := fun z hz ↦
    (ch.mem_Ω_iff_pos (hrmap_ball z hz.1)).mpr (by
      rw [PiLp.smul_apply, smul_eq_mul]
      exact mul_pos hr_pos (by simpa [mem_sdHalf] using hz.2))
  have hrmap_fr : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ frontier (HalfSpace m),
      ch.Ψ (r • z) ∈ frontier Ω := fun z hz ↦
    (ch.mem_frontier_iff_eq_zero hΩ.isOpen (hrmap_ball z hz.1)).mpr (by
      have hz0 : z 0 = 0 := by simpa [frontier_sdHalf] using hz.2
      simp [hz0])
  have hv_zero_out : ∀ z, z ∉ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4) →
      v =ᶠ[𝓝 z] 0 := fun z hz ↦ by
    have hopen : IsOpen (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4))ᶜ :=
      isClosed_closedBall.isOpen_compl
    refine Filter.eventually_of_mem (hopen.mem_nhds hz) fun y hy ↦ ?_
    have hy' : (3 / 4 : ℝ) ≤ dist y 0 := le_of_lt (by simpa [mem_closedBall] using hy)
    simp only [v, Pi.zero_apply, ζ.zero_of_le_dist hy', zero_mul]
  have hv_cont : ContinuousOn v (closure (HalfSpace m)) := fun z hz ↦ by
    by_cases hzc : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4)
    · have hzb : z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
        closedBall_subset_ball (by norm_num) hzc
      have hw_cont : ContinuousWithinAt w (closure (HalfSpace m)) z := by
        have hΨ_cont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ch.Ψ (r • y)) z :=
          (ch.hΨ_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hrmap_ball z hzb))).comp
            (continuous_id.const_smul r).continuousAt
        have hu_cw : ContinuousWithinAt u (closure Ω) (ch.Ψ (r • z)) :=
          hu_cont _ (hrmap_cl z ⟨hzb, hz⟩)
        have hmap_ev : MapsTo (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ch.Ψ (r • y))
            (closure (HalfSpace m) ∩ ball 0 1) (closure Ω) :=
          fun y hy ↦ hrmap_cl y ⟨hy.2, hy.1⟩
        have hcw_inter : ContinuousWithinAt w (closure (HalfSpace m) ∩ ball 0 1) z :=
          hu_cw.comp (f := fun y ↦ ch.Ψ (r • y)) hΨ_cont.continuousWithinAt hmap_ev
        exact hcw_inter.mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds hzb))
      exact ζ.continuous.continuousWithinAt.mul hw_cont
    · exact ((continuousAt_const (y := (0 : ℝ))).congr (hv_zero_out z hzc).symm).continuousWithinAt
  have hw_cd : ContDiffOn ℝ 2 w (ball 0 1 ∩ HalfSpace m) := fun z hz ↦ by
    have h1 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ r • y) z :=
      (contDiff_id.const_smul r).contDiffAt
    have h2 : ContDiffAt ℝ 2 ch.Ψ (r • z) :=
      ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds (hrmap_ball z hz.1))
    have h3 : ContDiffAt ℝ 2 u (ch.Ψ (r • z)) :=
      hu_cd.contDiffAt (hΩ.isOpen.mem_nhds (hrmap_open z hz))
    exact (h3.comp z (h2.comp z h1)).contDiffWithinAt
  have hv_cd : ContDiffOn ℝ 2 v (HalfSpace m) := fun z hz ↦ by
    by_cases hzc : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4)
    · have hzb : z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
        closedBall_subset_ball (by norm_num) hzc
      have hw_at : ContDiffAt ℝ 2 w z :=
        hw_cd.contDiffAt ((isOpen_ball.inter (isOpen_sdHalf m)).mem_nhds ⟨hzb, hz⟩)
      exact (ζ.contDiffAt.mul hw_at).contDiffWithinAt
    · exact (contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq
        (hv_zero_out z hzc)).contDiffWithinAt
  have hv_bdry : ∀ z ∈ frontier (HalfSpace m), v z = 0 := fun z hz ↦ by
    by_cases hzc : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4)
    · have hzb : z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
        closedBall_subset_ball (by norm_num) hzc
      simp only [v, w, hu_bdry _ (hrmap_fr z ⟨hzb, hz⟩), mul_zero]
    · have hge : (3 / 4 : ℝ) ≤ dist z 0 := le_of_lt (by simpa [mem_closedBall] using hzc)
      simp only [v, ζ.zero_of_le_dist hge, zero_mul]
  have hu_cl_bdd : ∀ x ∈ closure Ω, |u x| ≤ M₁ := fun x hx ↦ by
    have hne : (nhdsWithin x Ω).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact le_of_tendsto ((hu_cont x hx).abs.mono_left (nhdsWithin_mono x subset_closure))
      (eventually_nhdsWithin_of_forall hu0)
  have hv_bdd : Bornology.IsBounded (v '' closure (HalfSpace m)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M₁, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [Real.norm_eq_abs]
    by_cases hzc : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4)
    · have hzb : z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
        closedBall_subset_ball (by norm_num) hzc
      rw [abs_mul, abs_of_nonneg ζ.nonneg]
      calc ζ z * |u (ch.Ψ (r • z))| ≤ 1 * M₁ :=
            mul_le_mul ζ.le_one (hu_cl_bdd _ (hrmap_cl z ⟨hzb, hz⟩)) (abs_nonneg _) zero_le_one
        _ = M₁ := one_mul _
    · have hge : (3 / 4 : ℝ) ≤ dist z 0 := le_of_lt (by simpa [mem_closedBall] using hzc)
      simpa only [v, ζ.zero_of_le_dist hge, zero_mul, abs_zero] using hM₁
  have hg_zero_out : ∀ z ∈ HalfSpace m,
      z ∉ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4) → g_fun z = 0 := fun z _ hz ↦ by
    have hnt0 : z ∉ tsupport (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
      rwa [ζ.tsupport_eq]
    have hnt1 : z ∉ tsupport (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) := fun h ↦
      hnt0 (tsupport_fderiv_subset ℝ h)
    have hζz : ζ z = 0 := image_eq_zero_of_notMem_tsupport hnt0
    have hdζz : fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z = 0 :=
      fderiv_of_notMem_tsupport ℝ hnt0
    have hd2ζz : fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z = 0 :=
      fderiv_of_notMem_tsupport ℝ hnt1
    simp [g_fun, hζz, hdζz, hd2ζz]
  have hv_pde : ∀ z ∈ HalfSpace m, nonDivergenceOp a_r b_r c_r v z - v z = g_fun z := fun z hz ↦ by
    by_cases hzc : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4)
    · have hzb : z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
        closedBall_subset_ball (by norm_num) hzc
      have hPz : P z = z := radialRetract_eq_self (closedBall_subset_closedBall (by norm_num) hzc)
      have hw_at : ContDiffAt ℝ 2 w z :=
        hw_cd.contDiffAt ((isOpen_ball.inter (isOpen_sdHalf m)).mem_nhds ⟨hzb, hz⟩)
      have hζ_at : ContDiffAt ℝ 2 (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z := ζ.contDiffAt
      have hv_d1 : fderiv ℝ v z =
          ζ z • fderiv ℝ w z + w z • fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z := by
        simpa [v] using
          fderiv_fun_mul (hζ_at.differentiableAt two_ne_zero) (hw_at.differentiableAt two_ne_zero)
      have hv_d2 : ∀ p q,
          fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
            ζ z * fderiv ℝ (fderiv ℝ w) z (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
            w z * fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
            fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single p 1) *
              fderiv ℝ w z (EuclideanSpace.single q 1) +
            fderiv ℝ w z (EuclideanSpace.single p 1) *
              fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single q 1) :=
        fun p q ↦ TauCeti.fderiv_fderiv_mul_apply hζ_at hw_at _ _
      have hrz : r • z ∈ ball 0 (2 * ch.ρ) ∩ HalfSpace m := by
        refine ⟨hrmap_ball z hzb, ?_⟩
        rw [mem_sdHalf, PiLp.smul_apply, smul_eq_mul]
        exact mul_pos hr_pos (by simpa [mem_sdHalf] using hz)
      have huΨ_at : ContDiffAt ℝ 2 (u ∘ ch.Ψ) (r • z) :=
        (hu_cd.contDiffAt (hΩ.isOpen.mem_nhds (hrmap_open z ⟨hzb, hz⟩))).comp (r • z)
          (ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds hrz.1))
      have hw_d1 : ∀ ξ, fderiv ℝ w z ξ = r * fderiv ℝ (u ∘ ch.Ψ) (r • z) ξ := fun ξ ↦ by
        have hsm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ r • y)
            (r • ContinuousLinearMap.id ℝ _) z := (hasFDerivAt_id z).const_smul r
        have hc : fderiv ℝ w z =
            (fderiv ℝ (u ∘ ch.Ψ) (r • z)).comp (r • ContinuousLinearMap.id ℝ _) := by
          change fderiv ℝ ((u ∘ ch.Ψ) ∘ fun y ↦ r • y) z = _
          rw [fderiv_comp z (huΨ_at.differentiableAt two_ne_zero) hsm.differentiableAt, hsm.fderiv]
        rw [hc]
        simp
      have hw_d2 : ∀ p q,
          fderiv ℝ (fderiv ℝ w) z (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
            r ^ 2 * fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (r • z)
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := fun p q ↦ by
        have hsm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ r • y) z :=
          (contDiff_id.const_smul r).contDiffAt
        have hsm1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ r • y) z =
            r • ContinuousLinearMap.id ℝ _ := ((hasFDerivAt_id z).const_smul r).fderiv
        have hsm2 : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ r • y)) z = 0 := by
          have hev : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ r • y) =
              fun _ ↦ r • ContinuousLinearMap.id ℝ _ :=
            funext fun y ↦ ((hasFDerivAt_id y).const_smul r).fderiv
          rw [hev, fderiv_const_apply]
        have hch := TauCeti.fderiv_fderiv_comp_apply (f := u ∘ ch.Ψ)
          (φ := fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ r • y) huΨ_at hsm
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
        change fderiv ℝ (fderiv ℝ ((u ∘ ch.Ψ) ∘ fun y ↦ r • y)) z _ _ = _
        rw [hch, hsm1, hsm2]
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
          zero_apply, map_zero, add_zero, map_smul, smul_eq_mul]
        ring
      have hLw_eq : nonDivergenceOp a_r b_r c_r w z =
          r ^ 2 * nonDivergenceOp a b c u (ch.Ψ (r • z)) := by
        rw [← pullback_nonDivergenceOp_eq ch hΩ.isOpen hu_cd hrz, nonDivergenceOp_apply,
          nonDivergenceOp_apply]
        simp only [a_r, b_r, c_r, hPz, hw_d2, hw_d1, map_smul, smul_eq_mul, w, Function.comp_apply]
        have hsum : ∑ p, ∑ q, pullbackA ch a (r • z) p q *
              (r ^ 2 * fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (r • z)
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) =
            r ^ 2 * ∑ p, ∑ q, pullbackA ch a (r • z) p q *
              fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (r • z)
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by ring
        rw [hsum]
        ring
      rw [nonDivergenceOp_apply, hv_d1]
      simp_rw [hv_d2]
      have hsplit : ∑ p, ∑ q, a_r z p q *
            (ζ z * fderiv ℝ (fderiv ℝ w) z (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
              w z * fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
              fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single p 1) *
                fderiv ℝ w z (EuclideanSpace.single q 1) +
              fderiv ℝ w z (EuclideanSpace.single p 1) *
                fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single q 1)) =
          ζ z * (∑ p, ∑ q, a_r z p q *
            fderiv ℝ (fderiv ℝ w) z (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) +
          (∑ p, ∑ q, a_r z p q *
            (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single p 1) *
                fderiv ℝ w z (EuclideanSpace.single q 1) +
              fderiv ℝ w z (EuclideanSpace.single p 1) *
                fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single q 1) +
              w z * fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hsplit]
      have hLw_exp := hLw_eq
      rw [nonDivergenceOp_apply] at hLw_exp
      simp only [add_apply, smul_apply, smul_eq_mul, v, g_fun]
      rw [← hLw_exp]
      ring
    · rw [hg_zero_out z hz hzc]
      have hev := hv_zero_out z hzc
      have hd1_ev : fderiv ℝ v =ᶠ[𝓝 z] 0 := by
        have hopen : IsOpen (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4))ᶜ :=
          isClosed_closedBall.isOpen_compl
        refine Filter.eventually_of_mem (hopen.mem_nhds hzc) fun y hy ↦ ?_
        rw [(hv_zero_out y hy).fderiv_eq]
        exact fderiv_const_apply (0 : ℝ)
      have hzero2 : fderiv ℝ (0 : EuclideanSpace ℝ (Fin (m + 1)) →
          (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)) z = 0 := fderiv_const_apply _
      have hzero1 : fderiv ℝ (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z = 0 :=
        fderiv_const_apply (0 : ℝ)
      rw [nonDivergenceOp_apply, hd1_ev.fderiv_eq, hev.fderiv_eq, hev.self_of_nhds,
        hzero2, hzero1]
      simp
  exact ⟨hv_cont, hv_cd, hv_bdry, hv_bdd, hg_zero_out, hv_pde⟩

/-- Step 3a: `C^{1,α}` bounds on the pulled-back and rescaled solution `w(z) = u (ch.Ψ (r • z))`
on `ball 0 (7 / 8) ∩ HalfSpace m`. -/
private lemma chart_pullback_w_bounds {m : ℕ} {α : ℝ≥0} (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {r M₁ : ℝ} {K₁ : ℝ≥0}
    (hr_pos : 0 < r) (hr_le1 : r ≤ 1) (hr_leρ : r ≤ ch.ρ) (hM₁ : 0 ≤ M₁)
    (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu0 : ∀ x ∈ Ω, |u x| ≤ M₁) (hdu0 : ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ M₁)
    (hdu_hol : HolderOnWith K₁ α (fderiv ℝ u) Ω) :
    let B78 := ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 8) ∩ HalfSpace m
    let w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ u (ch.Ψ (r • z))
    let K_w := ch.M + 2
    let K_dw := ch.M ^ (α : ℝ) + ch.M ^ 2 + 2 * ch.M
    MapsTo (fun z ↦ ch.Ψ (r • z)) B78 Ω ∧
    LipschitzOnWith (r * ch.M).toNNReal (fun z ↦ ch.Ψ (r • z)) B78 ∧
    (∀ z ∈ B78, |w z| ≤ M₁) ∧
    (∀ z ∈ B78, ‖fderiv ℝ w z‖ ≤ ch.M * M₁) ∧
    HolderOnWith (K_w * M₁).toNNReal α w B78 ∧
    HolderOnWith (K_dw * (M₁ + (K₁ : ℝ))).toNNReal α (fderiv ℝ w) B78 := by
  intro B78 w K_w K_dw
  have hM0 : 0 ≤ ch.M := by linarith [ch.hM]
  have hrmap_ball : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      r • z ∈ ball 0 (2 * ch.ρ) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    have hz1 : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
    calc r * ‖z‖ < r * 1 := mul_lt_mul_of_pos_left hz1 hr_pos
      _ = r := mul_one r
      _ < 2 * ch.ρ := by linarith [ch.hρ]
  have hrmap_open : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ HalfSpace m,
      ch.Ψ (r • z) ∈ Ω := fun z hz ↦
    (ch.mem_Ω_iff_pos (hrmap_ball z hz.1)).mpr (by
      rw [PiLp.smul_apply, smul_eq_mul]
      exact mul_pos hr_pos (by simpa [mem_sdHalf] using hz.2))
  have hw_cd : ContDiffOn ℝ 2 w (ball 0 1 ∩ HalfSpace m) := fun z hz ↦ by
    have h1 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ r • y) z :=
      (contDiff_id.const_smul r).contDiffAt
    have h2 : ContDiffAt ℝ 2 ch.Ψ (r • z) :=
      ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds (hrmap_ball z hz.1))
    have h3 : ContDiffAt ℝ 2 u (ch.Ψ (r • z)) :=
      hu_cd.contDiffAt (hΩ.isOpen.mem_nhds (hrmap_open z hz))
    exact (h3.comp z (h2.comp z h1)).contDiffWithinAt
  have hB78_sub : B78 ⊆ ball 0 1 ∩ HalfSpace m :=
    inter_subset_inter_left _ (ball_subset_ball (by norm_num))
  have hΨr_map_B78 : MapsTo (fun z ↦ ch.Ψ (r • z)) B78 Ω :=
    fun z hz ↦ hrmap_open z (hB78_sub hz)
  have hΨr_lip_B78 : LipschitzOnWith (r * ch.M).toNNReal (fun z ↦ ch.Ψ (r • z)) B78 := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    have h1 := ch.hΨ_lip.dist_le_mul (r • x) (hrmap_ball x (hB78_sub hx).1)
      (r • y) (hrmap_ball y (hB78_sub hy).1)
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
      Real.coe_toNNReal _ hM0] at h1
    exact h1.trans (le_of_eq (by ring))
  have hw_bdd : ∀ z ∈ B78, |w z| ≤ M₁ := fun z hz ↦ hu0 _ (hΨr_map_B78 hz)
  have hdw_eq : ∀ z ∈ B78,
      fderiv ℝ w z = r • ((fderiv ℝ u (ch.Ψ (r • z))).comp (fderiv ℝ ch.Ψ (r • z))) := fun z hz ↦ by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ r • y)
        (r • ContinuousLinearMap.id ℝ _) z := (hasFDerivAt_id z).const_smul r
    have h2 : HasFDerivAt ch.Ψ (fderiv ℝ ch.Ψ (r • z)) (r • z) :=
      ((ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds (hrmap_ball z (hB78_sub hz).1))).differentiableAt
        two_ne_zero).hasFDerivAt
    have h3 : HasFDerivAt u (fderiv ℝ u (ch.Ψ (r • z))) (ch.Ψ (r • z)) :=
      ((hu_cd.contDiffAt (hΩ.isOpen.mem_nhds (hΨr_map_B78 hz))).differentiableAt
        two_ne_zero).hasFDerivAt
    change fderiv ℝ (u ∘ ch.Ψ ∘ fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ r • y) z = _
    rw [(h3.comp z (h2.comp z h1)).fderiv]
    ext ξ
    simp
  have hdw_bdd : ∀ z ∈ B78, ‖fderiv ℝ w z‖ ≤ ch.M * M₁ := fun z hz ↦ by
    rw [hdw_eq z hz, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    calc r * ‖(fderiv ℝ u (ch.Ψ (r • z))).comp (fderiv ℝ ch.Ψ (r • z))‖
        ≤ 1 * (‖fderiv ℝ u (ch.Ψ (r • z))‖ * ‖fderiv ℝ ch.Ψ (r • z)‖) :=
          mul_le_mul hr_le1 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (M₁ * ch.M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hdu0 _ (hΨr_map_B78 hz)) (ch.hΨ_d1 _ (hrmap_ball z (hB78_sub hz).1))
              (norm_nonneg _) hM₁) zero_le_one
      _ = ch.M * M₁ := by ring
  have hw_hol : HolderOnWith (K_w * M₁).toNNReal α w B78 := by
    have hlip : LipschitzOnWith (ch.M * M₁).toNNReal w B78 :=
      Convex.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun z hz ↦ (hw_cd.contDiffAt ((isOpen_ball.inter (isOpen_sdHalf m)).mem_nhds
          (hB78_sub hz))).differentiableAt two_ne_zero)
        (fun z hz ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
          exact hdw_bdd z hz)
        ((convex_ball 0 (7 / 8)).inter (convex_sdHalf m))
    have h := hlip.holderOnWith_of_norm_le (M := M₁.toNNReal)
      (fun z hz ↦ by rw [Real.norm_eq_abs, Real.coe_toNNReal _ hM₁]; exact hw_bdd z hz) hα1.le
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hM₁,
      Real.coe_toNNReal _ (by positivity)]
    simp only [K_w]
    exact le_of_eq (by ring)
  have hdΨ_hol : HolderOnWith (ch.M ^ 2 + 2 * ch.M).toNNReal α
      (fun z ↦ fderiv ℝ ch.Ψ (r • z)) B78 := by
    have hlip : LipschitzOnWith (ch.M ^ 2).toNNReal (fun z ↦ fderiv ℝ ch.Ψ (r • z)) B78 := by
      have hdiff : ∀ z ∈ B78,
          HasFDerivAt (fun y ↦ fderiv ℝ ch.Ψ (r • y))
            ((fderiv ℝ (fderiv ℝ ch.Ψ) (r • z)).comp (r • ContinuousLinearMap.id ℝ _)) z :=
        fun z hz ↦
          ((ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds
            (hrmap_ball z (hB78_sub hz).1))).hasFDerivAt_fderiv le_rfl).comp z
              ((hasFDerivAt_id z).const_smul r)
      refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun z hz ↦ (hdiff z hz).differentiableAt)
        (fun z hz ↦ ?_) ((convex_ball 0 (7 / 8)).inter (convex_sdHalf m))
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (sq_nonneg _), (hdiff z hz).fderiv]
      calc ‖(fderiv ℝ (fderiv ℝ ch.Ψ) (r • z)).comp (r • ContinuousLinearMap.id ℝ _)‖
          ≤ ‖fderiv ℝ (fderiv ℝ ch.Ψ) (r • z)‖ * ‖r • ContinuousLinearMap.id ℝ _‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ch.M * 1 := by
            have h1 : ‖fderiv ℝ (fderiv ℝ ch.Ψ) (r • z)‖ ≤ ch.M := by
              rw [norm_fderiv_fderiv_eq_cb]; exact ch.hΨ_d2 _ (hrmap_ball z (hB78_sub hz).1)
            have h2 : ‖r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
              calc r * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))‖
                  ≤ 1 * 1 := mul_le_mul hr_le1 ContinuousLinearMap.norm_id_le
                      (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            exact mul_le_mul h1 h2 (norm_nonneg _) hM0
        _ ≤ ch.M ^ 2 := by nlinarith [ch.hM]
    have h := hlip.holderOnWith_of_norm_le (M := ch.M.toNNReal)
      (fun z hz ↦ by
        rw [Real.coe_toNNReal _ hM0]
        exact ch.hΨ_d1 _ (hrmap_ball z (hB78_sub hz).1)) hα1.le
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ hM0,
      Real.coe_toNNReal _ (by positivity)]
  have hduΨ_hol : HolderOnWith ((K₁ : ℝ) * ch.M ^ (α : ℝ)).toNNReal α
      (fun z ↦ fderiv ℝ u (ch.Ψ (r • z))) B78 := by
    have hcomp := hdu_hol.comp hΨr_lip_B78.holderOnWith hΨr_map_B78
    have hcomp' : HolderOnWith (K₁ * (r * ch.M).toNNReal ^ (α : ℝ)) α
        (fun z ↦ fderiv ℝ u (ch.Ψ (r • z))) B78 := by
      simpa only [mul_one, Function.comp_def] using hcomp
    refine hcomp'.mono_const ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    have hrpow : (r * ch.M) ^ (α : ℝ) ≤ ch.M ^ (α : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) α.coe_nonneg
    exact mul_le_mul_of_nonneg_left hrpow K₁.coe_nonneg
  have hdw_hol : HolderOnWith (K_dw * (M₁ + (K₁ : ℝ))).toNNReal α (fderiv ℝ w) B78 := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hdw_eq x hx, hdw_eq y hy, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr_pos, Real.coe_toNNReal _ (by positivity)]
    have hd1 : ‖fderiv ℝ u (ch.Ψ (r • x)) - fderiv ℝ u (ch.Ψ (r • y))‖ ≤
        (K₁ : ℝ) * ch.M ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
      have hd := hduΨ_hol.dist_le hx hy
      rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hd
    have hd2 : ‖fderiv ℝ ch.Ψ (r • x) - fderiv ℝ ch.Ψ (r • y)‖ ≤
        (ch.M ^ 2 + 2 * ch.M) * ‖x - y‖ ^ (α : ℝ) := by
      have hd := hdΨ_hol.dist_le hx hy
      rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hd
    have hsp : (fderiv ℝ u (ch.Ψ (r • x))).comp (fderiv ℝ ch.Ψ (r • x)) -
          (fderiv ℝ u (ch.Ψ (r • y))).comp (fderiv ℝ ch.Ψ (r • y)) =
        (fderiv ℝ u (ch.Ψ (r • x)) - fderiv ℝ u (ch.Ψ (r • y))).comp (fderiv ℝ ch.Ψ (r • x)) +
        (fderiv ℝ u (ch.Ψ (r • y))).comp (fderiv ℝ ch.Ψ (r • x) - fderiv ℝ ch.Ψ (r • y)) := by
      ext ξ
      simp
    rw [hsp]
    have ht1 : ‖(fderiv ℝ u (ch.Ψ (r • x)) - fderiv ℝ u (ch.Ψ (r • y))).comp
        (fderiv ℝ ch.Ψ (r • x))‖ ≤
        (K₁ : ℝ) * (ch.M ^ (α : ℝ) * ch.M) * ‖x - y‖ ^ (α : ℝ) := by
      calc _ ≤ ‖fderiv ℝ u (ch.Ψ (r • x)) - fderiv ℝ u (ch.Ψ (r • y))‖ *
              ‖fderiv ℝ ch.Ψ (r • x)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ((K₁ : ℝ) * ch.M ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ)) * ch.M :=
            mul_le_mul hd1 (ch.hΨ_d1 _ (hrmap_ball x (hB78_sub hx).1)) (norm_nonneg _)
              (by positivity)
        _ = (K₁ : ℝ) * (ch.M ^ (α : ℝ) * ch.M) * ‖x - y‖ ^ (α : ℝ) := by ring
    have ht2 : ‖(fderiv ℝ u (ch.Ψ (r • y))).comp (fderiv ℝ ch.Ψ (r • x) - fderiv ℝ ch.Ψ (r • y))‖ ≤
        M₁ * (ch.M ^ 2 + 2 * ch.M) * ‖x - y‖ ^ (α : ℝ) := by
      calc _ ≤ ‖fderiv ℝ u (ch.Ψ (r • y))‖ * ‖fderiv ℝ ch.Ψ (r • x) - fderiv ℝ ch.Ψ (r • y)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M₁ * ((ch.M ^ 2 + 2 * ch.M) * ‖x - y‖ ^ (α : ℝ)) :=
            mul_le_mul (hdu0 _ (hΨr_map_B78 hy)) hd2 (norm_nonneg _) hM₁
        _ = M₁ * (ch.M ^ 2 + 2 * ch.M) * ‖x - y‖ ^ (α : ℝ) := by ring
    have hMα_le : ch.M ^ (α : ℝ) ≤ ch.M := by
      have := Real.rpow_le_rpow_of_exponent_le ch.hM (show (α : ℝ) ≤ 1 from hα1.le)
      rwa [Real.rpow_one] at this
    have hKdw1 : ch.M ^ (α : ℝ) * ch.M ≤ K_dw := by
      have : ch.M ^ (α : ℝ) * ch.M ≤ ch.M ^ 2 := by nlinarith [ch.hM]
      have : 0 ≤ ch.M ^ (α : ℝ) + 2 * ch.M := by positivity
      simp only [K_dw]
      linarith
    have hKdw2 : ch.M ^ 2 + 2 * ch.M ≤ K_dw := by
      have : 0 ≤ ch.M ^ (α : ℝ) := by positivity
      simp only [K_dw]
      linarith
    calc r * ‖(fderiv ℝ u (ch.Ψ (r • x)) - fderiv ℝ u (ch.Ψ (r • y))).comp (fderiv ℝ ch.Ψ (r • x)) +
            (fderiv ℝ u (ch.Ψ (r • y))).comp (fderiv ℝ ch.Ψ (r • x) - fderiv ℝ ch.Ψ (r • y))‖
        ≤ 1 * (‖(fderiv ℝ u (ch.Ψ (r • x)) - fderiv ℝ u (ch.Ψ (r • y))).comp
              (fderiv ℝ ch.Ψ (r • x))‖ +
            ‖(fderiv ℝ u (ch.Ψ (r • y))).comp
              (fderiv ℝ ch.Ψ (r • x) - fderiv ℝ ch.Ψ (r • y))‖) :=
          mul_le_mul hr_le1 (norm_add_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ (K₁ : ℝ) * (ch.M ^ (α : ℝ) * ch.M) * ‖x - y‖ ^ (α : ℝ) +
            M₁ * (ch.M ^ 2 + 2 * ch.M) * ‖x - y‖ ^ (α : ℝ) := by
          rw [one_mul]; exact add_le_add ht1 ht2
      _ ≤ (K₁ : ℝ) * K_dw * ‖x - y‖ ^ (α : ℝ) + M₁ * K_dw * ‖x - y‖ ^ (α : ℝ) := by gcongr
      _ = K_dw * (M₁ + (K₁ : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by ring
  exact ⟨hΨr_map_B78, hΨr_lip_B78, hw_bdd, hdw_bdd, hw_hol, hdw_hol⟩

/-- Step 3b: Quantitative `C^{0,α}(HalfSpace m)` bound on the cutoff forcing term `g_fun` in terms
of `Mf + M₁ + K₁`. -/
private lemma chart_rhs_holder_bound {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {M_pb B r M₁ Mf : ℝ} {K₁ : ℝ≥0}
    (hM_pb_pos : 0 < M_pb) (hB1 : 1 ≤ B) (hr_pos : 0 < r) (hr_le1 : r ≤ 1) (hr_leρ : r ≤ ch.ρ)
    (hM₁ : 0 ≤ M₁) (hMf : 0 ≤ Mf)
    (hζ0 : ∀ z : EuclideanSpace ℝ (Fin (m + 1)), |(unitBump m : _ → ℝ) z| ≤ B)
    (hζH : HolderOnWith B.toNNReal α (unitBump m : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) univ)
    (hdζ0 : ∀ z, ‖fderiv ℝ (unitBump m : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z‖ ≤ B)
    (hdζH : HolderOnWith B.toNNReal α
      (fderiv ℝ (unitBump m : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) univ)
    (hd2ζ0 : ∀ z, ‖fderiv ℝ (fderiv ℝ (unitBump m : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z‖ ≤ B)
    (hd2ζH : HolderOnWith B.toNNReal α
      (fderiv ℝ (fderiv ℝ (unitBump m : EuclideanSpace ℝ (Fin (m + 1)) → ℝ))) univ)
    (ha_r_bdd : ∀ p q, ∀ z ∈ HalfSpace m, |pullbackA ch a (r • radialRetract 0 1 z) p q| ≤ M_pb)
    (ha_r_hol_raw : ∀ p q, HolderOnWith (M_pb * (2 * r) ^ (α : ℝ)).toNNReal α
      (fun z ↦ pullbackA ch a (r • radialRetract 0 1 z) p q) (HalfSpace m))
    (hb_r_bdd_raw : ∀ z ∈ HalfSpace m,
      ‖r • pullbackB ch a b (r • radialRetract 0 1 z)‖ ≤ r * M_pb)
    (hb_r_hol_raw : HolderOnWith (r * M_pb * (2 * r) ^ (α : ℝ)).toNNReal α
      (fun z ↦ r • pullbackB ch a b (r • radialRetract 0 1 z)) (HalfSpace m))
    (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu0 : ∀ x ∈ Ω, |u x| ≤ M₁) (hdu0 : ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ M₁)
    (hdu_hol : HolderOnWith K₁ α (fderiv ℝ u) Ω)
    (hLu0 : ∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf)
    (hLu_hol : HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω) :
    let P : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := radialRetract 0 1
    let a_r := fun z ↦ pullbackA ch a (r • P z)
    let b_r := fun z ↦ r • pullbackB ch a b (r • P z)
    let ζ := unitBump m
    let w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ u (ch.Ψ (r • z))
    let g_fun : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
      ζ z * (r ^ 2 * nonDivergenceOp a b c u (ch.Ψ (r • z))) +
        (∑ p, ∑ q, a_r z p q *
          (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single p 1) *
              fderiv ℝ w z (EuclideanSpace.single q 1) +
            fderiv ℝ w z (EuclideanSpace.single p 1) *
              fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single q 1) +
            w z * fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))) +
        w z * fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (b_r z) -
        ζ z * w z
    let Ha_r := M_pb * (2 * r) ^ (α : ℝ)
    let Mb_r := r * M_pb
    let Hb_r := r * M_pb * (2 * r) ^ (α : ℝ)
    let K_w := ch.M + 2
    let K_dw := ch.M ^ (α : ℝ) + ch.M ^ 2 + 2 * ch.M
    let C_sup := B + ((m + 1 : ℝ) ^ 2) * (M_pb * (2 * B * ch.M + B)) + B * Mb_r + B
    let C_hol_loc :=
      (B * ch.M ^ (α : ℝ) + B) +
        ((m + 1 : ℝ) ^ 2) *
          (M_pb * (2 * (B * K_dw + B * ch.M) + (B + B * K_w)) +
            Ha_r * (2 * B * ch.M + B)) +
        (B * Hb_r + B * Mb_r + K_w * B * Mb_r) + (B * K_w + B)
    let C_g := C_sup + (C_hol_loc + C_sup * (8 : ℝ) ^ (α : ℝ))
    ∃ g : HolderSpace α (HalfSpace m) ℝ,
      (∀ z (hz : z ∈ HalfSpace m), g ⟨z, hz⟩ = g_fun z) ∧
      ‖g‖ ≤ C_g * (Mf + M₁ + (K₁ : ℝ)) := by
  intro P a_r b_r ζ w g_fun Ha_r Mb_r Hb_r K_w K_dw C_sup C_hol_loc C_g
  have hM0 : 0 ≤ ch.M := by linarith [ch.hM]
  have hB0 : 0 ≤ B := by linarith
  set S_tot : ℝ := Mf + M₁ + (K₁ : ℝ)
  have hS_tot : 0 ≤ S_tot := by positivity
  have hMf_le : Mf ≤ S_tot := by simp only [S_tot]; linarith [K₁.coe_nonneg]
  have hM₁_le : M₁ ≤ S_tot := by simp only [S_tot]; linarith [K₁.coe_nonneg]
  let B78 := ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 8) ∩ HalfSpace m
  obtain ⟨hΨr_map_B78, hΨr_lip_B78, hw_bdd, hdw_bdd, hw_hol, hdw_hol⟩ :=
    chart_pullback_w_bounds hα1 hΩ ch hr_pos hr_le1 hr_leρ hM₁ hu_cd hu0 hdu0 hdu_hol
  have hw_hol_S : HolderOnWith (K_w * S_tot).toNNReal α w B78 :=
    hw_hol.mono_const (Real.toNNReal_mono (mul_le_mul_of_nonneg_left hM₁_le (by positivity)))
  have hg_zero_out : ∀ z ∈ HalfSpace m,
      z ∉ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4) → g_fun z = 0 := fun z _ hz ↦ by
    have hnt0 : z ∉ tsupport (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
      rwa [ζ.tsupport_eq]
    have hnt1 : z ∉ tsupport (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) := fun h ↦
      hnt0 (tsupport_fderiv_subset ℝ h)
    have hζz : ζ z = 0 := image_eq_zero_of_notMem_tsupport hnt0
    have hdζz : fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z = 0 :=
      fderiv_of_notMem_tsupport ℝ hnt0
    have hd2ζz : fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z = 0 :=
      fderiv_of_notMem_tsupport ℝ hnt1
    simp [g_fun, hζz, hdζz, hd2ζz]
  -- Component bounds on `B78`.
  have hdζ_comp : ∀ p : Fin (m + 1),
      (∀ z ∈ B78, |fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z
        (EuclideanSpace.single p 1)| ≤ B) ∧
      HolderOnWith B.toNNReal α (fun z ↦ fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z
        (EuclideanSpace.single p 1)) B78 := fun p ↦ by
    refine ⟨fun z _ ↦ ?_, HolderOnWith.of_dist_le fun x _ y _ ↦ ?_⟩
    · calc _ ≤ ‖fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z‖ *
            ‖EuclideanSpace.single p (1 : ℝ)‖ := abs_clm_apply_le _ _
        _ ≤ B := by rw [norm_single_one_cb, mul_one]; exact hdζ0 z
    · rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hB0]
      have hd := hdζH.dist_le (mem_univ x) (mem_univ y)
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hB0] at hd
      calc _ = |(fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x -
              fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y)
              (EuclideanSpace.single p 1)| := by simp
        _ ≤ ‖fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x -
              fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y‖ *
              ‖EuclideanSpace.single p (1 : ℝ)‖ := abs_clm_apply_le _ _
        _ ≤ B * ‖x - y‖ ^ (α : ℝ) := by rw [norm_single_one_cb, mul_one]; exact hd
  have hd2ζ_comp : ∀ p q : Fin (m + 1),
      (∀ z ∈ B78, |fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤ B) ∧
      HolderOnWith B.toNNReal α
        (fun z ↦ fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) B78 := fun p q ↦ by
    refine ⟨fun z _ ↦ ?_, HolderOnWith.of_dist_le fun x _ y _ ↦ ?_⟩
    · calc _ ≤ ‖fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
            (EuclideanSpace.single p 1)‖ * ‖EuclideanSpace.single q (1 : ℝ)‖ :=
          abs_clm_apply_le _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z‖ * 1 * 1 := by
          rw [norm_single_one_cb]
          exact mul_le_mul_of_nonneg_right
            ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [norm_single_one_cb])) zero_le_one
        _ ≤ B := by rw [mul_one, mul_one]; exact hd2ζ0 z
    · rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hB0]
      have hd := hd2ζH.dist_le (mem_univ x) (mem_univ y)
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hB0] at hd
      calc _ = |(fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x -
              fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) y)
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| := by simp
        _ ≤ ‖(fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x -
              fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) y)
              (EuclideanSpace.single p 1)‖ * ‖EuclideanSpace.single q (1 : ℝ)‖ :=
            abs_clm_apply_le _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x -
              fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) y‖ * 1 * 1 := by
            rw [norm_single_one_cb]
            exact mul_le_mul_of_nonneg_right
              ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [norm_single_one_cb])) zero_le_one
        _ ≤ B * ‖x - y‖ ^ (α : ℝ) := by rw [mul_one, mul_one]; exact hd
  have hdw_comp : ∀ q : Fin (m + 1),
      (∀ z ∈ B78, |fderiv ℝ w z (EuclideanSpace.single q 1)| ≤ ch.M * S_tot) ∧
      HolderOnWith (K_dw * S_tot).toNNReal α
        (fun z ↦ fderiv ℝ w z (EuclideanSpace.single q 1)) B78 := fun q ↦ by
    refine ⟨fun z hz ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    · calc _ ≤ ‖fderiv ℝ w z‖ * ‖EuclideanSpace.single q (1 : ℝ)‖ := abs_clm_apply_le _ _
        _ = ‖fderiv ℝ w z‖ := by rw [norm_single_one_cb, mul_one]
        _ ≤ ch.M * M₁ := hdw_bdd z hz
        _ ≤ ch.M * S_tot := by gcongr
    · rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      have hd := hdw_hol.dist_le hx hy
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hd
      have hM₁K₁_le : M₁ + (K₁ : ℝ) ≤ S_tot := by simp only [S_tot]; linarith
      calc _ = |(fderiv ℝ w x - fderiv ℝ w y) (EuclideanSpace.single q 1)| := by simp
        _ ≤ ‖fderiv ℝ w x - fderiv ℝ w y‖ * ‖EuclideanSpace.single q (1 : ℝ)‖ :=
            abs_clm_apply_le _ _
        _ = ‖fderiv ℝ w x - fderiv ℝ w y‖ := by rw [norm_single_one_cb, mul_one]
        _ ≤ K_dw * (M₁ + (K₁ : ℝ)) * ‖x - y‖ ^ (α : ℝ) := hd
        _ ≤ K_dw * S_tot * ‖x - y‖ ^ (α : ℝ) := by gcongr
  have hbr_bdd : ∀ p q, ∀ z ∈ B78,
      |fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single p 1) *
          fderiv ℝ w z (EuclideanSpace.single q 1) +
        fderiv ℝ w z (EuclideanSpace.single p 1) *
          fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single q 1) +
        w z * fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤
        (2 * B * ch.M + B) * S_tot := fun p q z hz ↦ by
    have ha1 : |fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single p 1) *
        fderiv ℝ w z (EuclideanSpace.single q 1)| ≤ B * (ch.M * S_tot) := by
      rw [abs_mul]
      exact mul_le_mul ((hdζ_comp p).1 z hz) ((hdw_comp q).1 z hz) (abs_nonneg _) hB0
    have ha2 : |fderiv ℝ w z (EuclideanSpace.single p 1) *
        fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single q 1)| ≤
        (ch.M * S_tot) * B := by
      rw [abs_mul]
      exact mul_le_mul ((hdw_comp p).1 z hz) ((hdζ_comp q).1 z hz) (abs_nonneg _) (by positivity)
    have ha3 : |w z * fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤ S_tot * B := by
      rw [abs_mul]
      exact mul_le_mul ((hw_bdd z hz).trans hM₁_le) ((hd2ζ_comp p q).1 z hz) (abs_nonneg _) hS_tot
    calc _ ≤ (B * (ch.M * S_tot) + (ch.M * S_tot) * B) + S_tot * B :=
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha1 ha2)) ha3)
      _ = (2 * B * ch.M + B) * S_tot := by ring
  -- Sup bound on `HalfSpace m`.
  have hg_sup : ∀ z ∈ HalfSpace m, |g_fun z| ≤ C_sup * S_tot := fun z hz ↦ by
    by_cases hzc : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4)
    · have hzB : z ∈ B78 := ⟨closedBall_subset_ball (by norm_num) hzc, hz⟩
      have h1 : |ζ z * (r ^ 2 * nonDivergenceOp a b c u (ch.Ψ (r • z)))| ≤ B * S_tot := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r)]
        have hsq1 : r ^ 2 ≤ 1 := by nlinarith
        calc |ζ z| * (r ^ 2 * |nonDivergenceOp a b c u (ch.Ψ (r • z))|)
            ≤ B * (1 * Mf) :=
              mul_le_mul (hζ0 z) (mul_le_mul hsq1 (hLu0 _ (hΨr_map_B78 hzB)) (abs_nonneg _)
                zero_le_one) (by positivity) hB0
          _ ≤ B * S_tot := by rw [one_mul]; gcongr
      have h2 : |∑ p, ∑ q, a_r z p q *
          (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single p 1) *
              fderiv ℝ w z (EuclideanSpace.single q 1) +
            fderiv ℝ w z (EuclideanSpace.single p 1) *
              fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single q 1) +
            w z * fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))| ≤
          ((m + 1 : ℝ) ^ 2) * (M_pb * (2 * B * ch.M + B)) * S_tot := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hp : ∀ p : Fin (m + 1),
            |∑ q, a_r z p q *
              (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single p 1) *
                  fderiv ℝ w z (EuclideanSpace.single q 1) +
                fderiv ℝ w z (EuclideanSpace.single p 1) *
                  fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single q 1) +
                w z * fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))| ≤
              (m + 1 : ℝ) * (M_pb * (2 * B * ch.M + B) * S_tot) := fun p ↦ by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ q : Fin (m + 1), _
              ≤ ∑ _q : Fin (m + 1), (M_pb * (2 * B * ch.M + B) * S_tot) :=
                Finset.sum_le_sum fun q _ ↦ by
                  rw [abs_mul]
                  calc |a_r z p q| * _ ≤ M_pb * ((2 * B * ch.M + B) * S_tot) :=
                        mul_le_mul (ha_r_bdd p q z hz) (hbr_bdd p q z hzB) (abs_nonneg _)
                          hM_pb_pos.le
                    _ = M_pb * (2 * B * ch.M + B) * S_tot := by ring
            _ = (m + 1 : ℝ) * (M_pb * (2 * B * ch.M + B) * S_tot) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                push_cast; ring
        calc ∑ p : Fin (m + 1), _
            ≤ ∑ _p : Fin (m + 1), ((m + 1 : ℝ) * (M_pb * (2 * B * ch.M + B) * S_tot)) :=
              Finset.sum_le_sum fun p _ ↦ hp p
          _ = ((m + 1 : ℝ) ^ 2) * (M_pb * (2 * B * ch.M + B)) * S_tot := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      have h3 : |w z * fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (b_r z)| ≤
          B * Mb_r * S_tot := by
        rw [abs_mul]
        have hdζb : |fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (b_r z)| ≤ B * Mb_r :=
          (abs_clm_apply_le _ _).trans (mul_le_mul (hdζ0 z) (hb_r_bdd_raw z hz)
            (norm_nonneg _) hB0)
        calc |w z| * _ ≤ S_tot * (B * Mb_r) :=
              mul_le_mul ((hw_bdd z hzB).trans hM₁_le) hdζb (abs_nonneg _) hS_tot
          _ = B * Mb_r * S_tot := by ring
      have h4 : |ζ z * w z| ≤ B * S_tot := by
        rw [abs_mul]
        exact mul_le_mul (hζ0 z) ((hw_bdd z hzB).trans hM₁_le) (abs_nonneg _) hB0
      calc |g_fun z|
          ≤ ((B * S_tot + ((m + 1 : ℝ) ^ 2) * (M_pb * (2 * B * ch.M + B)) * S_tot) +
              B * Mb_r * S_tot) + B * S_tot :=
            (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
              (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)
        _ = C_sup * S_tot := by simp only [C_sup]; ring
    · rw [hg_zero_out z hz hzc, abs_zero]
      positivity
  -- Local Hölder bound on `B78`.
  have hg_hol_B78 : HolderOnWith (C_hol_loc * S_tot).toNNReal α g_fun B78 := by
    have ht1_hol : HolderOnWith ((B * ch.M ^ (α : ℝ) + B) * S_tot).toNNReal α
        (fun z ↦ ζ z * (r ^ 2 * nonDivergenceOp a b c u (ch.Ψ (r • z)))) B78 := by
      have hLu_comp : HolderOnWith (Mf * ch.M ^ (α : ℝ)).toNNReal α
          (fun z ↦ r ^ 2 * nonDivergenceOp a b c u (ch.Ψ (r • z))) B78 := by
        refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
        rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
        have hcomp := hLu_hol.comp hΨr_lip_B78.holderOnWith hΨr_map_B78
        have hd := hcomp.dist_le hx hy
        rw [Real.dist_eq, dist_eq_norm] at hd
        push_cast at hd
        rw [Real.coe_toNNReal _ hMf, Real.coe_toNNReal _ (by positivity), mul_one] at hd
        have hfac : r ^ 2 * nonDivergenceOp a b c u (ch.Ψ (r • x)) -
            r ^ 2 * nonDivergenceOp a b c u (ch.Ψ (r • y)) =
            r ^ 2 * (nonDivergenceOp a b c u (ch.Ψ (r • x)) -
              nonDivergenceOp a b c u (ch.Ψ (r • y))) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg r)]
        have hsq1 : r ^ 2 ≤ 1 := by nlinarith
        have hrpow : (r * ch.M) ^ (α : ℝ) ≤ ch.M ^ (α : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) α.coe_nonneg
        calc r ^ 2 * |nonDivergenceOp a b c u (ch.Ψ (r • x)) -
              nonDivergenceOp a b c u (ch.Ψ (r • y))|
            ≤ 1 * (Mf * (r * ch.M) ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ)) :=
              mul_le_mul hsq1 hd (abs_nonneg _) zero_le_one
          _ ≤ Mf * ch.M ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ) := by rw [one_mul]; gcongr
      have hLu_bdd : ∀ z ∈ B78, |r ^ 2 * nonDivergenceOp a b c u (ch.Ψ (r • z))| ≤ Mf :=
        fun z hz ↦ by
          rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
          have hsq1 : r ^ 2 ≤ 1 := by nlinarith
          calc r ^ 2 * |nonDivergenceOp a b c u (ch.Ψ (r • z))| ≤ 1 * Mf :=
                mul_le_mul hsq1 (hLu0 _ (hΨr_map_B78 hz)) (abs_nonneg _) zero_le_one
            _ = Mf := one_mul _
      have h := holderOnWith_mul_real_pb (S := B78) hB0 hB0 hMf (by positivity)
        (fun z _ ↦ hζ0 z) (hζH.mono (subset_univ _)) hLu_bdd hLu_comp
      refine h.mono_const (Real.toNNReal_mono ?_)
      calc B * (Mf * ch.M ^ (α : ℝ)) + B * Mf = (B * ch.M ^ (α : ℝ) + B) * Mf := by ring
        _ ≤ (B * ch.M ^ (α : ℝ) + B) * S_tot := by gcongr
    have ht2_hol : HolderOnWith (((m + 1 : ℝ) ^ 2) *
        (M_pb * (2 * (B * K_dw + B * ch.M) + (B + B * K_w)) +
          Ha_r * (2 * B * ch.M + B)) * S_tot).toNNReal α
        (fun z ↦ ∑ p, ∑ q, a_r z p q *
          (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single p 1) *
              fderiv ℝ w z (EuclideanSpace.single q 1) +
            fderiv ℝ w z (EuclideanSpace.single p 1) *
              fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single q 1) +
            w z * fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))) B78 := by
      have hpq : ∀ p q : Fin (m + 1),
          HolderOnWith ((M_pb * (2 * (B * K_dw + B * ch.M) + (B + B * K_w)) +
              Ha_r * (2 * B * ch.M + B)) * S_tot).toNNReal α
            (fun z ↦ a_r z p q *
              (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single p 1) *
                  fderiv ℝ w z (EuclideanSpace.single q 1) +
                fderiv ℝ w z (EuclideanSpace.single p 1) *
                  fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z
                    (EuclideanSpace.single q 1) +
                w z * fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))) B78 := fun p q ↦ by
        have hm1 := holderOnWith_mul_real_pb (S := B78) hB0 hB0 (by positivity) (by positivity)
          (hdζ_comp p).1 (hdζ_comp p).2 (hdw_comp q).1 (hdw_comp q).2
        have hm2 := holderOnWith_mul_real_pb (S := B78) (by positivity) (by positivity) hB0 hB0
          (hdw_comp p).1 (hdw_comp p).2 (hdζ_comp q).1 (hdζ_comp q).2
        have hm3 := holderOnWith_mul_real_pb (S := B78) hS_tot (by positivity) hB0 hB0
          (fun z hz ↦ (hw_bdd z hz).trans hM₁_le) hw_hol_S
          (hd2ζ_comp p q).1 (hd2ζ_comp p q).2
        have hbr_hol := holderOnWith_add_pb (by positivity) (by positivity)
          (holderOnWith_add_pb (by positivity) (by positivity) hm1 hm2) hm3
        have hmul := holderOnWith_mul_real_pb (S := B78) hM_pb_pos.le (by positivity)
          (by positivity) (by positivity)
          (fun z hz ↦ ha_r_bdd p q z hz.2) ((ha_r_hol_raw p q).mono inter_subset_right)
          (hbr_bdd p q) hbr_hol
        refine hmul.mono_const (Real.toNNReal_mono (le_of_eq ?_))
        ring
      have h1 : ∀ p, HolderOnWith ((m + 1 : ℝ) *
          ((M_pb * (2 * (B * K_dw + B * ch.M) + (B + B * K_w)) +
            Ha_r * (2 * B * ch.M + B)) * S_tot)).toNNReal α
          (fun z ↦ ∑ q, a_r z p q *
            (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single p 1) *
                fderiv ℝ w z (EuclideanSpace.single q 1) +
              fderiv ℝ w z (EuclideanSpace.single p 1) *
                fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (EuclideanSpace.single q 1) +
              w z * fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))) B78 := fun p ↦ by
        simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
          holderOnWith_finset_sum_pb (s := Finset.univ) (by positivity) fun q _ ↦ hpq p q
      have h2 := holderOnWith_finset_sum_pb (s := Finset.univ) (by positivity) fun p _ ↦ h1 p
      refine h2.mono_const (Real.toNNReal_mono (le_of_eq ?_))
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      ring
    have ht3_hol : HolderOnWith ((B * Hb_r + B * Mb_r + K_w * B * Mb_r) * S_tot).toNNReal α
        (fun z ↦ w z * fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (b_r z)) B78 := by
      have hdζb_hol : HolderOnWith (B * Hb_r + B * Mb_r).toNNReal α
          (fun z ↦ fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (b_r z)) B78 :=
        holderOnWith_clm_apply_pb (S := B78) hB0 hB0 (by positivity) (by positivity)
          (fun z _ ↦ hdζ0 z) (hdζH.mono (subset_univ _))
          (fun z hz ↦ hb_r_bdd_raw z hz.2) (hb_r_hol_raw.mono inter_subset_right)
      have hdζb_bdd : ∀ z ∈ B78,
          |fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z (b_r z)| ≤ B * Mb_r := fun z hz ↦
        (abs_clm_apply_le _ _).trans (mul_le_mul (hdζ0 z) (hb_r_bdd_raw z hz.2) (norm_nonneg _) hB0)
      have h := holderOnWith_mul_real_pb (S := B78) hS_tot (by positivity)
        (by positivity) (by positivity)
        (fun z hz ↦ (hw_bdd z hz).trans hM₁_le) hw_hol_S hdζb_bdd hdζb_hol
      refine h.mono_const (Real.toNNReal_mono (le_of_eq ?_))
      ring
    have ht4_hol : HolderOnWith ((B * K_w + B) * S_tot).toNNReal α
        (fun z ↦ ζ z * w z) B78 := by
      have h := holderOnWith_mul_real_pb (S := B78) hB0 hB0 hS_tot (by positivity)
        (fun z _ ↦ hζ0 z) (hζH.mono (subset_univ _))
        (fun z hz ↦ (hw_bdd z hz).trans hM₁_le) hw_hol_S
      refine h.mono_const (Real.toNNReal_mono (le_of_eq ?_))
      ring
    have h123 := holderOnWith_add_pb (by positivity) (by positivity)
      (holderOnWith_add_pb (by positivity) (by positivity) ht1_hol ht2_hol) ht3_hol
    have h1234 := holderOnWith_sub_pb (by positivity) (by positivity) h123 ht4_hol
    refine h1234.mono_const (Real.toNNReal_mono (le_of_eq ?_))
    simp only [C_hol_loc]
    ring
  have hg_hol_HS : HolderOnWith
      (C_hol_loc * S_tot + C_sup * S_tot * (8 : ℝ) ^ (α : ℝ)).toNNReal α g_fun (HalfSpace m) :=
    holderOnWith_extend_zero_of_support (by positivity) (by positivity)
      hg_zero_out hg_sup hg_hol_B78
  let g : HolderSpace α (HalfSpace m) ℝ := holderSpaceOfHolderOnWith hα g_fun
    (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hg_sup z hz) hg_hol_HS
  refine ⟨g, fun z hz ↦ by
    simp [g], ?_⟩
  refine (norm_holderSpaceOfHolderOnWith_le hα g_fun (by positivity)
    (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hg_sup z hz) hg_hol_HS).trans ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  simp only [C_g]
  exact le_of_eq (by ring)

/-- **Local boundary chart `C^{2,α}` bootstrap and quantitative estimate.** Given a standardized
`C^{2,α}` boundary chart `ch`, ellipticity constants `0 < lam ≤ Lam`, and coefficient bound
`M_coeff ≥ 0`, there exist a perturbation radius `r ∈ (0, ch.ρ / 2]` and constant `C > 0`
(depending only on `ch, m, α, lam, Lam, M_coeff`) such that every classical solution
`u ∈ C⁰(closure Ω) ∩ C²(Ω)` vanishing on `frontier Ω` with `C^{1,α}` bounds `(M₁, K₁)` and
`C^{0,α}` forcing bound `Mf` satisfies uniform `C^{2,α}` bounds
`‖D²u‖, [D²u]_α ≤ C * (Mf + M₁ + K₁)` on `ch.subDomain (r / 2) ∩ Ω`. -/
theorem exists_chart_boundary_c2alpha_bootstrap {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {lam Lam M_coeff : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M_coeff) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ ch.ρ / 2 ∧ 0 < C ∧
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
        (∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω →
        (∀ x ∈ ch.subDomain (r / 2) ∩ Ω,
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (Mf + M₁ + K₁)) ∧
        HolderOnWith (C * (Mf + M₁ + K₁)).toNNReal α
          (iteratedFDeriv ℝ 2 u) (ch.subDomain (r / 2) ∩ Ω) := by
  have hM0 : 0 ≤ ch.M := by linarith [ch.hM]
  have hMsq : 0 < ch.M ^ 2 := sq_pos_of_pos (by linarith [ch.hM])
  obtain ⟨δ₀, C_pert, hδ₀, hC_pert, hboot⟩ := exists_halfSpace_bootstrap_and_bound m hα hα1
    (lam := lam / ch.M ^ 2) (Lam := Lam * ch.M ^ 2) (div_pos hlam hMsq)
  obtain ⟨M_pb, hM_pb1, hpb⟩ := exists_pullback_coeff_bounds hα1.le ch hM
  obtain ⟨B, hB1, hζ0, hζH, hdζ0, hdζH, hd2ζ0, hd2ζH⟩ := exists_unitBump_bounds m hα1.le
  have hM_pb_pos : 0 < M_pb := by linarith
  have hB0 : 0 ≤ B := by linarith
  set r : ℝ := min (min 1 (ch.ρ / 2)) ((δ₀ / (2 * M_pb)) ^ ((α : ℝ)⁻¹) / 2)
  have hr_pos : 0 < r := lt_min (lt_min zero_lt_one (half_pos ch.hρ))
    (half_pos (Real.rpow_pos_of_pos (div_pos hδ₀ (by positivity)) _))
  have hr_le1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_leρ2 : r ≤ ch.ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_leρ : r ≤ ch.ρ := hr_leρ2.trans (by linarith [ch.hρ])
  have hr_small : M_pb * (2 * r) ^ (α : ℝ) ≤ δ₀ := by
    have h2r : 2 * r ≤ (δ₀ / (2 * M_pb)) ^ ((α : ℝ)⁻¹) := by
      have := min_le_right (min 1 (ch.ρ / 2)) ((δ₀ / (2 * M_pb)) ^ ((α : ℝ)⁻¹) / 2)
      linarith
    have hpow : (2 * r) ^ (α : ℝ) ≤ δ₀ / (2 * M_pb) := by
      calc (2 * r) ^ (α : ℝ)
          ≤ ((δ₀ / (2 * M_pb)) ^ ((α : ℝ)⁻¹)) ^ (α : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2r α.coe_nonneg
        _ = δ₀ / (2 * M_pb) := Real.rpow_inv_rpow (by positivity) (NNReal.coe_pos.mpr hα).ne'
    calc M_pb * (2 * r) ^ (α : ℝ) ≤ M_pb * (δ₀ / (2 * M_pb)) :=
          mul_le_mul_of_nonneg_left hpow hM_pb_pos.le
      _ = δ₀ / 2 := by field_simp [hM_pb_pos.ne']
      _ ≤ δ₀ := by linarith
  set C_push : ℝ :=
    r⁻¹ ^ 2 * ch.M ^ 2 + r⁻¹ * ch.M +
      (r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) * ch.M ^ (α : ℝ) * ch.M ^ 2 +
        2 * r⁻¹ ^ 2 * ch.M * (ch.M ^ 3 + 2 * ch.M) +
        (r⁻¹ ^ 2 * ch.M + 2 * r⁻¹) * ch.M +
        r⁻¹ * (ch.K : ℝ))
  have hC_push_pos : 0 < C_push := by
    have h1 : 0 < r⁻¹ ^ 2 * ch.M ^ 2 := by positivity
    have h2 : 0 ≤ r⁻¹ * ch.M +
        (r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) * ch.M ^ (α : ℝ) * ch.M ^ 2 +
          2 * r⁻¹ ^ 2 * ch.M * (ch.M ^ 3 + 2 * ch.M) +
          (r⁻¹ ^ 2 * ch.M + 2 * r⁻¹) * ch.M +
          r⁻¹ * (ch.K : ℝ)) := by positivity
    linarith
  set Ha_r : ℝ := M_pb * (2 * r) ^ (α : ℝ)
  set Mb_r : ℝ := r * M_pb
  set Hb_r : ℝ := r * M_pb * (2 * r) ^ (α : ℝ)
  set K_w : ℝ := ch.M + 2
  set K_dw : ℝ := ch.M ^ (α : ℝ) + ch.M ^ 2 + 2 * ch.M
  set C_sup : ℝ := B + ((m + 1 : ℝ) ^ 2) * (M_pb * (2 * B * ch.M + B)) + B * Mb_r + B
  set C_hol_loc : ℝ :=
    (B * ch.M ^ (α : ℝ) + B) +
      ((m + 1 : ℝ) ^ 2) *
        (M_pb * (2 * (B * K_dw + B * ch.M) + (B + B * K_w)) +
          Ha_r * (2 * B * ch.M + B)) +
      (B * Hb_r + B * Mb_r + K_w * B * Mb_r) + (B * K_w + B)
  set C_g : ℝ := C_sup + (C_hol_loc + C_sup * (8 : ℝ) ^ (α : ℝ))
  have hC_g_pos : 0 < C_g := by
    have : 0 < B := by linarith
    have : 0 ≤ ((m + 1 : ℝ) ^ 2) * (M_pb * (2 * B * ch.M + B)) + B * Mb_r + B := by positivity
    have : 0 ≤ C_hol_loc + C_sup * (8 : ℝ) ^ (α : ℝ) := by positivity
    linarith
  set C_final : ℝ := C_push * (C_pert * C_g)
  refine ⟨r, C_final, hr_pos, hr_leρ2, by positivity, ?_⟩
  intro a b c u M₁ Mf K₁ hEll ha hb hc hc_nonpos hM₁ hMf
    hu_cont hu_cd hu_bdry hu0 hdu0 hdu_hol hLu0 hLu_hol
  obtain ⟨ha_pb, hb_pb, hc_pb⟩ := hpb ha hb hc
  obtain ⟨hA₀_lo, hA₀_hi, hEll_r, hc_r_nonpos, ha_r_bdd, ha_r_hol_raw, ha_r_osc, ha_r_hol,
    hb_r_bdd_raw, hb_r_bdd, hb_r_hol_raw, hb_r_hol, hc_r_bdd, hc_r_hol⟩ :=
    chart_rescaled_coeffs hα1 ch hM_pb_pos hδ₀ hr_pos hr_le1 hr_leρ hr_small hEll hc_nonpos
      ha_pb hb_pb hc_pb
  obtain ⟨hv_cont, hv_cd, hv_bdry, hv_bdd, _, hv_pde⟩ :=
    chart_cutoff_pde hΩ ch hr_pos hr_leρ hM₁ hu_cont hu_cd hu_bdry hu0 (a := a) (b := b) (c := c)
  obtain ⟨g, hg_eq, hg_norm⟩ :=
    chart_rhs_holder_bound hα hα1 hΩ ch hM_pb_pos hB1 hr_pos hr_le1 hr_leρ hM₁ hMf
      hζ0 hζH hdζ0 hdζH hd2ζ0 hd2ζH ha_r_bdd ha_r_hol_raw hb_r_bdd_raw hb_r_hol_raw
      hu_cd hu0 hdu0 hdu_hol hLu0 hLu_hol (c := c)
  obtain ⟨u_hs, hv_eq_u, hu_hs_norm⟩ := hboot hA₀_lo hA₀_hi hEll_r hc_r_nonpos
    ha_r_osc ha_r_hol hb_r_bdd hb_r_hol hc_r_bdd hc_r_hol g hv_cont hv_cd hv_bdry hv_bdd
    (fun z hz ↦ by rw [hv_pde z hz, ← hg_eq z hz])
  have hu_hs_bound : ‖u_hs‖ ≤ C_pert * C_g * (Mf + M₁ + (K₁ : ℝ)) :=
    hu_hs_norm.trans (by
      calc C_pert * ‖g‖ ≤ C_pert * (C_g * (Mf + M₁ + (K₁ : ℝ))) :=
            mul_le_mul_of_nonneg_left hg_norm hC_pert.le
        _ = C_pert * C_g * (Mf + M₁ + (K₁ : ℝ)) := by ring)
  have hu_eq_half : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2) ∩ HalfSpace m,
      u (ch.Ψ (r • z)) = u_hs z := fun z hz ↦ by
    have h1 := hv_eq_u z (subset_closure hz.2)
    have hζ1 : (unitBump m : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z = 1 :=
      (unitBump m).one_of_mem_closedBall (ball_subset_closedBall hz.1)
    simpa only [hζ1, one_mul] using h1
  obtain ⟨hpush_sup, hpush_hol⟩ :=
    pushforward_c2alpha_from_halfSpace hα1.le hΩ.isOpen ch hr_pos hu_eq_half
  have hscale_bound : C_push * ‖u_hs‖ ≤ C_final * (Mf + M₁ + (K₁ : ℝ)) := by
    calc C_push * ‖u_hs‖ ≤ C_push * (C_pert * C_g * (Mf + M₁ + (K₁ : ℝ))) :=
          mul_le_mul_of_nonneg_left hu_hs_bound hC_push_pos.le
      _ = C_final * (Mf + M₁ + (K₁ : ℝ)) := by simp only [C_final]; ring
  exact ⟨fun x hx ↦ (hpush_sup x hx).trans hscale_bound,
    hpush_hol.mono_const (Real.toNNReal_mono hscale_bound)⟩

end TauCeti.PDE
