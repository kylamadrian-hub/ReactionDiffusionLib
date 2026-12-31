/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.SysPerturb
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.ObliqueWeight
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A smooth positive super-vector field with an oblique boundary inequality

For the lower bound in Lam–Lou, Theorem 3.2.8 (p. 66), the book builds a supersolution from the
Perron–Frobenius vector field of `c(x)` (implicit function theorem, `c ∈ C²`, `c(x)`
irreducible) plus a boundary layer `Aδ⁻²(δ − d(x))³₊` (distance function). Here, for a
continuous matrix field `D` on `Ω̄` with positive local super-vectors (`D(x₀) v < M v`), we take
* `W = ∑ᵢ χᵢ vᵢ`, a finite sum of smooth bumps `χᵢ` times the local super-vectors (the inequality
  `D(x) v ≤ M v` is preserved by nonnegative combinations, so no continuity of the Perron vector
  is needed), and
* `w = e^{Aρ} W`, with `ρ` of `ObliqueProblem.exists_contDiff_fderiv_eq_mul_inner` (its
  differential on `∂Ω` is a positive multiple of the outward normal): the scalar weight keeps
  `D(x) w ≤ M w` and makes `p_k · ∇w_k + p_k⁰ w_k ≥ 0` on `∂Ω` for `A` large.

## Main statements

* `exists_boundary_rho`, `exists_smooth_supervector`, `exists_super_field`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open Metric Set Filter Topology TauCeti.PDE
open scoped RealInnerProductSpace ContDiff NNReal

variable {N K : ℕ}

/-- A `C²` function whose derivative along every `p_k` is bounded below by a positive constant
on `∂Ω`. -/
theorem exists_boundary_rho {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothConnectedDomain Ω)
    {p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hpc : ∀ k, ContinuousOn (p k) (frontier Ω))
    (hpn : ∀ k, ∀ z ∈ frontier Ω, 0 < ⟪p k z, -inwardUnitNormal Ω z⟫) :
    ∃ ρ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 2 ρ ∧ ∃ c > 0, ∀ k, ∀ z ∈ frontier Ω,
      c ≤ fderiv ℝ ρ z (p k z) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ => 0, contDiff_const, 1, one_pos, fun k z hz => ?_⟩
    exfalso
    have hsing : ∀ x z : EuclideanSpace ℝ (Fin 0), x = z := fun x z ↦
      PiLp.ext fun i ↦ i.elim0
    obtain ⟨x₁, hx₁⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
    have hU : Ω = univ := eq_univ_of_forall fun x => hsing x₁ x ▸ hx₁
    rw [hU, frontier_univ] at hz
    exact hz
  obtain ⟨ρ, hρ, c0, hc0, hρz⟩ := ObliqueProblem.exists_contDiff_fderiv_eq_mul_inner
    (Comparison.isC2AlphaDomain_of_smooth hΩ hN)
  have hfc : IsCompact (frontier Ω) :=
    (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded.isCompact_closure.of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  have hpos : ∀ k, ∀ z ∈ frontier Ω, 0 < fderiv ℝ ρ z (p k z) := fun k z hz => by
    obtain ⟨s, hs, hsv⟩ := hρz z hz
    rw [hsv]
    exact mul_pos (hc0.trans_le hs) (hpn k z hz)
  have hcont : ∀ k, ContinuousOn (fun z => fderiv ℝ ρ z (p k z)) (frontier Ω) := fun k =>
    (hρ.continuous_fderiv (by norm_num)).continuousOn.clm_apply (hpc k)
  have hk : ∀ k, ∃ c > 0, ∀ z ∈ frontier Ω, c ≤ fderiv ℝ ρ z (p k z) := fun k => by
    rcases (frontier Ω).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => by rw [he] at hz; exact hz.elim⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hfc.exists_isMinOn hne (hcont k)
      exact ⟨_, hpos k z₀ hz₀, fun z hz => hmin hz⟩
  choose c hc hcle using hk
  obtain ⟨c₁, hc₁, hle⟩ := exists_pos_le_of_pos c hc
  exact ⟨ρ, hρ, c₁, hc₁, fun k z hz => (hle k).trans (hcle k z hz)⟩

/-- **A smooth positive super-vector field.** If every point of a compact set `S` has a positive
vector `v` and a radius `r` with `∑_l D(y)_{kl} v_l < M v_k` for `y ∈ S ∩ B_r(x₀)`, then some
`W ∈ C^∞(ℝᴺ)^K` is positive on `S` with `∑_l D(y)_{kl} W_l(y) ≤ M W_k(y)` on `S`. -/
theorem exists_smooth_supervector {S : Set (EuclideanSpace ℝ (Fin N))} (hS : IsCompact S)
    {D : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ} {M : ℝ}
    (hloc : ∀ x₀ ∈ S, ∃ v : Fin K → ℝ, (∀ k, 0 < v k) ∧ ∃ r > 0, ∀ y ∈ S, dist y x₀ < r →
      ∀ k, ∑ l, D y k l * v l < M * v k) :
    ∃ W : Fin K → EuclideanSpace ℝ (Fin N) → ℝ, (∀ k, ContDiff ℝ 2 (W k)) ∧
      (∀ k, ∀ y ∈ S, 0 < W k y) ∧ ∀ k, ∀ y ∈ S, ∑ l, D y k l * W l y ≤ M * W k y := by
  choose! v hv r hr hvr using hloc
  obtain ⟨t, htS, hcover⟩ := hS.elim_nhds_subcover (fun x => ball x (r x / 2))
    fun x hx => ball_mem_nhds x (half_pos (hr x hx))
  let χ : t → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := fun x =>
    ⟨r x / 2, r x, half_pos (hr x (htS x x.2)), half_lt_self (hr x (htS x x.2))⟩
  let W : Fin K → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun k y => ∑ x : t, χ x (y - x) * v x k
  have hχ0 : ∀ x : t, ∀ y, 0 ≤ χ x (y - x) := fun x y => (χ x).nonneg
  refine ⟨W, fun k => ?_, fun k y hy => ?_, fun k y hy => ?_⟩
  · exact ContDiff.sum fun x _ =>
      (((χ x).contDiff).comp (contDiff_id.sub contDiff_const)).mul contDiff_const
  · obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcover hy)
    have h1 : χ ⟨x, hxt⟩ (y - x) = 1 := (χ ⟨x, hxt⟩).one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact (mem_ball.1 hyx).le)
    have h2 : χ ⟨x, hxt⟩ (y - x) * v x k ≤ W k y :=
      Finset.single_le_sum (f := fun x : t => χ x (y - x) * v x k)
        (fun x _ => mul_nonneg (hχ0 x y) (hv x (htS x x.2) k).le) (Finset.mem_univ _)
    rw [h1, one_mul] at h2
    exact (hv x (htS x hxt) k).trans_le h2
  · have e : ∑ l, D y k l * W l y = ∑ x : t, χ x (y - x) * ∑ l, D y k l * v x l := by
      simp only [W, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => by ring
    rw [e, show M * W k y = ∑ x : t, χ x (y - x) * (M * v x k) by
      simp only [W, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h0 : χ x (y - x) = 0
    · rw [h0, zero_mul, zero_mul]
    · have hmem : y - x ∈ Function.support (χ x) := h0
      rw [(χ x).support_eq, mem_ball, dist_zero_right, ← dist_eq_norm] at hmem
      exact mul_le_mul_of_nonneg_left (hvr x (htS x x.2) y hy hmem k).le (hχ0 x y)

/-- **A smooth positive super-vector field with the oblique boundary inequality.** -/
theorem exists_super_field {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothConnectedDomain Ω)
    {D : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ} {M : ℝ}
    (hloc : ∀ x₀ ∈ closure Ω, ∃ v : Fin K → ℝ, (∀ k, 0 < v k) ∧ ∃ r > 0,
      ∀ y ∈ closure Ω, dist y x₀ < r → ∀ k, ∑ l, D y k l * v l < M * v k)
    {p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    (hpc : ∀ k, ContinuousOn (p k) (frontier Ω))
    (hpn : ∀ k, ∀ z ∈ frontier Ω, 0 < ⟪p k z, -inwardUnitNormal Ω z⟫)
    (hp0 : ∀ k, ∀ z ∈ frontier Ω, 0 ≤ p0 k z) :
    ∃ w : Fin K → EuclideanSpace ℝ (Fin N) → ℝ, (∀ k, ContDiff ℝ 2 (w k)) ∧
      (∀ k, ∀ y ∈ closure Ω, 0 < w k y) ∧
      (∀ k, ∀ y ∈ closure Ω, ∑ l, D y k l * w l y ≤ M * w k y) ∧
      ∀ k, ∀ z ∈ frontier Ω, 0 ≤ fderiv ℝ (w k) z (p k z) + p0 k z * w k z := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hcpt := hΩb.isBounded.isCompact_closure
  have hfc : IsCompact (frontier Ω) :=
    hcpt.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨W, hW2, hWpos, hWsup⟩ := exists_smooth_supervector hcpt hloc
  obtain ⟨ρ, hρ, c, hc, hρc⟩ := exists_boundary_rho hΩ hpc hpn
  -- bounds on the boundary
  have hb : ∀ k, ∃ B ≥ 0, ∀ z ∈ frontier Ω,
      |fderiv ℝ (W k) z (p k z)| ≤ B * (c * W k z) := fun k => by
    rcases (frontier Ω).eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, fun z hz => by rw [he] at hz; exact hz.elim⟩
    have hq : ContinuousOn (fun z => |fderiv ℝ (W k) z (p k z)| / (c * W k z)) (frontier Ω) :=
      (((hW2 k).continuous_fderiv (by norm_num)).continuousOn.clm_apply (hpc k)).abs.div
        (continuousOn_const.mul (hW2 k).continuous.continuousOn) fun z hz =>
          (mul_pos hc (hWpos k z (frontier_subset_closure hz))).ne'
    obtain ⟨z₀, hz₀, hmax⟩ := hfc.exists_isMaxOn hne hq
    refine ⟨|fderiv ℝ (W k) z₀ (p k z₀)| / (c * W k z₀),
      div_nonneg (abs_nonneg _) (mul_pos hc (hWpos k z₀ (frontier_subset_closure hz₀))).le,
      fun z hz => ?_⟩
    have h1 := hmax hz
    have h2 : 0 < c * W k z := mul_pos hc (hWpos k z (frontier_subset_closure hz))
    simp only [mem_ofPred_eq] at h1
    rwa [div_le_iff₀ h2] at h1
  choose B hB0 hBle using hb
  set A := ∑ k, B k with hA
  have hBA : ∀ k, B k ≤ A := fun k => Finset.single_le_sum (f := B) (fun k _ => hB0 k)
    (Finset.mem_univ k)
  have hexp : ContDiff ℝ 2 fun y => Real.exp (A * ρ y) :=
    Real.contDiff_exp.comp (contDiff_const.mul hρ)
  refine ⟨fun k y => Real.exp (A * ρ y) * W k y, fun k => hexp.mul (hW2 k),
    fun k y hy => mul_pos (Real.exp_pos _) (hWpos k y hy), fun k y hy => ?_, fun k z hz => ?_⟩
  · have e : ∑ l, D y k l * (Real.exp (A * ρ y) * W l y) =
        Real.exp (A * ρ y) * ∑ l, D y k l * W l y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (hWsup k y hy) (Real.exp_pos (A * ρ y)).le
    linarith
  · have hρd : HasFDerivAt ρ (fderiv ℝ ρ z) z :=
      ((hρ.differentiable (by norm_num)) z).hasFDerivAt
    have hWd : HasFDerivAt (W k) (fderiv ℝ (W k) z) z :=
      (((hW2 k).differentiable (by norm_num)) z).hasFDerivAt
    have hd := ((hρd.const_mul A).exp).mul hWd
    have hd' : HasFDerivAt (fun y => Real.exp (A * ρ y) * W k y) _ z := hd
    change 0 ≤ fderiv ℝ (fun y => Real.exp (A * ρ y) * W k y) z (p k z) +
      p0 k z * (Real.exp (A * ρ z) * W k z)
    rw [hd'.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have hWz := hWpos k z (frontier_subset_closure hz)
    have h1 := hBle k z hz
    have h2 := hρc k z hz
    have h3 := hp0 k z hz
    have he := Real.exp_pos (A * ρ z)
    have h4 : 0 ≤ fderiv ℝ (W k) z (p k z) + W k z * (A * fderiv ℝ ρ z (p k z)) := by
      have h5 : B k * (c * W k z) ≤ A * (c * W k z) :=
        mul_le_mul_of_nonneg_right (hBA k) (by positivity)
      have h6 : A * (c * W k z) ≤ W k z * (A * fderiv ℝ ρ z (p k z)) := by
        have : 0 ≤ A := (hB0 k).trans (hBA k)
        nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg this hWz.le)]
      linarith [neg_abs_le (fderiv ℝ (W k) z (p k z))]
    have h7 : 0 ≤ p0 k z * (Real.exp (A * ρ z) * W k z) := by positivity
    have h8 := mul_nonneg he.le h4
    nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
