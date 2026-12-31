/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Limit
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Concentration
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Boundary
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Geometry
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.DimZero
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall

/-!
# Lam–Lou, Proposition 1.3.17 and Remark 1.3.18

The normalized principal eigenfunction `φ_1` (`sup_Ω φ_1 = 1`) of (1.37) tends to `0` locally
uniformly in `Ω_0 = {x ∈ Ω̄ : c(x) < sup_Ω c}` as `d → 0+`:
* at points of `Ω ∩ Ω_0`: `Concentration.eventually_lt_of_mem_interior`;
* at points `x_0 ∈ ∂Ω ∩ Ω_0` (`eventually_lt_of_mem_frontier`): the barrier
  `e^{k(|x − x_c|² − ρ²)}` centred at `x_c = x_0 + ε ν(x_0)` (the book's `x_0 − ε n_0`) with
  `ρ = 2ε`, compared with `φ_1` on `Ω̄ ∩ B_ρ(x_c)` by `Boundary.le_exp_of_frontier_sign`; for `ε`
  small the sign condition `n(z) · (z − x_c) ≥ 0` on `∂Ω ∩ B_ρ(x_c)` follows from
  `Geometry.exists_inner_normal_bounds`.
Remark 1.3.18 follows by compactness.

## Main statements

* `lamlou_prop_1_3_17_internal`
* `lamlou_rem_1_3_18_internal`
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ReactionDiffusionLib.LamLou.Internal.SmallDiffusion

open ReactionDiffusionLib.GilbargTrudinger TauCeti.PDE

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- **Decay near points of `∂Ω ∩ Ω_0`.** -/
theorem eventually_lt_of_mem_frontier (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω)
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ContinuousOn c (closure Ω))
    (hp0 : ∀ x ∈ frontier Ω, 0 ≤ p0 x) {μ1 : ℝ → ℝ}
    (hμ1 : ∀ ε > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), μ1 d < -sSup (c '' Ω) + ε)
    {φ1 : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ1 : ∀ d : ℝ, 0 < d → IsObliqueStrongSolution Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (φ1 d) (fun x => μ1 d * φ1 d x))
    (hφ0 : ∀ d : ℝ, 0 < d → ∀ x ∈ closure Ω, 0 ≤ φ1 d x)
    (hφ1_le : ∀ d : ℝ, 0 < d → ∀ x ∈ closure Ω, φ1 d x ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ frontier Ω) (hcx₀ : c x₀ < sSup (c '' Ω)) :
    ∃ r > 0, ∀ ε > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ x ∈ ball x₀ r ∩ closure Ω, φ1 d x < ε := by
  have hΩb := hΩ.isSmoothBoundedDomain
  obtain ⟨r₀, hr₀, C, hC0, hG⟩ := exists_inner_normal_bounds hΩb hx₀
  have hν1 : ‖inwardUnitNormal Ω x₀‖ = 1 := (exists_ball_subset_of_isSmoothBoundedDomain hΩb hx₀).1
  set ν₀ := inwardUnitNormal Ω x₀ with hν₀
  set S := sSup (c '' Ω) with hS
  set δ := (S - c x₀) / 3 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hx₀cl : x₀ ∈ closure Ω := frontier_subset_closure hx₀
  obtain ⟨η, hη, hηc⟩ := Metric.continuousWithinAt_iff.1 (hc x₀ hx₀cl) δ hδ
  set r := min (min r₀ η) (1 / (8 * (C + 1))) with hrdef
  have hr : 0 < r := lt_min (lt_min hr₀ hη) (by positivity)
  have hrr₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hrη : r ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hrC : C * r ≤ 1 / 8 := by
    have h1 : r ≤ 1 / (8 * (C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  set e := r / 3 with he
  have he0 : 0 < e := by positivity
  set xc := x₀ + e • ν₀ with hxc
  set ρ := 2 * e with hρ
  have hρ0 : 0 < ρ := by positivity
  have hnorm_e : ‖e • ν₀‖ = e := by rw [norm_smul, hν1, mul_one, Real.norm_of_nonneg he0.le]
  have hball : ball xc ρ ⊆ ball x₀ r := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have : x - x₀ = (x - xc) + e • ν₀ := by rw [hxc]; abel
    calc ‖x - x₀‖ ≤ ‖x - xc‖ + ‖e • ν₀‖ := by rw [this]; exact norm_add_le _ _
      _ < r := by rw [hnorm_e]; linarith
  -- the sign condition
  have hsign : ∀ z ∈ frontier Ω ∩ ball xc ρ, 0 ≤ ⟪-inwardUnitNormal Ω z, z - xc⟫ := by
    intro z hz
    have hzr : z ∈ ball x₀ r₀ := ball_subset_ball hrr₀ (hball hz.2)
    obtain ⟨h1, h2⟩ := hG z ⟨hz.1, hzr⟩
    have h3 := h1 x₀ ⟨hx₀cl, mem_ball_self hr₀⟩
    have hdz : ‖x₀ - z‖ < r := by
      have := hball hz.2; rw [mem_ball, dist_eq_norm] at this; rwa [norm_sub_rev]
    have e1 : ⟪-inwardUnitNormal Ω z, z - xc⟫ =
        ⟪inwardUnitNormal Ω z, x₀ - z⟫ + e * ⟪inwardUnitNormal Ω z, ν₀⟫ := by
      rw [hxc, inner_neg_left, ← inner_neg_right, neg_sub, add_sub_right_comm, inner_add_right,
        real_inner_smul_right]
    rw [e1]
    have h4 : C * ‖x₀ - z‖ ^ 2 ≤ C * r * r := by
      have : ‖x₀ - z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdz.le 2
      nlinarith
    have h5 : C * r * r ≤ r / 8 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h2 he0.le
    linarith
  -- `c + μ_1 ≤ −δ` near `x_0`
  have hcb : ∀ x ∈ closure Ω ∩ ball xc ρ, c x ≤ S - 2 * δ := fun x hx => by
    have hd := hηc hx.1 (lt_of_lt_of_le (hball hx.2) hrη)
    rw [Real.dist_eq] at hd
    have := le_abs_self (c x - c x₀)
    rw [hδdef] at ⊢
    rw [hδdef] at hd
    linarith
  refine ⟨e / 2, by positivity, fun ε hε => ?_⟩
  set k := max 0 (-(4 * Real.log ε) / (7 * e ^ 2)) + 1 with hkdef
  have hk0 : 0 ≤ k := by positivity
  have hkε : Real.exp (-(7 * k * e ^ 2 / 4)) < ε := by
    rw [← Real.exp_log hε, Real.exp_lt_exp]
    have h1 : -(4 * Real.log ε) / (7 * e ^ 2) < k := by
      rw [hkdef]; linarith [le_max_right 0 (-(4 * Real.log ε) / (7 * e ^ 2))]
    rw [div_lt_iff₀ (by positivity)] at h1
    nlinarith
  set B := 4 * k ^ 2 * ρ ^ 2 + 2 * k * N with hB
  have hB0 : 0 ≤ B := by positivity
  have hev : Iio (δ / (B + 1)) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev, hμ1 δ hδ] with d hd hd' hμd
  have hd0 : (0 : ℝ) < d := hd
  have hdB : d * B ≤ δ := by
    rw [mem_Iio, lt_div_iff₀ (by positivity)] at hd'
    nlinarith
  have hδ' : ∀ x ∈ Ω ∩ ball xc ρ, c x + μ1 d ≤ -δ := fun x hx => by
    linarith [hcb x ⟨subset_closure hx.1, hx.2⟩]
  have hest := le_exp_of_frontier_sign hN hΩ hd0 hc hp0 (hφ1 d hd0) (hφ0 d hd0) (hφ1_le d hd0)
    hδ hδ' hk0 hdB hsign
  intro x hx
  have hxc' : ‖x - xc‖ < 3 * e / 2 := by
    have h1 := mem_ball.1 hx.1
    rw [dist_eq_norm] at h1
    have : x - xc = (x - x₀) - e • ν₀ := by rw [hxc]; abel
    calc ‖x - xc‖ ≤ ‖x - x₀‖ + ‖e • ν₀‖ := by rw [this]; exact norm_sub_le _ _
      _ < 3 * e / 2 := by rw [hnorm_e]; linarith
  have hxb : x ∈ ball xc ρ := by rw [mem_ball, dist_eq_norm]; linarith
  refine lt_of_le_of_lt (hest x ⟨hx.2, hxb⟩) (lt_of_le_of_lt ?_ hkε)
  rw [Real.exp_le_exp]
  have h1 : ‖x - xc‖ ^ 2 ≤ (3 * e / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxc'.le 2
  rw [hρ]
  nlinarith

/-- **Lam–Lou, Proposition 1.3.17**, with the hypotheses of `lamlou_prop_1_3_17`. -/
theorem lamlou_prop_1_3_17_internal (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω))
    (hp0_nonneg : ∀ x ∈ closure Ω, 0 ≤ p0 x)
    {μ1 : ℝ → ℝ} {φ1 : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hμ1 : ∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (μ1 d))
    (hφ1 : ∀ d : ℝ, 0 < d → IsObliqueStrongSolution Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (φ1 d) (fun x => μ1 d * φ1 d x))
    (hφ1_pos : ∀ d : ℝ, 0 < d → ∀ x ∈ Ω, 0 < φ1 d x)
    (hφ1_sup : ∀ d : ℝ, 0 < d → sSup (φ1 d '' Ω) = 1) :
    TendstoLocallyUniformlyOn φ1 (fun _ => 0) (𝓝[>] 0)
      {x | x ∈ closure Ω ∧ c x < sSup (c '' Ω)} := by
  have hΩbd : Bornology.IsBounded Ω := hΩ.isSmoothBoundedDomain.isBounded
  obtain ⟨K, hK⟩ := hc
  have hcc : ContinuousOn c (closure Ω) := hK.continuousOn hα
  have hp0 : ∀ x ∈ frontier Ω, 0 ≤ p0 x := fun x hx => hp0_nonneg x (frontier_subset_closure hx)
  have hlim := (neg_sSup_le_and_tendsto hΩ hcc hp0 (μ1 := μ1) fun d hd => by
    obtain ⟨φ, hφ, hpos, -⟩ := hμ1 d hd
    exact ⟨φ, hφ, hpos⟩).2
  have hμ : ∀ ε > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), μ1 d < -sSup (c '' Ω) + ε := fun ε hε =>
    (tendsto_order.1 hlim).2 _ (by linarith)
  have hφ0 : ∀ d : ℝ, 0 < d → ∀ x ∈ closure Ω, 0 ≤ φ1 d x := fun d hd =>
    StrongMax.nonneg_on_closure (hφ1 d hd).1 fun x hx => (hφ1_pos d hd x hx).le
  have hφ1_le : ∀ d : ℝ, 0 < d → ∀ x ∈ closure Ω, φ1 d x ≤ 1 := fun d hd =>
    le_one_of_sSup_eq hΩbd (hφ1 d hd).1 (hφ1_sup d hd)
  refine tendstoLocallyUniformlyOn_of_bdry hΩ hcc hμ hφ1 hφ1_pos hφ1_sup fun x₀ hx₀ hcx₀ => ?_
  rcases Nat.eq_zero_or_pos N with hN | hN
  · -- dimension zero: `∂Ω = ∅`
    subst hN
    have hΩu : Ω = univ := PrincipalEigen.eq_univ_dim_zero
      (isSmoothConnectedDomain_iff.1 hΩ).2.nonempty
    rw [hΩu, frontier_univ] at hx₀
    exact absurd hx₀ (notMem_empty _)
  obtain ⟨r, hr, hdec⟩ := eventually_lt_of_mem_frontier hN hΩ hcc hp0 hμ hφ1 hφ0 hφ1_le hx₀
    hcx₀
  refine ⟨ball x₀ r, ball_mem_nhds x₀ hr, fun ε hε => ?_⟩
  filter_upwards [hdec ε hε, self_mem_nhdsWithin] with d hd hd0
  intro x hx
  rw [abs_of_nonneg (hφ0 d hd0 x hx.2)]
  exact hd x hx

/-- **Lam–Lou, Remark 1.3.18**, with the hypotheses of `lamlou_rem_1_3_18`. -/
theorem lamlou_rem_1_3_18_internal (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω))
    (hp0_nonneg : ∀ x ∈ closure Ω, 0 ≤ p0 x)
    {μ1 : ℝ → ℝ} {φ1 : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hμ1 : ∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (μ1 d))
    (hφ1 : ∀ d : ℝ, 0 < d → IsObliqueStrongSolution Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (φ1 d) (fun x => μ1 d * φ1 d x))
    (hφ1_pos : ∀ d : ℝ, 0 < d → ∀ x ∈ Ω, 0 < φ1 d x)
    (hφ1_sup : ∀ d : ℝ, 0 < d → sSup (φ1 d '' Ω) = 1) :
    ∀ δ : ℝ, 0 < δ → TendstoUniformlyOn φ1 (fun _ => 0) (𝓝[>] 0)
      {x | x ∈ closure Ω ∧ c x ≤ sSup (c '' Ω) - δ} := by
  obtain ⟨K, hK⟩ := hc
  exact tendstoUniformlyOn_of_tendstoLocallyUniformlyOn hΩ.isSmoothBoundedDomain.isBounded
    (hK.continuousOn hα)
    (lamlou_prop_1_3_17_internal hΩ hα ⟨K, hK⟩ hp0_nonneg hμ1 hφ1 hφ1_pos hφ1_sup)

end ReactionDiffusionLib.LamLou.Internal.SmallDiffusion

end
