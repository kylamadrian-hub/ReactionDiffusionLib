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
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Holder
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.DimZero
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContRep

/-!
# The small-diffusion limit of the principal eigenvalue (Lam–Lou, Proposition 1.3.16)

For `−dΔφ − cφ = μφ` in `Ω`, `n · ∇φ + p_0 φ = 0` on `∂Ω` (Lam–Lou, (1.37)), with `p_0 ≥ 0`:
* (1.42) `μ_1 ≥ −sup_Ω c` (`EigenBounds.neg_le_of_isObliqueStrongSolution`);
* (1.43) `μ_1 → −sup_Ω c` as `d → 0+`: by the upper bound `μ_1 ≤ d (N + 4)² / r² − inf_{B_r} c`
  (`EigenBounds.le_of_closedBall_subset`) at a point `x_0` where `c` is nearly maximal, as in the
  book ("Taking lim sup as `d → 0`, and then sending `r → 0`"). In dimension `N = 0`,
  `μ_1 = −c(0)` for every `d`.

## Main statements

* `neg_sSup_le_and_tendsto`: (1.42), (1.43) for `c` continuous on `Ω̄`
* `lamlou_prop_1_3_16_internal`: the statement of `lamlou_prop_1_3_16`
-/

public section

open MeasureTheory Metric Set Filter
open scoped NNReal Topology

namespace ReactionDiffusionLib.LamLou.Internal.SmallDiffusion

open ReactionDiffusionLib.GilbargTrudinger TauCeti.PDE

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- Strong solutions only see `c` in `Ω`. -/
theorem isObliqueStrongSolution_congr_c (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c g p0 u f : EuclideanSpace ℝ (Fin N) → ℝ} (hcg : EqOn c g Ω)
    (h : IsObliqueStrongSolution Ω a b c p p0 u f) : IsObliqueStrongSolution Ω a b g p p0 u f := by
  obtain ⟨h1, Du, D2u, h2, h3, h4, h5⟩ := h
  refine ⟨h1, Du, D2u, h2, h3, ?_, h5⟩
  filter_upwards [h4, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  rw [← hx]
  simp only [strongOp, hcg hxΩ]

/-- `c` continuous on the compact `Ω̄` is bounded above on `Ω`. -/
theorem bddAbove_image (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc : ContinuousOn c (closure Ω)) : BddAbove (c '' Ω) :=
  ((hΩ.isSmoothBoundedDomain.isBounded.isCompact_closure.image_of_continuousOn hc).bddAbove).mono
    (image_mono subset_closure)

/-- **(1.42) and (1.43)** for `c` continuous on `Ω̄`, with the principal eigenvalue replaced by
any `μ_1(d)` having a strong eigenfunction positive on `Ω̄`. -/
theorem neg_sSup_le_and_tendsto (hΩ : IsSmoothConnectedDomain Ω)
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ContinuousOn c (closure Ω))
    (hp0 : ∀ x ∈ frontier Ω, 0 ≤ p0 x) {μ1 : ℝ → ℝ}
    (hμ1 : ∀ d : ℝ, 0 < d → ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
        (fun x => -inwardUnitNormal Ω x) p0 φ (fun x => μ1 d * φ x) ∧
        ∀ x ∈ closure Ω, 0 < φ x) :
    (∀ d : ℝ, 0 < d → -sSup (c '' Ω) ≤ μ1 d) ∧
      Tendsto μ1 (𝓝[>] 0) (𝓝 (-sSup (c '' Ω))) := by
  have hΩo : IsOpen Ω := hΩ.isSmoothBoundedDomain.isOpen
  have hne : Ω.Nonempty := (isSmoothConnectedDomain_iff.1 hΩ).2.nonempty
  have hbdd := bddAbove_image hΩ hc
  set S := sSup (c '' Ω) with hS
  have hcS : ∀ x ∈ Ω, c x ≤ S := fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩
  have hlow : ∀ d : ℝ, 0 < d → -S ≤ μ1 d := by
    intro d hd
    obtain ⟨φ, hφ, hpos⟩ := hμ1 d hd
    exact neg_le_of_isObliqueStrongSolution hΩ continuousOn_const continuousOn_const hc
      (ell_smul_one hd) (inner_normal_pos hΩ) hp0 hφ hpos hcS
  refine ⟨hlow, tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact lt_of_lt_of_le ha' (hlow d hd)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · -- dimension zero: `μ_1(d) = −c(0) = −S`
    subst hN
    have hΩu : Ω = univ := PrincipalEigen.eq_univ_dim_zero hne
    have hS0 : S = c 0 := by
      rw [hS, hΩu, show (univ : Set (EuclideanSpace ℝ (Fin 0))) = {0} from
        eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun x _ => PrincipalEigen.eq_zero_dim_zero x⟩,
        image_singleton, csSup_singleton]
    filter_upwards [self_mem_nhdsWithin] with d hd
    obtain ⟨φ, hφ, hpos⟩ := hμ1 d hd
    have h1 := (PrincipalEigen.isObliqueStrongSolution_dim_zero_iff hΩu _ _).1 hφ
    have h2 : 0 < φ 0 := hpos 0 (by rw [hΩu, closure_univ]; exact mem_univ _)
    have h3 : μ1 d = -c 0 := by
      have : (μ1 d + c 0) * φ 0 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h h2.ne'
    rw [h3, ← hS0]
    exact ha'
  -- `N ≥ 1`
  set ε := a' + S with hε
  have hε0 : 0 < ε := by linarith
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hcx₀⟩ := exists_lt_of_lt_csSup (hne.image c)
    (show S - ε / 3 < S by linarith)
  have hcont : ContinuousAt c x₀ :=
    hc.continuousAt (mem_of_superset (hΩo.mem_nhds hx₀) subset_closure)
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hcont (ε / 3) (by positivity)
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 hΩo x₀ hx₀
  set r := min δ ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrρ : r < ρ := by rw [hr]; linarith [min_le_right δ ρ]
  have hrδ : r < δ := by rw [hr]; linarith [min_le_left δ ρ]
  have hball : closedBall x₀ r ⊆ Ω := (closedBall_subset_ball hrρ).trans hρΩ
  have hm : ∀ x ∈ ball x₀ r, c x₀ - ε / 3 ≤ c x := fun x hx => by
    have h := hδc (lt_trans (mem_ball.1 hx) hrδ)
    rw [Real.dist_eq] at h
    linarith [neg_abs_le (c x - c x₀)]
  set K := ((N : ℝ) + 4) ^ 2 / r ^ 2 with hK
  have hK0 : 0 < K := by positivity
  have hev : Iio (ε / 3 / K) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with d hd hd'
  obtain ⟨φ, hφ, hpos⟩ := hμ1 d hd
  have hup := le_of_closedBall_subset hN hΩ hd hc hφ hpos hr0 hball hm
  have hdK : d * K < ε / 3 := by
    rw [mem_Iio, lt_div_iff₀ hK0] at hd'
    linarith
  rw [← hK] at hup
  linarith

/-- **Lam–Lou, Proposition 1.3.16**, with the hypotheses of `lamlou_prop_1_3_16` (`c` Hölder on
`Ω`; it is replaced by its continuous extension to `Ω̄`, which agrees with `c` on `Ω`). -/
theorem lamlou_prop_1_3_16_internal {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (hp0_nonneg : ∀ x ∈ closure Ω, 0 ≤ p0 x) :
    (∀ d : ℝ, 0 < d → ∀ μ : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0 μ →
        -sSup (c '' Ω) ≤ μ) ∧
    ∀ μ1 : ℝ → ℝ, (∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (μ1 d)) →
        Tendsto μ1 (𝓝[>] 0) (𝓝 (-sSup (c '' Ω))) := by
  have hΩo : IsOpen Ω := hΩ.isSmoothBoundedDomain.isOpen
  obtain ⟨K, hK⟩ := hc
  obtain ⟨g, hg, hgc⟩ := PrincipalEigen.exists_continuousOn_closure_of_holder
    (M := (K : ℝ)) (α := (α : ℝ)) (by exact_mod_cast hα) fun x hx y hy => by
      rw [← Real.dist_eq]; exact hK.dist_le hx hy
  have hcg : EqOn c g Ω := fun x hx => (hgc hx).symm
  have hSg : sSup (c '' Ω) = sSup (g '' Ω) := by rw [hcg.image_eq]
  have hp0 : ∀ x ∈ frontier Ω, 0 ≤ p0 x := fun x hx => hp0_nonneg x (frontier_subset_closure hx)
  have key : ∀ μ1 : ℝ → ℝ, (∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (μ1 d)) → ∀ d : ℝ, 0 < d → ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 g
          (fun x => -inwardUnitNormal Ω x) p0 φ (fun x => μ1 d * φ x) ∧
          ∀ x ∈ closure Ω, 0 < φ x := by
    intro μ1 h d hd
    obtain ⟨φ, hφ, hpos, -⟩ := h d hd
    exact ⟨φ, isObliqueStrongSolution_congr_c hΩo hcg hφ, hpos⟩
  refine ⟨fun d hd μ hμ => ?_, fun μ1 h => ?_⟩
  · obtain ⟨φ, hφ, hpos, -⟩ := hμ
    rw [hSg]
    have hbdd := bddAbove_image hΩ hg
    exact neg_le_of_isObliqueStrongSolution hΩ continuousOn_const continuousOn_const hg
      (ell_smul_one hd) (inner_normal_pos hΩ) hp0 (isObliqueStrongSolution_congr_c hΩo hcg hφ)
      hpos fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩
  · rw [hSg]
    exact (neg_sSup_le_and_tendsto hΩ hg hp0 (key μ1 h)).2

end ReactionDiffusionLib.LamLou.Internal.SmallDiffusion

end
