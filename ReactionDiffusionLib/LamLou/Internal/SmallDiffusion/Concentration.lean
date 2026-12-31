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
public import ReactionDiffusionLib.LamLou.Internal.StrongMax.Barrier
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Bump
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Limit
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Hopf
import ReactionDiffusionLib.LamLou.Internal.StrongMax.InteriorPositivity
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.DimZero
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup

/-!
# Decay of the normalized principal eigenfunction as `d → 0` (Lam–Lou, Prop. 1.3.17, Rem. 1.3.18)

Lam–Lou, Proposition 1.3.17 (p. 24): for the principal eigenfunction `φ_1` of (1.37) normalized
by `sup_Ω φ_1 = 1`, `φ_1 → 0` locally uniformly in `Ω_0 = {x ∈ Ω̄ : c(x) < sup_Ω c}`.

The book argues with the WKB transform `w_ε = −ε log φ_1` and its semi-relaxed limit. Here, at
points `x_0 ∈ Ω ∩ Ω_0`, the decay is obtained by a barrier argument instead: near `x_0`,
`c + μ_1 ≤ −δ` for small `d` (by (1.43)), so `φ_1 ≤ 1` is a subsolution of `dΔv = δ v`, and the
weak maximum principle for strong subsolutions (`StrongMax.nonpos_of_strongOp_nonneg`) compares
it with `Z = e^{k(|x − x_0|² − ρ²)}` on `B_ρ(x_0)` whenever `d(4k²ρ² + 2kN) ≤ δ`, which gives
`φ_1 ≤ e^{−3kρ²/4}` on `B_{ρ/2}(x_0)`.

The points of `Ω_0 ∩ ∂Ω` are treated in `SmallDiffusion.Decay` (barrier comparison up to the
boundary, `SmallDiffusion.Boundary`); `tendstoLocallyUniformlyOn_of_bdry` assembles the two cases,
taking the decay near such points as a hypothesis.

Remark 1.3.18 (uniform convergence on `{x ∈ Ω̄ : c(x) ≤ sup_Ω c − δ}`) follows from Proposition
1.3.17 by compactness (`tendstoUniformlyOn_of_tendstoLocallyUniformlyOn`).

## Main statements

* `le_exp_of_closedBall_subset`: the barrier comparison
* `eventually_lt_of_mem_interior`: the decay near points of `Ω ∩ Ω_0`
* `tendstoLocallyUniformlyOn_of_bdry`: Proposition 1.3.17, given the decay near `Ω_0 ∩ ∂Ω`
* `tendstoUniformlyOn_of_tendstoLocallyUniformlyOn`: Proposition 1.3.17 ⇒ Remark 1.3.18
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace ReactionDiffusionLib.LamLou.Internal.SmallDiffusion

open ReactionDiffusionLib.GilbargTrudinger TauCeti.PDE

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- `Δ e^{−α|x−y|²} = (4α²|x − y|² − 2αN) e^{−α|x−y|²}`. -/
theorem sum_barrierD2_diag (α : ℝ) (y x : EuclideanSpace ℝ (Fin N)) :
    ∑ i, StrongMax.barrierD2 α y i i x =
      (4 * α ^ 2 * ‖x - y‖ ^ 2 - 2 * α * N) * StrongMax.gaussFactor α y x := by
  have h : ∀ i, StrongMax.barrierD2 α y i i x =
      4 * α ^ 2 * StrongMax.gaussFactor α y x * ((x - y) i * (x - y) i) -
        2 * α * StrongMax.gaussFactor α y x := fun i => by
    simp only [StrongMax.barrierD2, ite_true]; ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sq_eq_norm_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Barrier comparison.** Let `φ ≤ 1` on `Ω̄` be a strong solution of `−dΔφ − cφ = μφ`,
`B̄_ρ(x_0) ⊆ Ω`, `c + μ ≤ −δ` in `B_ρ(x_0)` and `d (4k²ρ² + 2kN) ≤ δ`, `k ≥ 0`. Then
`φ(x) ≤ e^{k(|x − x_0|² − ρ²)}` in `B_ρ(x_0)`. -/
theorem le_exp_of_closedBall_subset (hN : 0 < N) (hΩbd : Bornology.IsBounded Ω) {d : ℝ}
    (hd : 0 < d) {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}
    {p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hc : ContinuousOn c (closure Ω)) {μ : ℝ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c p p0 φ
      (fun x => μ * φ x)) (hφ1 : ∀ x ∈ closure Ω, φ x ≤ 1) {x₀ : EuclideanSpace ℝ (Fin N)}
    {ρ δ k : ℝ} (hρ : 0 < ρ) (hball : closedBall x₀ ρ ⊆ Ω)
    (hδ : ∀ x ∈ ball x₀ ρ, c x + μ ≤ -δ) (hk : 0 ≤ k)
    (hdk : d * (4 * k ^ 2 * ρ ^ 2 + 2 * k * N) ≤ δ) :
    ∀ x ∈ ball x₀ ρ, φ x ≤ Real.exp (k * (‖x - x₀‖ ^ 2 - ρ ^ 2)) := by
  obtain ⟨hφc, Dφ, D2φ, hW, hDc, heq, -⟩ := hφ
  set A := ball x₀ ρ with hAdef
  have hAΩ : A ⊆ Ω := ball_subset_closedBall.trans hball
  have hAfin : volume A ≠ ∞ := measure_ball_lt_top.ne
  have hN1 : (1 : ℝ≥0∞) ≤ N := by exact_mod_cast hN
  set E0 := Real.exp (-(k * ρ ^ 2)) with hE0
  set Z : EuclideanSpace ℝ (Fin N) → ℝ := fun x => E0 * StrongMax.gaussFactor (-k) x₀ x
    with hZdef
  have hZ : ∀ x, Z x = Real.exp (k * (‖x - x₀‖ ^ 2 - ρ ^ 2)) := by
    intro x
    simp only [hZdef, hE0, StrongMax.gaussFactor, ← Real.exp_add]
    congr 1
    ring
  have hZpos : ∀ x, 0 < Z x := fun x => by rw [hZ]; exact Real.exp_pos _
  -- weak derivatives
  have hWZ : HasW2pWeakDerivs A N Z (fun i x => E0 * StrongMax.barrierD (-k) x₀ i x)
      (fun i j x => E0 * StrongMax.barrierD2 (-k) x₀ i j x) := by
    have h0 := StrongMax.hasW2pWeakDerivs_barrier (Ω := A) isBounded_ball hN1 (-k) 0 x₀
    have h1 := StrongMax.HasW2pWeakDerivs.const_mul
      (GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.add_const h0 hAfin 1) E0
    refine PrincipalEigen.HasW2pWeakDerivs.congr_ae h1 (Eventually.of_forall fun x => ?_)
      (fun i => Eventually.of_forall fun x => rfl) (fun i j => Eventually.of_forall fun x => rfl)
    simp [hZdef, StrongMax.barrier]
  have hWφ : HasW2pWeakDerivs A N φ Dφ D2φ := by
    have h := GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono'
      (hW ((N + 2 : ℕ) : ℝ≥0∞) (by exact_mod_cast (by omega)) (ENNReal.natCast_lt_top _)) hAΩ
    exact StrongMax.hasW2pWeakDerivs_of_le h hAfin hN1 (by exact_mod_cast (by omega))
  have hWv : HasW2pWeakDerivs A N (fun x => 1 * φ x - Z x)
      (fun i x => 1 * Dφ i x - E0 * StrongMax.barrierD (-k) x₀ i x)
      (fun i j x => 1 * D2φ i j x - E0 * StrongMax.barrierD2 (-k) x₀ i j x) := by
    have h := StrongMax.HasW2pWeakDerivs.add (StrongMax.HasW2pWeakDerivs.const_mul hWφ 1)
      (StrongMax.HasW2pWeakDerivs.const_mul hWZ (-1))
    refine PrincipalEigen.HasW2pWeakDerivs.congr_ae h (Eventually.of_forall fun x => ?_)
      (fun i => Eventually.of_forall fun x => ?_) (fun i j => Eventually.of_forall fun x => ?_)
    all_goals (beta_reduce; ring)
  -- the operator with zeroth-order coefficient `c + μ`
  set c' : EuclideanSpace ℝ (Fin N) → ℝ := fun x => c x + μ with hc'
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hdk
  obtain ⟨C, hC⟩ := hΩbd.isCompact_closure.exists_bound_of_continuousOn
    (hc.add continuousOn_const)
  obtain ⟨lam0, hlam0, hell⟩ := ell_smul_one (Ω := A) hd
  have hcond := StrongMax.condition947_of_bounds (b := 0) (c := c') (K := max d C) hlam0 hell
    fun x hx => ⟨fun i j => by
        by_cases h : i = j
        · subst h; simp [abs_of_pos hd]
        · simp [h, le_max_of_le_left hd.le],
      by simp [le_max_of_le_left hd.le],
      le_max_of_le_right (by simpa [hc'] using hC x (subset_closure (hAΩ hx)))⟩
  have hcneg : ∀ x ∈ A, c' x ≤ 0 := fun x hx => by
    simp only [hc']; linarith [hδ x hx]
  have hL : ∀ᵐ x ∂(volume.restrict A), 0 ≤ strongOp (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ))
      0 c' (fun x => 1 * φ x - Z x)
      (fun i x => 1 * Dφ i x - E0 * StrongMax.barrierD (-k) x₀ i x)
      (fun i j x => 1 * D2φ i j x - E0 * StrongMax.barrierD2 (-k) x₀ i j x) x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hAΩ heq,
      ae_restrict_mem isOpen_ball.measurableSet] with x hx hxA
    beta_reduce at hx
    rw [strongOp_smul_sub, StrongMax.strongOp_change_c _ 0 c c' φ Dφ D2φ x,
      strongOp_smul_one d c' Z]
    have hsum : ∑ i, E0 * StrongMax.barrierD2 (-k) x₀ i i x =
        (4 * k ^ 2 * ‖x - x₀‖ ^ 2 + 2 * k * N) * Z x := by
      rw [← Finset.mul_sum, sum_barrierD2_diag]
      simp only [hZdef]
      ring
    rw [hsum]
    have hxρ : ‖x - x₀‖ ^ 2 ≤ ρ ^ 2 := by
      have := mem_ball.1 hxA
      rw [dist_eq_norm] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this.le 2
    have h1 : d * (4 * k ^ 2 * ‖x - x₀‖ ^ 2 + 2 * k * N) ≤ δ := by
      refine le_trans ?_ hdk
      gcongr
    have h2 := hδ x hxA
    have hZx := hZpos x
    simp only [hc']
    nlinarith [mul_le_mul_of_nonneg_right h1 hZx.le]
  have hcont : ContinuousOn (fun x => 1 * φ x - Z x) (closure A) := by
    have hsub : closure A ⊆ closure Ω :=
      (closure_ball_subset_closedBall.trans hball).trans subset_closure
    refine ((continuousOn_const.mul hφc).mono hsub).sub ?_
    exact (continuous_const.mul (StrongMax.continuous_gaussFactor (-k) x₀)).continuousOn
  have hfr : ∀ z ∈ frontier A, 1 * φ z - Z z ≤ 0 := by
    intro z hz
    rw [hAdef, frontier_ball x₀ hρ.ne', mem_sphere, dist_eq_norm] at hz
    have hzΩ : z ∈ closure Ω := subset_closure (hball (by
      rw [mem_closedBall, dist_eq_norm, hz]))
    rw [hZ, hz, sub_self, mul_zero, Real.exp_zero]
    linarith [hφ1 z hzΩ]
  have hres := StrongMax.nonpos_of_strongOp_nonneg hN isOpen_ball isBounded_ball
    (ne_univ_of_isBounded hN isBounded_ball) hcond hcneg hWv hL hcont hfr
  intro x hx
  have := hres x hx
  rw [← hZ x]
  linarith

/-- `sup_Ω φ = 1` for `φ` continuous on the compact `Ω̄` gives `φ ≤ 1` on `Ω̄`. -/
theorem le_one_of_sSup_eq (hΩbd : Bornology.IsBounded Ω) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφc : ContinuousOn φ (closure Ω)) (hsup : sSup (φ '' Ω) = 1) :
    ∀ x ∈ closure Ω, φ x ≤ 1 := by
  have hbdd : BddAbove (φ '' Ω) :=
    ((hΩbd.isCompact_closure.image_of_continuousOn hφc).bddAbove).mono
      (image_mono subset_closure)
  refine fun x hx => le_on_closure (fun y hy => ?_) hφc continuousOn_const hx
  rw [← hsup]
  exact le_csSup hbdd ⟨y, hy, rfl⟩

/-- **Decay near points of `Ω ∩ Ω_0`.** Let `φ_1(d) ≤ 1` on `Ω̄` be a strong eigenfunction for
`μ_1(d)`, where `limsup_{d→0+} μ_1(d) ≤ −sup_Ω c`. If `x_0 ∈ Ω` and `c(x_0) < sup_Ω c`,
then `φ_1(d) → 0` uniformly on a ball around `x_0`. -/
theorem eventually_lt_of_mem_interior (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω)
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ContinuousOn c (closure Ω)) {μ1 : ℝ → ℝ}
    (hμ1 : ∀ ε > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), μ1 d < -sSup (c '' Ω) + ε)
    {φ1 : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ1 : ∀ d : ℝ, 0 < d → IsObliqueStrongSolution Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (φ1 d) (fun x => μ1 d * φ1 d x))
    (hφ1_le : ∀ d : ℝ, 0 < d → ∀ x ∈ closure Ω, φ1 d x ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ Ω) (hcx₀ : c x₀ < sSup (c '' Ω)) :
    ∃ r > 0, ball x₀ r ⊆ Ω ∧ ∀ ε > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ x ∈ ball x₀ r, φ1 d x < ε := by
  have hΩo : IsOpen Ω := hΩ.isSmoothBoundedDomain.isOpen
  have hΩbd : Bornology.IsBounded Ω := hΩ.isSmoothBoundedDomain.isBounded
  set S := sSup (c '' Ω) with hS
  set δ := (S - c x₀) / 3 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hcont : ContinuousAt c x₀ :=
    hc.continuousAt (mem_of_superset (hΩo.mem_nhds hx₀) subset_closure)
  obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.1 hcont δ hδ
  obtain ⟨ρ', hρ', hρ'Ω⟩ := Metric.isOpen_iff.1 hΩo x₀ hx₀
  set ρ := min η ρ' / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρρ' : ρ < ρ' := by rw [hρdef]; linarith [min_le_right η ρ']
  have hρη : ρ < η := by rw [hρdef]; linarith [min_le_left η ρ']
  have hball : closedBall x₀ ρ ⊆ Ω := (closedBall_subset_ball hρρ').trans hρ'Ω
  have hcb : ∀ x ∈ ball x₀ ρ, c x ≤ S - 2 * δ := fun x hx => by
    have h := hηc (lt_trans (mem_ball.1 hx) hρη)
    rw [Real.dist_eq] at h
    have := le_abs_self (c x - c x₀)
    rw [hδdef] at h ⊢
    linarith
  refine ⟨ρ / 2, by positivity, (ball_subset_ball (by linarith)).trans
    (ball_subset_closedBall.trans hball), fun ε hε => ?_⟩
  -- choose `k` with `e^{−3kρ²/4} < ε`
  set k := max 0 (-(4 * Real.log ε) / (3 * ρ ^ 2)) + 1 with hkdef
  have hk0 : 0 ≤ k := by positivity
  have hkε : Real.exp (-(3 * k * ρ ^ 2 / 4)) < ε := by
    rw [← Real.exp_log hε, Real.exp_lt_exp]
    have h1 : -(4 * Real.log ε) / (3 * ρ ^ 2) < k := by
      rw [hkdef]; linarith [le_max_right 0 (-(4 * Real.log ε) / (3 * ρ ^ 2))]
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
  have hδ' : ∀ x ∈ ball x₀ ρ, c x + μ1 d ≤ -δ := fun x hx => by
    linarith [hcb x hx]
  have hest := le_exp_of_closedBall_subset hN hΩbd hd0 hc (hφ1 d hd0) (hφ1_le d hd0) hρ hball
    hδ' hk0 hdB
  intro x hx
  have hxρ : x ∈ ball x₀ ρ := ball_subset_ball (by linarith) hx
  refine lt_of_le_of_lt (hest x hxρ) (lt_of_le_of_lt ?_ hkε)
  rw [Real.exp_le_exp]
  have h1 : ‖x - x₀‖ ^ 2 ≤ (ρ / 2) ^ 2 := by
    have := mem_ball.1 hx
    rw [dist_eq_norm] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this.le 2
  nlinarith

/-- **Proposition 1.3.17, given the decay near `Ω_0 ∩ ∂Ω`** (the hypothesis `hbdry`, supplied by
`SmallDiffusion.eventually_lt_of_mem_frontier`). -/
theorem tendstoLocallyUniformlyOn_of_bdry (hΩ : IsSmoothConnectedDomain Ω)
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ContinuousOn c (closure Ω)) {μ1 : ℝ → ℝ}
    (hμ1 : ∀ ε > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), μ1 d < -sSup (c '' Ω) + ε)
    {φ1 : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ1 : ∀ d : ℝ, 0 < d → IsObliqueStrongSolution Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) p0
      (φ1 d) (fun x => μ1 d * φ1 d x))
    (hφ1_pos : ∀ d : ℝ, 0 < d → ∀ x ∈ Ω, 0 < φ1 d x)
    (hφ1_sup : ∀ d : ℝ, 0 < d → sSup (φ1 d '' Ω) = 1)
    (hbdry : ∀ x₀ ∈ frontier Ω, c x₀ < sSup (c '' Ω) → ∃ t ∈ 𝓝 x₀, ∀ ε > 0,
      ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ x ∈ t ∩ closure Ω, |φ1 d x| < ε) :
    TendstoLocallyUniformlyOn φ1 (fun _ => 0) (𝓝[>] 0)
      {x | x ∈ closure Ω ∧ c x < sSup (c '' Ω)} := by
  have hΩo : IsOpen Ω := hΩ.isSmoothBoundedDomain.isOpen
  have hΩbd : Bornology.IsBounded Ω := hΩ.isSmoothBoundedDomain.isBounded
  have hφ1_le : ∀ d : ℝ, 0 < d → ∀ x ∈ closure Ω, φ1 d x ≤ 1 := fun d hd =>
    le_one_of_sSup_eq hΩbd (hφ1 d hd).1 (hφ1_sup d hd)
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x₀ hx₀
  rcases (closure_eq_self_union_frontier Ω ▸ hx₀.1 : x₀ ∈ Ω ∪ frontier Ω) with hxΩ | hxf
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · -- dimension zero: `Ω = {0}` and `c(x_0) = sup c`
      subst hN
      have hΩu : Ω = univ := PrincipalEigen.eq_univ_dim_zero ⟨x₀, hxΩ⟩
      exfalso
      have h := hx₀.2
      rw [hΩu, show (univ : Set (EuclideanSpace ℝ (Fin 0))) = {x₀} from
        eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun x _ =>
          (PrincipalEigen.eq_zero_dim_zero x).trans (PrincipalEigen.eq_zero_dim_zero x₀).symm⟩,
        image_singleton, csSup_singleton] at h
      exact lt_irrefl _ h
    obtain ⟨r, hr, hrΩ, hdec⟩ := eventually_lt_of_mem_interior hN hΩ hc hμ1 hφ1 hφ1_le
      hxΩ hx₀.2
    refine ⟨ball x₀ r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x₀ hr), ?_⟩
    filter_upwards [hdec ε hε, self_mem_nhdsWithin] with d hd hd0
    intro y hy
    rw [dist_eq_norm, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_pos (hφ1_pos d hd0 y (hrΩ hy))]
    exact hd y hy
  · obtain ⟨t, ht, hdec⟩ := hbdry x₀ hxf hx₀.2
    refine ⟨{x | x ∈ closure Ω ∧ c x < sSup (c '' Ω)} ∩ t,
      inter_mem_nhdsWithin _ ht, ?_⟩
    filter_upwards [hdec ε hε] with d hd
    intro y hy
    rw [dist_eq_norm, Real.norm_eq_abs, zero_sub, abs_neg]
    exact hd y ⟨hy.2, hy.1.1⟩

/-- **Proposition 1.3.17 ⇒ Remark 1.3.18.** Locally uniform convergence on
`Ω_0 = {x ∈ Ω̄ : c(x) < sup_Ω c}` gives uniform convergence on each compact
`{x ∈ Ω̄ : c(x) ≤ sup_Ω c − δ}`, `δ > 0`. -/
theorem tendstoUniformlyOn_of_tendstoLocallyUniformlyOn (hΩbd : Bornology.IsBounded Ω)
    {c : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ContinuousOn c (closure Ω))
    {φ1 : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (h : TendstoLocallyUniformlyOn φ1 (fun _ => 0) (𝓝[>] 0)
      {x | x ∈ closure Ω ∧ c x < sSup (c '' Ω)}) :
    ∀ δ : ℝ, 0 < δ → TendstoUniformlyOn φ1 (fun _ => 0) (𝓝[>] 0)
      {x | x ∈ closure Ω ∧ c x ≤ sSup (c '' Ω) - δ} := by
  intro δ hδ
  have hcl : IsClosed {x | x ∈ closure Ω ∧ c x ≤ sSup (c '' Ω) - δ} :=
    hc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hK : IsCompact {x | x ∈ closure Ω ∧ c x ≤ sSup (c '' Ω) - δ} :=
    hΩbd.isCompact_closure.of_isClosed_subset hcl fun x hx => hx.1
  have hsub : {x | x ∈ closure Ω ∧ c x ≤ sSup (c '' Ω) - δ} ⊆
      {x | x ∈ closure Ω ∧ c x < sSup (c '' Ω)} := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (h.mono hsub)

end ReactionDiffusionLib.LamLou.Internal.SmallDiffusion

end
