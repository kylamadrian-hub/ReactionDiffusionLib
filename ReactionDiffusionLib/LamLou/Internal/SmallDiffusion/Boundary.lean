/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Internal.StrongMax.Barrier
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Bump
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Concentration
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.MaxPrinciple
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Hopf
import ReactionDiffusionLib.LamLou.Internal.StrongMax.InteriorPositivity
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup

/-!
# Barrier comparison up to the boundary

Local form of the comparison in the proof of Lam–Lou, Proposition 1.3.17 (p. 25), at points of
`∂Ω`: let `φ ≤ 1` be a nonnegative strong solution of `−dΔφ − cφ = μφ`, `n · ∇φ + p_0 φ = 0`,
`p_0 ≥ 0`, with `c + μ ≤ −δ` in `Ω ∩ B_ρ(y)`, and let `Z = e^{k(|x − y|² − ρ²)}` with
`d (4k²ρ² + 2kN) ≤ δ`. If `n · (z − y) ≥ 0` at the boundary points `z ∈ ∂Ω ∩ B_ρ(y)` (so that
`n · ∇Z ≥ 0` there; the book's centre `x_0 − ε n_0`), then `φ ≤ Z` on `Ω̄ ∩ B_ρ(y)`.

The proof is the touching argument of Lemma 1.3.5, localized: at a positive maximum point of
`φ − Z` on `Ω̄ ∩ B̄_ρ(y)`, the function `w = max(φ − Z) + Z − φ ≥ 0` vanishes and `L w > 0`; an
interior zero contradicts the strong maximum principle on a small ball
(`StrongMax.eqOn_zero_or_pos_of_bookOp_nonneg`), a boundary zero contradicts the Hopf lemma on an
interior ball (`StrongMax.fderiv_apply_neg_of_inner_pos`) and the boundary condition.

## Main statements

* `le_exp_of_frontier_sign`
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ReactionDiffusionLib.LamLou.Internal.SmallDiffusion

open ReactionDiffusionLib.GilbargTrudinger TauCeti.PDE

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- `e^{−kρ²} e^{k|x−y|²} = e^{k(|x − y|² − ρ²)}`. -/
theorem expBar_eq (k ρ : ℝ) (y x : EuclideanSpace ℝ (Fin N)) :
    Real.exp (-(k * ρ ^ 2)) * StrongMax.gaussFactor (-k) y x =
      Real.exp (k * (‖x - y‖ ^ 2 - ρ ^ 2)) := by
  simp only [StrongMax.gaussFactor, ← Real.exp_add]
  congr 1
  ring

/-- The barrier `Z = e^{−kρ²} e^{k|x−y|²}` is `W^{2,p}` on bounded sets. -/
theorem hasW2pWeakDerivs_expBar {A : Set (EuclideanSpace ℝ (Fin N))}
    (hA : Bornology.IsBounded A) {p : ℝ≥0∞} (hp : 1 ≤ p) (k ρ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    HasW2pWeakDerivs A p (fun x => Real.exp (-(k * ρ ^ 2)) * StrongMax.gaussFactor (-k) y x)
      (fun i x => Real.exp (-(k * ρ ^ 2)) * StrongMax.barrierD (-k) y i x)
      (fun i j x => Real.exp (-(k * ρ ^ 2)) * StrongMax.barrierD2 (-k) y i j x) := by
  have h0 := StrongMax.hasW2pWeakDerivs_barrier (Ω := A) hA hp (-k) 0 y
  have h1 := StrongMax.HasW2pWeakDerivs.const_mul
    (GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.add_const h0 hA.measure_lt_top.ne 1)
    (Real.exp (-(k * ρ ^ 2)))
  refine PrincipalEigen.HasW2pWeakDerivs.congr_ae h1 (Eventually.of_forall fun x => ?_)
    (fun i => Eventually.of_forall fun x => rfl) (fun i j => Eventually.of_forall fun x => rfl)
  simp [StrongMax.barrier]

/-- `L Z = (d (4k²|x − y|² + 2kN) + c) Z` for `L = dΔ + c`. -/
theorem strongOp_expBar (d : ℝ) (c : EuclideanSpace ℝ (Fin N) → ℝ) (k ρ : ℝ)
    (y x : EuclideanSpace ℝ (Fin N)) :
    strongOp (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
        (fun x => Real.exp (-(k * ρ ^ 2)) * StrongMax.gaussFactor (-k) y x)
        (fun i x => Real.exp (-(k * ρ ^ 2)) * StrongMax.barrierD (-k) y i x)
        (fun i j x => Real.exp (-(k * ρ ^ 2)) * StrongMax.barrierD2 (-k) y i j x) x =
      (d * (4 * k ^ 2 * ‖x - y‖ ^ 2 + 2 * k * N) + c x) *
        (Real.exp (-(k * ρ ^ 2)) * StrongMax.gaussFactor (-k) y x) := by
  rw [strongOp_smul_one, ← Finset.mul_sum, sum_barrierD2_diag]
  ring

/-- `n · ∇Z = 2k Z n · (x − y)`. -/
theorem sum_mul_barrierD (k : ℝ) (y x v : EuclideanSpace ℝ (Fin N)) :
    ∑ i, v i * StrongMax.barrierD (-k) y i x =
      2 * k * StrongMax.gaussFactor (-k) y x * ⟪v, x - y⟫ := by
  simp only [StrongMax.barrierD, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Barrier comparison up to the boundary.** See the module docstring. -/
theorem le_exp_of_frontier_sign (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω) {d : ℝ}
    (hd : 0 < d) {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ContinuousOn c (closure Ω))
    (hp0 : ∀ x ∈ frontier Ω, 0 ≤ p0 x) {μ : ℝ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun x => -inwardUnitNormal Ω x) p0 φ (fun x => μ * φ x))
    (hφ0 : ∀ x ∈ closure Ω, 0 ≤ φ x) (hφ1 : ∀ x ∈ closure Ω, φ x ≤ 1)
    {y : EuclideanSpace ℝ (Fin N)} {ρ δ k : ℝ} (hδpos : 0 < δ)
    (hδ : ∀ x ∈ Ω ∩ ball y ρ, c x + μ ≤ -δ) (hk : 0 ≤ k)
    (hdk : d * (4 * k ^ 2 * ρ ^ 2 + 2 * k * N) ≤ δ)
    (hsign : ∀ z ∈ frontier Ω ∩ ball y ρ, 0 ≤ ⟪-inwardUnitNormal Ω z, z - y⟫) :
    ∀ x ∈ closure Ω ∩ ball y ρ, φ x ≤ Real.exp (k * (‖x - y‖ ^ 2 - ρ ^ 2)) := by
  have hΩb := hΩ.isSmoothBoundedDomain
  have hΩo : IsOpen Ω := hΩb.isOpen
  have hΩbd : Bornology.IsBounded Ω := hΩb.isBounded
  obtain ⟨hφc, Dφ, D2φ, hW, hDc, heq, hB⟩ := hφ
  set q : ℝ≥0∞ := ((N + 2 : ℕ) : ℝ≥0∞) with hq
  have hWq : HasW2pWeakDerivs Ω q φ Dφ D2φ :=
    hW q (by rw [hq]; exact_mod_cast (by omega : 1 < N + 2)) (ENNReal.natCast_lt_top _)
  have hNq : (N : ℝ≥0∞) ≤ q := by rw [hq]; exact Nat.cast_le.2 (by omega)
  set E0 := Real.exp (-(k * ρ ^ 2)) with hE0
  set Z : EuclideanSpace ℝ (Fin N) → ℝ := fun x => E0 * StrongMax.gaussFactor (-k) y x
    with hZdef
  have hZ : ∀ x, Z x = Real.exp (k * (‖x - y‖ ^ 2 - ρ ^ 2)) := fun x => expBar_eq k ρ y x
  have hZpos : ∀ x, 0 < Z x := fun x => by rw [hZ]; exact Real.exp_pos _
  have hZc : Continuous Z := continuous_const.mul (StrongMax.continuous_gaussFactor (-k) y)
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, ⟨hx₁cl, hx₁b⟩, hx₁⟩ := hcon
  -- the maximum of `φ − Z` on `Ω̄ ∩ B̄_ρ(y)`
  set Kset := closure Ω ∩ closedBall y ρ with hKset
  have hKc : IsCompact Kset := hΩbd.isCompact_closure.inter_right isClosed_closedBall
  have hfc : ContinuousOn (fun x => φ x - Z x) Kset :=
    (hφc.mono inter_subset_left).sub hZc.continuousOn
  obtain ⟨xs, hxsK, hmax⟩ := hKc.exists_isMaxOn ⟨x₁, hx₁cl, ball_subset_closedBall hx₁b⟩ hfc
  set M := φ xs - Z xs with hMdef
  have hle : ∀ x ∈ Kset, φ x - Z x ≤ M := fun x hx => hmax hx
  have hM : 0 < M := by
    have := hle x₁ ⟨hx₁cl, ball_subset_closedBall hx₁b⟩
    rw [← hZ x₁] at hx₁
    linarith
  have hxsb : xs ∈ ball y ρ := by
    rw [mem_ball, dist_eq_norm]
    refine lt_of_le_of_ne (by simpa [dist_eq_norm] using hxsK.2) fun h => ?_
    have h1 : Z xs = 1 := by rw [hZ, h, sub_self, mul_zero, Real.exp_zero]
    have h2 := hφ1 xs hxsK.1
    rw [hMdef, h1] at hM
    linarith
  -- `w = (Z − φ) + M`
  set u : EuclideanSpace ℝ (Fin N) → ℝ := fun x => 1 * Z x - φ x with hu
  set Du : Fin N → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun i x => 1 * (E0 * StrongMax.barrierD (-k) y i x) - Dφ i x with hDu
  set D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun i j x => 1 * (E0 * StrongMax.barrierD2 (-k) y i j x) - D2φ i j x with hD2u
  set w : EuclideanSpace ℝ (Fin N) → ℝ := fun x => u x + M with hw
  have hWu : HasW2pWeakDerivs Ω q u Du D2u := by
    have h := StrongMax.HasW2pWeakDerivs.add
      (StrongMax.HasW2pWeakDerivs.const_mul (hasW2pWeakDerivs_expBar hΩbd hWq.1 k ρ y) 1)
      (StrongMax.HasW2pWeakDerivs.const_mul hWq (-1))
    refine PrincipalEigen.HasW2pWeakDerivs.congr_ae h (Eventually.of_forall fun x => ?_)
      (fun i => Eventually.of_forall fun x => ?_) (fun i j => Eventually.of_forall fun x => ?_)
    all_goals (simp only [hu, hDu, hD2u, hZdef]; ring)
  have hWw : HasW2pWeakDerivs Ω q w Du D2u :=
    GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.add_const hWu hΩbd.measure_lt_top.ne M
  have hwK : ∀ x ∈ Kset, 0 ≤ w x := fun x hx => by
    have := hle x hx
    simp only [hw, hu]
    linarith
  have hws : w xs = 0 := by simp only [hw, hu, hMdef]; ring
  have hwc : ContinuousOn w (closure Ω) :=
    ((continuousOn_const.mul hZc.continuousOn).sub hφc).add continuousOn_const
  have hDuc : ∀ i, ContinuousOn (Du i) (closure Ω) := fun i =>
    (continuousOn_const.mul (continuous_const.mul
      (StrongMax.differentiable_barrierD (-k) y i).continuous).continuousOn).sub (hDc i)
  -- the operator `dΔ + c'`, `c' = c + μ`
  set c' : EuclideanSpace ℝ (Fin N) → ℝ := fun x => c x + μ with hc'
  set A : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ :=
    fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ) with hA
  have hLw : ∀ᵐ x ∂(volume.restrict (Ω ∩ ball y ρ)), strongOp A 0 c' w Du D2u x ≤ -(δ * M) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left heq,
      ae_restrict_mem (hΩo.inter isOpen_ball).measurableSet] with x hx hxA
    beta_reduce at hx
    rw [hw, StrongMax.strongOp_add_const, hu, strongOp_smul_sub,
      StrongMax.strongOp_change_c A 0 c c' φ Dφ D2φ x, hA, strongOp_expBar]
    have hxρ : ‖x - y‖ ^ 2 ≤ ρ ^ 2 := by
      have := mem_ball.1 hxA.2
      rw [dist_eq_norm] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this.le 2
    have h1 : d * (4 * k ^ 2 * ‖x - y‖ ^ 2 + 2 * k * N) ≤ δ := by
      refine le_trans ?_ hdk
      gcongr
    have h2 := hδ x hxA
    have hZx := hZpos x
    simp only [hc']
    have hZx' : Real.exp (-(k * ρ ^ 2)) * StrongMax.gaussFactor (-k) y x = Z x := rfl
    rw [hZx']
    have h3 : (d * (4 * k ^ 2 * ‖x - y‖ ^ 2 + 2 * k * N) + (c x + μ)) * Z x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hZx.le
    have h4 : (c x + μ) * M ≤ -(δ * M) := by nlinarith
    nlinarith [hx]
  -- bounds of the coefficients
  obtain ⟨C, hC⟩ := hΩbd.isCompact_closure.exists_bound_of_continuousOn
    (hc.add continuousOn_const)
  have hK : ∀ x ∈ Ω, (∀ i j, |A x i j| ≤ max d C) ∧ ‖(0 : EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin N)) x‖ ≤ max d C ∧ |c' x| ≤ max d C := fun x hx =>
    ⟨fun i j => by
        by_cases h : i = j
        · subst h; simp [hA, abs_of_pos hd]
        · simp [hA, h, le_max_of_le_left hd.le],
      by simp [le_max_of_le_left hd.le],
      le_max_of_le_right (by simpa [hc'] using hC x (subset_closure hx))⟩
  obtain ⟨lam0, hlam0, hell⟩ := ell_smul_one (Ω := Ω) hd
  -- Claim: `w > 0` in `Ω ∩ B_ρ(y)`
  have hpos : ∀ z ∈ Ω ∩ ball y ρ, 0 < w z := by
    intro z hz
    by_contra hz0
    have hwz : w z = 0 :=
      le_antisymm (not_lt.1 hz0) (hwK z ⟨subset_closure hz.1, ball_subset_closedBall hz.2⟩)
    obtain ⟨r', hr', hr'sub⟩ := Metric.isOpen_iff.1 (hΩo.inter isOpen_ball) z hz
    have hWb : HasW2pWeakDerivs (ball z r') q w Du D2u :=
      GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono' hWw (hr'sub.trans inter_subset_left)
    have hLb : ∀ᵐ x ∂(volume.restrict (ball z r')), strongOp A 0 c' w Du D2u x ≤ -(δ * M) :=
      ae_restrict_of_ae_restrict_of_subset hr'sub hLw
    rcases StrongMax.eqOn_zero_or_pos_of_bookOp_nonneg hN isOpen_ball
        (convex_ball z r').isPreconnected hlam0
        (fun x hx => hell x (hr'sub hx).1) (fun x hx => hK x (hr'sub hx).1) hWb hNq
        (hLb.mono fun x hx => by
          rw [StrongMax.bookOp_eq_neg_strongOp]; nlinarith)
        (hwc.mono fun x hx => subset_closure (hr'sub hx).1)
        (fun x hx => hwK x ⟨subset_closure (hr'sub hx).1,
          ball_subset_closedBall (hr'sub hx).2⟩) with h0 | h0
    · have hop := PrincipalEigen.strongOp_ae_eq_of_eqOn_const (a := A) (b := 0) (c := c')
        isOpen_ball isBounded_ball hWb (κ := 0) h0
      refine PrincipalEigen.false_of_ae_restrict_of_isOpen isOpen_ball ⟨z, mem_ball_self hr'⟩
        (hLb.and hop) fun x _ h => ?_
      obtain ⟨h1, h2⟩ := h
      rw [h2, mul_zero] at h1
      nlinarith [mul_pos hδpos hM]
    · exact (h0 z (mem_ball_self hr')).ne' hwz
  -- so the zero `xs` lies on `∂Ω`
  have hxsΩ : xs ∉ Ω := fun h => (hpos xs ⟨h, hxsb⟩).ne' hws
  have hxsfr : xs ∈ frontier Ω := ⟨hxsK.1, by rwa [hΩo.interior_eq]⟩
  obtain ⟨hν1, R, hR, hRball⟩ := exists_ball_subset_of_isSmoothBoundedDomain hΩb hxsfr
  set ν := inwardUnitNormal Ω xs with hνdef
  have hgap : 0 < ρ - ‖xs - y‖ := by
    have := mem_ball.1 hxsb; rw [dist_eq_norm] at this; linarith
  set R' := min R ((ρ - ‖xs - y‖) / 2) with hR'
  have hR'0 : 0 < R' := lt_min hR (by linarith)
  set B := ball (xs + R' • ν) R' with hBdef
  have hBΩ : B ⊆ Ω := (ball_add_smul_subset hν1 (min_le_left _ _)).trans hRball
  have hBcl : ∀ x ∈ closedBall (xs + R' • ν) R', ‖x - y‖ ≤ ρ := fun x hx => by
    rw [mem_closedBall, dist_eq_norm] at hx
    have e : x - y = (x - (xs + R' • ν)) + R' • ν + (xs - y) := by abel
    have h1 : ‖R' • ν‖ = R' := by rw [norm_smul, hν1, mul_one, Real.norm_of_nonneg hR'0.le]
    have h2 : R' ≤ (ρ - ‖xs - y‖) / 2 := min_le_right _ _
    calc ‖x - y‖ ≤ ‖x - (xs + R' • ν)‖ + ‖R' • ν‖ + ‖xs - y‖ := by
          rw [e]; exact norm_add₃_le
      _ ≤ ρ := by linarith
  have hBb : B ⊆ ball y ρ := fun x hx => by
    rw [mem_ball, dist_eq_norm]
    have hx' := hx
    rw [hBdef, mem_ball, dist_eq_norm] at hx'
    have e : x - y = (x - (xs + R' • ν)) + R' • ν + (xs - y) := by abel
    have h1 : ‖R' • ν‖ = R' := by rw [norm_smul, hν1, mul_one, Real.norm_of_nonneg hR'0.le]
    have h2 : R' ≤ (ρ - ‖xs - y‖) / 2 := min_le_right _ _
    calc ‖x - y‖ ≤ ‖x - (xs + R' • ν)‖ + ‖R' • ν‖ + ‖xs - y‖ := by
          rw [e]; exact norm_add₃_le
      _ < ρ := by linarith
  have hclB : closure B ⊆ Kset := fun x hx => by
    have hx' : x ∈ closedBall (xs + R' • ν) R' := closure_ball_subset_closedBall hx
    exact ⟨closure_mono hBΩ hx, by rw [mem_closedBall, dist_eq_norm]; exact hBcl x hx'⟩
  -- the Hopf lemma on `B`
  set Dw₁ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    fun x => ∑ i, Du i x • EuclideanSpace.proj (𝕜 := ℝ) i with hDw₁
  have hfd := hasFDerivAt_of_hasW2pWeakDerivs hΩo hWw (hwc.mono subset_closure)
    fun i => (hDuc i).mono subset_closure
  have hDw₁c : ContinuousOn Dw₁ (closure Ω) :=
    continuousOn_finsetSum _ fun i _ => (hDuc i).smul continuousOn_const
  have hnB : ‖xs - (xs + R' • ν)‖ = R' := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, hν1, mul_one, Real.norm_of_nonneg hR'0.le]
  have hv : 0 < ⟪-ν, xs - (xs + R' • ν)⟫ := by
    rw [sub_add_cancel_left, inner_neg_neg, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hν1]
    simpa using hR'0
  have hneg := StrongMax.fderiv_apply_neg_of_inner_pos hN isOpen_ball hlam0
    (fun x hx => hell x (hBΩ hx)) (fun x hx => hK x (hBΩ hx))
    (GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono' hWw hBΩ) hNq
    (ae_restrict_of_ae_restrict_of_subset (subset_inter hBΩ hBb) hLw |>.mono fun x hx => by
      nlinarith)
    (hwc.mono (closure_mono hBΩ)) (fun x hx => hwK x (hclB hx))
    (fun x hx => hpos x ⟨hBΩ hx, hBb hx⟩)
    (fun x hx => (hfd x (hBΩ hx)).differentiableAt.differentiableWithinAt)
    (hDw₁c.mono (closure_mono hBΩ)) (fun x hx => (hfd x (hBΩ hx)).fderiv.symm) hR'0
    subset_rfl hnB hws hv
  -- but the boundary condition and `n · ∇Z ≥ 0` give `∂_n w(xs) ≥ 0`
  have hBC := hB xs hxsfr
  have hsg := hsign xs ⟨hxsfr, hxsb⟩
  have hval0 : Dw₁ xs (-ν) = ∑ i, Du i xs * (-ν) i := by
    simp only [hDw₁, FunLike.coe_sum, Finset.sum_apply, smul_apply, proj_apply', smul_eq_mul]
  have hval : Dw₁ xs (-ν) = E0 * (2 * k * StrongMax.gaussFactor (-k) y xs *
      ⟪-ν, xs - y⟫) - ∑ i, (-ν) i * Dφ i xs := by
    rw [hval0, ← sum_mul_barrierD, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hDu]
    ring
  rw [hval] at hneg
  have hφs := hφ0 xs hxsK.1
  have hp0s := hp0 xs hxsfr
  have hG := StrongMax.gaussFactor_pos (-k) y xs
  have hE := Real.exp_pos (-(k * ρ ^ 2))
  have h1 : 0 ≤ E0 * (2 * k * StrongMax.gaussFactor (-k) y xs * ⟪-ν, xs - y⟫) := by
    positivity
  have h2 : ∑ i, (-ν) i * Dφ i xs = -(p0 xs * φ xs) := by
    simp only [hνdef] at hBC ⊢
    linarith
  rw [h2] at hneg
  nlinarith [mul_nonneg hp0s hφs]

end ReactionDiffusionLib.LamLou.Internal.SmallDiffusion

end
