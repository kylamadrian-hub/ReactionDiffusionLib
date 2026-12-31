/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Dyn.ClassicalAttract
public import ReactionDiffusionLib.LamLou.Ch02.IsCompetitionGloballyAsymptoticallyStable

/-!
# Classical solutions of (2.35): Lyapunov stability of the semi-trivial state (internal)

Lam–Lou §2.3, (2.35) with `σ = (1/τ, 1)`, diffusions
`(d₁/τ, d₂)`.
* `tendsto_of_isSandwich`: under the sandwich property, every orbit of the period map from `D`
  with nonzero second component converges to `(0, θ_v)`;
* `exists_small_time`: uniform continuity at `t = 0`;
* `period_lip`: Lipschitz dependence over one period between two trajectories;
* `stable_of_classical` (**Lyapunov stability**): data within `δ` of `(0, V(·, 0))` give
  solutions within `ε` of `(0, V)` for all `t ≥ 0`. Proof: up to time `n₀ + 2` by Lipschitz
  dependence (from a small time `s > 0`, uniform continuity at `t = 0`); afterwards the values at
  time `1` lie in the competitive interval `[(0, R), (c₀/2, θ_v/2)]_K`, `c₀ = min θ_v`, whose
  endpoint orbits converge to `(0, θ_v)` (the sandwich), plus one period of Lipschitz dependence.
* `gas_of_classical`: `IsCompetitionGloballyAsymptoticallyStable Ω τ d₁ d₂ m 0 V`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.stable_of_classical`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.gas_of_classical`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys ReactionDiffusionLib.LamLou.Internal.Ch02Dyn

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {hN : 0 < N}

/-- **Uniform continuity at `t = 0`.** -/
theorem exists_small_time (hΩc : IsCompact (closure Ω)) {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hf : ContinuousOn f (closure Ω ×ˢ Ici 0)) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 ≤ s → s ≤ s₀ → ∀ y ∈ closure Ω, |f (y, s) - f (y, 0)| < η := by
  have hK : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) := hΩc.prod isCompact_Icc
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hf.mono (prod_mono subset_rfl Icc_subset_Ici_self)))
    η hη
  refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, fun s hs0 hs y hy => ?_⟩
  have hs1 : s ≤ 1 := hs.trans (min_le_right _ _)
  have hd : dist (y, s) (y, (0 : ℝ)) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hs0]
    exact max_lt hδ (lt_of_le_of_lt (hs.trans (min_le_left _ _)) (by linarith))
  have h := hδf (y, s) ⟨hy, hs0, hs1⟩ (y, 0) ⟨hy, le_rfl, zero_le_one⟩ hd
  rwa [Real.dist_eq] at h

namespace NeuSys

section General

variable {d : Fin 2 → ℝ} (P : NeuSys hN Ω d) {σ : Fin 2 → ℝ}
  {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Orbits converge under the sandwich property** (nonzero second component). -/
theorem tendsto_of_isSandwich [CompactSpace (closure Ω)] (hΩ : IsSmoothConnectedDomain Ω)
    (hd1 : 0 < d 1) (hc : CompCoef Ω σ m) {θv : C(closure Ω, ℝ)} {M₀ : ℝ}
    (hS : P.IsSandwich σ m θv M₀) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D)
    (hx1 : x 1 ≠ 0) : Tendsto (fun n => (P.pmap σ m)^[n] x) atTop (𝓝 ![0, θv]) := by
  obtain ⟨M, hM, -, hxM, hM₀M⟩ := P.exists_bound_max hc x M₀
  set S := P.pmap σ m with hSdef
  have hlowD : (![0, ContinuousMap.const (closure Ω) M] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D := by
    rw [← P.mem_swap_D, sw_vec]; exact P.swap.const_axis_mem_D hM
  have hupD := P.const_axis_mem_D hM
  have hne1 : ∀ j, S^[j] x 1 ≠ 0 := by
    intro j
    induction j with
    | zero => exact hx1
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ne_zero_of_pos hΩ (P.pmap_pos hΩ hc 1 hd1 (P.iter_mem hc hx j) ih) (fun y => le_rfl)
  have hε := hS M hM₀M (fun n i y => S^[n] x i y)
    (fun n y => (P.mem_D.1 (P.iter_mem hc hx n) 0).2 y)
    (fun n y => (P.iter_compete hc hx hlowD (fun y => (P.mem_D.1 hx 0).2 y)
      (fun y => by simpa using hxM 1 y) n y).2)
    (fun n y => (P.iter_compete hc hupD hx (fun y => by simpa using hxM 0 y)
      (fun y => (P.mem_D.1 hx 1).2 y) n y).1)
    (fun k hk => by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine exists_pos_le (g := S^[j + 1] x 1) fun y => ?_
      rw [Function.iterate_succ_apply']
      exact P.pmap_pos hΩ hc 1 hd1 (P.iter_mem hc hx j) (hne1 j) y)
    (fun z hz k h0 h1 n y => by
      have := P.iter_compete hc hz (P.iter_mem hc hx k) h0 h1 n y
      rw [← Function.iterate_add_apply, Nat.add_comm n k] at this
      exact this)
  refine Metric.tendsto_atTop.2 fun ε hε0 => ?_
  obtain ⟨n₀, hn₀⟩ := hε (ε / 2) (by positivity)
  refine ⟨n₀, fun n hn => lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun i => ?_)
    (by linarith : ε / 2 < ε)⟩
  refine (ContinuousMap.dist_le (by positivity)).2 fun y => ?_
  rw [Real.dist_eq]
  obtain ⟨h0, h1⟩ := hn₀ n hn y
  fin_cases i
  · simpa using h0.le
  · simpa using h1.le

/-- **Lipschitz dependence over one period** between two trajectories. -/
theorem period_lip (hc : CompCoef Ω σ m) {w W : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hw : ∀ T : ℝ, 0 ≤ T → P.Sol σ m 0 T w) (hW : ∀ T : ℝ, 0 ≤ T → P.Sol σ m 0 T W) {R : ℝ}
    (hmR : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R)
    (hB : ∀ i, ∀ X ∈ closure Ω ×ˢ Ici 0, 0 ≤ w i X ∧ w i X ≤ R)
    (hBW : ∀ i, ∀ X ∈ closure Ω ×ˢ Ici 0, 0 ≤ W i X ∧ W i X ≤ R) (n : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (h0 : ∀ k, ∀ y ∈ closure Ω, |w k (y, (n : ℝ)) - W k (y, (n : ℝ))| ≤ A) :
    ∀ k, ∀ x ∈ closure Ω, ∀ r ∈ Icc (0 : ℝ) 1,
      |w k (x, n + r) - W k (x, n + r)| ≤ A * lipC σ R := by
  have hw1 := P.traj_shift hc hw n 1 zero_le_one
  have hW1 := P.traj_shift hc hW n 1 zero_le_one
  have hb1 : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 1,
      0 ≤ w i (X + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ))) ∧
        w i (X + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ))) ≤ R := fun i X hX =>
    hB i _ (shift_mem ⟨hX.1, hX.2.1⟩ n (Nat.cast_nonneg n))
  have hb2 : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 1,
      0 ≤ W i (X + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ))) ∧
        W i (X + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ))) ≤ R := fun i X hX =>
    hBW i _ (shift_mem ⟨hX.1, hX.2.1⟩ n (Nat.cast_nonneg n))
  have o1 := bound_open hmR hb1
  have o2 := bound_open hmR hb2
  have hlip := IsCompSol.abs_sub_le P.hyp hw1 hW1 hc.hσ (fun X hX => ⟨(o1 X hX).1,
    (o1 X hX).2.1, (o2 X hX).2.1⟩) (fun X hX k => ⟨(o1 X hX).2.2 k, (o2 X hX).2.2 k⟩) hA
    (fun k y hy => by
      have e : (y, (0 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ)) = (y, (n : ℝ)) := by
        ext <;> simp
      change |w k ((y, (0 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ))) -
        W k ((y, (0 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ)))| ≤ A
      rw [e]
      exact h0 k y hy)
  intro k x hx r hr
  have e : (x, r) + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ)) = (x, n + r) := by
    ext
    · simp
    · simp only [Prod.snd_add]; ring
  have h := hlip k x hx r hr
  simp only [e] at h
  have hcoef : 0 ≤ 2 * ((|σ 0| + |σ 1|) * (4 * |R|)) := by positivity
  have hexp := exp_mul_le_exp hcoef (by linarith [hr.2] : r - 0 ≤ 1)
  exact h.trans (mul_le_mul_of_nonneg_left hexp hA)

end General

section Classical

variable {τ d₁ d₂ : ℝ} (P : NeuSys hN Ω ![d₁ / τ, d₂]) {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Lyapunov stability for classical solutions.** See the module docstring. -/
theorem stable_of_classical [CompactSpace (closure Ω)] (hΩ : IsSmoothConnectedDomain Ω)
    (hτ : 0 < τ) (hd : ∀ i, 0 < (![d₁ / τ, d₂] : Fin 2 → ℝ) i)
    (hc : CompCoef Ω ![1 / τ, 1] m) {θv : C(closure Ω, ℝ)} {M₀ : ℝ}
    (hS : P.IsSandwich ![1 / τ, 1] m θv M₀)
    (hθvD : (![0, θv] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D) (hθvpos : ∀ y, 0 < θv y)
    {V : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hV : LamLou.IsCompetitionNeumannSolution Ω τ d₁ d₂ m 0 V)
    (hV0 : ∀ y : closure Ω, V ((y : EuclideanSpace ℝ (Fin N)), 0) = θv y)
    (hVper : ∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      LamLou.IsCompetitionNeumannSolution Ω τ d₁ d₂ m u v →
      (∀ x ∈ closure Ω, 0 ≤ u (x, 0) ∧ 0 ≤ v (x, 0)) →
      (∀ x ∈ closure Ω, |u (x, 0) - (0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, 0)| +
        |v (x, 0) - V (x, 0)| < δ) →
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ closure Ω,
        |u (x, t) - (0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, t)| + |v (x, t) - V (x, t)| < ε := by
  intro ε hε
  obtain ⟨c₀, hc₀, hc₀le⟩ := exists_pos_le hθvpos
  have hθv0 : ∀ y, 0 ≤ θv y := fun y => (hθvpos y).le
  have hV0' : ∀ x ∈ closure Ω, 0 ≤ (0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, 0) ∧
      0 ≤ V (x, 0) := fun x hx => ⟨le_rfl, by rw [hV0 ⟨x, hx⟩]; exact hθv0 _⟩
  have hVnn := P.nonneg_of_classical hτ hc.cont hV hV0'
  -- bounds of `V`
  obtain ⟨BW, hBW⟩ := P.traj_bound_of_classical hτ hc hV hV0'
  obtain ⟨BV1, hBV1⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    (hV.2.1.mono (prod_mono subset_rfl (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0)))
  have hVle : ∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t) ≤ max |BV1| BW := by
    intro x hx t ht
    rcases le_or_gt t 1 with h1 | h1
    · have := hBV1 (x, t) ⟨hx, ht, h1⟩
      rw [Real.norm_eq_abs] at this
      exact ((le_abs_self _).trans (this.trans (le_abs_self _))).trans (le_max_left _ _)
    · have := (hBW 1 (x, t - 1) ⟨hx, by rw [mem_Ici]; linarith⟩).2
      rw [shift_one, sub_add_cancel] at this
      exact this.trans (le_max_right _ _)
  obtain ⟨Rm, hRm, hmRm, hθR⟩ := P.exists_bound hc ![θv, 0]
  have hθRm : ∀ y, θv y ≤ Rm := fun y => (le_abs_self _).trans (by simpa using hθR 0 y)
  set R := max (Rm + 2) (max |BV1| BW) with hRdef
  have hR2 : Rm + 2 ≤ R := le_max_left _ _
  have hR : 0 < R := by linarith
  have hmR : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R := fun X hX =>
    (hmRm X hX).trans (by linarith)
  have hVR : ∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t) ≤ R := fun x hx t ht =>
    (hVle x hx t ht).trans (le_max_right _ _)
  set Cexp := 2 * ((|(![1 / τ, 1] : Fin 2 → ℝ) 0| + |(![1 / τ, 1] : Fin 2 → ℝ) 1|) * (4 * |R|))
    with hCexp
  have hCexp0 : 0 ≤ Cexp := by positivity
  have hL1 : 1 ≤ lipC ![1 / τ, 1] R := Real.one_le_exp hCexp0
  -- the two endpoints of the competitive interval
  set zp : Fin 2 → C(closure Ω, ℝ) :=
    ![ContinuousMap.const (closure Ω) (c₀ / 2), (1 / 2 : ℝ) • θv] with hzp
  set zR : Fin 2 → C(closure Ω, ℝ) := ![0, ContinuousMap.const (closure Ω) R] with hzR
  have hθvL : θv ∈ P.L 1 := by simpa using (P.mem_D.1 hθvD 1).1
  have hzpD : zp ∈ P.D := by
    refine P.mem_D.2 fun i => ?_
    fin_cases i
    · refine ⟨P.const_mem_L 0 _, fun y => ?_⟩
      change 0 ≤ c₀ / 2
      positivity
    · refine ⟨(P.L 1).smul_mem _ hθvL, fun y => ?_⟩
      simp only [hzp]
      simp [hθv0 y]
  have hzRD : zR ∈ P.D := by
    rw [← P.mem_swap_D, show sw zR = ![ContinuousMap.const (closure Ω) R, 0] from sw_vec _ _]
    exact P.swap.const_axis_mem_D hR.le
  have hzp1 : zp 1 ≠ 0 := ne_zero_of_pos hΩ (h := fun y => θv y / 2)
    (fun y => by linarith [hθvpos y]) (fun y => by simp [hzp]; linarith)
  have hzR1 : zR 1 ≠ 0 := ne_zero_of_pos hΩ (h := fun _ => R) (fun _ => hR)
    (fun y => by simp [hzR])
  have hlimp := P.tendsto_of_isSandwich hΩ (hd 1) hc hS hzpD hzp1
  have hlimR := P.tendsto_of_isSandwich hΩ (hd 1) hc hS hzRD hzR1
  set ε₁ := ε / (4 * lipC ![1 / τ, 1] R) with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hlimp) ε₁ hε₁
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hlimR) ε₁ hε₁
  set n₀ := N₁ + N₂ with hn₀
  set E := Real.exp (Cexp * ((n₀ : ℝ) + 2)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set δ := min (1 / 4) (min (c₀ / (8 * E)) (ε / (8 * E))) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδc : δ * (8 * E) ≤ c₀ := by
    have : δ ≤ c₀ / (8 * E) :=
      (min_le_right (1 / 4) _).trans (min_le_left (c₀ / (8 * E)) (ε / (8 * E)))
    rw [le_div_iff₀ (by positivity)] at this
    exact this
  have hδε : δ * (8 * E) ≤ ε := by
    have : δ ≤ ε / (8 * E) :=
      (min_le_right (1 / 4) _).trans (min_le_right (c₀ / (8 * E)) (ε / (8 * E)))
    rw [le_div_iff₀ (by positivity)] at this
    exact this
  refine ⟨δ, hδ, fun u v huv h0 hδuv t ht x hx => ?_⟩
  have hdat : ∀ y ∈ closure Ω, |u (y, 0)| < δ ∧ |v (y, 0) - V (y, 0)| < δ := fun y hy => by
    have := hδuv y hy
    simp only [Pi.zero_apply, sub_zero] at this
    exact ⟨by linarith [abs_nonneg (v (y, 0) - V (y, 0))], by linarith [abs_nonneg (u (y, 0))]⟩
  rcases ht.eq_or_lt with rfl | htpos
  · have := hδuv x hx
    nlinarith
  -- a small time `s`
  have hΩc := P.isCompact_closure
  obtain ⟨su, hsu, hsuf⟩ := exists_small_time hΩc huv.1 hδ
  obtain ⟨sv, hsv, hsvf⟩ := exists_small_time hΩc huv.2.1 hδ
  obtain ⟨sV, hsV, hsVf⟩ := exists_small_time hΩc hV.2.1 hδ
  set s := min (min su (min sv sV)) (min (t / 2) (1 / 2)) with hsdef
  have hs0 : 0 < s := lt_min (lt_min hsu (lt_min hsv hsV)) (lt_min (by linarith) (by norm_num))
  have hsu' : s ≤ su := (min_le_left _ _).trans (min_le_left _ _)
  have hsv' : s ≤ sv := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsV' : s ≤ sV := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hst : s < t := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hs1 : s < 1 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hus := hsuf s hs0.le hsu'
  have hvs := hsvf s hs0.le hsv'
  have hVs := hsVf s hs0.le hsV'
  have hnn := P.nonneg_of_classical hτ hc.cont huv h0
  -- bounds after `s`
  have hbnd : ∀ k, ∀ X ∈ closure Ω ×ˢ Ici s, 0 ≤ (![u, v] : Fin 2 → _ → ℝ) k X ∧
      (![u, v] : Fin 2 → _ → ℝ) k X ≤ R := by
    intro k X hX
    refine ⟨hnn k X ⟨hX.1, hs0.le.trans hX.2⟩, ?_⟩
    have hsol := P.sol_of_classical hτ huv (s := s) (T := X.2) hs0
    obtain ⟨B0, hB0⟩ := (hΩc.prod isCompact_Icc).exists_bound_of_continuousOn (hsol 0).cont
    obtain ⟨B1, hB1⟩ := (hΩc.prod isCompact_Icc).exists_bound_of_continuousOn (hsol 1).cont
    have hle := IsCompSol.le_bound P.hyp hsol hc.hσ hR.le (B := max R (max B0 B1))
      (fun Y hY => ?_) (fun Y hY l => hnn l Y ⟨subset_closure hY.1, hs0.le.trans hY.2.1.le⟩)
      (fun Y hY => (le_abs_self _).trans (hmR Y ⟨subset_closure hY.1, mem_univ _⟩))
      (fun l y hy => ?_)
    · exact hle k X.1 hX.1 X.2 ⟨hX.2, le_rfl⟩
    · have hY' : Y ∈ closure Ω ×ˢ Icc s X.2 := ⟨subset_closure hY.1, hY.2.1.le, hY.2.2.le⟩
      have h2 := hB0 Y hY'
      have h3 := hB1 Y hY'
      rw [Real.norm_eq_abs] at h2 h3
      refine ⟨(hmR Y ⟨hY'.1, mem_univ _⟩).trans (le_max_left _ _), fun l => ?_⟩
      obtain rfl | rfl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
      · exact h2.trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact h3.trans ((le_max_right _ _).trans (le_max_right _ _))
    · obtain ⟨hu0, hv0⟩ := hdat y hy
      have h1 := hus y hy
      have h2 := hvs y hy
      have h3 : V (y, 0) = θv ⟨y, hy⟩ := hV0 ⟨y, hy⟩
      have h4 := hθRm ⟨y, hy⟩
      rw [abs_lt] at hu0 hv0 h1 h2
      obtain rfl | rfl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
      · change u (y, s) ≤ R
        linarith
      · change v (y, s) ≤ R
        linarith
  have hbV : ∀ k, ∀ X ∈ closure Ω ×ˢ Ici (0 : ℝ),
      0 ≤ (![0, V] : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) k X ∧
      (![0, V] : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) k X ≤ R := by
    intro k X hX
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · exact ⟨le_rfl, hR.le⟩
    · exact ⟨hVnn 1 X hX, hVR X.1 hX.1 X.2 hX.2⟩
  -- Lipschitz dependence on `[s, t + 2]`
  have hsolu := P.sol_of_classical hτ huv (s := s) (T := t + 2) hs0
  have hsolV := P.sol_of_classical hτ hV (s := s) (T := t + 2) hs0
  have hinit : ∀ k, ∀ y ∈ closure Ω, |(![u, v] : Fin 2 → _ → ℝ) k (y, s) -
      (![0, V] : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) k (y, s)| ≤ 3 * δ := by
    intro k y hy
    obtain ⟨hu0, hv0⟩ := hdat y hy
    have h1 := hus y hy
    have h2 := hvs y hy
    have h3 := hVs y hy
    rw [abs_lt] at hu0 hv0 h1 h2 h3
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · change |u (y, s) - 0| ≤ 3 * δ
      rw [sub_zero, abs_le]
      constructor <;> linarith
    · change |v (y, s) - V (y, s)| ≤ 3 * δ
      rw [abs_le]
      constructor <;> linarith
  have hlip := IsCompSol.abs_sub_le P.hyp hsolu hsolV hc.hσ (B := R) (fun X hX => by
      have hX1 : X ∈ closure Ω ×ˢ Ici s := ⟨subset_closure hX.1, hX.2.1.le⟩
      have hX0 : X ∈ closure Ω ×ˢ Ici 0 := ⟨subset_closure hX.1, (hs0.trans hX.2.1).le⟩
      refine ⟨hmR X ⟨hX1.1, mem_univ _⟩, fun k => ?_, fun k => ?_⟩
      · rw [abs_of_nonneg (hbnd k X hX1).1]; exact (hbnd k X hX1).2
      · rw [abs_of_nonneg (hbV k X hX0).1]; exact (hbV k X hX0).2)
    (fun X hX k => ⟨(hbnd k X ⟨subset_closure hX.1, hX.2.1.le⟩).1,
      (hbV k X ⟨subset_closure hX.1, (hs0.trans hX.2.1).le⟩).1⟩) (by positivity) hinit
  have hexpE : ∀ k, ∀ y ∈ closure Ω, ∀ t' ∈ Icc s (t + 2), t' ≤ (n₀ : ℝ) + 2 →
      |(![u, v] : Fin 2 → _ → ℝ) k (y, t') -
        (![0, V] : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) k (y, t')| ≤
        3 * δ * E := by
    intro k y hy t' ht' hle
    have h := hlip k y hy t' ht'
    have h2 : Real.exp (Cexp * (t' - s)) ≤ E :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hCexp0)
    exact h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hδE : 0 < δ * E := by positivity
  rcases le_or_gt t ((n₀ : ℝ) + 2) with hA | hB
  · have h0' := hexpE 0 x hx t ⟨hst.le, by linarith⟩ hA
    have h1' := hexpE 1 x hx t ⟨hst.le, by linarith⟩ hA
    change |u (x, t) - (0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, t)| ≤ 3 * δ * E at h0'
    change |v (x, t) - V (x, t)| ≤ 3 * δ * E at h1'
    linarith
  -- after `n₀ + 2`: the sandwich at time `1`
  have hone : ∀ k, ∀ y ∈ closure Ω, |(![u, v] : Fin 2 → _ → ℝ) k (y, 1) -
      (![0, V] : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) k (y, 1)| ≤ 3 * δ * E := fun k y hy =>
    hexpE k y hy 1 ⟨hs1.le, by linarith⟩ (by linarith [(Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)])
  have h3δ : 3 * δ * E ≤ c₀ / 2 := by nlinarith
  have hVn : ∀ (n : ℕ) (y : closure Ω), V ((y : EuclideanSpace ℝ (Fin N)), (n : ℝ)) = θv y := by
    intro n y
    induction n with
    | zero => simpa using hV0 y
    | succ n ih =>
      push_cast
      rw [hVper y y.2 n (Nat.cast_nonneg n), ih]
  have hw := P.traj_sol_of_classical hτ hc huv
  have hW := P.traj_sol_of_classical hτ hc hV
  have hBw : ∀ i, ∀ X ∈ closure Ω ×ˢ Ici 0,
      0 ≤ (![u, v] : Fin 2 → _ → ℝ) i (X + ((0 : EuclideanSpace ℝ (Fin N)), 1)) ∧
        (![u, v] : Fin 2 → _ → ℝ) i (X + ((0 : EuclideanSpace ℝ (Fin N)), 1)) ≤ R :=
    fun i X hX => hbnd i _ ⟨(shift_mem hX 1 zero_le_one).1, by
      simp only [Prod.snd_add, mem_Ici]; linarith [mem_Ici.1 hX.2]⟩
  have hBW' : ∀ i, ∀ X ∈ closure Ω ×ˢ Ici 0,
      0 ≤ (![0, V] : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) i
        (X + ((0 : EuclideanSpace ℝ (Fin N)), 1)) ∧
        (![0, V] : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) i
          (X + ((0 : EuclideanSpace ℝ (Fin N)), 1)) ≤ R :=
    fun i X hX => hbV i _ (shift_mem hX 1 zero_le_one)
  have hw00 : ∀ y : closure Ω, (![u, v] : Fin 2 → _ → ℝ) 0
      (((y : EuclideanSpace ℝ (Fin N)), 0) + ((0 : EuclideanSpace ℝ (Fin N)), 1)) ≤ zp 0 y := by
    intro y
    have h := hone 0 y y.2
    change |u ((y : EuclideanSpace ℝ (Fin N)), 1) - 0| ≤ 3 * δ * E at h
    rw [shift_one, zero_add]
    change u ((y : EuclideanSpace ℝ (Fin N)), 1) ≤ c₀ / 2
    rw [sub_zero, abs_le] at h
    linarith
  have hw01 : ∀ y : closure Ω, zp 1 y ≤ (![u, v] : Fin 2 → _ → ℝ) 1
      (((y : EuclideanSpace ℝ (Fin N)), 0) + ((0 : EuclideanSpace ℝ (Fin N)), 1)) := by
    intro y
    have h := hone 1 y y.2
    change |v ((y : EuclideanSpace ℝ (Fin N)), 1) - V ((y : EuclideanSpace ℝ (Fin N)), 1)| ≤
      3 * δ * E at h
    have h1 := hVn 1 y
    rw [Nat.cast_one] at h1
    rw [h1, abs_le] at h
    rw [shift_one, zero_add]
    change (1 / 2 : ℝ) * θv y ≤ v ((y : EuclideanSpace ℝ (Fin N)), 1)
    linarith [hc₀le y]
  have hw00' : ∀ y : closure Ω, zR 0 y ≤ (![u, v] : Fin 2 → _ → ℝ) 0
      (((y : EuclideanSpace ℝ (Fin N)), 0) + ((0 : EuclideanSpace ℝ (Fin N)), 1)) := fun y => by
    simpa [hzR] using (hBw 0 ((y : EuclideanSpace ℝ (Fin N)), 0) ⟨y.2, mem_Ici.2 le_rfl⟩).1
  have hw01' : ∀ y : closure Ω, (![u, v] : Fin 2 → _ → ℝ) 1
      (((y : EuclideanSpace ℝ (Fin N)), 0) + ((0 : EuclideanSpace ℝ (Fin N)), 1)) ≤ zR 1 y :=
    fun y => by
      simpa [hzR] using (hBw 1 ((y : EuclideanSpace ℝ (Fin N)), 0) ⟨y.2, mem_Ici.2 le_rfl⟩).2
  set n := ⌊t - 1⌋₊ with hndef
  have hnt : (n : ℝ) ≤ t - 1 := Nat.floor_le (by linarith)
  have htn : t - 1 < n + 1 := Nat.lt_floor_add_one _
  have hn₀n : n₀ ≤ n := Nat.le_floor (by linarith)
  have hup := P.traj_le_iter hc hw hBw hzpD hw00 hw01 n
  have hlo := P.iter_le_traj hc hw hBw hzRD hw00' hw01' n
  have hinit_n : ∀ k, ∀ y ∈ closure Ω,
      |(![u, v] : Fin 2 → _ → ℝ) k ((y, (n : ℝ)) + ((0 : EuclideanSpace ℝ (Fin N)), 1)) -
        (![0, V] : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) k
          ((y, (n : ℝ)) + ((0 : EuclideanSpace ℝ (Fin N)), 1))| ≤
        ε₁ := by
    intro k y hy
    obtain ⟨u1, u2⟩ := hup ⟨y, hy⟩
    obtain ⟨l1, l2⟩ := hlo ⟨y, hy⟩
    have e1 := abs_sub_le_dist_pi ((P.pmap ![1 / τ, 1] m)^[n] zp) ![0, θv] 0 ⟨y, hy⟩
    have e2 := abs_sub_le_dist_pi ((P.pmap ![1 / τ, 1] m)^[n] zp) ![0, θv] 1 ⟨y, hy⟩
    have e3 := abs_sub_le_dist_pi ((P.pmap ![1 / τ, 1] m)^[n] zR) ![0, θv] 1 ⟨y, hy⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ContinuousMap.zero_apply, sub_zero] at e1 e2 e3
    have d1 := hN₁ n (by omega)
    have d2 := hN₂ n (by omega)
    obtain ⟨a1, a2⟩ := abs_lt.1 (e1.trans_lt d1)
    obtain ⟨b1, b2⟩ := abs_lt.1 (e2.trans_lt d1)
    obtain ⟨c1, c2⟩ := abs_lt.1 (e3.trans_lt d2)
    have hnn0 := (hBw 0 (y, (n : ℝ)) ⟨hy, mem_Ici.2 (Nat.cast_nonneg n)⟩).1
    have hVy := hVn (n + 1) ⟨y, hy⟩
    push_cast at hVy
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · change |(![u, v] : Fin 2 → _ → ℝ) 0 ((y, (n : ℝ)) + ((0 : EuclideanSpace ℝ (Fin N)), 1)) -
        0| ≤ ε₁
      rw [sub_zero, abs_le]
      constructor <;> linarith
    · change |(![u, v] : Fin 2 → _ → ℝ) 1 ((y, (n : ℝ)) + ((0 : EuclideanSpace ℝ (Fin N)), 1)) -
        V ((y, (n : ℝ)) + ((0 : EuclideanSpace ℝ (Fin N)), 1))| ≤ ε₁
      rw [shift_one, hVy]
      rw [shift_one] at u2 l2
      rw [abs_le]
      constructor <;> linarith
  have hpl := P.period_lip hc hw hW hmR hBw hBW' n hε₁.le hinit_n
  have hr : t - 1 - n ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h0' := hpl 0 x hx (t - 1 - n) hr
  have h1' := hpl 1 x hx (t - 1 - n) hr
  have e : ((x, (n : ℝ) + (t - 1 - n)) + ((0 : EuclideanSpace ℝ (Fin N)), (1 : ℝ))) = (x, t) := by
    ext
    · simp
    · simp only [Prod.snd_add]; ring
  simp only [e] at h0' h1'
  change |u (x, t) - (0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, t)| ≤ _ at h0'
  change |v (x, t) - V (x, t)| ≤ _ at h1'
  have h3 : ε₁ * lipC ![1 / τ, 1] R = ε / 4 := by
    rw [hε₁def]; field_simp
  linarith

/-- **Global asymptotic stability of `(0, V)`** (as in Theorem 2.3.2), given the sandwich
property and the classical periodic solution `(0, V)` with `V(·, 0) = θ_v`. -/
theorem gas_of_classical [CompactSpace (closure Ω)] (hΩ : IsSmoothConnectedDomain Ω)
    (hτ : 0 < τ) (hd : ∀ i, 0 < (![d₁ / τ, d₂] : Fin 2 → ℝ) i)
    (hc : CompCoef Ω ![1 / τ, 1] m) {θv : C(closure Ω, ℝ)} {M₀ : ℝ}
    (hS : P.IsSandwich ![1 / τ, 1] m θv M₀) (hM₀ : 0 ≤ M₀)
    (hθvD : (![0, θv] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D) (hθvpos : ∀ y, 0 < θv y)
    {V : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hV : LamLou.IsCompetitionNeumannSolution Ω τ d₁ d₂ m 0 V)
    (hV0 : ∀ y : closure Ω, V ((y : EuclideanSpace ℝ (Fin N)), 0) = θv y)
    (hVper : ∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) :
    LamLou.IsCompetitionGloballyAsymptoticallyStable Ω τ d₁ d₂ m 0 V := by
  refine ⟨fun ε hε => ?_, fun u v huv h0 _ hv0 =>
    P.attract_of_classical hΩ hτ hd hc hS hM₀ (fun y => (hθvpos y).le) hV hV0 hVper huv h0 hv0⟩
  obtain ⟨δ, hδ, h⟩ := P.stable_of_classical hΩ hτ hd hc hS hθvD hθvpos hV hV0 hVper ε hε
  exact ⟨δ, hδ, fun u v huv h0 _ _ hδ' => h u v huv h0 hδ'⟩

/-- **Global attraction, relative to the classical regularity of the semi-trivial state.** Under
the hypotheses of `tendsto_snd_state` for (2.35) (`σ = (1/τ, 1)`, diffusions `(d₁/τ, d₂)`):
there is a positive fixed point `(0, θ_v)` of the period map such that every classical periodic
solution `(0, V)` of (2.35) with `V(·, 0) = θ_v` is globally asymptotically stable in the sense
of `IsCompetitionGloballyAsymptoticallyStable`. The existence of such a classical `V` is the
interior `C^{2,1}` regularity of `Ch02E4`. -/
theorem gas_of_e3 [CompactSpace (closure Ω)] (hΩ : IsSmoothConnectedDomain Ω) (hτ : 0 < τ)
    (hd : ∀ i, 0 < (![d₁ / τ, d₂] : Fin 2 → ℝ) i) (hc : CompCoef Ω ![1 / τ, 1] m)
    {θ : C(closure Ω, ℝ)} (hθ : (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D)
    (hθfix : P.pmap ![1 / τ, 1] m ![θ, 0] = ![θ, 0]) (hθne : θ ≠ 0)
    {Θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hΘ : ∀ (T' : ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (B : ℝ), 1 ≤ T' →
      P.Sol ![1 / τ, 1] m 0 T' u →
      (∀ i (y : closure Ω), u i (y, 0) = (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) i y) →
      (∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T', 0 ≤ u i X ∧ u i X ≤ B) →
      ∀ X ∈ closure Ω ×ˢ Icc 0 1, Θ X = u 0 X)
    {μ : ℝ} (hμ : μ < 0) {ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hψ : LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N d₂) 0
      (fun X => (![1 / τ, 1] : Fin 2 → ℝ) 1 * (m X - Θ X)) (fun X => -inwardUnitNormal Ω X.1) 0
      ψ (fun X => μ * ψ X))
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 < ψ X)
    (hnoco : ∀ x ∈ P.D, P.pmap ![1 / τ, 1] m x = x → x 0 = 0 ∨ x 1 = 0) :
    ∃ θv : C(closure Ω, ℝ), (![0, θv] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D ∧
      P.pmap ![1 / τ, 1] m ![0, θv] = ![0, θv] ∧ (∀ y, 0 < θv y) ∧
      ∀ V : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        LamLou.IsCompetitionNeumannSolution Ω τ d₁ d₂ m 0 V →
        (∀ y : closure Ω, V ((y : EuclideanSpace ℝ (Fin N)), 0) = θv y) →
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) →
        LamLou.IsCompetitionGloballyAsymptoticallyStable Ω τ d₁ d₂ m 0 V := by
  have hσ : ∀ i, 0 < (![1 / τ, 1] : Fin 2 → ℝ) i := fun i => by
    fin_cases i
    · exact one_div_pos.2 hτ
    · exact one_pos
  obtain ⟨θv, M₀, hθv, hθvfix, hθvpos, hM₀, -, -, hS⟩ :=
    P.exists_isSandwich hΩ hd hσ hc hθ hθfix hθne hΘ hμ hψ hψpos hnoco
  exact ⟨θv, hθv, hθvfix, hθvpos, fun V hV hV0 hVper =>
    P.gas_of_classical hΩ hτ hd hc hS hM₀ hθv hθvpos hV hV0 hVper⟩

end Classical

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
