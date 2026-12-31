/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.LogLower
public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.PerIco
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.PerBridge
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompStrong

/-!
# Fixed points of the period map are periodic strong solutions (internal)

Lam–Lou §2.3, the logistic equation (2.36) divided by `τ`, as the axis `x_1 = 0` of the
competition system. Let `(θ, 0) ∈ D` be a fixed point of the period map and
`u` the solution on `[0, 2]` with data `(θ, 0)`, so that `u_1 ≡ 0` and `u_0(·, 1) = θ = u_0(·, 0)`.

* `exists_perNeumann_of_fix`: `u_0` is in the periodic resolvent class `IsPerNeumannSol` of
  `w_t − d_0 Δw + w = F`, `F = σ_0 u_0 (m − u_0) + u_0`, with the global `W^{2,1}_{N+3}`
  regularity. Route: the periodic resolvent solution `v` with the source `F`
  (`exists_periodic_resolvent_const`) is a source-class solution (`src_of_perNeumann`); the
  difference `D = u_0 − v` solves `D_t − d_0 ΔD = −D`, so `e^t D` has source `0` and
  `|D(·, 1)| ≤ e^{−1} sup |D(·, 0)|`; with `D(·, 1) = D(·, 0)` this forces `D = 0`.
* `exists_periodic_of_fix`: the periodic extension `Θ = perIco u_0` is continuous on `Ω̄ × ℝ`,
  `1`-periodic, nonnegative, equal to `θ` at `t = 0` and to `u_0` on `Ω̄ × [0, 1]` for every
  bounded nonnegative solution `u` with data `(θ, 0)`, and is a Lam–Lou periodic strong solution
  of `Θ_t − d_0 ΔΘ − σ_0 (m − Θ) Θ = 0`, Neumann (all exponents, by the bootstrap
  `strongSol_all_of_isPerNeumannSol`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.isPerNeumannSol_congr_eqOn`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.exists_perNeumann_of_fix`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.exists_periodic_of_fix`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {d : Fin 2 → ℝ} {hN : 0 < N}

/-- **Congruence of the periodic resolvent class** under equality on `Ω̄ × [0, 1]`. -/
theorem isPerNeumannSol_congr_eqOn {d₀ k q : ℝ} {f u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hΩo : IsOpen Ω) (h : IsPerNeumannSol Ω d₀ k q f u)
    (huv : ∀ X ∈ closure Ω ×ˢ Icc 0 1, u X = v X) : IsPerNeumannSol Ω d₀ k q f v := by
  obtain ⟨hc, hp, hs, Du, hDc, hDd, hb⟩ := h
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  refine ⟨hc.congr fun X hX => (huv X hX).symm, fun x hx => ?_, strongSol_congr_ae hs ?_, Du,
    hDc, fun X hX => ?_, hb⟩
  · rw [← huv (x, 0) ⟨hx, le_rfl, zero_le_one⟩, ← huv (x, 1) ⟨hx, zero_le_one, le_rfl⟩]
    exact hp x hx
  · filter_upwards [ae_restrict_mem hQm] with X hX
    exact huv X ⟨subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩
  · refine (hDd X hX).congr_of_eventuallyEq ?_
    filter_upwards [hΩo.mem_nhds hX.1] with y hy
    exact (huv (y, X.2) ⟨subset_closure hy, hX.2⟩).symm

namespace NeuSys

variable (P : NeuSys hN Ω d) {σ : Fin 2 → ℝ} {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Periodic resolvent solutions are source-class solutions** (zero-order term moved to the
source, Neumann data of species `0`). -/
theorem src_of_perNeumann {k : ℝ} {F v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hv : IsPerNeumannSol Ω (d 0) k (expQ N) F v) :
    IsSrcSol Ω (constA N (d 0)) 0 (ptOf (P.β 0)) (fun _ => 0) (p0Of (P.γ 0)) 0 1
      (fun X => F X - k * v X) v := by
  obtain ⟨hc, -, hs, Du, hDc, hDd, hb⟩ := hv
  refine ⟨hc, fun Q' h1 h2 h3 => ?_, ⟨Du, hDc.mono (prod_mono subset_rfl Ioc_subset_Icc_self),
    fun X hX => hDd X ⟨hX.1, Ioc_subset_Icc_self hX.2⟩, fun X hX => ?_⟩⟩
  · have hQ'Q : Q' ⊆ Ω ×ˢ Ioc 0 1 := fun X hX => by
      have := h3 (subset_closure hX)
      exact ⟨this.1, this.2.1, this.2.2.le⟩
    have hfin : volume Q' ≠ ⊤ := (h2.measure_lt_top.trans_le' (measure_mono subset_closure)).ne
    have hr : (N : ℝ) + 1 ≤ expQ N := by unfold expQ; linarith
    have h := strongSol_restrict hQ'Q hfin hr (strongSol_change_c (c₂ := fun _ => 0) hs)
    convert h using 1
    funext X
    ring
  · obtain ⟨e1, e2⟩ := P.heq 0 X ⟨hX.1, mem_univ _⟩
    rw [e1, e2, zero_mul, add_zero]
    exact hb X ⟨hX.1, Ioc_subset_Icc_self hX.2⟩

/-- **A fixed point of the period map on the first axis gives a periodic resolvent solution.**
See the module docstring. -/
theorem exists_perNeumann_of_fix (hΩ : IsSmoothConnectedDomain Ω) (hd : 0 < d 0)
    (hc : CompCoef Ω σ m) {θ : C(closure Ω, ℝ)}
    (hθ : (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D) (hfix : P.pmap σ m ![θ, 0] = ![θ, 0]) :
    ∃ (u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (R : ℝ), 0 ≤ R ∧
      (∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R) ∧ P.Sol σ m 0 2 u ∧
      (∀ i (y : closure Ω), u i (y, 0) = (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) i y) ∧
      (∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 2, 0 ≤ u i X ∧ u i X ≤ R) ∧
      IsPerNeumannSol Ω (d 0) 1 (expQ N) (fun X => σ 0 * u 0 X * (m X - u 0 X) + u 0 X)
        (u 0) := by
  set x : Fin 2 → C(closure Ω, ℝ) := ![θ, 0] with hx
  obtain ⟨R, hR0, hmR, hxR⟩ := P.exists_bound hc x
  obtain ⟨u, hu, hu0, hb⟩ := P.exists_sol' hc (by norm_num : (1 : ℝ) ≤ 2) hR0 hmR hθ
    (fun i y => (le_abs_self _).trans (hxR i y))
  refine ⟨u, R, hR0, hmR, hu, hu0, hb, ?_⟩
  have hu1 := P.sol_snd_eq_zero hu hmR hb (fun z hz => by rw [hu0 1 ⟨z, hz⟩]; simp [hx])
  have hper : ∀ y ∈ closure Ω, u 0 (y, 1) = u 0 (y, 0) := by
    intro y hy
    have e := P.pmap_eq hc hθ (by norm_num) hu hu0 hb 0 ⟨y, hy⟩
    rw [hfix] at e
    rw [← e, hu0 0 ⟨y, hy⟩]
  -- the source
  set F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun X => σ 0 * u 0 X * (m X - u 0 X) + u 0 X
    with hF
  have hK : closure Ω ×ˢ Icc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 2 :=
    prod_mono subset_rfl (Icc_subset_Icc_right (by norm_num))
  have hu0c : ContinuousOn (u 0) (closure Ω ×ˢ Icc 0 1) := (hu 0).cont.mono hK
  have hmc : ContinuousOn m (closure Ω ×ˢ Icc 0 1) :=
    hc.cont.mono (prod_mono subset_rfl (subset_univ _))
  have hFc : ContinuousOn F (closure Ω ×ˢ Icc 0 1) :=
    ((continuousOn_const.mul hu0c).mul (hmc.sub hu0c)).add hu0c
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := P.isOpen.measurableSet.prod measurableSet_Ioc
  have hQK : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioc_subset_Icc_self
  have hFm : AEStronglyMeasurable F (volume.restrict (Ω ×ˢ Ioc 0 1)) :=
    (hFc.mono hQK).aestronglyMeasurable hQm
  have hfinQ : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) := by
    refine isFiniteMeasure_restrict.2 ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top P.isBounded.measure_lt_top.ne (by simp)
  obtain ⟨CF, hCF⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hFc
  have hFq : MemLp F (ENNReal.ofReal (expQ N)) (volume.restrict (Ω ×ˢ Ioc 0 1)) :=
    MemLp.of_bound hFm CF ((ae_restrict_mem hQm).mono fun X hX => hCF X (hQK hX))
  obtain ⟨C, -, hR⟩ := exists_periodic_resolvent_const hN hΩ hd one_pos (lt_expQ N)
  obtain ⟨v, hvc, hvp, hvs, hvg, -⟩ :=
    hR hFm.mk hFm.stronglyMeasurable_mk.measurable (hFq.ae_eq hFm.ae_eq_mk)
  have hv : IsPerNeumannSol Ω (d 0) 1 (expQ N) F v :=
    IsPerNeumannSol.congr_src ⟨hvc, hvp, hvs, hvg⟩ hFm.ae_eq_mk.symm
  -- the difference `D = u₀ − v`
  have hD := ((hu 0).mono_right (by norm_num : (1 : ℝ) ≤ 2)).sub (P.src_of_perNeumann hv)
  have hD' : IsSrcSol Ω (constA N (d 0)) 0 (ptOf (P.β 0)) (fun _ => 0) (p0Of (P.γ 0)) 0 1
      (fun X => -(u 0 X - v X)) (fun X => u 0 X - v X) := by
    refine hD.congr_src fun X hX => ?_
    have e1 : u 1 X = 0 :=
      hu1 X.1 (subset_closure hX.1) X.2 ⟨hX.2.1.le, by linarith [hX.2.2]⟩
    simp only [compSrc, hF, e1]
    ring
  have hw := Ch02Sys.IsSrcSol.timeMul Real.contDiff_exp hD'
  have hw' : IsSrcSol Ω (constA N (d 0)) 0 (ptOf (P.β 0)) (fun _ => 0) (p0Of (P.γ 0)) 0 1
      (fun _ => 0) (fun X => Real.exp X.2 * (u 0 X - v X)) := by
    refine hw.congr_src fun X _ => ?_
    simp only [Real.deriv_exp]
    ring
  -- the contraction bound
  have hA : ∀ M : ℝ, 0 ≤ M → (∀ y ∈ closure Ω, |u 0 (y, 0) - v (y, 0)| ≤ M) →
      ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) 1, |Real.exp t * (u 0 (y, t) - v (y, t))| ≤ M := by
    intro M hM h0 y hy t ht
    have h := hw'.abs_le (P.hyp 0) hM le_rfl (fun _ _ => by simp)
      (fun z hz => by simpa using h0 z hz) y hy t ht
    simpa using h
  have hC : ∀ M : ℝ, 0 ≤ M → (∀ y ∈ closure Ω, |u 0 (y, 0) - v (y, 0)| ≤ M) →
      ∀ y ∈ closure Ω, |u 0 (y, 0) - v (y, 0)| ≤ Real.exp (-1) * M := by
    intro M hM h0 y hy
    have h := hA M hM h0 y hy 1 ⟨zero_le_one, le_rfl⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos 1), hper y hy, ← hvp y hy] at h
    calc |u 0 (y, 0) - v (y, 0)|
        = Real.exp (-1) * (Real.exp 1 * |u 0 (y, 0) - v (y, 0)|) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-1) * M := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  have hDc : ContinuousOn (fun X => u 0 X - v X) (closure Ω ×ˢ Icc 0 1) := hu0c.sub hvc
  obtain ⟨M₀, hM₀⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hDc
  have hM₀' : ∀ y ∈ closure Ω, |u 0 (y, 0) - v (y, 0)| ≤ max M₀ 0 := fun y hy =>
    (hM₀ (y, 0) ⟨hy, le_rfl, zero_le_one⟩).trans (le_max_left _ _)
  have hn : ∀ n : ℕ, ∀ y ∈ closure Ω,
      |u 0 (y, 0) - v (y, 0)| ≤ Real.exp (-1) ^ n * max M₀ 0 := by
    intro n
    induction n with
    | zero => simpa using hM₀'
    | succ n ih =>
      intro y hy
      have h := hC _ (mul_nonneg (pow_nonneg (Real.exp_pos _).le n) (le_max_right _ _)) ih y hy
      rw [pow_succ]
      linarith [h, show Real.exp (-1) * (Real.exp (-1) ^ n * max M₀ 0) =
        Real.exp (-1) ^ n * Real.exp (-1) * max M₀ 0 by ring]
  have hlim : Tendsto (fun n : ℕ => Real.exp (-1) ^ n * max M₀ 0) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-1)).le
      (Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0))).mul_const (max M₀ 0)
    simpa using h
  have hzero : ∀ y ∈ closure Ω, |u 0 (y, 0) - v (y, 0)| ≤ 0 := fun y hy =>
    ge_of_tendsto' hlim fun n => hn n y hy
  have huv : ∀ X ∈ closure Ω ×ˢ Icc 0 1, v X = u 0 X := by
    intro X hX
    have h := hA 0 le_rfl hzero X.1 hX.1 X.2 hX.2
    have h' : Real.exp X.2 * (u 0 X - v X) = 0 := abs_nonpos_iff.1 h
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact absurd h1 (Real.exp_pos _).ne'
    · linarith
  exact isPerNeumannSol_congr_eqOn P.isOpen hv huv

/-- **A fixed point of the period map on the first axis is a periodic strong solution of the
logistic equation.** See the module docstring. -/
theorem exists_periodic_of_fix (hΩ : IsSmoothConnectedDomain Ω) (hd : 0 < d 0)
    (hc : CompCoef Ω σ m) {θ : C(closure Ω, ℝ)}
    (hθ : (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D) (hfix : P.pmap σ m ![θ, 0] = ![θ, 0]) :
    ∃ Θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, ContinuousOn Θ (closure Ω ×ˢ univ) ∧
      (∀ x t, Θ (x, t + 1) = Θ (x, t)) ∧
      (∀ y : closure Ω, Θ ((y : EuclideanSpace ℝ (Fin N)), 0) = θ y) ∧
      (∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), 0 ≤ Θ X) ∧
      (∀ (T' : ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (B : ℝ), 1 ≤ T' →
        P.Sol σ m 0 T' u →
        (∀ i (y : closure Ω), u i (y, 0) = (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) i y) →
        (∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T', 0 ≤ u i X ∧ u i X ≤ B) →
        ∀ X ∈ closure Ω ×ˢ Icc 0 1, Θ X = u 0 X) ∧
      LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N (d 0)) 0
        (fun X => σ 0 * (m X - Θ X)) (fun X => -inwardUnitNormal Ω X.1) 0 Θ (fun _ => 0) := by
  obtain ⟨u, R, hR0, hmR, hu, hu0, hb, hpn⟩ := P.exists_perNeumann_of_fix hΩ hd hc hθ hfix
  have hper01 : ∀ x ∈ closure Ω, u 0 (x, 0) = u 0 (x, 1) := hpn.2.1
  set Θ := perIco (u 0) with hΘ
  have hΘeq : ∀ X ∈ closure Ω ×ˢ Icc 0 1, Θ X = u 0 X := perIco_eq hper01
  have hΘc : ContinuousOn Θ (closure Ω ×ˢ univ) := continuousOn_perIco hpn.1 hper01
  have hΘ0 : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), 0 ≤ Θ X := by
    intro X hX
    have hm := toIcoMod_mem_Ico one_pos (0 : ℝ) X.2
    exact (hb 0 (X.1, toIcoMod one_pos 0 X.2) ⟨hX.1, hm.1, by linarith [hm.2]⟩).1
  refine ⟨Θ, hΘc, perIco_add_one (u 0), fun y => ?_, hΘ0,
    fun T' u' B hT' hu' hu'0 hB X hX => ?_, ?_⟩
  · rw [hΘeq _ ⟨y.2, le_rfl, zero_le_one⟩, hu0 0 y]
    simp
  · rw [hΘeq X hX]
    exact P.eq_of_sol hc (by norm_num) hT' hu hu' hb hB
      (fun i z hz => by rw [hu0 i ⟨z, hz⟩, hu'0 i ⟨z, hz⟩]) 0 X.1 hX.1 X.2 hX.2
  -- the strong form
  have hpnΘ := isPerNeumannSol_congr_eqOn P.isOpen hpn fun X hX => (hΘeq X hX).symm
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := P.isOpen.measurableSet.prod measurableSet_Ioc
  have hQK : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioc_subset_Icc_self
  set G : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun X => 0 + (σ 0 * (m X - Θ X) - -1) * Θ X
    with hG
  have h2 : IsPerNeumannSol Ω (d 0) 1 (expQ N) G Θ := by
    refine hpnΘ.congr_src ?_
    filter_upwards [ae_restrict_mem hQm] with X hX
    simp only [hG, hΘeq X (hQK hX)]
    ring
  have hGc : ContinuousOn G (closure Ω ×ˢ univ) :=
    continuousOn_const.add (((continuousOn_const.mul (hc.cont.sub hΘc)).sub
      continuousOn_const).mul hΘc)
  have hGm : AEStronglyMeasurable G (volume.restrict (Ω ×ˢ Ioc 0 1)) :=
    (hGc.mono (prod_mono subset_closure (subset_univ _))).aestronglyMeasurable hQm
  have hfinQ : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) := by
    refine isFiniteMeasure_restrict.2 ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top P.isBounded.measure_lt_top.ne (by simp)
  obtain ⟨CG, hCG⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    (hGc.mono (prod_mono subset_rfl (subset_univ (Icc (0 : ℝ) 1))))
  have hGq : ∀ r : ℝ, 1 ≤ r → MemLp G (ENNReal.ofReal r) (volume.restrict (Ω ×ˢ Ioc 0 1)) :=
    fun r _ => MemLp.of_bound hGm CG ((ae_restrict_mem hQm).mono fun X hX => hCG X (hQK hX))
  have hall := strongSol_all_of_isPerNeumannSol hN hΩ hd one_pos
    (by unfold expQ; linarith) h2 hGm hGq
  exact periodic_of_isPerNeumannSol (c' := fun X => σ 0 * (m X - Θ X)) (f := fun _ => 0) h2 hall

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
