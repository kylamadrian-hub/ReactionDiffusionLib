/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.PerSol
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompStrong

/-!
# Arbitrary fixed points of the period map are periodic strong solutions (internal)

Lam–Lou Thm 2.3.2, exclusion of coexistence states. The axis version is
`NeuSys.exists_periodic_of_fix` (fixed point `(θ, 0)`). Here `z ∈ D` is an arbitrary fixed point
of the period map, both components possibly nonzero. Let `u` be the solution on `[0, 2]` with
data `z`, so that `u_i(·, 1) = z_i = u_i(·, 0)` for both `i`.

* `NeuSys.perNeumann_of_per_comp`: if `u_i(·, 1) = u_i(·, 0)`, then `u_i` is in the periodic
  resolvent class `IsPerNeumannSol` of `w_t − d_i Δw + w = F_i`,
  `F_i = σ_i u_i (m − u_0 − u_1) + u_i`. Route as in `exists_perNeumann_of_fix`: compare with the
  periodic resolvent solution with source `F_i`; the difference contracts by `e^{−1}` per period.
* `NeuSys.exists_periodic_of_fix_pair`: the periodic extensions `Θ_i = perIco u_i` (of the same
  solution `u`) are continuous on `Ω̄ × ℝ`, `1`-periodic, nonnegative, equal to `z_i` at `t = 0`,
  and Lam–Lou periodic strong solutions of `Θ_t − d_i ΔΘ − σ_i (m − Θ_0 − Θ_1) Θ = 0`, Neumann.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.perNeumann_of_per_comp`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.exists_periodic_of_fix_pair`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {d : Fin 2 → ℝ} {hN : 0 < N}

namespace NeuSys

variable (P : NeuSys hN Ω d) {σ : Fin 2 → ℝ} {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Periodic resolvent solutions are source-class solutions** (zero-order term moved to the
source, Neumann data of species `i`). -/
theorem src_of_perNeumann_comp (i : Fin 2) {k : ℝ} {F v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hv : IsPerNeumannSol Ω (d i) k (expQ N) F v) :
    IsSrcSol Ω (constA N (d i)) 0 (ptOf (P.β i)) (fun _ => 0) (p0Of (P.γ i)) 0 1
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
  · obtain ⟨e1, e2⟩ := P.heq i X ⟨hX.1, mem_univ _⟩
    rw [e1, e2, zero_mul, add_zero]
    exact hb X ⟨hX.1, Ioc_subset_Icc_self hX.2⟩

/-- **A component that returns to its initial value after one period is a periodic resolvent
solution.** See the module docstring. -/
theorem perNeumann_of_per_comp (hΩ : IsSmoothConnectedDomain Ω) (i : Fin 2) (hd : 0 < d i)
    (hc : CompCoef Ω σ m) {u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : P.Sol σ m 0 2 u) (hper : ∀ y ∈ closure Ω, u i (y, 1) = u i (y, 0)) :
    IsPerNeumannSol Ω (d i) 1 (expQ N)
      (fun X => σ i * u i X * (m X - u 0 X - u 1 X) + u i X) (u i) := by
  set F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun X => σ i * u i X * (m X - u 0 X - u 1 X) + u i X with hF
  have hK : closure Ω ×ˢ Icc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 2 :=
    prod_mono subset_rfl (Icc_subset_Icc_right (by norm_num))
  have huc : ∀ l, ContinuousOn (u l) (closure Ω ×ˢ Icc 0 1) := fun l => (hu l).cont.mono hK
  have hmc : ContinuousOn m (closure Ω ×ˢ Icc 0 1) :=
    hc.cont.mono (prod_mono subset_rfl (subset_univ _))
  have hFc : ContinuousOn F (closure Ω ×ˢ Icc 0 1) :=
    ((continuousOn_const.mul (huc i)).mul ((hmc.sub (huc 0)).sub (huc 1))).add (huc i)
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
  have hv : IsPerNeumannSol Ω (d i) 1 (expQ N) F v :=
    IsPerNeumannSol.congr_src ⟨hvc, hvp, hvs, hvg⟩ hFm.ae_eq_mk.symm
  -- the difference `D = u_i − v`
  have hD := ((hu i).mono_right (by norm_num : (1 : ℝ) ≤ 2)).sub (P.src_of_perNeumann_comp i hv)
  have hD' : IsSrcSol Ω (constA N (d i)) 0 (ptOf (P.β i)) (fun _ => 0) (p0Of (P.γ i)) 0 1
      (fun X => -(u i X - v X)) (fun X => u i X - v X) := by
    refine hD.congr_src fun X _ => ?_
    simp only [compSrc, hF]
    ring
  have hw := Ch02Sys.IsSrcSol.timeMul Real.contDiff_exp hD'
  have hw' : IsSrcSol Ω (constA N (d i)) 0 (ptOf (P.β i)) (fun _ => 0) (p0Of (P.γ i)) 0 1
      (fun _ => 0) (fun X => Real.exp X.2 * (u i X - v X)) := by
    refine hw.congr_src fun X _ => ?_
    simp only [Real.deriv_exp]
    ring
  -- the contraction bound
  have hA : ∀ M : ℝ, 0 ≤ M → (∀ y ∈ closure Ω, |u i (y, 0) - v (y, 0)| ≤ M) →
      ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) 1, |Real.exp t * (u i (y, t) - v (y, t))| ≤ M := by
    intro M hM h0 y hy t ht
    have h := hw'.abs_le (P.hyp i) hM le_rfl (fun _ _ => by simp)
      (fun z hz => by simpa using h0 z hz) y hy t ht
    simpa using h
  have hC : ∀ M : ℝ, 0 ≤ M → (∀ y ∈ closure Ω, |u i (y, 0) - v (y, 0)| ≤ M) →
      ∀ y ∈ closure Ω, |u i (y, 0) - v (y, 0)| ≤ Real.exp (-1) * M := by
    intro M hM h0 y hy
    have h := hA M hM h0 y hy 1 ⟨zero_le_one, le_rfl⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos 1), hper y hy, ← hvp y hy] at h
    calc |u i (y, 0) - v (y, 0)|
        = Real.exp (-1) * (Real.exp 1 * |u i (y, 0) - v (y, 0)|) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-1) * M := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  have hDc : ContinuousOn (fun X => u i X - v X) (closure Ω ×ˢ Icc 0 1) := (huc i).sub hvc
  obtain ⟨M₀, hM₀⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hDc
  have hM₀' : ∀ y ∈ closure Ω, |u i (y, 0) - v (y, 0)| ≤ max M₀ 0 := fun y hy =>
    (hM₀ (y, 0) ⟨hy, le_rfl, zero_le_one⟩).trans (le_max_left _ _)
  have hn : ∀ n : ℕ, ∀ y ∈ closure Ω,
      |u i (y, 0) - v (y, 0)| ≤ Real.exp (-1) ^ n * max M₀ 0 := by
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
  have hzero : ∀ y ∈ closure Ω, |u i (y, 0) - v (y, 0)| ≤ 0 := fun y hy =>
    ge_of_tendsto' hlim fun n => hn n y hy
  have huv : ∀ X ∈ closure Ω ×ˢ Icc 0 1, v X = u i X := by
    intro X hX
    have h := hA 0 le_rfl hzero X.1 hX.1 X.2 hX.2
    have h' : Real.exp X.2 * (u i X - v X) = 0 := abs_nonpos_iff.1 h
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact absurd h1 (Real.exp_pos _).ne'
    · linarith
  exact isPerNeumannSol_congr_eqOn P.isOpen hv huv

/-- **An arbitrary fixed point of the period map is a periodic strong solution of the
competition system** (both components from the same solution). See the module docstring. -/
theorem exists_periodic_of_fix_pair (hΩ : IsSmoothConnectedDomain Ω) (hd : ∀ i, 0 < d i)
    (hc : CompCoef Ω σ m) {z : Fin 2 → C(closure Ω, ℝ)} (hz : z ∈ P.D)
    (hfix : P.pmap σ m z = z) :
    ∃ Θ : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ, ∀ i,
      ContinuousOn (Θ i) (closure Ω ×ˢ univ) ∧ (∀ x t, Θ i (x, t + 1) = Θ i (x, t)) ∧
      (∀ y : closure Ω, Θ i ((y : EuclideanSpace ℝ (Fin N)), 0) = z i y) ∧
      (∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), 0 ≤ Θ i X) ∧
      LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N (d i)) 0
        (fun X => σ i * (m X - Θ 0 X - Θ 1 X)) (fun X => -inwardUnitNormal Ω X.1) 0 (Θ i)
        (fun _ => 0) := by
  obtain ⟨R, hR0, hmR, hxR⟩ := P.exists_bound hc z
  obtain ⟨u, hu, hu0, hb⟩ := P.exists_sol' hc (by norm_num : (1 : ℝ) ≤ 2) hR0 hmR hz
    (fun i y => (le_abs_self _).trans (hxR i y))
  have hper : ∀ i, ∀ y ∈ closure Ω, u i (y, 1) = u i (y, 0) := by
    intro i y hy
    have e := P.pmap_eq hc hz (by norm_num) hu hu0 hb i ⟨y, hy⟩
    rw [hfix] at e
    rw [← e, hu0 i ⟨y, hy⟩]
  have hpn := fun i => P.perNeumann_of_per_comp hΩ i (hd i) hc hu (hper i)
  have hper01 : ∀ i, ∀ x ∈ closure Ω, u i (x, 0) = u i (x, 1) := fun i => (hpn i).2.1
  set Θ : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun i => perIco (u i) with hΘ
  have hΘeq : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 1, Θ i X = u i X := fun i => perIco_eq (hper01 i)
  have hΘc : ∀ i, ContinuousOn (Θ i) (closure Ω ×ˢ univ) :=
    fun i => continuousOn_perIco (hpn i).1 (hper01 i)
  have hΘ0 : ∀ i, ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), 0 ≤ Θ i X := by
    intro i X hX
    have hm := toIcoMod_mem_Ico one_pos (0 : ℝ) X.2
    exact (hb i (X.1, toIcoMod one_pos 0 X.2) ⟨hX.1, hm.1, by linarith [hm.2]⟩).1
  refine ⟨Θ, fun i => ⟨hΘc i, perIco_add_one (u i), fun y => ?_, hΘ0 i, ?_⟩⟩
  · rw [hΘeq i _ ⟨y.2, le_rfl, zero_le_one⟩, hu0 i y]
  -- the strong form
  have hpnΘ := isPerNeumannSol_congr_eqOn P.isOpen (hpn i) fun X hX => (hΘeq i X hX).symm
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := P.isOpen.measurableSet.prod measurableSet_Ioc
  have hQK : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioc_subset_Icc_self
  set G : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun X => 0 + (σ i * (m X - Θ 0 X - Θ 1 X) - -1) * Θ i X with hG
  have h2 : IsPerNeumannSol Ω (d i) 1 (expQ N) G (Θ i) := by
    refine hpnΘ.congr_src ?_
    filter_upwards [ae_restrict_mem hQm] with X hX
    simp only [hG, hΘeq 0 X (hQK hX), hΘeq 1 X (hQK hX), hΘeq i X (hQK hX)]
    ring
  have hGc : ContinuousOn G (closure Ω ×ˢ univ) :=
    continuousOn_const.add (((continuousOn_const.mul ((hc.cont.sub (hΘc 0)).sub (hΘc 1))).sub
      continuousOn_const).mul (hΘc i))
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
  have hall := strongSol_all_of_isPerNeumannSol hN hΩ (hd i) one_pos
    (by unfold expQ; linarith) h2 hGm hGq
  exact periodic_of_isPerNeumannSol (c' := fun X => σ i * (m X - Θ 0 X - Θ 1 X))
    (f := fun _ => 0) h2 hall

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
