/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.Bound
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.EigenSmooth
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Theorem 2.3.1: resolvent representation of periodic states (internal)

Lam–Lou, Theorem 2.3.1 (p. 52, step 5), compactness of coexistence states. With the periodic Neumann
resolvent at `d₀` (`R₀ = (∂_t − d₀Δ + 1)⁻¹` on `L^q(Ω × (0, 1))`, `B = ΔR₀`, `R_Y` the continuous
representative on `Ω̄ × [0, 1]`):

* `exists_resSpec_compact`: the operators with `ResSpec` and **`R_Y` compact** (the
  Arzelà–Ascoli part of `Ch02Param.isCompactOperator_of_holder`);
* `rep_of_periodic`: a periodic strong solution `w` of `w_t − d₀Δw = c w` (`c` continuous) is
  `R_Y((c + 1) w)` on `Ω̄ × [0, 1]`;
* `rep_of_periodic_pert`: at a nearby diffusion rate `d` (`|d − d₀| ‖B‖ < 1`), `w` is
  `R_Y(1 − (d − d₀)B)⁻¹((c + 1) w)` (`pertRes`), by uniqueness at `d`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.exists_resSpec_compact`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.rep_of_periodic_pert`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

open MeasureTheory Set Filter Topology TauCeti ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch02Param
open scoped ENNReal NNReal BoundedContinuousFunction

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E}

/-- **The resolvent operators at `d₀` with `R_Y` compact** (exponent `N + 3`, `k = 1`). -/
theorem exists_resSpec_compact (hN : 0 < N) (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) {d₀ : ℝ}
    (hd₀ : 0 < d₀) [Fact (1 ≤ ENNReal.ofReal ((N : ℝ) + 3))] :
    ∃ (R0 B : Lp ℝ (ENNReal.ofReal ((N : ℝ) + 3)) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
        Lp ℝ (ENNReal.ofReal ((N : ℝ) + 3)) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)))
      (RY : Lp ℝ (ENNReal.ofReal ((N : ℝ) + 3)) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
        (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ)),
      ResSpec Ω d₀ 1 ((N : ℝ) + 3) R0 B RY ∧ IsCompactOperator RY := by
  have hq : (N : ℝ) + 2 < (N : ℝ) + 3 := by linarith
  set q : ℝ := (N : ℝ) + 3 with hqdef
  obtain ⟨C, D, hC, hD, R0, B, RY, h0⟩ := exists_resolvent_ops hN hΩ hd₀ one_pos hq
  obtain ⟨κ, K, δ, θ, lam, Λ, k', β, γ, -, -, -, hS⟩ := exists_evolSetting_const hN hΩ hd₀ 1
  have S := hS q 1 hq one_pos
  have hΩ2 := S.hΩ2
  have hΩo := S.hΩ
  have hΩb := S.hΩb
  have h : ∀ g, ∃ (u ut : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (ux : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (uxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsW21pSobolev q (Ω ×ˢ Ioc 0 1) (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
        (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ)) ∧
      ContinuousOn u (closure Ω ×ˢ Icc 0 1) ∧
      (R0 g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) =ᵐ[volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)] u ∧
      (∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), RY g X = u X) ∧
      (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |u X| ≤ C * ‖g‖) ∧
      eLpNorm ut (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) ≤
        ENNReal.ofReal (D * ‖g‖) ∧
      (∀ i, eLpNorm (ux i) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) ≤
        ENNReal.ofReal (D * ‖g‖)) ∧
      ∀ i j, eLpNorm (uxx i j) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) ≤
        ENNReal.ofReal (D * ‖g‖) := fun g => by
    obtain ⟨u, ut, ux, uxx, hs, hW, -, hR0, hRY, -, hsup, hbt, hbx, hbxx⟩ := h0 g
    exact ⟨u, ut, ux, uxx, hW, hs.1, hR0, hRY, hsup, hbt, hbx, hbxx⟩
  have hspec : ResSpec Ω d₀ 1 q R0 B RY := fun g => by
    obtain ⟨u, ut, ux, uxx, a1, a2, a3, a4, a5, a6, -⟩ := h0 g
    exact ⟨u, ut, ux, uxx, a1, a2, a3, a4, a5, a6⟩
  refine ⟨R0, B, RY, hspec, ?_⟩
  obtain ⟨Kh, hKh, hhol⟩ := exists_holder_w21 hN hΩ2 hΩo hΩb hq
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  have hQK : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioc_subset_Icc_self
  have hfin : volume (Ω ×ˢ Ioc (0 : ℝ) 1) ≠ ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by simp)
  set V : ℝ≥0∞ := (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) univ ^ (ENNReal.ofReal q).toReal⁻¹ with hV
  have hVf : V ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by
    rw [Measure.restrict_apply_univ]; exact hfin)
  set A : ℝ := V.toReal * C + D with hA
  have hA0 : 0 ≤ A := by positivity
  -- the uniform Hölder bound
  have hH : ∀ g, ∀ X Y : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), |RY g X - RY g Y| ≤
      Kh * A * ‖g‖ * parabolicDist (X : EuclideanSpace ℝ (Fin N) × ℝ) Y ^ (2 / 3 : ℝ) := by
    intro g X Y
    obtain ⟨u, ut, ux, uxx, hW, huc, -, hRY, hsup, hbt, hbx, hbxx⟩ := h g
    have hDA : D ≤ A := le_add_of_nonneg_left (by positivity)
    have hle : ENNReal.ofReal (D * ‖g‖) ≤ ENNReal.ofReal (A * ‖g‖) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hDA (norm_nonneg _))
    have hbu : eLpNorm u (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) ≤
        ENNReal.ofReal (A * ‖g‖) := by
      have hm : AEStronglyMeasurable u (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) :=
        (huc.mono hQK).aestronglyMeasurable hQm
      have h1 := eLpNorm_le_of_ae_bound (C := C * ‖g‖) (p := ENNReal.ofReal q) hm
        (by
          filter_upwards [ae_restrict_mem hQm] with X hX
          exact (Real.norm_eq_abs _).trans_le (hsup X (hQK hX)))
      rw [← hV] at h1
      refine h1.trans ?_
      rw [← ENNReal.ofReal_toReal hVf, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hA]
      nlinarith [norm_nonneg g, ENNReal.toReal_nonneg (a := V)]
    have := hhol u ut ux uxx (A * ‖g‖) (by positivity) hW huc hbu (hbt.trans hle)
      (fun i => (hbx i).trans hle) (fun i j => (hbxx i j).trans hle) X X.2 Y Y.2
    rw [hRY, hRY]
    calc |u X - u Y| ≤ Kh * (A * ‖g‖) *
          parabolicDist (X : EuclideanSpace ℝ (Fin N) × ℝ) Y ^ (2 / 3 : ℝ) := this
      _ = Kh * A * ‖g‖ * parabolicDist (X : EuclideanSpace ℝ (Fin N) × ℝ) Y ^ (2 / 3 : ℝ) := by
        ring
  -- `R_Y` is compact
  have : CompactSpace ↥(closure Ω ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (hΩb.isCompact_closure.prod isCompact_Icc)
  change IsCompactOperator RY
  refine (isCompactOperator_iff_isCompact_closure_image_ball
    (RY : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →ₗ[ℝ]
      (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ)) one_pos).2 ?_
  refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ‖RY‖)
    (isCompact_closedBall _ _) _ ?_ ?_
  · rintro _ x ⟨g, hg, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hg1 : ‖g‖ < 1 := mem_ball_zero_iff.1 hg
    calc ‖(RY g) x‖ ≤ ‖RY g‖ := (RY g).norm_coe_le_norm x
      _ ≤ ‖RY‖ * ‖g‖ := RY.le_opNorm g
      _ ≤ ‖RY‖ * 1 := mul_le_mul_of_nonneg_left hg1.le (norm_nonneg RY)
      _ = ‖RY‖ := mul_one _
  · intro x₀
    refine Metric.equicontinuousAt_of_continuity_modulus
      (fun x : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1) =>
        Kh * A * parabolicDist (x₀ : EuclideanSpace ℝ (Fin N) × ℝ) x ^
        (2 / 3 : ℝ)) ?_ _ (Eventually.of_forall fun x i => ?_)
    · have hc : Continuous fun x : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1) => Kh * A *
          parabolicDist (x₀ : EuclideanSpace ℝ (Fin N) × ℝ) x ^ (2 / 3 : ℝ) :=
        continuous_const.mul ((continuous_parabolicDist.comp
          (continuous_const.prodMk continuous_subtype_val)).rpow_const
            fun _ => Or.inr (by norm_num))
      have h0 : Kh * A * parabolicDist (x₀ : EuclideanSpace ℝ (Fin N) × ℝ) x₀ ^
          (2 / 3 : ℝ) = 0 := by
        simp [parabolicDist, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
      simpa [h0] using hc.tendsto x₀
    · obtain ⟨_, ⟨g, hg, rfl⟩⟩ := i
      have hg1 : ‖g‖ < 1 := mem_ball_zero_iff.1 hg
      rw [Real.dist_eq]
      have hpd : 0 ≤ parabolicDist (x₀ : EuclideanSpace ℝ (Fin N) × ℝ) x ^ (2 / 3 : ℝ) :=
        Real.rpow_nonneg (by unfold parabolicDist; positivity) _
      calc |(RY g) x₀ - (RY g) x| ≤ Kh * A * ‖g‖ *
            parabolicDist (x₀ : EuclideanSpace ℝ (Fin N) × ℝ) x ^ (2 / 3 : ℝ) := hH g x₀ x
        _ ≤ Kh * A * 1 * parabolicDist (x₀ : EuclideanSpace ℝ (Fin N) × ℝ) x ^ (2 / 3 : ℝ) := by
          gcongr
        _ = _ := by ring

variable [Fact (1 ≤ ENNReal.ofReal ((N : ℝ) + 3))]
  {R0 B : Lp ℝ (ENNReal.ofReal ((N : ℝ) + 3)) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
    Lp ℝ (ENNReal.ofReal ((N : ℝ) + 3)) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))}
  {RY : Lp ℝ (ENNReal.ofReal ((N : ℝ) + 3)) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
    (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ)}

/-- **A periodic strong solution is `R_Y((c + 1) w)`.** -/
theorem rep_of_periodic (hN : 0 < N) (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) {d₀ : ℝ}
    (hd₀ : 0 < d₀) (hspec : ResSpec Ω d₀ 1 ((N : ℝ) + 3) R0 B RY) {c w : E × ℝ → ℝ}
    (hs : IsPeriodicParabolicStrongSolution Ω 1 (constA N d₀) 0 c
      (fun X => -TauCeti.PDE.inwardUnitNormal Ω X.1) 0 w (fun _ => 0))
    (hm : MemLp (fun X => (c X + 1) * w X) (ENNReal.ofReal ((N : ℝ) + 3))
      (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))) :
    ∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), RY (hm.toLp _) X = w X := by
  have hq1 : (N : ℝ) + 1 ≤ (N : ℝ) + 3 := by linarith
  have hu := isPerNeumannSol_of_periodic (k := 1) (q := (N : ℝ) + 3)
    (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hΩ.isOpen hs
  refine (ResSpec.rep hN hΩ hd₀ one_pos hq1 hspec _ hq1 hu ?_).2
  filter_upwards [hm.coeFn_toLp] with X hX
  rw [hX]
  ring

/-- **At a nearby diffusion rate**: a periodic strong solution `w` of `w_t − dΔw = c w` with
`|d − d₀| ‖B‖ < 1` is `pertRes R_Y B d₀ d ((c + 1) w)` on `Ω̄ × [0, 1]`. -/
theorem rep_of_periodic_pert (hN : 0 < N) (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {d₀ : ℝ} (hspec : ResSpec Ω d₀ 1 ((N : ℝ) + 3) R0 B RY) {d : ℝ}
    (hd : 0 < d) (hsmall : |d - d₀| * ‖B‖ < 1) {c w : E × ℝ → ℝ}
    (hs : IsPeriodicParabolicStrongSolution Ω 1 (constA N d) 0 c
      (fun X => -TauCeti.PDE.inwardUnitNormal Ω X.1) 0 w (fun _ => 0))
    (hm : MemLp (fun X => (c X + 1) * w X) (ENNReal.ofReal ((N : ℝ) + 3))
      (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))) :
    ∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), pertRes RY B d₀ d (hm.toLp _) X = w X := by
  have hq1 : (N : ℝ) + 1 ≤ (N : ℝ) + 3 := by linarith
  set g := hm.toLp _ with hgdef
  obtain ⟨h, -, hgY, hgf⟩ := pertRes_spec₂ (R0 := R0) (RY := RY) hsmall g
  obtain ⟨u, ut, ux, uxx, hus, hW, hequ, -, hRY, hB⟩ := hspec h
  have hF : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)),
      h X - (d - d₀) * ∑ i, uxx i i X = g X := by
    filter_upwards [Lp.coeFn_sub h ((d - d₀) • B h), Lp.coeFn_smul (d - d₀) (B h), hB]
      with X e1 e2 e3
    have e := congrFun (congrArg (fun f : Lp ℝ (ENNReal.ofReal ((N : ℝ) + 3))
      (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) => (f : E × ℝ → ℝ)) hgf) X
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [← e, e1, e2, e3]
  have hcls : IsPerNeumannSol Ω d 1 ((N : ℝ) + 3) g u := isPerNeumannSol_diffusion hus hW hequ hF
  have hw := isPerNeumannSol_of_periodic (k := 1) (q := (N : ℝ) + 3)
    (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hΩ.isOpen hs
  obtain ⟨R0', B', RY', hspec', -⟩ := exists_resSpec_compact hN hΩ hd
  intro X
  have h1 := (ResSpec.rep hN hΩ hd one_pos hq1 hspec' g hq1 hcls (Eventually.of_forall
    fun _ => rfl)).2 X
  have h2 := (ResSpec.rep hN hΩ hd one_pos hq1 hspec' g hq1 hw (by
    filter_upwards [hm.coeFn_toLp] with Y hY
    rw [hgdef, hY]
    ring)).2 X
  rw [hgY, hRY, ← h1, h2]

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

end
