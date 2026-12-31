/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ResOp
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.HolderW21
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Compactness of the periodic resolvent `R₀` (internal)

Compactness of `R₀`: `R₀ = J ∘ R_Y` with the bounded inclusion
`J : (Ω̄ × [0, 1] →ᵇ ℝ) → L_q(Ω × (0, 1])` (`boundedToLp`), and `R_Y` maps the unit ball into a
set of uniformly bounded functions with the uniform space–time Hölder modulus
`K δ(X, Y)^{2/3}` (`exists_holder_w21`), which has compact closure by Arzelà–Ascoli
(`isCompactOperator_of_holder`). Combined with `exists_resolvent_ops`:
`exists_resolvent_ops_compact`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.isCompactOperator_of_holder`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.exists_resolvent_ops_compact`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter Topology TauCeti ReactionDiffusionLib.ParabolicEmbedding
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ENNReal NNReal BoundedContinuousFunction

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {d₀ k q : ℝ}

open scoped Classical in
/-- The extension by `0` of a bounded continuous function on `Ω̄ × [0, 1]`. -/
def extK (Ω : Set (EuclideanSpace ℝ (Fin N))) (f : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ) :
    EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
  fun X => if h : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 then f ⟨X, h⟩ else 0

theorem extK_of_mem (f : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ)
    (X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1)) : extK Ω f X = f X := by
  simp [extK]

theorem continuousOn_extK (f : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ) :
    ContinuousOn (extK Ω f) (closure Ω ×ˢ Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have e : (closure Ω ×ˢ Icc (0 : ℝ) 1).domRestrict (extK Ω f) = ⇑f := by
    funext X; exact extK_of_mem f X
  rw [e]
  exact f.continuous

theorem norm_extK_le (f : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ) (X : EuclideanSpace ℝ (Fin N) × ℝ) :
    ‖extK Ω f X‖ ≤ ‖f‖ := by
  unfold extK
  split_ifs with h
  · exact f.norm_coe_le_norm _
  · simp

/-- **The bounded inclusion `J : (Ω̄ × [0, 1] →ᵇ ℝ) → L_q(Ω × (0, 1])`.** -/
theorem exists_boundedToLp (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] :
    ∃ J : (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ) →L[ℝ] Lp ℝ p (volume.restrict (Ω ×ˢ Ioc 0 1)),
      ∀ f, (J f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 1)]
        extK Ω f := by
  set μQ := volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1) with hμQ
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  have hKm : MeasurableSet (closure Ω ×ˢ Icc (0 : ℝ) 1) :=
    isClosed_closure.measurableSet.prod measurableSet_Icc
  have hQK : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioc_subset_Icc_self
  have hfin : volume (Ω ×ˢ Ioc (0 : ℝ) 1) ≠ ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by simp)
  have : IsFiniteMeasure μQ := isFiniteMeasure_restrict.2 hfin
  have hm : ∀ f, AEStronglyMeasurable (extK Ω f) μQ := fun f =>
    ((continuousOn_extK f).aestronglyMeasurable hKm).mono_measure
      (Measure.restrict_mono hQK le_rfl)
  have hmem : ∀ f, MemLp (extK Ω f) p μQ := fun f =>
    MemLp.of_bound (hm f) ‖f‖ (Eventually.of_forall fun X => norm_extK_le f X)
  have hadd : ∀ f g, extK Ω (f + g) = extK Ω f + extK Ω g := fun f g => by
    funext X
    by_cases hX : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 <;> simp [extK, hX]
  have hsmul : ∀ (t : ℝ) f, extK Ω (t • f) = t • extK Ω f := fun t f => by
    funext X
    by_cases hX : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 <;> simp [extK, hX]
  let Jl : (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ) →ₗ[ℝ] Lp ℝ p μQ :=
    { toFun := fun f => (hmem f).toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (by rw [hadd])
      map_smul' := fun t f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (by rw [hsmul]) }
  set V : ℝ≥0∞ := μQ univ ^ p.toReal⁻¹ with hV
  have hVf : V ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have hJb : ∀ f, ‖Jl f‖ ≤ V.toReal * ‖f‖ := fun f => by
    change ‖(hmem f).toLp‖ ≤ _
    rw [Lp.norm_toLp]
    have h1 := eLpNorm_le_of_ae_bound (C := ‖f‖) (p := p) (hm f)
      (Eventually.of_forall fun X => norm_extK_le f X)
    calc (eLpNorm (extK Ω f) p μQ).toReal ≤ (V * ENNReal.ofReal ‖f‖).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hVf ENNReal.ofReal_ne_top) h1
      _ = V.toReal * ‖f‖ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
  exact ⟨Jl.mkContinuous _ hJb, fun f => MemLp.coeFn_toLp (hmem f)⟩

/-- **Compactness from the Hölder bound.** If every `R₀ g` is a.e. a `W^{2,1}_q` function `u`,
continuous on `Ω̄ × [0, 1]` with `R_Y g = u` there, `|u| ≤ C ‖g‖` and `L_q` derivative bounds
`≤ D ‖g‖`, then `R₀` is compact. -/
theorem isCompactOperator_of_holder (hN : 0 < N) (hΩ2 : EllipticPDE.IsC2Domain hN Ω)
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {q : ℝ} (hq : (N : ℝ) + 2 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (R0 : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)))
    (RY : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
      (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ))
    (h : ∀ g, ∃ (u ut : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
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
        ENNReal.ofReal (D * ‖g‖)) :
    IsCompactOperator R0 := by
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
  have hRYc : IsCompactOperator RY := by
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
        _ ≤ ‖RY‖ * 1 := mul_le_mul_of_nonneg_left hg1.le (norm_nonneg _)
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
  -- `R₀ = J ∘ R_Y`
  obtain ⟨J, hJ⟩ := exists_boundedToLp (p := ENNReal.ofReal q) hΩo hΩb
  have hR : R0 = J.comp RY := by
    refine ContinuousLinearMap.ext fun g => Lp.ext ?_
    obtain ⟨u, -, -, -, -, -, hR0, hRY, -⟩ := h g
    filter_upwards [hR0, hJ (RY g), ae_restrict_mem hQm] with X h1 h2 hX
    rw [ContinuousLinearMap.comp_apply, h1, h2]
    have := extK_of_mem (RY g) ⟨X, hQK hX⟩
    rw [this, hRY]
  rw [hR]
  exact hRYc.clm_comp J

/-- **The resolvent operators, with `R₀` compact.** `exists_resolvent_ops` together with
`IsCompactOperator R₀` (`isCompactOperator_of_holder`). -/
theorem exists_resolvent_ops_compact (hN : 0 < N) (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    (hd₀ : 0 < d₀) (hk : 0 < k) (hq : (N : ℝ) + 2 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    ∃ (R0 B : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
        Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)))
      (RY : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
        (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ)),
      IsCompactOperator R0 ∧
      ∀ g : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)),
      ∃ (u ut : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (ux : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (uxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
        IsPerNeumannSol Ω d₀ k q g u ∧
        IsW21pSobolev q (Ω ×ˢ Ioc 0 1) (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
          (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ)) ∧
        (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)),
          ut X - d₀ * ∑ i, uxx i i X + k * u X = g X) ∧
        (R0 g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) =ᵐ[volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)] u ∧
        (∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), RY g X = u X) ∧
        (B g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) =ᵐ[volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)]
          (fun X => ∑ i, uxx i i X) ∧
        (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |u X| ≤ C * ‖g‖) ∧
        eLpNorm ut (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) ≤
          ENNReal.ofReal (D * ‖g‖) ∧
        (∀ i, eLpNorm (ux i) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) ≤
          ENNReal.ofReal (D * ‖g‖)) ∧
        ∀ i j, eLpNorm (uxx i j) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) ≤
          ENNReal.ofReal (D * ‖g‖) := by
  obtain ⟨C, D, hC, hD, R0, B, RY, h⟩ := exists_resolvent_ops hN hΩ hd₀ hk hq
  obtain ⟨κ, K, δ, θ, lam, Λ, k', β, γ, -, -, -, hS⟩ := exists_evolSetting_const hN hΩ hd₀ k
  have S := hS q 1 hq one_pos
  refine ⟨C, D, hC, hD, R0, B, RY, isCompactOperator_of_holder hN S.hΩ2 S.hΩ S.hΩb hq hC hD R0 RY
    fun g => ?_, h⟩
  obtain ⟨u, ut, ux, uxx, hs, hW, -, hR0, hRY, -, hsup, hbt, hbx, hbxx⟩ := h g
  exact ⟨u, ut, ux, uxx, hW, hs.1, hR0, hRY, hsup, hbt, hbx, hbxx⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
