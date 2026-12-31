/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.GreenDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Est

/-!
# Backward difference quotients in time and `∫∫ Δu u_t ≤ 0` (internal, first part)

Lam–Lou, Remark 2.2.12 (p. 45). For `u` with
`PerData` and `0 < h ≤ 1`, the backward difference quotient
`v_h(x, t) = (u(x, t) − u(x, (t − h)⁺)) / h` (`bdq`) is continuous on `Ω̄ × [0, 1]` with a
continuous spatial derivative, so it is an admissible multiplier in the Green identity, and
`p · (p − q) ≥ (|p|² − |q|²) / 2` gives (`integral_bdq_lap_le`)
`∫∫ v_h Δu ≤ −(1/(2h)) (∫_{1−h}^1 E − h E(0))`, `E(t) = ∫_Ω |∇u(·, t)|²` (`slEnergy`).
Since `E` is continuous on `[0, 1]` with `E(1) = E(0)` (`slEnergy_one`), the right side tends to
`0` as `h → 0⁺` (`eventually_integral_bdq_lap_le`). The passage `v_h → u_t` (second part, which
gives `∫∫ Δu u_t ≤ 0`) is not in this file.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.integral_bdq_lap_le`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.slEnergy_one`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.eventually_integral_bdq_lap_le`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Large

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- The time shift `(x, t) ↦ (x, (t − h)⁺)`. -/
@[expose] def tsh (h : ℝ) (X : E × ℝ) : E × ℝ := (X.1, max (X.2 - h) 0)

/-- The backward difference quotient `v_h(x, t) = (u(x, t) − u(x, (t − h)⁺)) / h`. -/
@[expose] def bdq (h : ℝ) (u : E × ℝ → ℝ) (X : E × ℝ) : ℝ := (u X - u (tsh h X)) / h

/-- The slice energy `E(t) = ∫_Ω |∇u(·, t)|²`. -/
@[expose] def slEnergy (Ω : Set E) (Du : E × ℝ → E →L[ℝ] ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, ∑ i, (Du (x, t) (EuclideanSpace.single i 1)) ^ 2

theorem continuous_tsh (h : ℝ) : Continuous (tsh (N := N) h) :=
  continuous_fst.prodMk ((continuous_snd.sub continuous_const).max continuous_const)

theorem mapsTo_tsh {S : Set E} {h : ℝ} (h0 : 0 ≤ h) :
    MapsTo (tsh (N := N) h) (S ×ˢ Icc 0 1) (S ×ˢ Icc 0 1) := fun X hX =>
  ⟨hX.1, le_max_right _ _, max_le (by linarith [hX.2.2]) zero_le_one⟩

/-- Pointwise: `∑ (pᵢ − qᵢ) pᵢ ≥ (∑ pᵢ² − ∑ qᵢ²) / 2`. -/
theorem sum_sub_mul_ge (p q : Fin N → ℝ) :
    (∑ i, p i ^ 2 - ∑ i, q i ^ 2) / 2 ≤ ∑ i, (p i - q i) * p i := by
  have h : ∑ i, (p i - q i) * p i - (∑ i, p i ^ 2 - ∑ i, q i ^ 2) / 2 =
      ∑ i, (p i - q i) ^ 2 / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0 : 0 ≤ ∑ i, (p i - q i) ^ 2 / 2 := Finset.sum_nonneg fun i _ => by positivity
  linarith

variable {Ω : Set E} {O : Opens (E × ℝ)} {u : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

theorem continuousOn_slEnergy (hu : PerData Ω O u Du uxx ut) :
    ContinuousOn (slEnergy Ω Du) (Icc 0 1) :=
  continuousOn_spaceInt hu.isOpen hu.bdd (continuousOn_finsetSum _ fun i _ => (hu.contDi i).pow 2)

/-- `∫_0^1 E((t − h)⁺) dt = h E(0) + ∫_0^{1−h} E` for `0 ≤ h ≤ 1`. -/
theorem integral_slEnergy_shift (hu : PerData Ω O u Du uxx ut) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) :
    ∫ t in (0 : ℝ)..1, slEnergy Ω Du (max (t - h) 0) =
      h * slEnergy Ω Du 0 + ∫ t in (0 : ℝ)..(1 - h), slEnergy Ω Du t := by
  have hEc := continuousOn_slEnergy hu
  have hc : ContinuousOn (fun t => slEnergy Ω Du (max (t - h) 0)) (Icc 0 1) :=
    hEc.comp ((continuous_id.sub continuous_const).max continuous_const).continuousOn
      fun t ht => ⟨le_max_right _ _, max_le (by linarith [ht.2]) zero_le_one⟩
  have hi : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a ≤ b →
      IntervalIntegrable (fun t => slEnergy Ω Du (max (t - h) 0)) volume a b :=
    fun a b ha hb hab => (hc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := h) (hi 0 h le_rfl h1 h0)
    (hi h 1 h0 le_rfl h1)]
  have e1 : ∫ t in (0 : ℝ)..h, slEnergy Ω Du (max (t - h) 0) = h * slEnergy Ω Du 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => slEnergy Ω Du 0) fun t ht => by
      rw [uIcc_of_le h0] at ht
      simp only [max_eq_right (by linarith [ht.2] : t - h ≤ 0)]]
    simp
  have e2 : ∫ t in h..1, slEnergy Ω Du (max (t - h) 0) =
      ∫ t in (0 : ℝ)..(1 - h), slEnergy Ω Du t := by
    rw [intervalIntegral.integral_congr (g := fun t => slEnergy Ω Du (t - h)) fun t ht => by
      rw [uIcc_of_le h1] at ht
      simp only [max_eq_left (by linarith [ht.1] : 0 ≤ t - h)]]
    rw [intervalIntegral.integral_comp_sub_right (fun t => slEnergy Ω Du t) h, sub_self]
  rw [e1, e2]

/-- **The Green inequality for backward difference quotients**:
`∫∫ v_h Δu ≤ −(1/(2h)) (∫_{1−h}^1 E − h E(0))` for `0 < h ≤ 1`. -/
theorem integral_bdq_lap_le (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
    {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, bdq h u X * ∑ i, uxx i i X ≤
      -((∫ t in (1 - h)..1, slEnergy Ω Du t) - h * slEnergy Ω Du 0) / (2 * h) := by
  have hΩb := hu.bdd
  have hT := mapsTo_tsh (N := N) (S := closure Ω) hh.le
  have hTΩ := mapsTo_tsh (N := N) (S := Ω) hh.le
  have hsc : ContinuousOn (fun X => u (tsh h X)) (closure Ω ×ˢ Icc 0 1) :=
    hu.cont.comp (continuous_tsh h).continuousOn hT
  have hDsc : ContinuousOn (fun X => Du (tsh h X)) (closure Ω ×ˢ Icc 0 1) :=
    hu.contD.comp (continuous_tsh h).continuousOn hT
  have hvc : ContinuousOn (bdq h u) (closure Ω ×ˢ Icc 0 1) :=
    (hu.cont.sub hsc).div_const h
  have hDvc : ContinuousOn (fun X => h⁻¹ • (Du X - Du (tsh h X))) (closure Ω ×ˢ Icc 0 1) :=
    ((hu.contD.sub hDsc).const_smul h⁻¹).congr fun _ _ => rfl
  have hvF : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 1,
      HasFDerivAt (fun y => bdq h u (y, X.2)) (h⁻¹ • (Du X - Du (tsh h X))) X.1 := by
    intro X hX
    have h2 := hu.hasFDeriv (tsh h X) (hTΩ hX)
    have h3 := ((hu.hasFDeriv X hX).sub h2).const_smul h⁻¹
    convert h3 using 1
    funext y
    simp only [bdq, tsh, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hG := hu.integral_mul_lap_eq hΩ hvc hDvc hvF
  rw [hG]
  -- the pointwise inequality
  set S : E × ℝ → ℝ := fun X => ∑ i, (Du X (EuclideanSpace.single i 1)) ^ 2 with hS
  have hSc : ContinuousOn S (closure Ω ×ˢ Icc 0 1) :=
    continuousOn_finsetSum _ fun i _ => (hu.contDi i).pow 2
  have hSsc : ContinuousOn (fun X => S (tsh h X)) (closure Ω ×ˢ Icc 0 1) :=
    hSc.comp (continuous_tsh h).continuousOn hT
  have hpt : ∀ X : E × ℝ, (S X - S (tsh h X)) / (2 * h) ≤
      ∑ i, (h⁻¹ • (Du X - Du (tsh h X))) (EuclideanSpace.single i 1) *
        Du X (EuclideanSpace.single i 1) := by
    intro X
    have h2 := sum_sub_mul_ge (fun i => Du X (EuclideanSpace.single i 1))
      (fun i => Du (tsh h X) (EuclideanSpace.single i 1))
    have e : ∑ i, (h⁻¹ • (Du X - Du (tsh h X))) (EuclideanSpace.single i 1) *
        Du X (EuclideanSpace.single i 1) = h⁻¹ * ∑ i, (Du X (EuclideanSpace.single i 1) -
          Du (tsh h X) (EuclideanSpace.single i 1)) * Du X (EuclideanSpace.single i 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
    rw [e, hS]
    have e2 : (∑ i, Du X (EuclideanSpace.single i 1) ^ 2 -
        ∑ i, Du (tsh h X) (EuclideanSpace.single i 1) ^ 2) / (2 * h) =
        h⁻¹ * ((∑ i, Du X (EuclideanSpace.single i 1) ^ 2 -
          ∑ i, Du (tsh h X) (EuclideanSpace.single i 1) ^ 2) / 2) := by
      field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hh.le)
  have hIq : IntegrableOn (fun X => (S X - S (tsh h X)) / (2 * h)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb ((hSc.sub hSsc).div_const _)
  have hIr : IntegrableOn (fun X => ∑ i, (h⁻¹ • (Du X - Du (tsh h X)))
      (EuclideanSpace.single i 1) * Du X (EuclideanSpace.single i 1)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (continuousOn_finsetSum _ fun i _ =>
      (hDvc.clm_apply continuousOn_const).mul (hu.contDi i))
  have hmono := setIntegral_mono_on hIq hIr (hu.isOpen.measurableSet.prod measurableSet_Ioo)
    fun X _ => hpt X
  -- the time integrals
  have hI1 : IntegrableOn S (Ω ×ˢ Ioo (0 : ℝ) 1) := integrableOn_cyl_of_continuousOn hΩb hSc
  have hI2 : IntegrableOn (fun X => S (tsh h X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb hSsc
  have hq : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (S X - S (tsh h X)) / (2 * h) =
      ((∫ t in (1 - h)..1, slEnergy Ω Du t) - h * slEnergy Ω Du 0) / (2 * h) := by
    rw [integral_div, integral_sub hI1 hI2, integral_cyl_interval hI1,
      integral_cyl_interval hI2]
    have e3 : ∫ t in (0 : ℝ)..1, ∫ x in Ω, S (tsh h (x, t)) =
        ∫ t in (0 : ℝ)..1, slEnergy Ω Du (max (t - h) 0) := rfl
    have e4 : ∫ t in (0 : ℝ)..1, ∫ x in Ω, S (x, t) = ∫ t in (0 : ℝ)..1, slEnergy Ω Du t := rfl
    rw [e3, e4, integral_slEnergy_shift hu hh.le h1]
    have hEi : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a ≤ b →
        IntervalIntegrable (slEnergy Ω Du) volume a b := fun a b ha hb hab =>
      ((continuousOn_slEnergy hu).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 - h)
      (hEi 0 (1 - h) le_rfl (by linarith) (by linarith)) (hEi (1 - h) 1 (by linarith) le_rfl
        (by linarith))]
    ring
  rw [hq] at hmono
  rw [neg_div]
  linarith

/-- `∇u(·, 1) = ∇u(·, 0)` on `Ω`, hence `E(1) = E(0)`. -/
theorem slEnergy_one (hu : PerData Ω O u Du uxx ut) : slEnergy Ω Du 1 = slEnergy Ω Du 0 := by
  refine setIntegral_congr_fun hu.isOpen.measurableSet fun x hx => ?_
  have h0 := hu.hasFDeriv (x, 0) ⟨hx, left_mem_Icc.2 zero_le_one⟩
  have h1 := hu.hasFDeriv (x, 1) ⟨hx, right_mem_Icc.2 zero_le_one⟩
  have e : (fun y => u (y, (1 : ℝ))) =ᶠ[𝓝 x] fun y => u (y, (0 : ℝ)) := by
    filter_upwards [hu.isOpen.mem_nhds hx] with y hy
    exact (hu.per y hy).symm
  have := (h1.congr_of_eventuallyEq e.symm).unique h0
  simp only [this]

/-- `(1/h) ∫_{1−h}^1 E → E(1)` as `h → 0⁺`. -/
theorem tendsto_avg_slEnergy (hu : PerData Ω O u Du uxx ut) :
    Tendsto (fun h => (∫ t in (1 - h)..1, slEnergy Ω Du t) / h) (𝓝[>] 0)
      (𝓝 (slEnergy Ω Du 1)) := by
  have hEc := continuousOn_slEnergy hu
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousWithinAt_iff.1
    (hEc (1 : ℝ) (right_mem_Icc.2 zero_le_one)) (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ one_pos, fun h hh hhd => ?_⟩
  have hh0 : 0 < h := hh
  have hd : |h| < min δ 1 := by simpa [Real.dist_eq] using hhd
  rw [abs_of_pos hh0] at hd
  have hhδ : h < δ := hd.trans_le (min_le_left _ _)
  have hh1 : h < 1 := hd.trans_le (min_le_right _ _)
  have hb : ∀ t ∈ uIoc (1 - h) 1, ‖slEnergy Ω Du t - slEnergy Ω Du 1‖ ≤ ε / 2 := by
    intro t ht
    rw [uIoc_of_le (by linarith)] at ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hdt : dist t 1 < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
      linarith [ht.1]
    exact (hδε htI hdt).le
  have hint : IntervalIntegrable (slEnergy Ω Du) volume (1 - h) 1 :=
    (hEc.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const] at h2
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h2
  rw [Real.dist_eq]
  have e : (∫ t in (1 - h)..1, slEnergy Ω Du t) / h - slEnergy Ω Du 1 =
      ((∫ t in (1 - h)..1, slEnergy Ω Du t) - h * slEnergy Ω Du 1) / h := by
    field_simp
  rw [e, abs_div, abs_of_pos hh0, div_lt_iff₀ hh0]
  rw [Real.norm_eq_abs, abs_of_pos hh0] at h2
  have := mul_pos hε hh0
  linarith

/-- **`limsup_{h → 0⁺} ∫∫ v_h Δu ≤ 0`**: for every `ε > 0`, `∫∫ v_h Δu ≤ ε` for all small
`h > 0`. -/
theorem eventually_integral_bdq_lap_le (hΩ : IsSmoothConnectedDomain Ω)
    (hu : PerData Ω O u Du uxx ut) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, bdq h u X * ∑ i, uxx i i X ≤ ε := by
  have ht := tendsto_avg_slEnergy hu
  rw [slEnergy_one hu] at ht
  have hev := (ht.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < 2 * ε)))
  filter_upwards [hev, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hball hh
  have hh0 : 0 < h := hh.1
  have h1 := integral_bdq_lap_le hΩ hu hh0 hh.2.le
  have hb : (∫ t in (1 - h)..1, slEnergy Ω Du t) / h - slEnergy Ω Du 0 > -(2 * ε) := by
    have := Metric.mem_ball.1 hball
    rw [Real.dist_eq] at this
    linarith [neg_abs_le ((∫ t in (1 - h)..1, slEnergy Ω Du t) / h - slEnergy Ω Du 0)]
  have e : -((∫ t in (1 - h)..1, slEnergy Ω Du t) - h * slEnergy Ω Du 0) / (2 * h) =
      -((∫ t in (1 - h)..1, slEnergy Ω Du t) / h - slEnergy Ω Du 0) / 2 := by
    field_simp
  rw [e] at h1
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
