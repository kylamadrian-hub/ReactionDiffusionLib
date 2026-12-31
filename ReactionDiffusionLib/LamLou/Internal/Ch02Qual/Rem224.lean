/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.TimeAverage
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Holder

/-!
# Lam–Lou, Remark 2.2.4: the inequalities (2.10) and their equality cases (internal)

For `c` `α`-Hölder on `Ω̄ × ℝ`: `∫_0^1 max_{Ω̄} c(·, t) dt ≥ max_{Ω̄} ĉ ≥ ⨍_Ω ĉ`, with equality in
the first iff some `x₀ ∈ Ω̄` has `c(x₀, t) = max c(·, t)` for `t ∈ [0, 1]`, and in the second iff
`ĉ` is constant on `Ω`. Maxima over `Ω̄` of continuous functions are `sSup` of the image of `Ω`
(`le_sSup_image_of_mem_closure`, `exists_eq_sSup_image`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Qual.rem_2_2_4`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Qual

open Set MeasureTheory TauCeti.PDE
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

section Sup

variable {Ω : Set E} {f : E → ℝ}

theorem bddAbove_image_of_continuousOn (hK : IsCompact (closure Ω))
    (hf : ContinuousOn f (closure Ω)) : BddAbove (f '' Ω) :=
  (hK.bddAbove_image hf).mono (image_mono subset_closure)

/-- Values on `Ω̄` are bounded by the supremum over `Ω`. -/
theorem le_sSup_image_of_mem_closure (hK : IsCompact (closure Ω))
    (hf : ContinuousOn f (closure Ω)) {x : E} (hx : x ∈ closure Ω) : f x ≤ sSup (f '' Ω) := by
  have hb := bddAbove_image_of_continuousOn hK hf
  have h1 : f '' closure Ω ⊆ closure (f '' Ω) := hf.image_closure
  have h2 : closure (f '' Ω) ⊆ Iic (sSup (f '' Ω)) :=
    closure_minimal (fun y hy => le_csSup hb hy) isClosed_Iic
  exact h2 (h1 ⟨x, hx, rfl⟩)

/-- The supremum over `Ω` is attained on `Ω̄`. -/
theorem exists_eq_sSup_image (hK : IsCompact (closure Ω)) (hne : Ω.Nonempty)
    (hf : ContinuousOn f (closure Ω)) : ∃ x₀ ∈ closure Ω, f x₀ = sSup (f '' Ω) := by
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn (hne.mono subset_closure) hf
  refine ⟨x₀, hx₀, le_antisymm (le_sSup_image_of_mem_closure hK hf hx₀) ?_⟩
  refine csSup_le (hne.image f) ?_
  rintro y ⟨x, hx, rfl⟩
  exact isMaxOn_iff.1 hmax x (subset_closure hx)

end Sup

/-- The spatial maximum `M(t) = sup_Ω c(·, t)` of an `α`-Hölder `c` is `α`-Hölder in `t`. -/
theorem holderWith_sSup_slice {Ω : Set E} (hK : IsCompact (closure Ω)) (hne : Ω.Nonempty)
    {c : E × ℝ → ℝ} {L α : ℝ≥0} (hα : 0 < α) (hc : HolderOnWith L α c (closure Ω ×ˢ univ)) :
    HolderOnWith L α (fun t => sSup ((fun x => c (x, t)) '' Ω)) univ := by
  have hsl : ∀ t, ContinuousOn (fun x => c (x, t)) (closure Ω) := fun t =>
    (hc.continuousOn hα).comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, mem_univ _⟩
  have key : ∀ t s : ℝ, sSup ((fun x => c (x, t)) '' Ω) ≤
      sSup ((fun x => c (x, s)) '' Ω) + L * dist t s ^ (α : ℝ) := by
    intro t s
    refine csSup_le (hne.image _) ?_
    rintro y ⟨x, hx, rfl⟩
    have h1 := hc.dist_le (x := (x, t)) (y := (x, s)) ⟨subset_closure hx, mem_univ _⟩
      ⟨subset_closure hx, mem_univ _⟩
    simp only [Prod.dist_eq, dist_self, dist_nonneg, sup_of_le_right] at h1
    have h2 := le_sSup_image_of_mem_closure hK (hsl s) (subset_closure hx)
    have h3 := (abs_sub_le_iff.1 (Real.dist_eq _ _ ▸ h1)).1
    linarith
  refine HolderOnWith.of_dist_le fun t _ s _ => ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · linarith [key t s]
  · have h := key s t
    rw [dist_comm] at h
    linarith

/-- **Lam–Lou, Remark 2.2.4** (internal form of `lamlou_rem_2_2_4`). -/
theorem rem_2_2_4 {Ω : Set E}
    (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ)) :
    (sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω) ≤
        ∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) ∧
      ((⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) ≤
        sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω)) ∧
      ((∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) =
          sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω) ↔
        ∃ x₀ ∈ closure Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1, c (x₀, t) = sSup ((fun x => c (x, t)) '' Ω)) ∧
      (sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω) =
          (⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) ↔
        ∀ x ∈ Ω, ∀ y ∈ Ω, (∫ t in (0 : ℝ)..1, c (x, t)) = ∫ t in (0 : ℝ)..1, c (y, t)) := by
  obtain ⟨L, hL⟩ := hc
  have hK : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hne : Ω.Nonempty := hΩ.nonempty
  have hΩo : IsOpen Ω := hΩ.isOpen
  set M : ℝ → ℝ := fun t => sSup ((fun x => c (x, t)) '' Ω) with hM
  set ch : E → ℝ := fun x => ∫ t in (0 : ℝ)..1, c (x, t) with hch
  set S := sSup (ch '' Ω) with hS
  have hMc : Continuous M :=
    continuousOn_univ.1 ((holderWith_sSup_slice hK hne hα hL).continuousOn hα)
  have hchc : ContinuousOn ch (closure Ω) := (holderOnWith_timeAvg hα hL).continuousOn hα
  have hsl : ∀ t, ContinuousOn (fun x => c (x, t)) (closure Ω) := fun t =>
    (hL.continuousOn hα).comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, mem_univ _⟩
  have hcM : ∀ x ∈ closure Ω, ∀ t, c (x, t) ≤ M t := fun x hx t =>
    le_sSup_image_of_mem_closure hK (hsl t) hx
  have hint : ∀ x ∈ closure Ω, IntervalIntegrable (fun t => c (x, t)) volume 0 1 :=
    fun x hx => (continuous_slice hα hL hx).intervalIntegrable 0 1
  have hle_x : ∀ x ∈ closure Ω, ch x ≤ ∫ t in (0 : ℝ)..1, M t := fun x hx =>
    intervalIntegral.integral_mono_on zero_le_one (hint x hx) (hMc.intervalIntegrable 0 1)
      fun t _ => hcM x hx t
  have h1 : S ≤ ∫ t in (0 : ℝ)..1, M t := by
    refine csSup_le (hne.image _) ?_
    rintro y ⟨x, hx, rfl⟩
    exact hle_x x (subset_closure hx)
  have hchS : ∀ x ∈ closure Ω, ch x ≤ S := fun x hx => le_sSup_image_of_mem_closure hK hchc hx
  -- measure facts
  have hμpos : 0 < volume.real Ω := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hΩo.measure_pos volume hne).ne' hΩ.isBounded.measure_lt_top.ne
  have hμfin : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  have hchi : IntegrableOn ch Ω := by
    refine (hchc.integrableOn_compact hK).mono_set subset_closure
  have havg : ⨍ x in Ω, ch x = (volume.real Ω)⁻¹ * ∫ x in Ω, ch x := by
    rw [setAverage_eq, smul_eq_mul]
  have hintle : ∫ x in Ω, ch x ≤ volume.real Ω * S := by
    have := setIntegral_mono_on hchi (integrableOn_const hμfin) hΩo.measurableSet
      fun x hx => hchS x (subset_closure hx)
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using this
  have h2 : ⨍ x in Ω, ch x ≤ S := by
    rw [havg]
    calc (volume.real Ω)⁻¹ * ∫ x in Ω, ch x ≤ (volume.real Ω)⁻¹ * (volume.real Ω * S) :=
          mul_le_mul_of_nonneg_left hintle (inv_nonneg.2 hμpos.le)
      _ = S := by field_simp
  refine ⟨h1, h2, ⟨fun heq => ?_, fun ⟨x₀, hx₀, hx₀M⟩ => ?_⟩, ⟨fun heq => ?_, fun hconst => ?_⟩⟩
  · -- first equality case, necessity
    obtain ⟨x₀, hx₀, hx₀S⟩ := exists_eq_sSup_image hK hne hchc
    refine ⟨x₀, hx₀, ?_⟩
    have hz : ∫ t in (0 : ℝ)..1, (M t - c (x₀, t)) = 0 := by
      rw [intervalIntegral.integral_sub (hMc.intervalIntegrable 0 1) (hint x₀ hx₀)]
      change (∫ t in (0 : ℝ)..1, M t) - ch x₀ = 0
      rw [hx₀S, heq, sub_self]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 1 ∪ Ioc 1 0)] fun t => M t - c (x₀, t) :=
      Filter.Eventually.of_forall fun t => sub_nonneg.2 (hcM x₀ hx₀ t)
    have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnn
      ((hMc.intervalIntegrable 0 1).sub (hint x₀ hx₀))).1 hz
    have hae' : (fun t => M t - c (x₀, t)) =ᵐ[volume.restrict (Ioo 0 1)] 0 :=
      ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioc_self.trans subset_union_left) hae
    have hcont : Continuous fun t => M t - c (x₀, t) := hMc.sub (continuous_slice hα hL hx₀)
    have heqOn := Measure.eqOn_open_of_ae_eq hae' isOpen_Ioo hcont.continuousOn
      continuousOn_const
    have heqOn' : EqOn (fun t => M t - c (x₀, t)) 0 (Icc 0 1) := by
      refine EqOn.of_subset_closure heqOn hcont.continuousOn continuousOn_const
        Ioo_subset_Icc_self ?_
      rw [closure_Ioo zero_ne_one]
    intro t ht
    have := heqOn' ht
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact this.symm
  · -- first equality case, sufficiency
    have hcongr : ∫ t in (0 : ℝ)..1, M t = ch x₀ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact (hx₀M t ht).symm
    exact le_antisymm (hcongr ▸ hchS x₀ hx₀) h1
  · -- second equality case, necessity
    have hz : ∫ x in Ω, (S - ch x) = 0 := by
      rw [integral_sub (integrableOn_const hμfin) hchi, setIntegral_const, smul_eq_mul]
      have : ∫ x in Ω, ch x = volume.real Ω * S := by
        rw [heq, havg]; field_simp
      rw [this, sub_self]
    have hnn : 0 ≤ᵐ[volume.restrict Ω] fun x => S - ch x :=
      (ae_restrict_mem hΩo.measurableSet).mono fun x hx => sub_nonneg.2 (hchS x
        (subset_closure hx))
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hnn
      ((integrableOn_const hμfin).sub hchi)).1 hz
    have heqOn := Measure.eqOn_open_of_ae_eq hae hΩo
      (continuousOn_const.sub (hchc.mono subset_closure)) continuousOn_const
    have hval : ∀ x ∈ Ω, ch x = S := fun x hx => by
      have := heqOn hx
      simp only [Pi.zero_apply, sub_eq_zero] at this
      exact this.symm
    intro x hx y hy
    exact (hval x hx).trans (hval y hy).symm
  · -- second equality case, sufficiency
    obtain ⟨x₁, hx₁⟩ := hne
    have himg : ch '' Ω = {ch x₁} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hconst x hx x₁ hx₁
      · rintro rfl; exact ⟨x₁, hx₁, rfl⟩
    have hS1 : S = ch x₁ := by rw [hS, himg, csSup_singleton]
    have havg1 : ⨍ x in Ω, ch x = ch x₁ := by
      rw [setAverage_congr_fun hΩo.measurableSet (Filter.Eventually.of_forall
        fun x hx => hconst x hx x₁ hx₁)]
      exact setAverage_const (hΩo.measure_pos volume ⟨x₁, hx₁⟩).ne' hμfin _
    rw [hS1]
    exact havg1.symm

end ReactionDiffusionLib.LamLou.Internal.Ch02Qual

end
