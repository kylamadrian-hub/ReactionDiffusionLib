/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem221Mass
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.LogAvgOf
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Rem222
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Lam–Lou, Lemma 2.2.1: the equality case of the lower bound (internal)

Lam–Lou, Lemma 2.2.1 (p. 37), "only if" direction for `λ₁ = −∫_0^1 max_{Ω̄} c(·, t) dt`, by
integrating the equation over `Ω`. With `M(t) = max_{Ω̄} c(·, t)`, the mass
`Φ(t) = ∫_Ω φ₁(x, t) dx` of the principal eigenfunction satisfies `Φ′ = ∫_Ω (c + λ₁) φ₁`
(`LogAvgHyp.hasWeakDeriv_mass`; Neumann condition). Hence
`ρ(t) = Φ(t) exp(−∫_0^t (M + λ₁))` has `ρ′ = −D(t) exp(−∫_0^t (M + λ₁))` with
`D(t) = ∫_Ω (M(t) − c(x, t)) φ₁(x, t) dx ≥ 0`. If `λ₁ = −∫_0^1 M`, then `ρ(1) = ρ(0)`
(periodicity), so `D ≡ 0` on `(0, 1)`, i.e. `c(x, t) = M(t)` for `x ∈ Ω`; continuity and
periodicity in `t` give `c(x, t) = c(y, t)` for all `t`. No strong maximum principle is used.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti.PDE
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Lemma 2.2.1, equality in the lower bound, "only if"**: `λ₁ = −∫_0^1 max_{Ω̄} c(·, t) dt`
forces `c(x, t) = c(y, t)` for `x, y ∈ Ω`. -/
theorem lem_2_2_1_max_only_if {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    {α : ℝ≥0} (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} {lam1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam1)
    (heq : lam1 = -(∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω))) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ, c (x, t) = c (y, t) := by
  obtain ⟨K, hK⟩ := hc
  have hcU : ContinuousOn c (closure Ω ×ˢ univ) := hK.continuousOn hα
  have hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    hcU.mono (prod_mono subset_rfl (subset_univ _))
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  obtain ⟨φ, hφ, hφpos, -⟩ := hlam1
  obtain ⟨Du, uxx, ut, h, hE, hB⟩ := logAvgHyp_of_strong hΩo hΩb hφ hφpos
  have hB' : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) 1, Du (x, t) (inwardUnitNormal Ω x) = 0 :=
    fun x hx t ht => by simpa [map_neg] using hB (x, t) ⟨hx, ht⟩
  have hw := h.hasWeakDeriv_mass hΩ hB' hcc hE
  set Φ : ℝ → ℝ := fun t => ∫ x in Ω, φ (x, t) with hΦ
  set G : ℝ → ℝ := fun t => ∫ x in Ω, (c (x, t) + lam1) * φ (x, t) with hG
  have hΦc : ContinuousOn Φ (Icc 0 1) := continuousOn_spaceInt hΩo hΩb h.cont
  have hgc : ContinuousOn (fun X : E × ℝ => (c X + lam1) * φ X) (closure Ω ×ˢ Icc 0 1) :=
    (hcc.add continuousOn_const).mul h.cont
  have hGc : ContinuousOn G (Icc 0 1) := continuousOn_spaceInt hΩo hΩb hgc
  have hFTC : ∀ t ∈ Icc (0 : ℝ) 1, ∫ r in (0 : ℝ)..t, G r = Φ t - Φ 0 := fun t ht =>
    hw.integral_eq_sub (hGc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hΦc
      (EventuallyEq.refl _ _) (left_mem_Icc.2 zero_le_one) ht
  have hΦd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (G t) t := fun t ht => by
    have h1 := (hGc.integral_hasDerivAt_of_mem_Ioo ht).const_add (Φ 0)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    rw [hFTC u (Ioo_subset_Icc_self hu)]
    ring
  -- the maximum `M(t)` and the integrating factor
  set M : ℝ → ℝ := fun t => sSup ((fun x => c (x, t)) '' Ω) with hM
  have hMc : Continuous M := Ch02Qual.continuous_sSup_slice hΩb.isCompact_closure hΩ.nonempty hcU
  have hcM : ∀ x ∈ Ω, ∀ t, c (x, t) ≤ M t := fun x hx t => by
    have hsl : ContinuousOn (fun y => c (y, t)) (closure Ω) :=
      hcU.comp (continuousOn_id.prodMk continuousOn_const) fun y hy => ⟨hy, trivial⟩
    exact le_csSup ((hΩb.isCompact_closure.image_of_continuousOn hsl).bddAbove.mono
      (image_mono subset_closure)) (mem_image_of_mem _ hx)
  set P : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (M s + lam1) with hP
  have hPd : ∀ t, HasDerivAt P (M t + lam1) t := fun t =>
    ((hMc.add continuous_const).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun t => (hPd t).continuousAt
  have hP0 : P 0 = 0 := by simp [hP]
  have hP1 : P 1 = 0 := by
    simp only [hP]
    rw [intervalIntegral.integral_add (hMc.intervalIntegrable _ _) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    linarith
  -- the defect `D(t) = ∫_Ω (M(t) − c) φ ≥ 0`
  have hsl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ {f : E × ℝ → ℝ}, ContinuousOn f (closure Ω ×ˢ Icc 0 1) →
      IntegrableOn (fun x => f (x, t)) Ω := fun t ht f hf =>
    ParamDependence.integrableOn_of_continuousOn_closure hΩb
      (hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, ht⟩)
  have hDf : ContinuousOn (fun X : E × ℝ => (M X.2 - c X) * φ X) (closure Ω ×ˢ Icc 0 1) :=
    ((hMc.comp continuous_snd).continuousOn.sub hcc).mul h.cont
  set D : ℝ → ℝ := fun t => ∫ x in Ω, (M t - c (x, t)) * φ (x, t) with hD
  have hDc : ContinuousOn D (Icc 0 1) := continuousOn_spaceInt hΩo hΩb hDf
  have hlin : ∀ t ∈ Icc (0 : ℝ) 1, D t = (M t + lam1) * Φ t - G t := fun t ht => by
    have e : (fun x => (M t - c (x, t)) * φ (x, t)) =
        fun x => (M t + lam1) * φ (x, t) - (c (x, t) + lam1) * φ (x, t) := by
      funext x
      ring
    simp only [hD, hΦ, hG]
    rw [e, integral_sub ((hsl t ht h.cont).const_mul _) (hsl t ht hgc), integral_const_mul]
  have hD0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ D t := fun t ht =>
    setIntegral_nonneg hΩo.measurableSet fun x hx =>
      mul_nonneg (sub_nonneg.2 (hcM x hx t)) (h.pos _ ⟨subset_closure hx, ht⟩).le
  -- `ρ = Φ e^{−P}` is periodic and nonincreasing
  set ρ : ℝ → ℝ := fun t => Φ t * Real.exp (-P t) with hρ
  have hρd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ρ (-(D t * Real.exp (-P t))) t := fun t ht => by
    have h1 := (hΦd t ht).mul ((hPd t).neg.exp)
    convert h1 using 1
    rw [hlin t (Ioo_subset_Icc_self ht), Pi.neg_apply]
    ring
  have hexc : Continuous fun t => Real.exp (-P t) := Real.continuous_exp.comp hPc.neg
  have hρc : ContinuousOn ρ (Icc 0 1) := hΦc.mul hexc.continuousOn
  have hfc : ContinuousOn (fun t => D t * Real.exp (-P t)) (Icc 0 1) :=
    hDc.mul hexc.continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hρc hρd
    (hfc.neg.intervalIntegrable_of_Icc zero_le_one)
  have hΦ10 : Φ 1 = Φ 0 :=
    setIntegral_congr_fun hΩo.measurableSet fun x hx => (h.per x hx).symm
  have hρ10 : ρ 1 = ρ 0 := by simp only [hρ, hP0, hP1, hΦ10]
  rw [hρ10, sub_self, intervalIntegral.integral_neg] at hftc
  have hI : ∫ t in Ioo (0 : ℝ) 1, D t * Real.exp (-P t) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    linarith
  have hDz : ∀ t ∈ Ioo (0 : ℝ) 1, D t = 0 := by
    have hi : IntegrableOn (fun t => D t * Real.exp (-P t)) (Ioo 0 1) :=
      hfc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioo
      fun t ht => mul_nonneg (hD0 t (Ioo_subset_Icc_self ht)) (Real.exp_pos _).le) hi).1 hI
    have heqOn := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hfc.mono Ioo_subset_Icc_self)
      continuousOn_const
    intro t ht
    have h1 := heqOn ht
    simp only [Pi.zero_apply] at h1
    exact (mul_eq_zero.1 h1).resolve_right (Real.exp_pos _).ne'
  -- `c(x, t) = M(t)` for `x ∈ Ω`, `t ∈ (0, 1)`
  have hcEq : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, c (x, t) = M t := fun t ht x hx => by
    have htc := Ioo_subset_Icc_self ht
    have hf : ContinuousOn (fun y => (M t - c (y, t)) * φ (y, t)) Ω :=
      hDf.comp (continuousOn_id.prodMk continuousOn_const) fun y hy => ⟨subset_closure hy, htc⟩
    have hi : IntegrableOn (fun y => (M t - c (y, t)) * φ (y, t)) Ω := hsl t htc hDf
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem
      hΩo.measurableSet fun y hy => mul_nonneg (sub_nonneg.2 (hcM y hy t))
        (h.pos _ ⟨subset_closure hy, htc⟩).le) hi).1 (hDz t ht)
    have h1 := Measure.eqOn_open_of_ae_eq hae hΩo hf continuousOn_const hx
    simp only [Pi.zero_apply] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_right (h.pos _ ⟨subset_closure hx, htc⟩).ne'
    linarith
  -- continuity and periodicity in `t`
  intro x hx y hy t
  set f : ℝ → ℝ := fun s => c (x, s) - c (y, s) with hf
  have hfc' : Continuous f :=
    (hcU.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ => ⟨subset_closure hx, trivial⟩).sub
    (hcU.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ => ⟨subset_closure hy, trivial⟩)
  have hfp : Function.Periodic f 1 := fun s => by
    simp only [hf, hcper x (subset_closure hx), hcper y (subset_closure hy)]
  have hf0 : EqOn f 0 (Ioo 0 1) := fun s hs => by
    simp only [hf, Pi.zero_apply, hcEq s hs x hx, hcEq s hs y hy, sub_self]
  have hf0' : EqOn f 0 (Icc 0 1) := by
    have h1 := hf0.closure hfc' continuous_zero
    rwa [closure_Ioo zero_ne_one] at h1
  obtain ⟨s, hs, hfs⟩ := hfp.exists_mem_Ico₀ one_pos t
  have h1 : f t = 0 := by
    rw [hfs]
    exact hf0' (Ico_subset_Icc_self hs)
  simp only [hf] at h1
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
