/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Energy
public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Aux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.LargeDiffusion
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.TimeInt
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Lam–Lou, Lemma 2.2.10: the estimate at a fixed diffusion rate (internal)

Lam–Lou, proof of Lemma 2.2.10 (pp. 43–44), for one `d > 0`. Let `φ` be the principal
eigenfunction (as in `LogAvgHyp`, with the equation and the Neumann condition), `|c| ≤ M`,
`|λ| ≤ M`, and let `C_P` be a Poincaré constant of `Ω`. If `λ + ⨍_Ω ĉ ≤ −δ` with `δ > 0`, then
`d ≤ K₀ = 2M C_P (1 + 4M² K₁²)`, `K₁ = e^{4M} (1/(e^δ − 1) + 1)` (`lem_2_2_10_est`).

Steps (book, p. 43): the energy identity (`LogAvgHyp.energy_eq`) gives
`d ∫∫ |∇φ|² ≤ 2M ∫∫ φ²`; Poincaré's inequality on each time slice bounds
`∫∫ (φ − φ̄)²`, `φ̄(t) = ⨍_Ω φ(·, t)`; the mass `m(t) = ∫_Ω φ(·, t)` solves `m′ = g m + r` with
`g = ⨍_Ω c(·, t) + λ` and `r = ∫_Ω (c + λ)(φ − φ̄)` (`LogAvgHyp.hasWeakDeriv_mass`), so
`ode_bound` bounds `m` by `∫_0^1 |r|`. Then `∫∫ φ² = ∫∫ (φ − φ̄)² + ∫_0^1 m²/|Ω|
≤ (K₀/d) ∫∫ φ²`. The normalization `∫∫ φ² = 1` of the book is not needed.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open scoped NNReal ENNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- Fubini on `Ω × (0, 1)`, time outside, as an interval integral. -/
theorem integral_cyl_interval {Ω : Set E} {f : E × ℝ → ℝ}
    (hf : IntegrableOn f (Ω ×ˢ Ioo (0 : ℝ) 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, f X = ∫ t in (0 : ℝ)..1, ∫ x in Ω, f (x, t) := by
  rw [integral_cyl_time hf, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- **The estimate of Lemma 2.2.10 at a fixed `d`.** -/
theorem lem_2_2_10_est {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {O : TopologicalSpace.Opens
    (E × ℝ)} {φ : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ} {uxx : Fin N → Fin N → E × ℝ → ℝ}
    {ut : E × ℝ → ℝ} (h : LogAvgHyp Ω O φ Du uxx ut)
    (hB : ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) 1, Du (x, t) (inwardUnitNormal Ω x) = 0)
    {c : E × ℝ → ℝ} (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d lam : ℝ} (hd : 0 < d)
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * φ X = lam * φ X)
    {M : ℝ} (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) (hlam : |lam| ≤ M)
    {CP : ℝ} (hCP0 : 0 ≤ CP)
    (hCP : ∀ (u : E → ℝ) (Du : E → E →L[ℝ] ℝ), ContinuousOn u (closure Ω) →
      ContinuousOn Du (closure Ω) → (∀ x ∈ Ω, HasFDerivAt u (Du x) x) →
      ∫ x in Ω, (u x - ⨍ y in Ω, u y) ^ 2 ≤
        CP * ∫ x in Ω, ∑ i, (Du x (EuclideanSpace.single i 1)) ^ 2)
    {δ : ℝ} (hδ : 0 < δ) (hgap : lam + ⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t) ≤ -δ) :
    d ≤ 2 * M * (CP * (1 + 4 * M ^ 2 *
      (Real.exp (2 * (2 * M)) * (1 / (Real.exp δ - 1) + 1)) ^ 2)) := by
  set K1 := Real.exp (2 * (2 * M)) * (1 / (Real.exp δ - 1) + 1) with hK1
  have hΩo : IsOpen Ω := h.isOpen
  have hΩb : Bornology.IsBounded Ω := h.bdd
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hlam
  set V : ℝ := volume.real Ω with hVdef
  have hV : 0 < V := ENNReal.toReal_pos (hΩo.measure_ne_zero volume hΩ.nonempty)
    hΩb.measure_lt_top.ne
  have hΩf : volume Ω < ∞ := hΩb.measure_lt_top
  -- slices
  have hslc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ {f : E × ℝ → ℝ}, ContinuousOn f (closure Ω ×ˢ Icc 0 1) →
      ContinuousOn (fun x => f (x, t)) (closure Ω) := fun t ht f hf =>
    hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, ht⟩
  have hsl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ {f : E × ℝ → ℝ}, ContinuousOn f (closure Ω ×ˢ Icc 0 1) →
      IntegrableOn (fun x => f (x, t)) Ω := fun t ht f hf =>
    ParamDependence.integrableOn_of_continuousOn_closure hΩb (hslc t ht hf)
  -- the mass and its derivative
  have hB' := hB
  have hw := h.hasWeakDeriv_mass hΩ hB' hcc heq
  set m : ℝ → ℝ := fun t => ∫ x in Ω, φ (x, t) with hm
  set G : ℝ → ℝ := fun t => ∫ x in Ω, (c (x, t) + lam) * φ (x, t) with hG
  have hmc : ContinuousOn m (Icc 0 1) := continuousOn_spaceInt hΩo hΩb h.cont
  have hgc' : ContinuousOn (fun X : E × ℝ => (c X + lam) * φ X) (closure Ω ×ˢ Icc 0 1) :=
    (hcc.add continuousOn_const).mul h.cont
  have hGc : ContinuousOn G (Icc 0 1) := continuousOn_spaceInt hΩo hΩb hgc'
  have hFTC : ∀ t ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..t, G s = m t - m 0 := fun t ht =>
    hw.integral_eq_sub (hGc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hmc
      (EventuallyEq.refl _ _) (left_mem_Icc.2 zero_le_one) ht
  have hmd0 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt m (G t) t := fun t ht => by
    have h1 := (hGc.integral_hasDerivAt_of_mem_Ioo ht).const_add (m 0)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    rw [hFTC u (Ioo_subset_Icc_self hu)]
    ring
  set cb : ℝ → ℝ := fun t => ∫ x in Ω, c (x, t) with hcb
  set g : ℝ → ℝ := fun t => cb t / V + lam with hg
  set r : ℝ → ℝ := fun t => G t - g t * m t with hr
  have hcbc : ContinuousOn cb (Icc 0 1) := continuousOn_spaceInt hΩo hΩb hcc
  have hgc : ContinuousOn g (Icc 0 1) := (hcbc.div_const V).add continuousOn_const
  have hrc : ContinuousOn r (Icc 0 1) := hGc.sub (hgc.mul hmc)
  have hmd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt m (g t * m t + r t) t := fun t ht => by
    convert hmd0 t ht using 1
    simp only [hr]
    ring
  have hper : m 1 = m 0 := setIntegral_congr_fun hΩo.measurableSet fun x hx => (h.per x hx).symm
  have hm0 : 0 ≤ m 0 := setIntegral_nonneg hΩo.measurableSet fun x hx =>
    (h.pos _ ⟨subset_closure hx, left_mem_Icc.2 zero_le_one⟩).le
  have hcbb : ∀ t ∈ Icc (0 : ℝ) 1, |cb t| ≤ M * V := fun t ht => by
    have h1 := norm_setIntegral_le_of_norm_le_const (f := fun x => c (x, t)) hΩf
      fun x hx => hM (x, t) ⟨subset_closure hx, ht⟩
    simpa [Real.norm_eq_abs] using h1
  have hgb : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ 2 * M := fun t ht => by
    have h1 : |cb t / V| ≤ M := by
      rw [abs_div, abs_of_pos hV, div_le_iff₀ hV]
      exact hcbb t ht
    calc |g t| ≤ |cb t / V| + |lam| := abs_add_le _ _
      _ ≤ 2 * M := by linarith
  -- `∫_0^1 g = ⨍_Ω ĉ + λ`
  have hcI : IntegrableOn c (Ω ×ˢ Ioo (0 : ℝ) 1) := integrableOn_cyl_of_continuousOn hΩb hcc
  have hgi : ∫ t in (0 : ℝ)..1, g t = (⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) + lam := by
    have h1 : ∫ t in (0 : ℝ)..1, cb t = ∫ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t) := by
      rw [← integral_cyl_interval hcI, integral_cyl_space hcI]
    simp only [hg]
    rw [intervalIntegral.integral_add ((hcbc.div_const V).intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const, intervalIntegral.integral_div, h1, setAverage_eq, smul_eq_mul]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    rw [div_eq_inv_mul]
  have hgi' : ∫ t in (0 : ℝ)..1, g t ≤ -δ := by rw [hgi]; linarith
  have hmb := ode_bound hmc hgc hrc hmd hper hm0 hgb hδ hgi'
  set R : ℝ := ∫ t in (0 : ℝ)..1, |r t| with hR
  -- `r = ∫_Ω (c + λ)(φ − m/V)` and the Cauchy–Schwarz bound
  set Pt : ℝ → ℝ := fun t => ∫ x in Ω, (φ (x, t) - m t / V) ^ 2 with hPt
  have hdevc : ContinuousOn (fun X : E × ℝ => φ X - m X.2 / V) (closure Ω ×ˢ Icc 0 1) :=
    h.cont.sub ((hmc.comp continuousOn_snd
      fun X (hX : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1) => hX.2).div_const V)
  have hr_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      r t = ∫ x in Ω, (c (x, t) + lam) * (φ (x, t) - m t / V) := fun t ht => by
    have e : (fun x => (c (x, t) + lam) * (φ (x, t) - m t / V)) =
        fun x => (c (x, t) + lam) * φ (x, t) - (m t / V) * (c (x, t) + lam) := by
      funext x; ring
    have hcl : IntegrableOn (fun x => c (x, t) + lam) Ω :=
      hsl t ht (f := fun X => c X + lam) (hcc.add continuousOn_const)
    have e1 : ∫ x in Ω, (c (x, t) + lam) * (φ (x, t) - m t / V) =
        G t - m t / V * (cb t + V * lam) := by
      rw [e, integral_sub (hsl t ht hgc') (hcl.const_mul _), integral_const_mul,
        integral_add (hsl t ht hcc) (integrableOn_const hΩf.ne), setIntegral_const, smul_eq_mul]
    rw [e1]
    simp only [hr, hg]
    field_simp
  have hPt0 : ∀ t, 0 ≤ Pt t := fun t => integral_nonneg fun x => sq_nonneg _
  have hr2 : ∀ t ∈ Icc (0 : ℝ) 1, r t ^ 2 ≤ 4 * M ^ 2 * V * Pt t := fun t ht => by
    have hf2 : IntegrableOn (fun x => (c (x, t) + lam) ^ 2) Ω :=
      hsl t ht (f := fun X => (c X + lam) ^ 2) ((hcc.add continuousOn_const).pow 2)
    have hg2 : IntegrableOn (fun x => (φ (x, t) - m t / V) ^ 2) Ω :=
      hsl t ht (f := fun X => (φ X - m X.2 / V) ^ 2) (hdevc.pow 2)
    have hfg : IntegrableOn (fun x => (c (x, t) + lam) * (φ (x, t) - m t / V)) Ω :=
      hsl t ht (f := fun X => (c X + lam) * (φ X - m X.2 / V))
        ((hcc.add continuousOn_const).mul hdevc)
    have hCS := ParamDependence.sq_setIntegral_mul_le hf2 hg2 hfg
    have hf2b : ∫ x in Ω, (c (x, t) + lam) ^ 2 ≤ 4 * M ^ 2 * V := by
      have h1 := norm_setIntegral_le_of_norm_le_const (f := fun x => (c (x, t) + lam) ^ 2) hΩf
        (C := 4 * M ^ 2) fun x hx => by
          have hcx := hM (x, t) ⟨subset_closure hx, ht⟩
          have h2 : |c (x, t) + lam| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h3 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
          linarith
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h1)
    rw [hr_eq t ht]
    exact hCS.trans (mul_le_mul_of_nonneg_right hf2b (hPt0 t))
  -- Poincaré on the slices
  set S : ℝ → ℝ := fun t => ∫ x in Ω, ∑ i, (Du (x, t) (EuclideanSpace.single i 1)) ^ 2 with hS
  have hPtS : ∀ t ∈ Icc (0 : ℝ) 1, Pt t ≤ CP * S t := fun t ht => by
    have h1 := hCP (fun x => φ (x, t)) (fun x => Du (x, t)) (hslc t ht h.cont)
      (h.contD.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, ht⟩)
      fun x hx => h.hasFDeriv (x, t) ⟨hx, ht⟩
    have havg : ⨍ y in Ω, φ (y, t) = m t / V := by
      rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
    simpa only [havg] using h1
  -- the slice identity `∫_Ω φ² = Pt + m²/V`
  have hslice : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x in Ω, φ (x, t) ^ 2 = Pt t + m t ^ 2 / V := fun t ht => by
    have e : (fun x => (φ (x, t) - m t / V) ^ 2) =
        fun x => φ (x, t) ^ 2 - (2 * (m t / V)) * φ (x, t) + (m t / V) ^ 2 := by
      funext x; ring
    have h2 : IntegrableOn (fun x => φ (x, t) ^ 2) Ω :=
      hsl t ht (f := fun X => φ X ^ 2) (h.cont.pow 2)
    have h1 : IntegrableOn (fun x => φ (x, t)) Ω := hsl t ht h.cont
    have i1 : ∫ x in Ω, (φ (x, t) ^ 2 - (2 * (m t / V)) * φ (x, t) + (m t / V) ^ 2) =
        (∫ x in Ω, (φ (x, t) ^ 2 - (2 * (m t / V)) * φ (x, t))) + ∫ _ in Ω, (m t / V) ^ 2 :=
      integral_add (by exact h2.sub (h1.const_mul _)) (integrableOn_const hΩf.ne)
    have i2 : ∫ x in Ω, (φ (x, t) ^ 2 - (2 * (m t / V)) * φ (x, t)) =
        (∫ x in Ω, φ (x, t) ^ 2) - ∫ x in Ω, (2 * (m t / V)) * φ (x, t) :=
      integral_sub h2 (by exact h1.const_mul _)
    simp only [hPt]
    rw [e, i1, i2, integral_const_mul, setIntegral_const, smul_eq_mul]
    simp only [hm, hVdef]
    field_simp
    ring
  -- time integrals
  have hScont : ContinuousOn S (Icc 0 1) := continuousOn_spaceInt hΩo hΩb
    (continuousOn_finsetSum _ fun i _ => (h.contDi i).pow 2)
  have hPtc : ContinuousOn Pt (Icc 0 1) := continuousOn_spaceInt hΩo hΩb (hdevc.pow 2)
  set A : ℝ := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X ^ 2 with hA
  set Ψ : ℝ := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (Du X (EuclideanSpace.single i 1)) ^ 2 with hΨ
  have hAI : A = ∫ t in (0 : ℝ)..1, (Pt t + m t ^ 2 / V) := by
    rw [hA, integral_cyl_interval (f := fun X => φ X ^ 2)
      (integrableOn_cyl_of_continuousOn hΩb (h.cont.pow 2))]
    exact intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      exact hslice t ht
  have hΨI : Ψ = ∫ t in (0 : ℝ)..1, S t := by
    rw [hΨ, integral_cyl_interval
      (f := fun X => ∑ i, (Du X (EuclideanSpace.single i 1)) ^ 2)
      (integrableOn_cyl_of_continuousOn hΩb
        (continuousOn_finsetSum _ fun i _ => (h.contDi i).pow 2))]
  have hΨ0 : 0 ≤ Ψ := setIntegral_nonneg (hΩo.measurableSet.prod measurableSet_Ioo)
    fun X _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hPtI : ∫ t in (0 : ℝ)..1, Pt t ≤ CP * Ψ := by
    rw [hΨI, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one (hPtc.intervalIntegrable_of_Icc
      zero_le_one) ((hScont.const_smul CP).intervalIntegrable_of_Icc zero_le_one) hPtS
  have hR2 : R ^ 2 ≤ 4 * M ^ 2 * V * (CP * Ψ) := by
    have h1 : R ^ 2 ≤ ∫ t in (0 : ℝ)..1, |r t| ^ 2 :=
      sq_intervalIntegral_le (hrc.abs.intervalIntegrable_of_Icc zero_le_one)
        ((hrc.abs.pow 2).intervalIntegrable_of_Icc zero_le_one)
    have h2 : ∫ t in (0 : ℝ)..1, |r t| ^ 2 ≤ ∫ t in (0 : ℝ)..1, 4 * M ^ 2 * V * Pt t :=
      intervalIntegral.integral_mono_on zero_le_one
        ((hrc.abs.pow 2).intervalIntegrable_of_Icc zero_le_one)
        ((hPtc.const_smul (4 * M ^ 2 * V)).intervalIntegrable_of_Icc zero_le_one)
        fun t ht => by rw [sq_abs]; exact hr2 t ht
    rw [intervalIntegral.integral_const_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left hPtI (by positivity : (0 : ℝ) ≤ 4 * M ^ 2 * V)
    linarith
  have hm2 : ∀ t ∈ Icc (0 : ℝ) 1, m t ^ 2 / V ≤ K1 ^ 2 * R ^ 2 / V := fun t ht => by
    have hR0 : 0 ≤ R := intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
    have h1 := hmb t ht
    have h2 : m t ^ 2 ≤ (K1 * R) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow] at h2
    exact div_le_div_of_nonneg_right h2 hV.le
  have hA1 : A ≤ CP * Ψ + K1 ^ 2 * R ^ 2 / V := by
    rw [hAI]
    have h1 : ∫ t in (0 : ℝ)..1, (Pt t + m t ^ 2 / V) ≤
        ∫ t in (0 : ℝ)..1, (Pt t + K1 ^ 2 * R ^ 2 / V) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((hPtc.add ((hmc.pow 2).div_const V)).intervalIntegrable_of_Icc zero_le_one)
        ((hPtc.add continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
        fun t ht => add_le_add le_rfl (hm2 t ht)
    rw [intervalIntegral.integral_add (hPtc.intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const] at h1
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h1
    linarith
  have hA2 : A ≤ CP * (1 + 4 * M ^ 2 * K1 ^ 2) * Ψ := by
    have h1 : K1 ^ 2 * R ^ 2 / V ≤ K1 ^ 2 * (4 * M ^ 2 * V * (CP * Ψ)) / V :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR2 (sq_nonneg _)) hV.le
    have e : K1 ^ 2 * (4 * M ^ 2 * V * (CP * Ψ)) / V = 4 * M ^ 2 * K1 ^ 2 * (CP * Ψ) := by
      field_simp
    linarith
  -- the energy identity
  have hEn := h.energy_eq hΩ hB hcc heq
  have hEb : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + lam) * φ X ^ 2 ≤ 2 * M * A := by
    rw [hA, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_cyl_of_continuousOn hΩb
      ((hcc.add continuousOn_const).mul (h.cont.pow 2)))
      ((integrableOn_cyl_of_continuousOn hΩb (h.cont.pow 2)).const_mul _)
      (hΩo.measurableSet.prod measurableSet_Ioo) fun X hX => ?_
    have hX' : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    have h1 : c X + lam ≤ 2 * M := by
      linarith [(abs_le.1 (hM X hX')).2, (abs_le.1 hlam).2]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hdΨ : d * Ψ ≤ 2 * M * A := hEn ▸ hEb
  -- positivity of `A`
  have hApos : 0 < A := by
    obtain ⟨X₀, hX₀, hmin⟩ := h.isCompact_closure.exists_isMinOn
      (hΩ.nonempty.closure.prod (nonempty_Icc.2 zero_le_one)) h.cont
    set ε := φ X₀ with hε
    have hε0 : 0 < ε := h.pos X₀ hX₀
    have hcylf : volume (Ω ×ˢ Ioo (0 : ℝ) 1) < ∞ :=
      (measure_mono (Set.prod_mono subset_closure Ioo_subset_Icc_self)).trans_lt
        h.isCompact_closure.measure_lt_top
    have hcylp : 0 < volume (Ω ×ˢ Ioo (0 : ℝ) 1) :=
      (hΩo.prod isOpen_Ioo).measure_pos volume (hΩ.nonempty.prod (nonempty_Ioo.2 zero_lt_one))
    have h1 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ε ^ 2 ≤ A := by
      refine setIntegral_mono_on (integrableOn_const hcylf.ne)
        (integrableOn_cyl_of_continuousOn hΩb (h.cont.pow 2))
        (hΩo.measurableSet.prod measurableSet_Ioo) fun X hX => ?_
      have hX' : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 :=
        ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
      exact pow_le_pow_left₀ hε0.le (hmin hX') 2
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 : 0 < volume.real (Ω ×ˢ Ioo (0 : ℝ) 1) :=
      ENNReal.toReal_pos hcylp.ne' hcylf.ne
    exact lt_of_lt_of_le (mul_pos h2 (pow_pos hε0 2)) h1
  -- conclusion
  have hK0 : 0 ≤ CP * (1 + 4 * M ^ 2 * K1 ^ 2) := by positivity
  have h1 : d * A ≤ 2 * M * (CP * (1 + 4 * M ^ 2 * K1 ^ 2)) * A := by
    have h2 := mul_le_mul_of_nonneg_left hA2 hd.le
    have h3 := mul_le_mul_of_nonneg_left hdΨ hK0
    nlinarith
  exact le_of_mul_le_mul_right h1 hApos

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
