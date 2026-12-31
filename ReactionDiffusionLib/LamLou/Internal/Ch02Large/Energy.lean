/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.PerData
public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Energy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.GreenSpace
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Est
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mass and refined energy bounds for large diffusion (internal)

Lam–Lou, Remark 2.2.12 (p. 45). Let `u > 0` be a
periodic Neumann solution (`PerData`) of `u_t − d Δu − c u = ℓ u` with `c` continuous, and let
`a(t) = ⨍_Ω u(·, t)` (`savg`). Then:

* `mass_hasDerivAt`: `m(t) = ∫_Ω u(·, t)` has the derivative `∫_Ω (c + ℓ) u(·, t)` on `(0, 1)`;
* `energy_dev`: `d ∫∫ |∇u|² = ∫∫ (c + ℓ) u (u − a)` (the energy identity minus
  `∫_0^1 a m' = 0`);
* `integral_dev_sq_le`: `∫∫ (u − a)² ≤ C_P ∫∫ |∇u|²` (Poincaré on each time slice);
* `energy_bound`: if `|c|, |ℓ| ≤ M`, then `d² ∫∫ |∇u|² ≤ 4 M² C_P ∫∫ u²`; hence
  `∫∫ (u − a)² ≤ 4 M² C_P² d⁻² ∫∫ u²` (`dev_bound`).

These are the bounds `‖u − a‖ = O(1/d)` of Bai–He–Ni, Prop. 3.2, (3.10), (3.19) (there with the
expansion `Γ_h`); here they follow from the energy identity alone.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.mass_hasDerivAt`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.energy_dev`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.energy_bound`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.dev_bound`

## References

* X. Bai, X. He, W.-M. Ni, J. Eur. Math. Soc. 25 (2023) 4583–4637, Proposition 3.2.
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

/-- The spatial average `a(t) = ⨍_Ω u(·, t)`. -/
@[expose] def savg (Ω : Set E) (u : E × ℝ → ℝ) (t : ℝ) : ℝ := ⨍ y in Ω, u (y, t)

theorem savg_eq (Ω : Set E) (u : E × ℝ → ℝ) (t : ℝ) :
    savg Ω u t = (∫ y in Ω, u (y, t)) / volume.real Ω := by
  rw [savg, setAverage_eq, smul_eq_mul, inv_mul_eq_div]

theorem continuousOn_savg {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u : E × ℝ → ℝ} (hu : ContinuousOn u (closure Ω ×ˢ Icc 0 1)) :
    ContinuousOn (savg Ω u) (Icc 0 1) := by
  have h := (continuousOn_spaceInt hΩo hΩb hu).div_const (volume.real Ω)
  exact h.congr fun t _ => savg_eq Ω u t

/-- `(x, t) ↦ u(x, t) − a(t)` is continuous on `Ω̄ × [0, 1]`. -/
theorem continuousOn_dev {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u : E × ℝ → ℝ} (hu : ContinuousOn u (closure Ω ×ˢ Icc 0 1)) :
    ContinuousOn (fun X : E × ℝ => u X - savg Ω u X.2) (closure Ω ×ˢ Icc 0 1) :=
  hu.sub ((continuousOn_savg hΩo hΩb hu).comp continuous_snd.continuousOn fun _ hX => hX.2)

/-- **Cauchy–Schwarz** for an arbitrary measure (discriminant of `t ↦ ∫ (t f − g)²`). -/
theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h : ∀ t : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (t * t) + (-2 * ∫ x, f x * g x ∂μ) * t +
      ∫ x, g x ^ 2 ∂μ := by
    intro t
    have h0 : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : ∀ x, (t * f x - g x) ^ 2 =
        ((t * t) * f x ^ 2 + (-2 * t) * (f x * g x)) + g x ^ 2 := fun x => by ring
    simp_rw [e] at h0
    have i1 : Integrable (fun x => (t * t) * f x ^ 2) μ := hf2.const_mul _
    have i2 : Integrable (fun x => (-2 * t) * (f x * g x)) μ := hfg.const_mul _
    have i3 : Integrable (fun x => (t * t) * f x ^ 2 + (-2 * t) * (f x * g x)) μ := i1.add i2
    rw [integral_add i3 hg2, integral_add i1 i2, integral_const_mul,
      integral_const_mul] at h0
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

variable {Ω : Set E} {O : Opens (E × ℝ)} {u : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

/-- A positive `PerData` function satisfies `LogAvgHyp`. -/
theorem logAvgHyp_of_pos' (h : PerData Ω O u Du uxx ut)
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) : LogAvgHyp Ω O u Du uxx ut := by
  have := h.isFiniteMeasure
  exact ⟨h.isOpen, h.bdd, h.hO, h.cont, hpos, h.contD, h.hasFDeriv, h.weak_xx, h.memLp_xx,
    h.weak_t, h.memLp_t.mono_exponent (by norm_num), h.per⟩

/-- **The mass ODE**: `m(t) = ∫_Ω u(·, t)` has the derivative `∫_Ω (c + ℓ) u(·, t)` on
`(0, 1)`. -/
theorem mass_hasDerivAt (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * u X = ℓ * u X) :
    ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => ∫ x in Ω, u (x, s))
      (∫ x in Ω, (c (x, t) + ℓ) * u (x, t)) t := by
  have h := logAvgHyp_of_pos' hu hpos
  have hw := h.hasWeakDeriv_mass hΩ hu.neumann_Ioc hcc heq
  set m : ℝ → ℝ := fun t => ∫ x in Ω, u (x, t) with hm
  set G : ℝ → ℝ := fun t => ∫ x in Ω, (c (x, t) + ℓ) * u (x, t) with hG
  have hmc : ContinuousOn m (Icc 0 1) := continuousOn_spaceInt hu.isOpen hu.bdd hu.cont
  have hGc : ContinuousOn G (Icc 0 1) :=
    continuousOn_spaceInt hu.isOpen hu.bdd ((hcc.add continuousOn_const).mul hu.cont)
  have hFTC : ∀ t ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..t, G s = m t - m 0 := fun t ht =>
    hw.integral_eq_sub (hGc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hmc
      (EventuallyEq.refl _ _) (left_mem_Icc.2 zero_le_one) ht
  intro t ht
  have h1 := (hGc.integral_hasDerivAt_of_mem_Ioo ht).const_add (m 0)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [hFTC s (Ioo_subset_Icc_self hs)]
  ring

/-- **The refined energy identity**: `d ∫∫ |∇u|² = ∫∫ (c + ℓ) u (u − a)`. -/
theorem energy_dev (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * u X = ℓ * u X) :
    d * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (Du X (EuclideanSpace.single i 1)) ^ 2 =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * u X * (u X - savg Ω u X.2) := by
  have h := logAvgHyp_of_pos' hu hpos
  have hEn := h.energy_eq hΩ hu.neumann_Ioc hcc heq
  have hΩo := hu.isOpen
  have hΩb := hu.bdd
  set V : ℝ := volume.real Ω with hV
  set m : ℝ → ℝ := fun t => ∫ x in Ω, u (x, t) with hm
  set G : ℝ → ℝ := fun t => ∫ x in Ω, (c (x, t) + ℓ) * u (x, t) with hG
  have hmc : ContinuousOn m (Icc 0 1) := continuousOn_spaceInt hΩo hΩb hu.cont
  have hgc : ContinuousOn (fun X : E × ℝ => (c X + ℓ) * u X) (closure Ω ×ˢ Icc 0 1) :=
    (hcc.add continuousOn_const).mul hu.cont
  have hGc : ContinuousOn G (Icc 0 1) := continuousOn_spaceInt hΩo hΩb hgc
  have hmd := mass_hasDerivAt hΩ hu hpos hcc heq
  have hper : m 1 = m 0 := setIntegral_congr_fun hΩo.measurableSet fun x hx => (hu.per x hx).symm
  -- `∫∫ (c + ℓ) u a = (1/V) ∫_0^1 m G = 0`
  have hac : ContinuousOn (fun X : E × ℝ => savg Ω u X.2) (closure Ω ×ˢ Icc 0 1) :=
    (continuousOn_savg hΩo hΩb hu.cont).comp continuous_snd.continuousOn fun _ hX => hX.2
  have hI1 : IntegrableOn (fun X => (c X + ℓ) * u X * savg Ω u X.2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (hgc.mul hac)
  have hI2 : IntegrableOn (fun X => (c X + ℓ) * u X ^ 2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb ((hcc.add continuousOn_const).mul (hu.cont.pow 2))
  have hzero : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * u X * savg Ω u X.2 = 0 := by
    rw [integral_cyl_interval hI1]
    have e : ∀ t, ∫ x in Ω, (c (x, t) + ℓ) * u (x, t) * savg Ω u (x, t).2 = m t / V * G t :=
      fun t => by
        simp only [savg_eq, integral_mul_const, hG, hm, hV]
        ring
    simp only [e]
    have hF : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => m s ^ 2 / (2 * V)) (m t / V * G t) t :=
      fun t ht => by
        have h2 := ((hmd t ht).pow 2).div_const (2 * V)
        convert h2 using 1
        have hV0 : V ≠ 0 := (ENNReal.toReal_pos (hΩo.measure_ne_zero volume hΩ.nonempty)
          hΩb.measure_lt_top.ne).ne'
        field_simp
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (f := fun s => m s ^ 2 / (2 * V)) ((hmc.pow 2).div_const _) hF
      (((hmc.div_const V).mul hGc).intervalIntegrable_of_Icc zero_le_one)]
    simp only [hper, sub_self]
  have e2 : (fun X : E × ℝ => (c X + ℓ) * u X * (u X - savg Ω u X.2)) =
      fun X => (c X + ℓ) * u X ^ 2 - (c X + ℓ) * u X * savg Ω u X.2 := by
    funext X; ring
  rw [hEn, e2, integral_sub hI2 hI1, hzero, sub_zero]

/-- **Poincaré on the time slices**: `∫∫ (u − a)² ≤ C_P ∫∫ |∇u|²`. -/
theorem integral_dev_sq_le (hu : PerData Ω O u Du uxx ut) {CP : ℝ}
    (hCP : ∀ (f : E → ℝ) (Df : E → E →L[ℝ] ℝ), ContinuousOn f (closure Ω) →
      ContinuousOn Df (closure Ω) → (∀ x ∈ Ω, HasFDerivAt f (Df x) x) →
      ∫ x in Ω, (f x - ⨍ y in Ω, f y) ^ 2 ≤
        CP * ∫ x in Ω, ∑ i, (Df x (EuclideanSpace.single i 1)) ^ 2) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (u X - savg Ω u X.2) ^ 2 ≤
      CP * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (Du X (EuclideanSpace.single i 1)) ^ 2 := by
  have hΩo := hu.isOpen
  have hΩb := hu.bdd
  have hdc := continuousOn_dev hΩo hΩb hu.cont
  have hSc : ContinuousOn (fun X => ∑ i, (Du X (EuclideanSpace.single i 1)) ^ 2)
      (closure Ω ×ˢ Icc 0 1) := continuousOn_finsetSum _ fun i _ => (hu.contDi i).pow 2
  rw [integral_cyl_interval (f := fun X => (u X - savg Ω u X.2) ^ 2)
      (integrableOn_cyl_of_continuousOn hΩb (hdc.pow 2)),
    integral_cyl_interval (integrableOn_cyl_of_continuousOn hΩb hSc),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuousOn_spaceInt hΩo hΩb (hdc.pow 2)).intervalIntegrable_of_Icc zero_le_one)
    (((continuousOn_spaceInt hΩo hΩb hSc).const_smul CP).intervalIntegrable_of_Icc
      zero_le_one) fun t ht => ?_
  have h1 := hCP (fun x => u (x, t)) (fun x => Du (x, t))
    (hu.cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, ht⟩)
    (hu.contD.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, ht⟩)
    fun x hx => hu.hasFDeriv (x, t) ⟨hx, ht⟩
  simpa only [savg] using h1

/-- **The energy bound**: `d² ∫∫ |∇u|² ≤ 4 M² C_P ∫∫ u²` for `|c|, |ℓ| ≤ M`. -/
theorem energy_bound (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * u X = ℓ * u X)
    {M : ℝ} (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) (hℓ : |ℓ| ≤ M) {CP : ℝ}
    (hCP0 : 0 ≤ CP)
    (hCP : ∀ (f : E → ℝ) (Df : E → E →L[ℝ] ℝ), ContinuousOn f (closure Ω) →
      ContinuousOn Df (closure Ω) → (∀ x ∈ Ω, HasFDerivAt f (Df x) x) →
      ∫ x in Ω, (f x - ⨍ y in Ω, f y) ^ 2 ≤
        CP * ∫ x in Ω, ∑ i, (Df x (EuclideanSpace.single i 1)) ^ 2) :
    d ^ 2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (Du X (EuclideanSpace.single i 1)) ^ 2 ≤
      4 * M ^ 2 * CP * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, u X ^ 2 := by
  have hΩo := hu.isOpen
  have hΩb := hu.bdd
  set D := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (Du X (EuclideanSpace.single i 1)) ^ 2 with hD
  set A := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, u X ^ 2 with hA
  set P := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (u X - savg Ω u X.2) ^ 2 with hP
  have hcyl : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioo
  have hD0 : 0 ≤ D := setIntegral_nonneg hcyl fun X _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hℓ
  have hPD : P ≤ CP * D := integral_dev_sq_le hu hCP
  have hdc := continuousOn_dev hΩo hΩb hu.cont
  have hfc : ContinuousOn (fun X => (c X + ℓ) * u X) (closure Ω ×ˢ Icc 0 1) :=
    (hcc.add continuousOn_const).mul hu.cont
  -- Cauchy–Schwarz
  have hCS := sq_integral_mul_le (μ := volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1))
    (f := fun X => (c X + ℓ) * u X) (g := fun X => u X - savg Ω u X.2)
    (integrableOn_cyl_of_continuousOn hΩb (hfc.pow 2))
    (integrableOn_cyl_of_continuousOn hΩb (hdc.pow 2))
    (integrableOn_cyl_of_continuousOn hΩb (hfc.mul hdc))
  have hE := energy_dev hΩ hu hpos hcc heq
  have hf2 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ((c X + ℓ) * u X) ^ 2 ≤ 4 * M ^ 2 * A := by
    rw [hA, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_cyl_of_continuousOn hΩb (hfc.pow 2))
      ((integrableOn_cyl_of_continuousOn hΩb (hu.cont.pow 2)).const_mul _) hcyl
      fun X hX => ?_
    have hX' : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    have h1 : |c X + ℓ| ≤ 2 * M := (abs_add_le _ _).trans (by linarith [hM X hX'])
    have h2 : (c X + ℓ) ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow]
    nlinarith [sq_nonneg (u X)]
  have hP0 : 0 ≤ P := setIntegral_nonneg hcyl fun X _ => sq_nonneg _
  have hA0 : 0 ≤ A := setIntegral_nonneg hcyl fun X _ => sq_nonneg _
  -- `(d D)² ≤ 4 M² A C_P D`
  have hkey : (d * D) ^ 2 ≤ 4 * M ^ 2 * A * (CP * D) := by
    have e : d * D = ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * u X * (u X - savg Ω u X.2) := hE
    rw [e]
    calc _ ≤ _ := hCS
      _ ≤ 4 * M ^ 2 * A * P := mul_le_mul hf2 le_rfl hP0 (by positivity)
      _ ≤ 4 * M ^ 2 * A * (CP * D) := mul_le_mul_of_nonneg_left hPD (by positivity)
  rcases hD0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; positivity
  · have : d ^ 2 * D * D ≤ 4 * M ^ 2 * CP * A * D := by nlinarith
    nlinarith

/-- `∫∫ (u − a)² ≤ 4 M² C_P² d⁻² ∫∫ u²`, i.e. `‖u − a‖ = O(1/d)`. -/
theorem dev_bound (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * u X = ℓ * u X)
    {M : ℝ} (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) (hℓ : |ℓ| ≤ M) {CP : ℝ}
    (hCP0 : 0 ≤ CP)
    (hCP : ∀ (f : E → ℝ) (Df : E → E →L[ℝ] ℝ), ContinuousOn f (closure Ω) →
      ContinuousOn Df (closure Ω) → (∀ x ∈ Ω, HasFDerivAt f (Df x) x) →
      ∫ x in Ω, (f x - ⨍ y in Ω, f y) ^ 2 ≤
        CP * ∫ x in Ω, ∑ i, (Df x (EuclideanSpace.single i 1)) ^ 2) :
    d ^ 2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (u X - savg Ω u X.2) ^ 2 ≤
      4 * M ^ 2 * CP ^ 2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, u X ^ 2 := by
  have h1 := energy_bound hΩ hu hpos hcc heq hM hℓ hCP0 hCP
  have h2 := integral_dev_sq_le hu hCP
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg d)
  calc _ ≤ d ^ 2 * (CP * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        ∑ i, (Du X (EuclideanSpace.single i 1)) ^ 2) := h3
    _ = CP * (d ^ 2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        ∑ i, (Du X (EuclideanSpace.single i 1)) ^ 2) := by ring
    _ ≤ CP * (4 * M ^ 2 * CP * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, u X ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hCP0
    _ = _ := by ring

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
