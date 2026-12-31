/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.PerData
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem221Mass
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.TimeSlice
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# The fundamental theorem of calculus on almost every time line (internal)

Lam–Lou, Remark 2.2.12 (p. 45). If `L_t` is the weak
time derivative of `L` on `O ⊇ Ω × (0, 1)`, with `L`, `L_t` integrable on `K × (0, 1)` for compact
`K ⊆ Ω` and `L` continuous on `Ω × [0, 1]`, then for every spatial test function `ζ` the function
`t ↦ ∫ ζ L(·, t)` has the weak derivative `t ↦ ∫ ζ L_t(·, t)` on `(0, 1)`
(`hasWeakLineDerivOn_testFun`, the argument of `Ch02Reg.ae_integral_timeDeriv_eq_zero`), hence
`L(x, τ) − L(x, 0) = ∫_0^τ L_t(x, ·)` for a.e. `x ∈ Ω`, for each `τ ∈ [0, 1]`
(`ae_sub_eq_integral_of_mem`). Rational `τ` and continuity give the identity for a.e. `x` and all
`τ ∈ [0, 1]` simultaneously (`PerData.ae_sub_eq_integral`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.hasWeakLineDerivOn_testFun`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.ae_sub_eq_integral_of_mem`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.PerData.ae_sub_eq_integral`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Large

open MeasureTheory Set Filter Topology TauCeti TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped Distributions ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- For a spatial test function `ζ`, `t ↦ ∫ ζ L(·, t)` has the weak derivative
`t ↦ ∫ ζ L_t(·, t)` on `(0, 1)`. -/
theorem hasWeakLineDerivOn_testFun {Ω : Opens E} {O : Opens (E × ℝ)}
    (hO : (Ω : Set E) ×ˢ Ioo (0 : ℝ) 1 ⊆ O) {L Lt : E × ℝ → ℝ}
    (h : HasWeakLineDerivOn volume O L Lt (0, 1))
    (hL : ∀ K : Set E, IsCompact K → K ⊆ Ω → IntegrableOn L (K ×ˢ Ioo 0 1))
    (hLt : ∀ K : Set E, IsCompact K → K ⊆ Ω → IntegrableOn Lt (K ×ˢ Ioo 0 1))
    (ζ : 𝓓(Ω, ℝ)) :
    HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩ (fun t => ∫ x, ζ x * L (x, t))
      (fun t => ∫ x, ζ x * Lt (x, t)) 1 := by
  have hIoo : ((Ω : Set E) ×ˢ (unitIoo : Set ℝ)) ⊆ O := hO
  have hΦ := integrableOn_testFun_mul ζ hL
  have hΨ := integrableOn_testFun_mul ζ hLt
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hΦ.locallyIntegrableOn,
    hΨ.locallyIntegrableOn, fun χ => ?_⟩
  have h1 := h.integral_lineDeriv_smul_eq_neg_integral_smul (tensorTest hIoo ζ χ)
  have hi1 := integrable_lineDeriv_smul_of_locallyIntegrableOn h.locallyIntegrableOn
    (tensorTest hIoo ζ χ) (0, 1)
  have hi2 := (tensorTest hIoo ζ χ).integrable_smul h.locallyIntegrableOn_deriv
  simp only [lineDeriv_tensorTest_snd, tensorTest_apply, smul_eq_mul] at h1 hi1 hi2
  rw [integral_tensor_mul (G := fun t => lineDeriv ℝ (χ : ℝ → ℝ) t 1) hi1,
    integral_tensor_mul hi2] at h1
  simpa only [smul_eq_mul] using h1

/-- For a spatial test function `ζ`, `t ↦ ∫ ζ L(·, t)` is continuous on `[0, 1]`. -/
theorem continuousOn_testFun {Ω : Opens E} {L : E × ℝ → ℝ}
    (hLc : ContinuousOn L ((Ω : Set E) ×ˢ Icc 0 1)) (ζ : 𝓓(Ω, ℝ)) :
    ContinuousOn (fun t => ∫ x, ζ x * L (x, t)) (Icc 0 1) := by
  obtain ⟨M, hM⟩ := (ζ.hasCompactSupport.isCompact.prod isCompact_Icc).exists_bound_of_continuousOn
    (hLc.mono (prod_mono ζ.tsupport_subset subset_rfl))
  refine continuousOn_of_dominated (bound := fun x => ‖ζ x‖ * max M 0) (fun t ht => ?_)
    (fun t ht => ae_of_all _ fun x => ?_) ?_ (ae_of_all _ fun x => ?_)
  · exact (continuous_testFun_mul ζ (hLc.comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy => ⟨hy, ht⟩)).aestronglyMeasurable
  · by_cases hx : x ∈ tsupport (ζ : E → ℝ)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hM (x, t) ⟨hx, ht⟩).trans (le_max_left _ _))
        (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · exact (ζ.continuous.integrable_of_hasCompactSupport ζ.hasCompactSupport).norm.mul_const _
  · by_cases hx : x ∈ (Ω : Set E)
    · exact continuousOn_const.mul (hLc.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht => ⟨hx, ht⟩)
    · have : ζ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (ζ.tsupport_subset h)
      simp only [this, zero_mul]
      exact continuousOn_const

/-- Fubini on `ℝᴺ × (0, τ)` against a spatial test function. -/
theorem integral_testFun_mul_Ioo {Ω : Opens E} (F : 𝓓(Ω, ℝ)) {V : E × ℝ → ℝ}
    (hV : ∀ K : Set E, IsCompact K → K ⊆ Ω → IntegrableOn V (K ×ˢ Ioo 0 1)) {τ : ℝ}
    (hτ : τ ≤ 1) :
    ∫ x, F x * ∫ t in Ioo (0 : ℝ) τ, V (x, t) = ∫ t in Ioo (0 : ℝ) τ, ∫ x, F x * V (x, t) := by
  have h := integrable_testFun_mul F hV
  have h' : Integrable (fun X : E × ℝ => F X.1 * V X)
      ((volume : Measure E).prod (volume.restrict (Ioo 0 τ))) :=
    h.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hτ) le_rfl))
  rw [← integral_integral_swap (f := fun x t => F x * V (x, t)) h']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [integral_const_mul]

/-- **FTC on a.e. time line, for a fixed `τ`**: `L(x, τ) − L(x, 0) = ∫_0^τ L_t(x, ·)` for a.e.
`x ∈ Ω`. -/
theorem ae_sub_eq_integral_of_mem {Ω : Opens E} {O : Opens (E × ℝ)}
    (hO : (Ω : Set E) ×ˢ Ioo (0 : ℝ) 1 ⊆ O) {L Lt : E × ℝ → ℝ}
    (h : HasWeakLineDerivOn volume O L Lt (0, 1))
    (hL : ∀ K : Set E, IsCompact K → K ⊆ Ω → IntegrableOn L (K ×ˢ Ioo 0 1))
    (hLt : ∀ K : Set E, IsCompact K → K ⊆ Ω → IntegrableOn Lt (K ×ˢ Ioo 0 1))
    (hLc : ContinuousOn L ((Ω : Set E) ×ˢ Icc 0 1)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x, x ∈ (Ω : Set E) → L (x, τ) - L (x, 0) - ∫ t in Ioo (0 : ℝ) τ, Lt (x, t) = 0 := by
  -- local integrability of the three terms on `Ω`
  have hloc : ∀ s ∈ Icc (0 : ℝ) 1, LocallyIntegrableOn (fun x => L (x, s)) (Ω : Set E) :=
    fun s hs => (hLc.comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy => ⟨hy, hs⟩).locallyIntegrableOn Ω.isOpen.measurableSet
  have hlocI : LocallyIntegrableOn (fun x => ∫ t in Ioo (0 : ℝ) τ, Lt (x, t)) (Ω : Set E) := by
    refine (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2 fun K hKΩ hK => ?_
    have h1 : Integrable Lt ((volume.restrict K).prod (volume.restrict (Ioo 0 τ))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hLt K hK hKΩ).mono_set (prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hτ.2))
    exact h1.integral_prod_left
  refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((hloc τ hτ).sub (hloc 0 (left_mem_Icc.2 zero_le_one))).sub hlocI) fun g hg hgc hgs => ?_
  let ζ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
  have hζg : ∀ x, ζ x = g x := fun _ => rfl
  have hweak := hasWeakLineDerivOn_testFun hO h hL hLt ζ
  have hΨ := integrableOn_testFun_mul ζ hLt
  have hftc := hweak.integral_eq_sub hΨ (continuousOn_testFun hLc ζ)
    (Filter.EventuallyEq.refl _ _) (left_mem_Icc.2 zero_le_one) hτ
  have hint : ∀ {f : E → ℝ}, LocallyIntegrableOn f (Ω : Set E) →
      Integrable (fun x => ζ x * f x) := fun hf => by
    simpa [smul_eq_mul] using ζ.integrable_smul (μ := volume) hf
  have e1 := integral_testFun_mul_Ioo ζ hLt hτ.2
  have i1 := hint (hloc τ hτ)
  have i2 := hint (hloc 0 (left_mem_Icc.2 zero_le_one))
  have i3 := hint hlocI
  simp only [smul_eq_mul, ← hζg, mul_sub]
  rw [integral_sub (f := fun x => ζ x * L (x, τ) - ζ x * L (x, 0)) (i1.sub i2) i3,
    integral_sub i1 i2, e1, ← hftc, intervalIntegral.integral_of_le hτ.1,
    integral_Ioc_eq_integral_Ioo, sub_self]

namespace PerData

variable {Ω : Set E} {O : Opens (E × ℝ)} {u : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

/-- **FTC on a.e. time line**: for a.e. `x ∈ Ω`, `u(x, ·) − u(x, 0) = ∫_0^· u_t(x, ·)` on
`[0, 1]`, and `u_t(x, ·)` is integrable on `(0, 1)`. -/
theorem ae_sub_eq_integral (hu : PerData Ω O u Du uxx ut) :
    ∀ᵐ x ∂(volume.restrict Ω), IntegrableOn (fun s => ut (x, s)) (Ioo 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, u (x, t) - u (x, 0) = ∫ s in (0 : ℝ)..t, ut (x, s) := by
  have hΩo := hu.isOpen
  let Ωo : Opens E := ⟨Ω, hΩo⟩
  have hO : (Ωo : Set E) ×ˢ Ioo (0 : ℝ) 1 ⊆ O := hu.hO.ge
  have := hu.isFiniteMeasure
  have hutI : IntegrableOn ut (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    memLp_one_iff_integrable.1 (hu.memLp_t.mono_exponent (by norm_num))
  have hL : ∀ K : Set E, IsCompact K → K ⊆ Ωo → IntegrableOn u (K ×ˢ Ioo 0 1) :=
    fun _ _ hKΩ => (integrableOn_cyl_of_continuousOn hu.bdd hu.cont).mono_set
      (prod_mono hKΩ subset_rfl)
  have hLt : ∀ K : Set E, IsCompact K → K ⊆ Ωo → IntegrableOn ut (K ×ˢ Ioo 0 1) :=
    fun _ _ hKΩ => hutI.mono_set (prod_mono hKΩ subset_rfl)
  have hLc : ContinuousOn u ((Ωo : Set E) ×ˢ Icc 0 1) :=
    hu.cont.mono (prod_mono subset_closure subset_rfl)
  -- rational times
  have hQ : ∀ᵐ x ∂(volume.restrict Ω), ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) 1 →
      u (x, q) - u (x, 0) - ∫ t in Ioo (0 : ℝ) q, ut (x, t) = 0 := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (q : ℝ) ∈ Icc (0 : ℝ) 1
    · have h1 := ae_sub_eq_integral_of_mem hO hu.weak_t hL hLt hLc hq
      rw [ae_restrict_iff' hΩo.measurableSet]
      filter_upwards [h1] with x hx hxΩ _ using hx hxΩ
    · exact ae_of_all _ fun x h => absurd h hq
  have hint : ∀ᵐ x ∂(volume.restrict Ω), IntegrableOn (fun s => ut (x, s)) (Ioo 0 1) := by
    have e : volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1) =
        (volume.restrict Ω).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have h1 : Integrable ut ((volume.restrict Ω).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      rw [← e]; exact hutI
    exact h1.prod_right_ae
  filter_upwards [hQ, hint, ae_restrict_mem hΩo.measurableSet] with x hxQ hxI hxΩ
  refine ⟨hxI, ?_⟩
  -- continuity in `t` and density of the rationals
  have hxIcc : IntegrableOn (fun s => ut (x, s)) (Icc 0 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioo (f := fun s => ut (x, s))).2 hxI
  have hcu : ContinuousOn (fun t => u (x, t)) (Icc 0 1) :=
    hLc.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hxΩ, ht⟩
  have hcI : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, ut (x, s)) (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := 1) (μ := volume)
      (f := fun s => ut (x, s)) (by rwa [uIcc_of_le zero_le_one])
    simpa [uIcc_of_le zero_le_one] using this
  have hEq : EqOn (fun t => u (x, t) - u (x, 0)) (fun t => ∫ s in (0 : ℝ)..t, ut (x, s))
      (Ioo 0 1 ∩ range ((↑) : ℚ → ℝ)) := by
    rintro _ ⟨ht, q, rfl⟩
    have h1 := hxQ q (Ioo_subset_Icc_self ht)
    simp only
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
    linarith
  have hsub : Icc (0 : ℝ) 1 ⊆ closure (Ioo 0 1 ∩ range ((↑) : ℚ → ℝ)) := by
    have h1 := Rat.isDenseEmbedding_coe_real.dense.open_subset_closure_inter
      (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    exact (closure_mono h1).trans (by rw [closure_closure])
  exact hEq.of_subset_closure (hcu.sub continuousOn_const) hcI
    (inter_subset_left.trans Ioo_subset_Icc_self) hsub

end PerData

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
