/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Time averages of space-time weak derivatives (internal)

Let `Ω ⊆ ℝᴺ` be open and `O ⊇ Ω × (0, 1)` open in space-time. Tensor products `ζ(x) χ(t)` of test
functions are test functions on `O` (`tensorTest`). With them and Fubini's theorem:

* `hasWeakLineDerivOn_timeAvg`: if `W` is the weak derivative of `V` in the spatial direction
  `(v, 0)` on `O`, and `V`, `W` are integrable on `K × (0, 1)` for compact `K ⊆ Ω`, then
  `x ↦ ∫_0^1 W(x, t) dt` is the weak derivative of `x ↦ ∫_0^1 V(x, t) dt` in the direction `v`
  on `Ω`;
* `ae_integral_timeDeriv_eq_zero`: if `Lt` is the weak time derivative of `L` on `O`, `L` is
  continuous on `Ω × [0, 1]` and `L(x, 0) = L(x, 1)`, then `∫_0^1 Lt(x, t) dt = 0` for a.e.
  `x ∈ Ω` (for a fixed spatial test function, `t ↦ ∫ ζ L(·, t)` has the weak derivative
  `t ↦ ∫ ζ Lt(·, t)` on `(0, 1)`, and the fundamental theorem of calculus applies).

These replace the slicing of `W^{2,1}_q` functions in time for the time average
`∫_0^1 log φ₁ dt` of Lam–Lou, proof of Lemma 2.2.5 (p. 39).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti TopologicalSpace
open scoped Distributions

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The open time interval `(0, 1)`. -/
abbrev unitIoo : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩

/-- **Tensor products of test functions** `ζ(x) χ(t)`. -/
@[expose] def tensorTest {Ω : Opens E} {I : Opens ℝ} {O : Opens (E × ℝ)}
    (hO : (Ω : Set E) ×ˢ (I : Set ℝ) ⊆ O) (ζ : 𝓓(Ω, ℝ)) (χ : 𝓓(I, ℝ)) : 𝓓(O, ℝ) where
  toFun X := ζ X.1 * χ X.2
  contDiff' := (ζ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)
  hasCompactSupport' := by
    refine HasCompactSupport.intro (ζ.hasCompactSupport.isCompact.prod
      χ.hasCompactSupport.isCompact) fun X hX => ?_
    rcases not_and_or.1 (by simpa [mem_prod] using hX) with h | h
    · simp [image_eq_zero_of_notMem_tsupport h]
    · simp [image_eq_zero_of_notMem_tsupport h]
  tsupport_subset' := by
    refine (closure_minimal (fun X hX => ?_) ((isClosed_tsupport (ζ : E → ℝ)).prod
      (isClosed_tsupport (χ : ℝ → ℝ)))).trans ?_
    · have h0 : ζ X.1 * χ X.2 ≠ 0 := hX
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul h0),
        subset_tsupport _ (right_ne_zero_of_mul h0)⟩
    · exact (prod_mono ζ.tsupport_subset χ.tsupport_subset).trans hO

theorem tensorTest_apply {Ω : Opens E} {I : Opens ℝ} {O : Opens (E × ℝ)}
    (hO : (Ω : Set E) ×ˢ (I : Set ℝ) ⊆ O) (ζ : 𝓓(Ω, ℝ)) (χ : 𝓓(I, ℝ)) (X : E × ℝ) :
    tensorTest hO ζ χ X = ζ X.1 * χ X.2 := rfl

/-- Spatial line derivatives of a tensor test function. -/
theorem lineDeriv_tensorTest_fst {Ω : Opens E} {I : Opens ℝ} {O : Opens (E × ℝ)}
    (hO : (Ω : Set E) ×ˢ (I : Set ℝ) ⊆ O) (ζ : 𝓓(Ω, ℝ)) (χ : 𝓓(I, ℝ)) (X : E × ℝ) (v : E) :
    lineDeriv ℝ (tensorTest hO ζ χ : E × ℝ → ℝ) X (v, 0) =
      lineDeriv ℝ (ζ : E → ℝ) X.1 v * χ X.2 := by
  have hζ : HasLineDerivAt ℝ (ζ : E → ℝ) (lineDeriv ℝ (ζ : E → ℝ) X.1 v) X.1 v :=
    ((ζ.contDiff.differentiable (by simp)) X.1).lineDifferentiableAt.hasLineDerivAt
  have h : HasLineDerivAt ℝ (tensorTest hO ζ χ : E × ℝ → ℝ)
      (lineDeriv ℝ (ζ : E → ℝ) X.1 v * χ X.2) X (v, 0) := by
    unfold HasLineDerivAt at hζ ⊢
    convert hζ.mul_const (χ X.2) using 1
    funext s
    simp [tensorTest_apply]
  exact h.lineDeriv

/-- Time derivatives of a tensor test function. -/
theorem lineDeriv_tensorTest_snd {Ω : Opens E} {I : Opens ℝ} {O : Opens (E × ℝ)}
    (hO : (Ω : Set E) ×ˢ (I : Set ℝ) ⊆ O) (ζ : 𝓓(Ω, ℝ)) (χ : 𝓓(I, ℝ)) (X : E × ℝ) :
    lineDeriv ℝ (tensorTest hO ζ χ : E × ℝ → ℝ) X (0, 1) =
      ζ X.1 * lineDeriv ℝ (χ : ℝ → ℝ) X.2 1 := by
  have hχ : HasLineDerivAt ℝ (χ : ℝ → ℝ) (lineDeriv ℝ (χ : ℝ → ℝ) X.2 1) X.2 1 :=
    ((χ.contDiff.differentiable (by simp)) X.2).lineDifferentiableAt.hasLineDerivAt
  have h : HasLineDerivAt ℝ (tensorTest hO ζ χ : E × ℝ → ℝ)
      (ζ X.1 * lineDeriv ℝ (χ : ℝ → ℝ) X.2 1) X (0, 1) := by
    unfold HasLineDerivAt at hχ ⊢
    convert hχ.const_mul (ζ X.1) using 1
    funext s
    simp [tensorTest_apply]
  exact h.lineDeriv

/-- Restricting the time variable to `I` in the product measure. -/
theorem integrable_prod_restrict_iff {I : Set ℝ} {f : E × ℝ → ℝ} :
    Integrable f ((volume : Measure E).prod (volume.restrict I)) ↔
      IntegrableOn f (univ ×ˢ I) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- A test function in `x` times a function integrable on `K × (0, 1)` for every compact
`K ⊆ Ω` is integrable on `ℝᴺ × (0, 1)`. -/
theorem integrable_testFun_mul {Ω : Opens E} (F : 𝓓(Ω, ℝ)) {V : E × ℝ → ℝ}
    (hV : ∀ K : Set E, IsCompact K → K ⊆ Ω → IntegrableOn V (K ×ˢ Ioo 0 1)) :
    Integrable (fun X => F X.1 * V X) ((volume : Measure E).prod (volume.restrict (Ioo 0 1))) := by
  rw [integrable_prod_restrict_iff]
  set K := tsupport (F : E → ℝ)
  have hK : IsCompact K := F.hasCompactSupport.isCompact
  obtain ⟨C, hC⟩ := F.continuous.bounded_above_of_compact_support F.hasCompactSupport
  have h1 : IntegrableOn (fun X => F X.1 * V X) (K ×ˢ Ioo 0 1) :=
    Integrable.bdd_mul (c := C) (hV K hK F.tsupport_subset)
      (F.continuous.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun X => hC X.1)
  have h2 : IntegrableOn (fun X => F X.1 * V X) (Kᶜ ×ˢ Ioo 0 1) :=
    integrableOn_zero.congr_fun (fun X hX => by
      simp [image_eq_zero_of_notMem_tsupport hX.1])
      ((isClosed_tsupport _).measurableSet.compl.prod measurableSet_Ioo)
  refine (h1.union h2).mono_set fun X hX => ?_
  by_cases hX1 : X.1 ∈ K
  · exact Or.inl ⟨hX1, hX.2⟩
  · exact Or.inr ⟨hX1, hX.2⟩

/-- Fubini for the time average against a spatial test function. -/
theorem integral_testFun_mul_timeAvg {Ω : Opens E} (F : 𝓓(Ω, ℝ)) {V : E × ℝ → ℝ}
    (hV : ∀ K : Set E, IsCompact K → K ⊆ Ω → IntegrableOn V (K ×ˢ Ioo 0 1)) :
    ∫ x, F x * ∫ t in (0 : ℝ)..1, V (x, t) =
      ∫ t in Ioo (0 : ℝ) 1, ∫ x, F x * V (x, t) := by
  have h := integrable_testFun_mul F hV
  rw [← integral_integral_swap (f := fun x t => F x * V (x, t)) h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_const_mul]

/-- The spatial integral against a test function is integrable in time on `(0, 1)`. -/
theorem integrableOn_testFun_mul {Ω : Opens E} (F : 𝓓(Ω, ℝ)) {V : E × ℝ → ℝ}
    (hV : ∀ K : Set E, IsCompact K → K ⊆ Ω → IntegrableOn V (K ×ˢ Ioo 0 1)) :
    IntegrableOn (fun t => ∫ x, F x * V (x, t)) (Ioo 0 1) :=
  (integrable_testFun_mul F hV).integral_prod_right

/-- Fubini for a tensor product. -/
theorem integral_tensor_mul {F : E → ℝ} {G : ℝ → ℝ} {V : E × ℝ → ℝ}
    (h : Integrable (fun X => F X.1 * G X.2 * V X)) :
    ∫ X, F X.1 * G X.2 * V X = ∫ t, G t * ∫ x, F x * V (x, t) := by
  rw [Measure.volume_eq_prod] at h ⊢
  rw [integral_prod_symm _ h]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

/-- Two time functions with the same integrals against all test functions on `(0, 1)` have the
same integral over `(0, 1)`. -/
theorem setIntegral_Ioo_eq_of_forall {Φ Ψ : ℝ → ℝ} (hΦ : IntegrableOn Φ (Ioo 0 1))
    (hΨ : IntegrableOn Ψ (Ioo 0 1))
    (h : ∀ χ : 𝓓(unitIoo, ℝ), ∫ t, χ t * Φ t = ∫ t, χ t * Ψ t) :
    ∫ t in Ioo (0 : ℝ) 1, Φ t = ∫ t in Ioo (0 : ℝ) 1, Ψ t := by
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (f := fun t => Φ t - Ψ t) (μ := volume)
    ((hΦ.sub hΨ).locallyIntegrableOn) fun g hg hgc hgs => by
      let χ : 𝓓(unitIoo, ℝ) := ⟨g, hg, hgc, hgs⟩
      have hχΦ : Integrable fun t => χ t * Φ t := by
        simpa [smul_eq_mul] using χ.integrable_smul (μ := volume) hΦ.locallyIntegrableOn
      have hχΨ : Integrable fun t => χ t * Ψ t := by
        simpa [smul_eq_mul] using χ.integrable_smul (μ := volume) hΨ.locallyIntegrableOn
      have := h χ
      simp only [smul_eq_mul, mul_sub]
      change ∫ t, χ t * Φ t - χ t * Ψ t = 0
      rw [integral_sub hχΦ hχΨ]
      exact sub_eq_zero.2 this
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [hae] with t ht htI
  exact sub_eq_zero.1 (ht htI)

/-- Time averages of functions integrable on `K × (0, 1)` for compact `K ⊆ Ω` are locally
integrable on `Ω`. -/
theorem locallyIntegrableOn_timeAvg {Ω : Opens E} {U : E × ℝ → ℝ}
    (hU : ∀ K : Set E, IsCompact K → K ⊆ Ω → IntegrableOn U (K ×ˢ Ioo 0 1)) :
    LocallyIntegrableOn (fun x => ∫ t in (0 : ℝ)..1, U (x, t)) Ω := by
  refine (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2 fun K hKΩ hK => ?_
  have h1 : Integrable U ((volume.restrict K).prod (volume.restrict (Ioo 0 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hU K hK hKΩ
  refine h1.integral_prod_left.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- **Time averages of spatial weak derivatives.** -/
theorem hasWeakLineDerivOn_timeAvg {Ω : Opens E} {O : Opens (E × ℝ)}
    (hO : (Ω : Set E) ×ˢ Ioo (0 : ℝ) 1 ⊆ O) {V W : E × ℝ → ℝ} {v : E}
    (h : HasWeakLineDerivOn volume O V W (v, 0))
    (hV : ∀ K : Set E, IsCompact K → K ⊆ Ω → IntegrableOn V (K ×ˢ Ioo 0 1))
    (hW : ∀ K : Set E, IsCompact K → K ⊆ Ω → IntegrableOn W (K ×ˢ Ioo 0 1)) :
    HasWeakLineDerivOn volume Ω (fun x => ∫ t in (0 : ℝ)..1, V (x, t))
      (fun x => ∫ t in (0 : ℝ)..1, W (x, t)) v := by
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, locallyIntegrableOn_timeAvg hV,
    locallyIntegrableOn_timeAvg hW, fun ζ => ?_⟩
  set F : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ v ζ
  have hF : ∀ x, F x = lineDeriv ℝ (ζ : E → ℝ) x v := fun x => by
    simp [F]
  have hIoo : ((Ω : Set E) ×ˢ (unitIoo : Set ℝ)) ⊆ O := hO
  have key : ∀ χ : 𝓓(unitIoo, ℝ), ∫ t, χ t * ∫ x, F x * V (x, t) =
      ∫ t, χ t * (-∫ x, ζ x * W (x, t)) := by
    intro χ
    have h1 := h.integral_lineDeriv_smul_eq_neg_integral_smul (tensorTest hIoo ζ χ)
    have hi1 := integrable_lineDeriv_smul_of_locallyIntegrableOn h.locallyIntegrableOn
      (tensorTest hIoo ζ χ) (v, 0)
    have hi2 := (tensorTest hIoo ζ χ).integrable_smul h.locallyIntegrableOn_deriv
    simp only [lineDeriv_tensorTest_fst, tensorTest_apply, smul_eq_mul, ← hF] at h1 hi1 hi2
    rw [integral_tensor_mul hi1, integral_tensor_mul hi2] at h1
    rw [h1, ← integral_neg]
    congr 1
    funext t
    ring
  have hΦ := integrableOn_testFun_mul F hV
  have hΨ := (integrableOn_testFun_mul ζ hW).neg
  have := setIntegral_Ioo_eq_of_forall hΦ hΨ key
  simp only [smul_eq_mul, ← hF]
  rw [integral_testFun_mul_timeAvg F hV, this, integral_testFun_mul_timeAvg ζ hW,
    ← integral_neg]
  rfl

/-- A test function times a function continuous on `Ω` is continuous. -/
theorem continuous_testFun_mul {Ω : Opens E} (ζ : 𝓓(Ω, ℝ)) {f : E → ℝ}
    (hf : ContinuousOn f Ω) : Continuous fun x => ζ x * f x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ (Ω : Set E)
  · exact ζ.continuous.continuousAt.mul (hf.continuousAt (Ω.isOpen.mem_nhds hx))
  · have hx' : x ∉ tsupport (ζ : E → ℝ) := fun h => hx (ζ.tsupport_subset h)
    have h0 : (fun y => ζ y * f y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport (ζ : E → ℝ)).isOpen_compl.mem_nhds hx'] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact (continuousAt_congr h0).2 continuousAt_const

/-- **Periodic time averages of weak time derivatives vanish.** -/
theorem ae_integral_timeDeriv_eq_zero {Ω : Opens E} {O : Opens (E × ℝ)}
    (hO : (Ω : Set E) ×ˢ Ioo (0 : ℝ) 1 ⊆ O) {L Lt : E × ℝ → ℝ}
    (h : HasWeakLineDerivOn volume O L Lt (0, 1))
    (hL : ∀ K : Set E, IsCompact K → K ⊆ Ω → IntegrableOn L (K ×ˢ Ioo 0 1))
    (hLt : ∀ K : Set E, IsCompact K → K ⊆ Ω → IntegrableOn Lt (K ×ˢ Ioo 0 1))
    (hLc : ContinuousOn L ((Ω : Set E) ×ˢ Icc 0 1))
    (hper : ∀ x ∈ (Ω : Set E), L (x, 0) = L (x, 1)) :
    ∀ᵐ x, x ∈ (Ω : Set E) → ∫ t in (0 : ℝ)..1, Lt (x, t) = 0 := by
  refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (locallyIntegrableOn_timeAvg hLt)
    fun g hg hgc hgs => ?_
  let ζ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
  have hζg : ∀ x, ζ x = g x := fun _ => rfl
  have hIoo : ((Ω : Set E) ×ˢ (unitIoo : Set ℝ)) ⊆ O := hO
  set Φ : ℝ → ℝ := fun t => ∫ x, ζ x * L (x, t)
  set Ψ : ℝ → ℝ := fun t => ∫ x, ζ x * Lt (x, t)
  have hΦ : IntegrableOn Φ (Ioo 0 1) := integrableOn_testFun_mul ζ hL
  have hΨ : IntegrableOn Ψ (Ioo 0 1) := integrableOn_testFun_mul ζ hLt
  have hweak : HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩ Φ Ψ 1 := by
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
  -- continuity of `Φ` on `[0, 1]`
  obtain ⟨M, hM⟩ := (ζ.hasCompactSupport.isCompact.prod isCompact_Icc).exists_bound_of_continuousOn
    (hLc.mono (prod_mono ζ.tsupport_subset subset_rfl))
  have hΦc : ContinuousOn Φ (Icc 0 1) := by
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
  have hftc := hweak.integral_eq_sub hΨ hΦc (Filter.EventuallyEq.refl _ _)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hper' : Φ 1 = Φ 0 := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ (Ω : Set E)
    · simp [hper x hx]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (ζ.tsupport_subset h)]
  have e1 := integral_testFun_mul_timeAvg ζ hLt
  simp only [smul_eq_mul, ← hζg]
  rw [e1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  change ∫ t in (0 : ℝ)..1, Ψ t = 0
  rw [hftc, hper', sub_self]

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
