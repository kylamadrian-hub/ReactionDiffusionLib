/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.W21Norm
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.TestFunction

/-!
# Time-constant extension of a `W^{2,p}` function

For `u ∈ W^{2,p}(Ω)` (`HasW2pWeakDerivs`, Gilbarg–Trudinger §7.5), the function
`U(x, t) = u(x)` on the cylinder `Q = Ω × (0, 1]` lies in `W^{2,1}_p(Q)` (`IsW21pSobolev`, Chen,
Definition 1.1) with spatial derivatives `Dᵢu`, `Dᵢⱼu` and time derivative `0`, and its
`W^{2,1}_p(Q)`-norm equals the `W^{2,p}(Ω)`-norm of `u` (the interval has length one). This is the
first step of the continuous-representative argument in the proof of Lam–Lou, Theorem 1.3.6
("by Sobolev imbedding", p. 15): the sealed parabolic embedding is applied to `U`.

## Main statements

* `hasWeakLineDerivOn_prod_space`, `hasWeakLineDerivOn_prod_time`
* `isW21pSobolev_timeConst`, `w21Norm_timeConst`
-/

public section

open MeasureTheory Set TopologicalSpace Distributions TauCeti
open scoped ENNReal NNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The slice `x ↦ φ(x, t)` of a test function on `Ω × (0, 1)` is a test function on `Ω`. -/
@[expose] noncomputable def sliceTest {Ω : Set E} (hΩ : IsOpen Ω)
    (φ : 𝓓(⟨Ω ×ˢ Ioo (0 : ℝ) 1, hΩ.prod isOpen_Ioo⟩, ℝ)) (t : ℝ) :
    𝓓(⟨Ω, hΩ⟩, ℝ) where
  toFun x := φ (x, t)
  contDiff' := φ.contDiff.comp (contDiff_id.prodMk contDiff_const)
  hasCompactSupport' := by
    refine HasCompactSupport.intro (φ.hasCompactSupport.isCompact.image continuous_fst)
      fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, t), h, rfl⟩
  tsupport_subset' := by
    have hcl : IsClosed {x : E | (x, t) ∈ tsupport φ} :=
      (isClosed_tsupport _).preimage (continuous_id.prodMk continuous_const)
    have hsub : tsupport (fun x => φ (x, t)) ⊆ {x : E | (x, t) ∈ tsupport φ} :=
      closure_minimal (fun x hx => subset_tsupport (φ : E × ℝ → ℝ) hx) hcl
    exact hsub.trans fun x hx => (φ.tsupport_subset hx).1

theorem sliceTest_apply {Ω : Set E} (hΩ : IsOpen Ω)
    (φ : 𝓓(⟨Ω ×ˢ Ioo (0 : ℝ) 1, hΩ.prod isOpen_Ioo⟩, ℝ)) (t : ℝ) (x : E) :
    sliceTest hΩ φ t x = φ (x, t) := rfl

/-- The volume of the unit interval `(0, 1]` restricted is a probability measure. -/
instance isProbabilityMeasure_restrict_Ioc :
    IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp⟩

instance isProbabilityMeasure_restrict_Ioo :
    IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by simp⟩

theorem volume_restrict_prod_eq {Ω : Set E} {I : Set ℝ} :
    (volume : Measure (E × ℝ)).restrict (Ω ×ˢ I) =
      (volume.restrict Ω).prod (volume.restrict I) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- The projection `Prod.fst` is measure preserving from `Ω × I` onto `Ω` when `|I| = 1`. -/
theorem measurePreserving_fst_restrict {Ω : Set E} {I : Set ℝ}
    [IsProbabilityMeasure (volume.restrict I)] :
    MeasurePreserving Prod.fst ((volume : Measure (E × ℝ)).restrict (Ω ×ˢ I))
      (volume.restrict Ω) := by
  rw [volume_restrict_prod_eq]
  exact measurePreserving_fst

theorem integrableOn_comp_fst {Ω : Set E} {I : Set ℝ} [IsProbabilityMeasure (volume.restrict I)]
    {f : E → ℝ} (hf : IntegrableOn f Ω) :
    IntegrableOn (fun X : E × ℝ => f X.1) (Ω ×ˢ I) :=
  (measurePreserving_fst_restrict (Ω := Ω) (I := I)).integrable_comp_of_integrable hf

theorem lineDeriv_prod_space {Ω : Set E} (hΩ : IsOpen Ω)
    (φ : 𝓓(⟨Ω ×ˢ Ioo (0 : ℝ) 1, hΩ.prod isOpen_Ioo⟩, ℝ)) (e x : E) (t : ℝ) :
    lineDeriv ℝ (φ : E × ℝ → ℝ) (x, t) (e, 0) = lineDeriv ℝ (sliceTest hΩ φ t : E → ℝ) x e := by
  simp only [lineDeriv, sliceTest_apply, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]

/-- A real weak line derivative on `Ω` gives the weak line derivative of the time-constant
extension on `Ω × (0, 1)`, in the direction `(e, 0)`. -/
theorem hasWeakLineDerivOn_prod_space {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℝ} {e : E}
    (h : HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ f g e) (hf : IntegrableOn f Ω)
    (hg : IntegrableOn g Ω) :
    HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo (0 : ℝ) 1, hΩ.prod isOpen_Ioo⟩
      (fun X : E × ℝ => (f X.1 : ℂ)) (fun X => (g X.1 : ℂ)) (e, 0) := by
  have hfl : LocallyIntegrableOn (fun X : E × ℝ => f X.1) (Ω ×ˢ Ioo (0 : ℝ) 1) volume :=
    (integrableOn_comp_fst hf).locallyIntegrableOn
  have hgl : LocallyIntegrableOn (fun X : E × ℝ => g X.1) (Ω ×ˢ Ioo (0 : ℝ) 1) volume :=
    (integrableOn_comp_fst hg).locallyIntegrableOn
  obtain ⟨-, -, -, hweak⟩ := hasWeakLineDerivOn_iff_testFunction.1 h
  have hfc : IntegrableOn (fun X : E × ℝ => (f X.1 : ℂ)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    Integrable.ofReal (integrableOn_comp_fst hf)
  have hgc : IntegrableOn (fun X : E × ℝ => (g X.1 : ℂ)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    Integrable.ofReal (integrableOn_comp_fst hg)
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hfc.locallyIntegrableOn,
    hgc.locallyIntegrableOn, fun φ => ?_⟩
  simp only [Complex.real_smul, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_neg]
  congr 1
  set ψ : 𝓓(⟨Ω ×ˢ Ioo (0 : ℝ) 1, hΩ.prod isOpen_Ioo⟩, ℝ) :=
    TestFunction.lineDerivCLM ℝ (e, 0) φ with hψ
  have hψx : ∀ X, ψ X = lineDeriv ℝ (φ : E × ℝ → ℝ) X (e, 0) := fun X =>
    TestFunction.lineDerivCLM_apply_of_le (by simp)
  have hi1 : Integrable (fun X : E × ℝ => lineDeriv ℝ (φ : E × ℝ → ℝ) X (e, 0) * f X.1) :=
    (ψ.integrable_smul hfl).congr (Filter.Eventually.of_forall fun X => by
      simp [hψx, smul_eq_mul])
  have hi2 : Integrable (fun X : E × ℝ => φ X * g X.1) :=
    (φ.integrable_smul hgl).congr (Filter.Eventually.of_forall fun X => by simp [smul_eq_mul])
  rw [Measure.volume_eq_prod] at hi1 hi2 ⊢
  rw [integral_prod_symm _ hi1, integral_prod_symm _ hi2, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have := hweak (sliceTest hΩ φ t)
  simp only [smul_eq_mul] at this
  calc ∫ x, lineDeriv ℝ (φ : E × ℝ → ℝ) (x, t) (e, 0) * f x
      = ∫ x, lineDeriv ℝ (sliceTest hΩ φ t : E → ℝ) x e * f x :=
        integral_congr_ae (Filter.Eventually.of_forall fun x =>
          congrArg (· * f x) (lineDeriv_prod_space hΩ φ e x t))
    _ = -∫ x, φ (x, t) * g x := this

/-- The time-constant extension has weak time derivative `0` on `Ω × (0, 1)`. -/
theorem hasWeakLineDerivOn_prod_time {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : IntegrableOn f Ω) :
    HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo (0 : ℝ) 1, hΩ.prod isOpen_Ioo⟩
      (fun X : E × ℝ => (f X.1 : ℂ)) 0 (0, 1) := by
  have hfl : LocallyIntegrableOn (fun X : E × ℝ => f X.1) (Ω ×ˢ Ioo (0 : ℝ) 1) volume :=
    (integrableOn_comp_fst hf).locallyIntegrableOn
  have hfc : IntegrableOn (fun X : E × ℝ => (f X.1 : ℂ)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    Integrable.ofReal (integrableOn_comp_fst hf)
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hfc.locallyIntegrableOn,
    locallyIntegrableOn_zero, fun φ => ?_⟩
  simp only [Complex.real_smul, ← Complex.ofReal_mul, Pi.zero_apply, smul_zero, integral_zero,
    neg_zero]
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero]
  set ψ : 𝓓(⟨Ω ×ˢ Ioo (0 : ℝ) 1, hΩ.prod isOpen_Ioo⟩, ℝ) :=
    TestFunction.lineDerivCLM ℝ (0, 1) φ with hψ
  have hψx : ∀ X, ψ X = lineDeriv ℝ (φ : E × ℝ → ℝ) X (0, 1) := fun X =>
    TestFunction.lineDerivCLM_apply_of_le (by simp)
  have hi1 : Integrable (fun X : E × ℝ => lineDeriv ℝ (φ : E × ℝ → ℝ) X (0, 1) * f X.1) :=
    (ψ.integrable_smul hfl).congr (Filter.Eventually.of_forall fun X => by
      simp [hψx, smul_eq_mul])
  rw [Measure.volume_eq_prod] at hi1 ⊢
  rw [integral_prod _ hi1]
  have hin : ∀ x : E, ∫ y, lineDeriv ℝ (φ : E × ℝ → ℝ) (x, y) (0, 1) * f (x, y).1 = 0 := by
    intro x
    change ∫ y, lineDeriv ℝ (φ : E × ℝ → ℝ) (x, y) (0, 1) * f x = 0
    rw [integral_mul_const]
    have hc : ContDiff ℝ 1 (fun s : ℝ => φ (x, s)) :=
      (φ.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
    have hcs : HasCompactSupport (fun s : ℝ => φ (x, s)) :=
      HasCompactSupport.intro (φ.hasCompactSupport.isCompact.image continuous_snd)
        fun s hs => image_eq_zero_of_notMem_tsupport fun h => hs ⟨(x, s), h, rfl⟩
    have hl : ∀ s : ℝ, lineDeriv ℝ (φ : E × ℝ → ℝ) (x, s) (0, 1) =
        fderiv ℝ (fun s : ℝ => φ (x, s)) s 1 := fun s => by
      rw [← ((hc.differentiable (by norm_num)) s).lineDeriv_eq_fderiv]
      simp only [lineDeriv, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, smul_eq_mul,
        mul_one]
    simp only [hl, TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hc hcs, zero_mul]
  simp only [hin, integral_zero]

theorem interior_prod_Ioc {Ω : Set E} (hΩ : IsOpen Ω) :
    interior (Ω ×ˢ Ioc (0 : ℝ) 1) = Ω ×ˢ Ioo 0 1 := by
  rw [interior_prod_eq, hΩ.interior_eq, interior_Ioc]

theorem memLp_comp_fst {Ω : Set E} {I : Set ℝ} [IsProbabilityMeasure (volume.restrict I)]
    {p : ℝ≥0∞} {g : E → ℂ} (hg : MemLp g p (volume.restrict Ω)) :
    MemLp (fun X : E × ℝ => g X.1) p (volume.restrict (Ω ×ˢ I)) :=
  hg.comp_measurePreserving measurePreserving_fst_restrict

theorem eLpNorm_comp_fst {Ω : Set E} {I : Set ℝ} [IsProbabilityMeasure (volume.restrict I)]
    {p : ℝ≥0∞} {g : E → ℂ} (hg : AEStronglyMeasurable g (volume.restrict Ω)) :
    eLpNorm (fun X : E × ℝ => g X.1) p (volume.restrict (Ω ×ˢ I)) =
      eLpNorm g p (volume.restrict Ω) :=
  eLpNorm_comp_measurePreserving hg measurePreserving_fst_restrict

/-- **Time-constant extension.** `u ∈ W^{2,p}(Ω)` gives `U(x, t) = u(x)` in `W^{2,1}_p` of the
cylinder `Ω × (0, 1]`, with spatial derivatives `Dᵢu`, `Dᵢⱼu` and time derivative `0`. -/
theorem isW21pSobolev_timeConst {Ω : Set E} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} {Du : Fin N → E → ℝ} {D2u : Fin N → Fin N → E → ℝ}
    (h : GilbargTrudinger.HasW2pWeakDerivs Ω (ENNReal.ofReal p) u Du D2u) :
    ParabolicEmbedding.IsW21pSobolev p (Ω ×ˢ Ioc (0 : ℝ) 1) (fun X => (u X.1 : ℂ)) 0
      (fun i X => (Du i X.1 : ℂ)) (fun i j X => (D2u i j X.1 : ℂ)) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have h' := h
  obtain ⟨-, hu, hDu, hD2u, -, -⟩ := h'
  have hO : (⟨interior (Ω ×ˢ Ioc (0 : ℝ) 1), isOpen_interior⟩ : Opens (E × ℝ)) =
      ⟨Ω ×ˢ Ioo 0 1, hΩ.prod isOpen_Ioo⟩ := Opens.ext (interior_prod_Ioc hΩ)
  unfold ParabolicEmbedding.IsW21pSobolev
  rw [hO]
  refine ⟨memLp_comp_fst hu.ofReal, fun i => memLp_comp_fst (hDu i).ofReal,
    fun i j => memLp_comp_fst (hD2u i j).ofReal, MemLp.zero, fun i => ?_, fun i j => ?_, ?_⟩
  · exact hasWeakLineDerivOn_prod_space hΩ
      (GilbargTrudinger.hasWeakLineDerivOn_Du (Ω := ⟨Ω, hΩ⟩) h i) (hu.integrable hp1)
      ((hDu i).integrable hp1)
  · exact hasWeakLineDerivOn_prod_space hΩ
      (GilbargTrudinger.hasWeakLineDerivOn_D2u (Ω := ⟨Ω, hΩ⟩) h i j) ((hDu i).integrable hp1)
      ((hD2u i j).integrable hp1)
  · exact hasWeakLineDerivOn_prod_time hΩ (hu.integrable hp1)

/-- The `W^{2,1}_p` norm of the time-constant extension on `Ω × (0, 1]` is the `W^{2,p}(Ω)`
norm of `u` (written as `w21Norm` on `Ω` with zero time derivative). -/
theorem w21Norm_timeConst {Ω : Set E} {p : ℝ} {u : E → ℝ} {Du : Fin N → E → ℝ}
    {D2u : Fin N → Fin N → E → ℝ}
    (h : GilbargTrudinger.HasW2pWeakDerivs Ω (ENNReal.ofReal p) u Du D2u) :
    ParabolicEmbedding.w21Norm (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) p
        (fun X => (u X.1 : ℂ)) 0 (fun i X => (Du i X.1 : ℂ)) (fun i j X => (D2u i j X.1 : ℂ)) =
      ParabolicEmbedding.w21Norm (volume.restrict Ω) p (fun x => (u x : ℂ)) 0
        (fun i x => (Du i x : ℂ)) (fun i j x => (D2u i j x : ℂ)) := by
  obtain ⟨-, hu, hDu, hD2u, -, -⟩ := h
  have e1 : ∀ i, eLpNorm (fun X : E × ℝ => (Du i X.1 : ℂ)) (ENNReal.ofReal p)
      (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) =
        eLpNorm (fun x => (Du i x : ℂ)) (ENNReal.ofReal p) (volume.restrict Ω) := fun i =>
    eLpNorm_comp_fst (hDu i).ofReal.aestronglyMeasurable
  have e2 : ∀ i j, eLpNorm (fun X : E × ℝ => (D2u i j X.1 : ℂ)) (ENNReal.ofReal p)
      (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) =
        eLpNorm (fun x => (D2u i j x : ℂ)) (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun i j => eLpNorm_comp_fst (hD2u i j).ofReal.aestronglyMeasurable
  have e0 : eLpNorm (fun X : E × ℝ => (u X.1 : ℂ)) (ENNReal.ofReal p)
      (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) =
        eLpNorm (fun x => (u x : ℂ)) (ENNReal.ofReal p) (volume.restrict Ω) :=
    eLpNorm_comp_fst hu.ofReal.aestronglyMeasurable
  simp only [ParabolicEmbedding.w21Norm, e0, e1, e2, eLpNorm_zero]

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
