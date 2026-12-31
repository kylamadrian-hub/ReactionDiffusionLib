/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.Basic
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Periodic strong solutions of the heat equation are very weak solutions (internal)

First step of the interior regularity argument for time-periodic strong solutions in
Lam–Lou, §2.3 (periodic parabolic problems). Let `Θ` be a strong (`W^{2,1}_q`) solution of
`Θ_t − dΔΘ − cΘ = 0` on `Ω × (0, 1]`, with `Θ` and `c` continuous on `Ω × ℝ` and `1`-periodic in
time. Then `Θ` is a very weak solution of `Θ_t − dΔΘ = cΘ` near every point of `Ω × ℝ`
(`ParabolicSchauder.IsLocVeryWeakHeat`):

* on the window `Ω × (0, 1)` the identity `∫ Θ (−φ_t − dΔφ) = ∫ cΘ φ` follows from the
  weak-derivative identities of the strong solution and the equation almost everywhere
  (`integral_heatAdj_window01`);
* it transfers to the windows `Ω × (k, k + 1)`, `k ∈ ℤ`, by periodicity and translation
  invariance of Lebesgue measure (`integral_heatAdj_windowK`);
* across an integer time `k` the test function is split as `φ s_R + φ s_L + φ (1 − s_R − s_L)`
  with smooth cut-offs at scale `δ`; the last part contributes `O(δ)` plus a term
  `∫ Θ φ (s_R' + s_L')` that tends to `0` by uniform continuity of `Θ φ` and
  `∫ (s_R' + s_L') = 0` (`integral_heatAdj_glue`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02E4.isLocVeryWeakHeat_of_periodic`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02E4

open MeasureTheory Set Metric Filter Topology Function TauCeti
  ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder
open scoped ContDiff Distributions

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- A real weak derivative from a complex one of real-valued functions. -/
theorem hasWeakLineDerivOn_re {O : TopologicalSpace.Opens (E × ℝ)} {u u' : E × ℝ → ℝ}
    {v : E × ℝ}
    (h : HasWeakLineDerivOn volume O (fun X => (u X : ℂ)) (fun X => (u' X : ℂ)) v) :
    HasWeakLineDerivOn volume O u u' v := by
  simpa using h.clm_comp Complex.reCLM

/-- The bundled test function of a smooth compactly supported `φ` with support in `O`. -/
@[expose] def toTest {O : TopologicalSpace.Opens (E × ℝ)} (φ : E × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (hsub : tsupport φ ⊆ O) : 𝓓(O, ℝ) :=
  ⟨φ, hφ, hcs, hsub⟩

@[simp] theorem coe_toTest {O : TopologicalSpace.Opens (E × ℝ)} (φ : E × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (hsub : tsupport φ ⊆ O) :
    (toTest φ hφ hcs hsub : E × ℝ → ℝ) = φ := rfl

theorem contDiff_fderiv_apply {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : E × ℝ) :
    ContDiff ℝ ∞ (fun X => fderiv ℝ φ X v) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fderiv_fderiv_apply {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (v w X : E × ℝ) :
    fderiv ℝ (fun Y => fderiv ℝ φ Y v) X w = fderiv ℝ (fderiv ℝ φ) X w v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) X :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiable (by simp) X
  rw [fderiv_clm_apply h1 (differentiableAt_const v)]
  simp

theorem tsupport_fderiv_apply_subset (φ : E × ℝ → ℝ) (v : E × ℝ) :
    tsupport (fun X => fderiv ℝ φ X v) ⊆ tsupport φ :=
  (tsupport_comp_subset (g := fun L : (E × ℝ) →L[ℝ] ℝ => L v) (by simp) (fderiv ℝ φ)).trans
    (tsupport_fderiv_subset ℝ)

/-- The weak-derivative identity against a smooth compactly supported `φ` with support in `O`. -/
theorem weak_apply {O : TopologicalSpace.Opens (E × ℝ)} {u u' : E × ℝ → ℝ} {v : E × ℝ}
    (h : HasWeakLineDerivOn volume O u u' v) {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (hsub : tsupport φ ⊆ O) :
    ∫ X, fderiv ℝ φ X v * u X = -∫ X, φ X * u' X := by
  have := h.integral_lineDeriv_smul_eq_neg_integral_smul (toTest φ hφ hcs hsub)
  simp only [coe_toTest, smul_eq_mul] at this
  rw [← this]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  dsimp only
  rw [(hφ.differentiable (by simp) X).lineDeriv_eq_fderiv]

theorem integrable_mul_of_loc {O : TopologicalSpace.Opens (E × ℝ)} {w : E × ℝ → ℝ}
    (hw : LocallyIntegrableOn w O volume) {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (hsub : tsupport φ ⊆ O) :
    Integrable (fun X => φ X * w X) := by
  simpa using (toTest φ hφ hcs hsub).integrable_smul hw

/-- The space and time identities of a strong solution on `Ω × (0, 1]`. -/
theorem integral_heatAdj_window01 {Ω : Set E} (hΩ : IsOpen Ω) {d : ℝ} {c Θ : E × ℝ → ℝ}
    (hs : LamLou.IsParabolicStrongSolution 2 (Ω ×ˢ Ioc 0 1)
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun _ => 0) Θ)
    (φ : E × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ Ω ×ˢ Ioo 0 1) :
    ∫ X, Θ X * heatAdj d φ X = ∫ X, (c X * Θ X) * φ X := by
  obtain ⟨ut, ux, uxx, ⟨-, -, -, -, hx, hxx, ht⟩, heq⟩ := hs
  set O : TopologicalSpace.Opens (E × ℝ) := ⟨interior (Ω ×ˢ Ioc 0 1), isOpen_interior⟩
  have hOsub : Ω ×ˢ Ioo (0 : ℝ) 1 ⊆ O :=
    interior_maximal (prod_mono subset_rfl Ioo_subset_Ioc_self) (hΩ.prod isOpen_Ioo)
  have hx' : ∀ i, HasWeakLineDerivOn volume O Θ (ux i) (EuclideanSpace.single i 1, 0) :=
    fun i => hasWeakLineDerivOn_re (hx i)
  have hxx' : ∀ i, HasWeakLineDerivOn volume O (ux i) (uxx i i)
      (EuclideanSpace.single i 1, 0) := fun i => hasWeakLineDerivOn_re (hxx i i)
  have ht' : HasWeakLineDerivOn volume O Θ ut (0, 1) := hasWeakLineDerivOn_re ht
  have hsubO : tsupport φ ⊆ O := hsub.trans hOsub
  have hQ : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩ.measurableSet.prod measurableSet_Ioc
  have hDs : ∀ v, ContDiff ℝ ∞ (fun X => fderiv ℝ φ X v) := fun v => contDiff_fderiv_apply hφ v
  have hDc : ∀ v, HasCompactSupport (fun X => fderiv ℝ φ X v) := fun v => hcs.fderiv_apply ℝ v
  have hDt : ∀ v, tsupport (fun X => fderiv ℝ φ X v) ⊆ O :=
    fun v => (tsupport_fderiv_apply_subset φ v).trans hsubO
  have hDD : ∀ v w X, fderiv ℝ (fun Y => fderiv ℝ φ Y v) X w = fderiv ℝ (fderiv ℝ φ) X w v :=
    fun v w X => fderiv_fderiv_apply hφ v w X
  have hT := weak_apply ht' hφ hcs hsubO
  have hS1 : ∀ i, ∫ X, fderiv ℝ (fderiv ℝ φ) X (EuclideanSpace.single i 1, 0)
      (EuclideanSpace.single i 1, 0) * Θ X =
      -∫ X, fderiv ℝ φ X (EuclideanSpace.single i 1, 0) * ux i X := by
    intro i
    rw [← weak_apply (hx' i) (hDs _) (hDc _) (hDt _)]
    simp only [hDD]
  have hS2 : ∀ i, ∫ X, fderiv ℝ φ X (EuclideanSpace.single i 1, 0) * ux i X =
      -∫ X, φ X * uxx i i X :=
    fun i => weak_apply (hxx' i) hφ hcs hsubO
  have IT : Integrable (fun X => fderiv ℝ φ X (0, 1) * Θ X) :=
    integrable_mul_of_loc ht'.locallyIntegrableOn (contDiff_fderiv_apply hφ _)
      (hcs.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset φ _).trans hsubO)
  have IDD : ∀ i, Integrable (fun X => fderiv ℝ (fderiv ℝ φ) X (EuclideanSpace.single i 1, 0)
      (EuclideanSpace.single i 1, 0) * Θ X) := by
    intro i
    have := integrable_mul_of_loc ht'.locallyIntegrableOn
      (contDiff_fderiv_apply (hDs (EuclideanSpace.single i 1, 0)) (EuclideanSpace.single i 1, 0))
      ((hDc _).fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset _ _).trans (hDt _))
    simpa only [hDD] using this
  have Iut : Integrable (fun X => φ X * ut X) :=
    integrable_mul_of_loc ht'.locallyIntegrableOn_deriv hφ hcs hsubO
  have Iuxx : ∀ i, Integrable (fun X => φ X * uxx i i X) :=
    fun i => integrable_mul_of_loc (hxx' i).locallyIntegrableOn_deriv hφ hcs hsubO
  have heq' : ∀ᵐ X ∂volume.restrict (Ω ×ˢ Ioc 0 1),
      ut X = d * ∑ i, uxx i i X + c X * Θ X := by
    filter_upwards [heq] with X h
    simp [Matrix.smul_apply, Matrix.one_apply, Finset.mul_sum] at h ⊢
    linarith
  have hR : ∫ X, (c X * Θ X) * φ X = ∫ X, (φ X * ut X - d * ∑ i, φ X * uxx i i X) := by
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hQ).1 heq'] with X hX
    by_cases hXQ : X ∈ Ω ×ˢ Ioc (0 : ℝ) 1
    · rw [hX hXQ, ← Finset.mul_sum]
      ring
    · have : φ X = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
        hXQ (prod_mono subset_rfl Ioo_subset_Ioc_self (hsub h'))
      simp [this]
  have hL : ∫ X, Θ X * heatAdj d φ X = ∫ X, (-(fderiv ℝ φ X (0, 1) * Θ X) -
      d * ∑ i, fderiv ℝ (fderiv ℝ φ) X (EuclideanSpace.single i 1, 0)
        (EuclideanSpace.single i 1, 0) * Θ X) := by
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [heatAdj, Finset.mul_sum, mul_sub, mul_neg]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have IT' : Integrable (fun X => -(fderiv ℝ φ X (0, 1) * Θ X)) := IT.neg
  rw [hL, hR, integral_sub IT' ((integrable_finsetSum _ fun i _ => IDD i).const_mul d),
    integral_sub Iut ((integrable_finsetSum _ fun i _ => Iuxx i).const_mul d),
    integral_neg, integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => IDD i,
    integral_finsetSum _ fun i _ => Iuxx i, hT]
  simp only [hS1, hS2, neg_neg]

/-- Product rule for `φ(x, t) w(t)` in a direction `(v, s)`. -/
theorem fderiv_mul_snd {f : E × ℝ → ℝ} {w : ℝ → ℝ} {X : E × ℝ} (hf : DifferentiableAt ℝ f X)
    (hw : DifferentiableAt ℝ w X.2) (v : E) (s : ℝ) :
    fderiv ℝ (fun Y => f Y * w Y.2) X (v, s) =
      w X.2 * fderiv ℝ f X (v, s) + f X * (s * deriv w X.2) := by
  have h := hf.hasFDerivAt.mul (hw.hasDerivAt.hasFDerivAt.comp X (hasFDerivAt_snd (p := X)))
  rw [show (fun Y => f Y * w Y.2) = f * (w ∘ Prod.snd) from rfl, h.fderiv]
  simp
  ring

/-- `heatAdj` of `φ(x, t) w(t)`. -/
theorem heatAdj_mul_snd {φ : E × ℝ → ℝ} {w : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w)
    (d : ℝ) (X : E × ℝ) :
    heatAdj d (fun Y => φ Y * w Y.2) X = w X.2 * heatAdj d φ X - φ X * deriv w X.2 := by
  have hφw : ContDiff ℝ ∞ (fun Y => φ Y * w Y.2) := hφ.mul (hw.comp contDiff_snd)
  have hdφ : ∀ Y, DifferentiableAt ℝ φ Y := fun Y => hφ.differentiable (by simp) Y
  have hdw : ∀ t, DifferentiableAt ℝ w t := fun t => hw.differentiable (by simp) t
  have hsp : ∀ i : Fin N, fderiv ℝ (fderiv ℝ (fun Y => φ Y * w Y.2)) X
      (EuclideanSpace.single i 1, 0) (EuclideanSpace.single i 1, 0) =
      w X.2 * fderiv ℝ (fderiv ℝ φ) X (EuclideanSpace.single i 1, 0)
        (EuclideanSpace.single i 1, 0) := by
    intro i
    rw [← fderiv_fderiv_apply hφw]
    have e1 : (fun Y => fderiv ℝ (fun Y => φ Y * w Y.2) Y (EuclideanSpace.single i 1, 0)) =
        fun Y => fderiv ℝ φ Y (EuclideanSpace.single i 1, 0) * w Y.2 := by
      funext Y
      rw [fderiv_mul_snd (hdφ Y) (hdw Y.2)]
      ring
    rw [e1, fderiv_mul_snd ((contDiff_fderiv_apply hφ _).differentiable (by simp) X) (hdw X.2),
      fderiv_fderiv_apply hφ]
    ring
  simp only [heatAdj, hsp]
  rw [show ((0 : E), (1 : ℝ)) = (0, 1) from rfl, fderiv_mul_snd (hdφ X) (hdw X.2),
    ← Finset.mul_sum]
  ring

/-- `heatAdj` commutes with translations. -/
theorem heatAdj_comp_add (φ : E × ℝ → ℝ) (a : E × ℝ) (d : ℝ) (X : E × ℝ) :
    heatAdj d (fun Y => φ (Y + a)) X = heatAdj d φ (X + a) := by
  have h1 : fderiv ℝ (fun Y => φ (Y + a)) = fun Y => fderiv ℝ φ (Y + a) :=
    funext fun Y => fderiv_comp_add_right a
  simp only [heatAdj, h1, fderiv_comp_add_right]

theorem volume_isAddRightInvariant_prodE :
    (volume : Measure (E × ℝ)).IsAddRightInvariant :=
  inferInstanceAs ((volume : Measure E).prod (volume : Measure ℝ)).IsAddRightInvariant

attribute [local instance] volume_isAddRightInvariant_prodE

theorem periodic_int {g : ℝ → ℝ} (hg : ∀ t, g (t + 1) = g t) (k : ℤ) (t : ℝ) :
    g (t + k) = g t := by
  simpa using (show Function.Periodic g 1 from hg).int_mul k t

/-- The very weak identity on the window `Ω × (k, k + 1)`, by periodicity. -/
theorem integral_heatAdj_windowK {Ω : Set E} (hΩ : IsOpen Ω) {d : ℝ} {c Θ : E × ℝ → ℝ}
    (hs : LamLou.IsParabolicStrongSolution 2 (Ω ×ˢ Ioc 0 1)
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun _ => 0) Θ)
    (hΘp : ∀ x t, Θ (x, t + 1) = Θ (x, t)) (hcp : ∀ x ∈ Ω, ∀ t, c (x, t + 1) = c (x, t))
    (k : ℤ) (φ : E × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ Ω ×ˢ Ioo (k : ℝ) (k + 1)) :
    ∫ X, Θ X * heatAdj d φ X = ∫ X, (c X * Θ X) * φ X := by
  set a : E × ℝ := (0, (k : ℝ))
  have hψ : ContDiff ℝ ∞ (fun Y => φ (Y + a)) := hφ.comp (contDiff_id.add contDiff_const)
  have hψc : HasCompactSupport (fun Y => φ (Y + a)) := hcs.comp_homeomorph (Homeomorph.addRight a)
  have hψs : tsupport (fun Y => φ (Y + a)) ⊆ Ω ×ˢ Ioo 0 1 := by
    have := tsupport_comp_eq_preimage φ (Homeomorph.addRight a)
    simp only [Function.comp_def, Homeomorph.coe_addRight] at this
    rw [this]
    intro Y hY
    obtain ⟨h1, h2⟩ := hsub hY
    simp only [a, Prod.fst_add, Prod.snd_add, add_zero, mem_Ioo] at h1 h2
    exact ⟨h1, by constructor <;> linarith [h2.1, h2.2]⟩
  have hw := integral_heatAdj_window01 hΩ hs _ hψ hψc hψs
  simp only [heatAdj_comp_add] at hw
  have hYa : ∀ Y : E × ℝ, Y + a = (Y.1, Y.2 + k) := fun Y => Prod.ext (by simp [a]) (by simp [a])
  have hΘa : ∀ Y, Θ (Y + a) = Θ Y := fun Y => by
    rw [hYa]; exact periodic_int (g := fun t => Θ (Y.1, t)) (fun t => hΘp Y.1 t) k Y.2
  rw [← integral_add_right_eq_self (fun X => Θ X * heatAdj d φ X) a,
    ← integral_add_right_eq_self (fun X => (c X * Θ X) * φ X) a]
  simp only [hΘa, hw]
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  by_cases hY : φ (Y + a) = 0
  · simp [hY]
  · have hYΩ : (Y + a).1 ∈ Ω := (hsub (subset_tsupport _ hY)).1
    simp only [a, Prod.fst_add, add_zero] at hYΩ
    have hca : c (Y + a) = c Y := by
      rw [hYa]; exact periodic_int (g := fun t => c (Y.1, t)) (fun t => hcp Y.1 hYΩ t) k Y.2
    change c Y * Θ Y * φ (Y + a) = c (Y + a) * Θ Y * φ (Y + a)
    rw [hca]

section Cut

/-- Right cut-off `s(t) = σ((t − k)/δ − 1)`: `0` for `t ≤ k + δ`, `1` for `t ≥ k + 2δ`. -/
def cutR (δ k t : ℝ) : ℝ := Real.smoothTransition ((t - k) / δ - 1)

/-- Left cut-off `s(t) = σ(−(t − k)/δ − 1)`: `1` for `t ≤ k − 2δ`, `0` for `t ≥ k − δ`. -/
def cutL (δ k t : ℝ) : ℝ := Real.smoothTransition (-(t - k) / δ - 1)

theorem deriv_smoothTransition_eq_zero {y : ℝ} (hy : y ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition y = 0 := by
  rcases lt_or_gt_of_ne (show y ≠ 0 from fun h => hy ⟨h.ge, by linarith⟩) with h | h
  · have : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 0 :=
      (eventually_lt_nhds h).mono fun z hz => Real.smoothTransition.zero_of_nonpos hz.le
    rw [this.deriv_eq, deriv_const]
  · have h1 : 1 < y := lt_of_not_ge fun h' => hy ⟨h.le, h'⟩
    have : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 1 :=
      (eventually_gt_nhds h1).mono fun z hz => Real.smoothTransition.one_of_one_le hz.le
    rw [this.deriv_eq, deriv_const]

theorem exists_bound_deriv_smoothTransition :
    ∃ C, 0 ≤ C ∧ ∀ y, |deriv Real.smoothTransition y| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc fun y hy => deriv_smoothTransition_eq_zero hy)
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun y => by simpa using hC y⟩

theorem contDiff_cutR (δ k : ℝ) : ContDiff ℝ ∞ (cutR δ k) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_id.sub contDiff_const).div_const δ).sub contDiff_const)

theorem contDiff_cutL (δ k : ℝ) : ContDiff ℝ ∞ (cutL δ k) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_id.sub contDiff_const).neg.div_const δ).sub contDiff_const)

variable {δ k t : ℝ}

theorem cutR_eq_zero (hδ : 0 < δ) (ht : t ≤ k + δ) : cutR δ k t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one hδ]; linarith)

theorem cutR_eq_one (hδ : 0 < δ) (ht : k + 2 * δ ≤ t) : cutR δ k t = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith)

theorem cutL_eq_zero (hδ : 0 < δ) (ht : k - δ ≤ t) : cutL δ k t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one hδ]; linarith)

theorem cutL_eq_one (hδ : 0 < δ) (ht : t ≤ k - 2 * δ) : cutL δ k t = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith)

theorem deriv_cutR (δ k t : ℝ) :
    deriv (cutR δ k) t = deriv Real.smoothTransition ((t - k) / δ - 1) * (1 / δ) := by
  have h1 : HasDerivAt (fun t : ℝ => (t - k) / δ - 1) (1 / δ) t := by
    simpa using (((hasDerivAt_id t).sub_const k).div_const δ).sub_const 1
  exact (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    _).hasDerivAt.comp t h1).deriv

theorem deriv_cutL (δ k t : ℝ) :
    deriv (cutL δ k) t = deriv Real.smoothTransition (-(t - k) / δ - 1) * (-1 / δ) := by
  have h1 : HasDerivAt (fun t : ℝ => -(t - k) / δ - 1) (-1 / δ) t := by
    simpa using ((((hasDerivAt_id t).sub_const k).neg).div_const δ).sub_const 1
  exact (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    _).hasDerivAt.comp t h1).deriv

theorem abs_deriv_cutR_le (hδ : 0 < δ) {C : ℝ} (hC : ∀ y, |deriv Real.smoothTransition y| ≤ C) :
    |deriv (cutR δ k) t| ≤ C / δ := by
  rw [deriv_cutR, abs_mul, abs_of_pos (one_div_pos.2 hδ), mul_one_div]
  exact div_le_div_of_nonneg_right (hC _) hδ.le

theorem abs_deriv_cutL_le (hδ : 0 < δ) {C : ℝ} (hC : ∀ y, |deriv Real.smoothTransition y| ≤ C) :
    |deriv (cutL δ k) t| ≤ C / δ := by
  rw [deriv_cutL, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hδ, mul_one_div]
  exact div_le_div_of_nonneg_right (hC _) hδ.le

theorem deriv_cutR_eq_zero (hδ : 0 < δ) (ht : t ∉ Icc (k - 2 * δ) (k + 2 * δ)) :
    deriv (cutR δ k) t = 0 := by
  rw [deriv_cutR, deriv_smoothTransition_eq_zero, zero_mul]
  rintro ⟨h0, h1⟩
  rw [sub_nonneg, one_le_div hδ] at h0
  rw [sub_le_iff_le_add, div_le_iff₀ hδ] at h1
  exact ht ⟨by linarith, by linarith⟩

theorem deriv_cutL_eq_zero (hδ : 0 < δ) (ht : t ∉ Icc (k - 2 * δ) (k + 2 * δ)) :
    deriv (cutL δ k) t = 0 := by
  rw [deriv_cutL, deriv_smoothTransition_eq_zero, zero_mul]
  rintro ⟨h0, h1⟩
  rw [sub_nonneg, one_le_div hδ] at h0
  rw [sub_le_iff_le_add, div_le_iff₀ hδ] at h1
  exact ht ⟨by linarith, by linarith⟩

theorem abs_one_sub_cut_le (hδ : 0 < δ) : |1 - cutR δ k t - cutL δ k t| ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg ((t - k) / δ - 1)
  have h1 := Real.smoothTransition.le_one ((t - k) / δ - 1)
  have h2 := Real.smoothTransition.nonneg (-(t - k) / δ - 1)
  have h3 := Real.smoothTransition.le_one (-(t - k) / δ - 1)
  rcases le_total t k with h | h
  · rw [cutR_eq_zero hδ (by linarith), abs_le]
    exact ⟨by unfold cutL; linarith, by unfold cutL; linarith⟩
  · rw [cutL_eq_zero hδ (by linarith), abs_le]
    exact ⟨by unfold cutR; linarith, by unfold cutR; linarith⟩

theorem one_sub_cut_eq_zero (hδ : 0 < δ) (ht : t ∉ Icc (k - 2 * δ) (k + 2 * δ)) :
    1 - cutR δ k t - cutL δ k t = 0 := by
  rcases le_or_gt t (k - 2 * δ) with h | h
  · rw [cutR_eq_zero hδ (by linarith), cutL_eq_one hδ h]; ring
  · have h' : k + 2 * δ < t := lt_of_not_ge fun h' => ht ⟨h.le, h'⟩
    rw [cutR_eq_one hδ h'.le, cutL_eq_zero hδ (by linarith)]; ring

/-- `∫ (s_R' + s_L') = 0`: the sum of the cut-offs is `1` at both ends of `[k − 2δ, k + 2δ]`. -/
theorem integral_deriv_cut (hδ : 0 < δ) :
    ∫ t, (deriv (cutR δ k) t + deriv (cutL δ k) t) = 0 := by
  set S : ℝ → ℝ := fun t => cutR δ k t + cutL δ k t
  have hS : ContDiff ℝ ∞ S := (contDiff_cutR δ k).add (contDiff_cutL δ k)
  have hdS : ∀ t, deriv S t = deriv (cutR δ k) t + deriv (cutL δ k) t := fun t =>
    deriv_add ((contDiff_cutR δ k).differentiable (by simp) t)
      ((contDiff_cutL δ k).differentiable (by simp) t)
  simp only [← hdS]
  have hab : k - 2 * δ ≤ k + 2 * δ := by linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (k - 2 * δ) (k + 2 * δ))
    fun t ht => by rw [hdS, deriv_cutR_eq_zero hδ ht, deriv_cutL_eq_zero hδ ht, add_zero],
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_deriv_eq_sub (fun t _ => hS.differentiable (by simp) t)
      ((hS.continuous_deriv (by simp)).intervalIntegrable _ _)]
  simp only [S]
  rw [cutR_eq_one hδ le_rfl, cutL_eq_zero hδ (by linarith), cutR_eq_zero hδ (by linarith),
    cutL_eq_one hδ le_rfl]
  ring

end Cut

theorem integrable_of_vanish {K : Set (E × ℝ)} (hK : IsCompact K) {f : E × ℝ → ℝ}
    (hf : Continuous f) (h0 : ∀ X ∉ K, f X = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)

theorem abs_integral_le_prod {K : Set E} (hK : IsCompact K) {a b : ℝ} (hab : a ≤ b)
    {f : E × ℝ → ℝ} {B : ℝ} (h0 : ∀ X ∉ K ×ˢ Icc a b, f X = 0) (hB : ∀ X, |f X| ≤ B) :
    |∫ X, f X| ≤ B * (volume.real K * (b - a)) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have hfin : volume (K ×ˢ Icc a b) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hK.measure_lt_top (by simp [Real.volume_Icc])
  have hre : volume.real (K ×ˢ Icc a b) = volume.real K * (b - a) := by
    rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le hab]
  have := norm_setIntegral_le_of_norm_le_const hfin
    (fun X _ => (Real.norm_eq_abs (f X)).le.trans (hB X))
  rwa [hre, Real.norm_eq_abs] at this

theorem continuous_mul_of_support {U : Set (E × ℝ)} (hU : IsOpen U) {Θ h : E × ℝ → ℝ}
    (hΘ : ContinuousOn Θ U) (hh : Continuous h) {K : Set (E × ℝ)} (hK : IsClosed K)
    (hKU : K ⊆ U) (hs : support h ⊆ K) : Continuous (fun X => Θ X * h X) :=
  (hΘ.mul hh.continuousOn).continuous_of_tsupport_subset hU
    ((closure_minimal (fun _ hX => hs (right_ne_zero_of_mul hX)) hK).trans hKU)

theorem support_heatAdj_subset (d : ℝ) (φ : E × ℝ → ℝ) :
    support (heatAdj d φ) ⊆ tsupport φ := by
  intro X hX
  by_contra hn
  have h1 : fderiv ℝ φ X = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hn (tsupport_fderiv_subset ℝ h)
  have h2 : fderiv ℝ (fderiv ℝ φ) X = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    hn (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
  exact hX (by simp [heatAdj, h1, h2])

theorem continuous_heatAdj (d : ℝ) {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (heatAdj d φ) := by
  have h1 : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)
  have e : heatAdj d φ = fun X => -(fderiv ℝ φ X (0, 1)) - d * ∑ i : Fin N,
      fderiv ℝ (fderiv ℝ φ) X (EuclideanSpace.single i 1, 0) (EuclideanSpace.single i 1, 0) :=
    rfl
  rw [e]
  fun_prop

/-- Gluing the window identities across the integer `k`. -/
theorem integral_heatAdj_glue {Ω : Set E} (hΩ : IsOpen Ω) {d : ℝ} {c Θ : E × ℝ → ℝ}
    (hs : LamLou.IsParabolicStrongSolution 2 (Ω ×ˢ Ioc 0 1)
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun _ => 0) Θ)
    (hΘc : ContinuousOn Θ (Ω ×ˢ univ)) (hΘp : ∀ x t, Θ (x, t + 1) = Θ (x, t))
    (hc : ContinuousOn c (Ω ×ˢ univ)) (hcp : ∀ x ∈ Ω, ∀ t, c (x, t + 1) = c (x, t))
    (k : ℤ) (φ : E × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ Ω ×ˢ Ioo ((k : ℝ) - 1 / 2) (k + 1 / 2)) :
    ∫ X, Θ X * heatAdj d φ X = ∫ X, (c X * Θ X) * φ X := by
  set U : Set (E × ℝ) := Ω ×ˢ univ
  have hU : IsOpen U := hΩ.prod isOpen_univ
  have hTU : tsupport φ ⊆ U := hsub.trans (prod_mono subset_rfl (subset_univ _))
  have hT : IsClosed (tsupport φ) := isClosed_tsupport φ
  have hK : IsCompact (tsupport φ) := hcs
  have hA : Continuous (heatAdj d φ) := continuous_heatAdj d hφ
  have φ0 : ∀ X ∉ tsupport φ, φ X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  have A0 : ∀ X ∉ tsupport φ, heatAdj d φ X = 0 := fun X hX =>
    notMem_support.1 fun h => hX (support_heatAdj_subset d φ h)
  have hsupp : ∀ {h : E × ℝ → ℝ}, (∀ X ∉ tsupport φ, h X = 0) → support h ⊆ tsupport φ :=
    fun h0 X hX => by_contra fun hn => hX (h0 X hn)
  have Ior : ∀ {Ψ : E × ℝ → ℝ}, ContinuousOn Ψ U → ∀ {h : E × ℝ → ℝ}, Continuous h →
      (∀ X ∉ tsupport φ, h X = 0) → Integrable (fun X => Ψ X * h X) :=
    fun hΨ _ hh h0 => integrable_of_vanish hK
      (continuous_mul_of_support hU hΨ hh hT hTU (hsupp h0)) (fun X hX => by simp [h0 X hX])
  have hΘA : Continuous (fun X => Θ X * heatAdj d φ X) :=
    continuous_mul_of_support hU hΘc hA hT hTU (support_heatAdj_subset d φ)
  have hcΘφ : Continuous (fun X => (c X * Θ X) * φ X) :=
    continuous_mul_of_support hU (hc.mul hΘc) hφ.continuous hT hTU (subset_tsupport φ)
  have hF : Continuous (fun X => Θ X * φ X) :=
    continuous_mul_of_support hU hΘc hφ.continuous hT hTU (subset_tsupport φ)
  have I2 : Integrable fun X => (c X * Θ X) * φ X := Ior (hc.mul hΘc) hφ.continuous φ0
  rw [← sub_eq_zero, ← integral_sub (Ior hΘc hA A0) I2]
  set G : E × ℝ → ℝ := fun X => Θ X * heatAdj d φ X - (c X * Θ X) * φ X with hGdef
  set F : E × ℝ → ℝ := fun X => Θ X * φ X with hFdef
  have hG : Continuous G := hΘA.sub hcΘφ
  have G0 : ∀ X ∉ tsupport φ, G X = 0 := fun X hX => by simp [G, φ0 X hX, A0 X hX]
  have F0 : ∀ X ∉ tsupport φ, F X = 0 := fun X hX => by simp [F, φ0 X hX]
  set K₁ : Set E := Prod.fst '' tsupport φ
  have hK₁ : IsCompact K₁ := hK.image continuous_fst
  have hK₁' : ∀ X : E × ℝ, X.1 ∉ K₁ → X ∉ tsupport φ := fun X h hX => h ⟨X, hX, rfl⟩
  set V := volume.real K₁
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨MG, hMG⟩ := hG.bounded_above_of_compact_support (HasCompactSupport.intro hK G0)
  have hMG0 : 0 ≤ MG := (norm_nonneg _).trans (hMG 0)
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_smoothTransition
  have hFu : UniformContinuous F :=
    (HasCompactSupport.intro hK F0).uniformContinuous_of_continuous hF
  have key : ∀ ε > 0, |∫ X, G X| ≤ (4 * MG * V + 8 * C * V) * ε := by
    intro ε hε
    obtain ⟨η, hη, hηF⟩ := Metric.uniformContinuous_iff.1 hFu ε hε
    set δ := min (min (1 / 8) (η / 4)) ε with hδdef
    have hδ : 0 < δ := lt_min (lt_min (by norm_num) (by linarith)) hε
    have hδ8 : δ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)
    have hδη : δ ≤ η / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hδε : δ ≤ ε := min_le_right _ _
    have hsR := contDiff_cutR δ (k : ℝ)
    have hsL := contDiff_cutL δ (k : ℝ)
    have hsRc : Continuous (cutR δ k) := hsR.continuous
    have hsLc : Continuous (cutL δ k) := hsL.continuous
    have hsRd : Continuous (deriv (cutR δ k)) := hsR.continuous_deriv (by simp)
    have hsLd : Continuous (deriv (cutL δ k)) := hsL.continuous_deriv (by simp)
    -- the two window identities
    have hR1 := integral_heatAdj_windowK hΩ hs hΘp hcp k (fun Y => φ Y * cutR δ k Y.2)
      (hφ.mul (hsR.comp contDiff_snd)) hcs.mul_right (by
        refine (closure_minimal (t := tsupport φ ∩ {Y : E × ℝ | (k : ℝ) + δ ≤ Y.2}) ?_
          (hT.inter (isClosed_le continuous_const continuous_snd))).trans ?_
        · intro Y hY
          refine ⟨subset_tsupport _ (left_ne_zero_of_mul hY), ?_⟩
          by_contra h
          exact right_ne_zero_of_mul hY (cutR_eq_zero hδ (le_of_lt (not_le.1 h)))
        · rintro Y ⟨h1, h2⟩
          obtain ⟨hY1, hY2⟩ := hsub h1
          simp only [mem_ofPred_eq] at h2
          simp only [mem_Ioo] at hY2
          exact ⟨hY1, by constructor <;> linarith [hY2.2]⟩)
    have hL1 := integral_heatAdj_windowK hΩ hs hΘp hcp (k - 1) (fun Y => φ Y * cutL δ k Y.2)
      (hφ.mul (hsL.comp contDiff_snd)) hcs.mul_right (by
        refine (closure_minimal (t := tsupport φ ∩ {Y : E × ℝ | Y.2 ≤ (k : ℝ) - δ}) ?_
          (hT.inter (isClosed_le continuous_snd continuous_const))).trans ?_
        · intro Y hY
          refine ⟨subset_tsupport _ (left_ne_zero_of_mul hY), ?_⟩
          by_contra h
          exact right_ne_zero_of_mul hY (cutL_eq_zero hδ (le_of_lt (not_le.1 h)))
        · rintro Y ⟨h1, h2⟩
          obtain ⟨hY1, hY2⟩ := hsub h1
          simp only [mem_ofPred_eq] at h2
          simp only [mem_Ioo] at hY2
          refine ⟨hY1, ?_⟩
          simp only [Int.cast_sub, Int.cast_one, mem_Ioo]
          constructor <;> linarith [hY2.1])
    simp only [heatAdj_mul_snd hφ hsR, heatAdj_mul_snd hφ hsL] at hR1 hL1
    have e1 : ∫ X, (G X * cutR δ k X.2 - F X * deriv (cutR δ k) X.2) = 0 := by
      have I1 : Integrable fun X => Θ X * (cutR δ k X.2 * heatAdj d φ X -
          φ X * deriv (cutR δ k) X.2) :=
        Ior hΘc (((hsRc.comp continuous_snd).mul hA).sub
          (hφ.continuous.mul (hsRd.comp continuous_snd))) fun X hX => by simp [φ0 X hX, A0 X hX]
      have I2 : Integrable fun X => (c X * Θ X) * (φ X * cutR δ k X.2) :=
        Ior (hc.mul hΘc) (hφ.continuous.mul (hsRc.comp continuous_snd))
          fun X hX => by simp [φ0 X hX]
      have : (fun X => G X * cutR δ k X.2 - F X * deriv (cutR δ k) X.2) = fun X =>
          Θ X * (cutR δ k X.2 * heatAdj d φ X - φ X * deriv (cutR δ k) X.2) -
            (c X * Θ X) * (φ X * cutR δ k X.2) := by
        funext X; simp only [G, F]; ring
      rw [this, integral_sub I1 I2, hR1, sub_self]
    have e2 : ∫ X, (G X * cutL δ k X.2 - F X * deriv (cutL δ k) X.2) = 0 := by
      have I1 : Integrable fun X => Θ X * (cutL δ k X.2 * heatAdj d φ X -
          φ X * deriv (cutL δ k) X.2) :=
        Ior hΘc (((hsLc.comp continuous_snd).mul hA).sub
          (hφ.continuous.mul (hsLd.comp continuous_snd))) fun X hX => by simp [φ0 X hX, A0 X hX]
      have I2 : Integrable fun X => (c X * Θ X) * (φ X * cutL δ k X.2) :=
        Ior (hc.mul hΘc) (hφ.continuous.mul (hsLc.comp continuous_snd))
          fun X hX => by simp [φ0 X hX]
      have : (fun X => G X * cutL δ k X.2 - F X * deriv (cutL δ k) X.2) = fun X =>
          Θ X * (cutL δ k X.2 * heatAdj d φ X - φ X * deriv (cutL δ k) X.2) -
            (c X * Θ X) * (φ X * cutL δ k X.2) := by
        funext X; simp only [G, F]; ring
      rw [this, integral_sub I1 I2, hL1, sub_self]
    -- decomposition
    set w : ℝ → ℝ := fun t => 1 - cutR δ k t - cutL δ k t with hw
    set u : ℝ → ℝ := fun t => deriv (cutR δ k) t + deriv (cutL δ k) t with hu
    have hwc : Continuous w := (continuous_const.sub hsRc).sub hsLc
    have huc : Continuous u := hsRd.add hsLd
    have hIcc : ∀ X : E × ℝ, X ∉ K₁ ×ˢ Icc ((k : ℝ) - 2 * δ) (k + 2 * δ) →
        X ∉ tsupport φ ∨ X.2 ∉ Icc ((k : ℝ) - 2 * δ) (k + 2 * δ) := by
      intro X hX
      rw [mem_prod, not_and_or] at hX
      exact hX.imp (hK₁' X) id
    have hcpt := hK₁.prod (isCompact_Icc (a := (k : ℝ) - 2 * δ) (b := k + 2 * δ))
    have u0 : ∀ t ∉ Icc ((k : ℝ) - 2 * δ) (k + 2 * δ), u t = 0 := fun t ht => by
      simp only [u, deriv_cutR_eq_zero hδ ht, deriv_cutL_eq_zero hδ ht, add_zero]
    have Fk0 : ∀ X : E × ℝ, X ∉ K₁ ×ˢ Icc ((k : ℝ) - 2 * δ) (k + 2 * δ) →
        F (X.1, k) * u X.2 = 0 := by
      intro X hX
      rw [mem_prod, not_and_or] at hX
      rcases hX with h | h
      · rw [F0 _ (hK₁' (X.1, k) h), zero_mul]
      · rw [u0 _ h, mul_zero]
    have Fd0 : ∀ X : E × ℝ, X ∉ K₁ ×ˢ Icc ((k : ℝ) - 2 * δ) (k + 2 * δ) →
        (F X - F (X.1, k)) * u X.2 = 0 := by
      intro X hX
      rw [sub_mul, Fk0 X hX, sub_zero]
      rcases hIcc X hX with h | h
      · rw [F0 X h, zero_mul]
      · rw [u0 _ h, mul_zero]
    have hFk : Continuous fun X : E × ℝ => F (X.1, k) :=
      hF.comp (continuous_fst.prodMk continuous_const)
    have IGw : Integrable fun X => G X * w X.2 :=
      integrable_of_vanish hK (hG.mul (hwc.comp continuous_snd)) fun X hX => by simp [G0 X hX]
    have IFk : Integrable fun X : E × ℝ => F (X.1, k) * u X.2 :=
      integrable_of_vanish hcpt (hFk.mul (huc.comp continuous_snd)) Fk0
    have IFd : Integrable fun X : E × ℝ => (F X - F (X.1, k)) * u X.2 :=
      integrable_of_vanish hcpt ((hF.sub hFk).mul (huc.comp continuous_snd)) Fd0
    have IR : Integrable fun X => G X * cutR δ k X.2 - F X * deriv (cutR δ k) X.2 :=
      integrable_of_vanish hK ((hG.mul (hsRc.comp continuous_snd)).sub
        (hF.mul (hsRd.comp continuous_snd))) fun X hX => by simp [G0 X hX, F0 X hX]
    have IL : Integrable fun X => G X * cutL δ k X.2 - F X * deriv (cutL δ k) X.2 :=
      integrable_of_vanish hK ((hG.mul (hsLc.comp continuous_snd)).sub
        (hF.mul (hsLd.comp continuous_snd))) fun X hX => by simp [G0 X hX, F0 X hX]
    have hdec : ∫ X, G X = (∫ X, G X * w X.2) + ∫ X, (F X - F (X.1, k)) * u X.2 := by
      have : (fun X => G X) = fun X => G X * w X.2 + (F X - F (X.1, k)) * u X.2 +
          F (X.1, k) * u X.2 + (G X * cutR δ k X.2 - F X * deriv (cutR δ k) X.2) +
          (G X * cutL δ k X.2 - F X * deriv (cutL δ k) X.2) := by
        funext X; simp only [w, u]; ring
      have hFk0 : ∫ X : E × ℝ, F (X.1, k) * u X.2 = 0 := by
        rw [Measure.volume_eq_prod E ℝ, integral_prod_mul (fun x => F (x, k)) u]
        simp only [u]
        rw [integral_deriv_cut hδ, mul_zero]
      have J1 : Integrable fun X : E × ℝ => G X * w X.2 + (F X - F (X.1, k)) * u X.2 :=
        IGw.add IFd
      have J2 : Integrable fun X : E × ℝ => G X * w X.2 + (F X - F (X.1, k)) * u X.2 +
          F (X.1, k) * u X.2 := J1.add IFk
      have J3 : Integrable fun X : E × ℝ => G X * w X.2 + (F X - F (X.1, k)) * u X.2 +
          F (X.1, k) * u X.2 + (G X * cutR δ k X.2 - F X * deriv (cutR δ k) X.2) := J2.add IR
      rw [this, integral_add J3 IL, integral_add J2 IR, integral_add J1 IFk,
        integral_add IGw IFd, e1, e2, hFk0]
      ring
    have hab : (k : ℝ) - 2 * δ ≤ k + 2 * δ := by linarith
    have hlen : (k : ℝ) + 2 * δ - (k - 2 * δ) = 4 * δ := by ring
    have b1 := abs_integral_le_prod hK₁ hab (f := fun X => G X * w X.2) (B := MG)
      (fun X hX => by
        rcases hIcc X hX with h | h
        · simp [G0 X h]
        · simp only [w, one_sub_cut_eq_zero hδ h, mul_zero])
      (fun X => by
        rw [abs_mul]
        have := mul_le_mul ((Real.norm_eq_abs _).symm.le.trans (hMG X))
          (abs_one_sub_cut_le (k := k) (t := X.2) hδ) (abs_nonneg _) hMG0
        rwa [mul_one] at this)
    have b2 := abs_integral_le_prod hK₁ hab (f := fun X => (F X - F (X.1, k)) * u X.2)
      (B := ε * (2 * C / δ)) Fd0
      (fun X => by
        by_cases hX : X.2 ∈ Icc ((k : ℝ) - 2 * δ) (k + 2 * δ)
        · rw [abs_mul]
          have hd : dist X (X.1, (k : ℝ)) < η := by
            rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
            simp only [mem_Icc] at hX
            rw [abs_lt]
            constructor <;> linarith
          have h1 : |F X - F (X.1, k)| ≤ ε := (hηF hd).le
          have h2 : |u X.2| ≤ 2 * C / δ := by
            simp only [u]
            refine (abs_add_le _ _).trans ?_
            have := abs_deriv_cutR_le (k := k) (t := X.2) hδ hC
            have := abs_deriv_cutL_le (k := k) (t := X.2) hδ hC
            rw [mul_div_assoc, two_mul]
            linarith
          exact mul_le_mul h1 h2 (abs_nonneg _) hε.le
        · rw [u0 _ hX, mul_zero, abs_zero]
          positivity)
    rw [hlen] at b1 b2
    have hb2 : ε * (2 * C / δ) * (V * (4 * δ)) = 8 * C * V * ε := by
      field_simp
      ring
    have hb1 : MG * (V * (4 * δ)) ≤ 4 * MG * V * ε := by
      have := mul_le_mul_of_nonneg_left hδε (by positivity : 0 ≤ 4 * MG * V)
      linarith
    rw [hdec]
    refine (abs_add_le _ _).trans ?_
    linarith
  by_contra hne
  set A := 4 * MG * V + 8 * C * V
  have hA0 : 0 ≤ A := by positivity
  have hpos : 0 < |∫ X, G X| := abs_pos.2 hne
  have h := key (|∫ X, G X| / (A + 1)) (div_pos hpos (by linarith))
  have : A * (|∫ X, G X| / (A + 1)) < |∫ X, G X| := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **A time-periodic strong solution of `Θ_t − dΔΘ = cΘ` is a very weak solution on `Ω × ℝ`.**
If `Θ` is a strong (`W^{2,1}_q`) solution of `Θ_t − dΔΘ − cΘ = 0` on `Ω × (0, 1]`, and `Θ` and
`c` are continuous on `Ω × ℝ` and `1`-periodic in time, then `∫ Θ (−φ_t − dΔφ) = ∫ cΘ φ` for
every smooth `φ` with compact support in a small ball around any point of `Ω × ℝ`. -/
theorem isLocVeryWeakHeat_of_periodic {Ω : Set E} (hΩ : IsOpen Ω) {d : ℝ} {c Θ : E × ℝ → ℝ}
    (hs : ∀ q : ℝ, 1 < q → LamLou.IsParabolicStrongSolution q (Ω ×ˢ Ioc 0 1)
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun _ => 0) Θ)
    (hΘc : ContinuousOn Θ (Ω ×ˢ univ)) (hΘp : ∀ x t, Θ (x, t + 1) = Θ (x, t))
    (hc : ContinuousOn c (Ω ×ˢ univ)) (hcp : ∀ x ∈ Ω, ∀ t, c (x, t + 1) = c (x, t)) :
    IsLocVeryWeakHeat d (Ω ×ˢ univ) Θ (fun X => c X * Θ X) := by
  have hs2 := hs 2 (by norm_num)
  intro X hX
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hΩ X.1 hX.1
  set r := min r₀ (1 / 4)
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hmem : ∀ Y ∈ ball X r, Y.1 ∈ Ω ∧ X.2 - 1 / 4 < Y.2 ∧ Y.2 < X.2 + 1 / 4 := by
    intro Y hY
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hY
    refine ⟨hball (mem_ball.2 (hY.1.trans_le (min_le_left _ _))), ?_⟩
    have h2 := hY.2.trans_le (min_le_right _ _)
    rw [Real.dist_eq, abs_lt] at h2
    constructor <;> linarith [h2.1, h2.2]
  refine ⟨r, hr, fun Y hY => ⟨(hmem Y hY).1, mem_univ _⟩, fun φ hφ hcs hsub => ?_⟩
  have hin : ∀ a b : ℝ, a ≤ X.2 - 1 / 4 → X.2 + 1 / 4 ≤ b → tsupport φ ⊆ Ω ×ˢ Ioo a b := by
    intro a b ha hb Y hY
    obtain ⟨h1, h2, h3⟩ := hmem Y (hsub hY)
    exact ⟨h1, by linarith, by linarith⟩
  set m := ⌊X.2⌋
  have hm1 : (m : ℝ) ≤ X.2 := Int.floor_le _
  have hm2 : X.2 < m + 1 := Int.lt_floor_add_one _
  by_cases h1 : X.2 < m + 1 / 4
  · exact integral_heatAdj_glue hΩ hs2 hΘc hΘp hc hcp m φ hφ hcs
      (hin _ _ (by linarith) (by linarith))
  by_cases h2 : m + 3 / 4 < X.2
  · refine integral_heatAdj_glue hΩ hs2 hΘc hΘp hc hcp (m + 1) φ hφ hcs (hin _ _ ?_ ?_) <;>
      push_cast <;> linarith
  · exact integral_heatAdj_windowK hΩ hs2 hΘp hcp m φ hφ hcs (hin _ _ (by linarith) (by linarith))

end ReactionDiffusionLib.LamLou.Internal.Ch02E4

end
