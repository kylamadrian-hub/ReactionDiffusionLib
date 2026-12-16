/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.LineDeriv
public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sobolev derivatives in `W^{1,2}_p(Ω)` are weak derivatives, and are unique

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Definition 2.2.1 (p. 51): "As before for `u ∈ W^{r,k+2r}_p(Ω)` the Sobolev derivatives
`D^α ∂_t^ρ u` are introduced" (cf. Definition 1.3.2: "`D^α u = L_p-lim D^α u^n`").

For an open `Ω` and `p ≥ 1`, the Sobolev derivatives `ut, ux, uxx` of `IsW12pSobolev` satisfy the
integration by parts identities against smooth compactly supported test functions in `Ω`; hence
they are determined almost everywhere in `Ω` by `u` (they do not depend on the defining
sequence). This is the well-definedness of Krylov's Sobolev derivatives.

## Main statements

* `IsW12pSobolev.integral_ut_mul`, `IsW12pSobolev.integral_ux_mul`,
  `IsW12pSobolev.integral_uxx_mul`: the weak derivative identities.
* `IsW12pSobolev.ae_eq`: uniqueness almost everywhere of the Sobolev derivatives.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a `C^1` real function along a line, as a complex-valued derivative. -/
theorem hasDerivAt_dir_of_contDiff {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (z e : E) :
    HasDerivAt (fun s : ℝ => (φ (z + s • e) : ℂ)) ((fderiv ℝ φ z e : ℝ) : ℂ) 0 := by
  have hl : HasDerivAt (fun s : ℝ => z + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have h := ((hφ.differentiable one_ne_zero) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact h.ofReal_comp

variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

section Bounds

omit [NormedSpace ℝ E] [ProperSpace E]

/-- An `L_1`-type bound: for `ψ` bounded by `C` and vanishing outside a compact `K`,
`∫_Ω |f ψ| ≤ C ‖f‖_{L_p(Ω)} |K|^{1 - 1/p}`. -/
theorem lintegral_eNorm_mul_le (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {Ω K : Set E}
    (hK : IsCompact K) {p : ℝ≥0∞} (hp : 1 ≤ p) {f ψ : E → ℂ}
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) {C : ℝ} (hψC : ∀ z, ‖ψ z‖ ≤ C)
    (hψK : ∀ z ∉ K, ψ z = 0) :
    ∫⁻ z, ‖f z * ψ z‖ₑ ∂(μ.restrict Ω) ≤
      ‖C‖ₑ * (eLpNorm f p (μ.restrict Ω) * μ K ^ (1 - 1 / p.toReal)) := by
  have hpt : ∀ z, ‖f z * ψ z‖ₑ ≤ ‖C‖ₑ * K.indicator (fun z => ‖f z‖ₑ) z := by
    intro z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, eNorm_mul, mul_comm]
      gcongr
      exact (eNorm_le_iff_norm_le.2 ((hψC z).trans (le_abs_self C))).trans
        (by rw [Real.eNorm_eq_ofReal_abs])
    · simp [hψK z hz]
  have : IsFiniteMeasure ((μ.restrict Ω).restrict K) :=
    isFiniteMeasure_restrict.2 ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top).ne
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ eNorm_ne_top, lintegral_indicator hK.measurableSet]
  gcongr
  have hfK : AEStronglyMeasurable f ((μ.restrict Ω).restrict K) := hf.restrict
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hfK
  rw [eLpNorm_one_eq_lintegral_eNorm hfK] at h1
  simp only [ENNReal.toReal_one, div_one] at h1
  refine h1.trans (mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self)
    (ENNReal.rpow_le_rpow ?_ ?_))
  · rw [Measure.restrict_apply_univ]
    exact Measure.restrict_apply_le _ _
  · rw [one_div, sub_nonneg]
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    · exact inv_le_one_of_one_le₀ (by
        simpa using ENNReal.toReal_mono hpt hp)

/-- `f ψ` is integrable on `Ω` for `f ∈ L_p(Ω)`, `p ≥ 1`, and `ψ` bounded and vanishing outside a
compact set. -/
theorem integrable_mul_of_memLp (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {Ω K : Set E}
    (hK : IsCompact K) {p : ℝ≥0∞} (hp : 1 ≤ p) {f ψ : E → ℂ} (hf : MemLp f p (μ.restrict Ω))
    (hψ : Continuous ψ) {C : ℝ} (hψC : ∀ z, ‖ψ z‖ ≤ C) (hψK : ∀ z ∉ K, ψ z = 0) :
    Integrable (fun z => f z * ψ z) (μ.restrict Ω) := by
  refine ⟨hf.aestronglyMeasurable.mul hψ.aestronglyMeasurable, ?_⟩
  refine (lintegral_eNorm_mul_le μ hK hp hf.aestronglyMeasurable hψC hψK).trans_lt ?_
  refine ENNReal.mul_lt_top eNorm_lt_top (ENNReal.mul_lt_top hf.eLpNorm_lt_top ?_)
  refine ENNReal.rpow_lt_top_of_nonneg ?_ hK.measure_lt_top.ne
  rw [one_div, sub_nonneg]
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp
  · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp)

/-- `L_p(Ω)` convergence implies convergence of the integrals against a bounded continuous
function vanishing outside a compact set. -/
theorem tendsto_integral_mul_of_tendsto_eLpNorm (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {Ω K : Set E} (hK : IsCompact K) {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℕ → E → ℂ} {G : E → ℂ}
    (hg : ∀ n, MemLp (g n) p (μ.restrict Ω)) (hG : MemLp G p (μ.restrict Ω))
    (hgG : Tendsto (fun n => eLpNorm (g n - G) p (μ.restrict Ω)) atTop (𝓝 0))
    {ψ : E → ℂ} (hψ : Continuous ψ) {C : ℝ} (hψC : ∀ z, ‖ψ z‖ ≤ C) (hψK : ∀ z ∉ K, ψ z = 0) :
    Tendsto (fun n => ∫ z in Ω, g n z * ψ z ∂μ) atTop (𝓝 (∫ z in Ω, G z * ψ z ∂μ)) := by
  refine tendsto_integral_of_L1 _ (hG.aestronglyMeasurable.mul hψ.aestronglyMeasurable)
    (Eventually.of_forall fun n => integrable_mul_of_memLp μ hK hp (hg n) hψ hψC hψK) ?_
  have hc : μ K ^ (1 - 1 / p.toReal) ≠ ⊤ := by
    refine (ENNReal.rpow_lt_top_of_nonneg ?_ hK.measure_lt_top.ne).ne
    rw [one_div, sub_nonneg]
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp)
  have hup : Tendsto (fun n => ‖C‖ₑ * (eLpNorm (g n - G) p (μ.restrict Ω) *
      μ K ^ (1 - 1 / p.toReal))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hgG (Or.inr hc))
      (Or.inr eNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => bot_le)
    fun n => ?_
  have h := lintegral_eNorm_mul_le μ hK hp
    ((hg n).aestronglyMeasurable.sub hG.aestronglyMeasurable) hψC hψK
  simpa [sub_mul] using h

end Bounds

/-- **Weak derivative of an `L_p` limit along a direction.** If `v n → u` and `w n → u'` in
`L_p(Ω)`, `p ≥ 1`, where `w n` is the continuous derivative of `v n` along `e` in `Ω`, then
`∫_Ω u' φ = -∫_Ω u ∂_e φ` for every `C^1` real function `φ` with compact support in `Ω`. -/
theorem integral_mul_eq_neg_of_tendsto (μ : Measure E) [μ.IsAddRightInvariant]
    [IsFiniteMeasureOnCompacts μ] {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {v w : ℕ → E → ℂ} {u u' : E → ℂ} {e : E}
    (hv : ∀ n, ∀ z ∈ Ω, HasDerivAt (fun s : ℝ => v n (z + s • e)) (w n z) 0)
    (hvc : ∀ n, ContinuousOn (v n) Ω) (hwc : ∀ n, ContinuousOn (w n) Ω)
    (hvL : ∀ n, MemLp (v n) p (μ.restrict Ω)) (hwL : ∀ n, MemLp (w n) p (μ.restrict Ω))
    (hu : MemLp u p (μ.restrict Ω)) (hu' : MemLp u' p (μ.restrict Ω))
    (h1 : Tendsto (fun n => eLpNorm (v n - u) p (μ.restrict Ω)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (w n - u') p (μ.restrict Ω)) atTop (𝓝 0))
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    ∫ z in Ω, u' z * φ z ∂μ = -∫ z in Ω, u z * (fderiv ℝ φ z e : ℂ) ∂μ := by
  have hφc : Continuous fun z => (φ z : ℂ) := Complex.continuous_ofReal.comp hφ.continuous
  have hφ'c : Continuous fun z => (fderiv ℝ φ z e : ℂ) :=
    Complex.continuous_ofReal.comp ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hK0 : ∀ z ∉ tsupport φ, (φ z : ℂ) = 0 := fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hK1 : ∀ z ∉ tsupport φ, (fderiv ℝ φ z e : ℂ) = 0 := fun z hz => by
    simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hz]
  obtain ⟨C0, hC0⟩ := (HasCompactSupport.intro hφs hK0).exists_bound_of_continuous hφc
  obtain ⟨C1, hC1⟩ := (HasCompactSupport.intro hφs hK1).exists_bound_of_continuous hφ'c
  have heq : ∀ n, ∫ z in Ω, w n z * φ z ∂μ = -∫ z in Ω, v n z * (fderiv ℝ φ z e : ℂ) ∂μ :=
    fun n => integral_lineDeriv_mul_eq_neg μ hΩ hφs hφΩ (hv n)
      (fun z _ => hasDerivAt_dir_of_contDiff hφ z e) (hvc n) (hwc n) hφc.continuousOn
      hφ'c.continuousOn fun z hz => by simp [hK0 z hz, hK1 z hz]
  have hA := tendsto_integral_mul_of_tendsto_eLpNorm μ hφs hp hwL hu' h2 hφc hC0 hK0
  have hB := tendsto_integral_mul_of_tendsto_eLpNorm μ hφs hp hvL hu h1 hφ'c hC1 hK1
  simp_rw [heq] at hA
  exact tendsto_nhds_unique hA hB.neg

/-- Two functions in `L_p(Ω)`, `p ≥ 1`, `Ω` open, with the same integrals against all smooth
compactly supported test functions in `Ω`, agree almost everywhere in `Ω`. -/
theorem ae_eq_restrict_of_integral_mul_eq [FiniteDimensional ℝ E] (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : E → ℂ} (hf : MemLp f p (μ.restrict Ω)) (hg : MemLp g p (μ.restrict Ω))
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z in Ω, f z * φ z ∂μ = ∫ z in Ω, g z * φ z ∂μ) :
    f =ᵐ[μ.restrict Ω] g := by
  have hloc : LocallyIntegrableOn (f - g) Ω μ := by
    rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
    intro k hk hkc
    have : IsFiniteMeasure ((μ.restrict Ω).restrict k) := isFiniteMeasure_restrict.2
      ((Measure.restrict_apply_le _ _).trans_lt hkc.measure_lt_top).ne
    have h1 : Integrable (f - g) ((μ.restrict Ω).restrict k) :=
      ((hf.sub hg).restrict k).integrable hp
    rwa [Measure.restrict_restrict_of_subset hk] at h1
  have h0 := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hφs hφΩ => ?_
  · rw [EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [h0] with z hz hzΩ
    exact sub_eq_zero.1 (hz hzΩ)
  · have hφc : Continuous fun z => (φ z : ℂ) := Complex.continuous_ofReal.comp hφ.continuous
    have hK0 : ∀ z ∉ tsupport φ, (φ z : ℂ) = 0 := fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport hz]
    obtain ⟨C, hC⟩ := (HasCompactSupport.intro hφs hK0).exists_bound_of_continuous hφc
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport (fun h => hz (hφΩ h))]]
    simp_rw [Pi.sub_apply, Complex.real_smul, mul_comm (φ _ : ℂ), sub_mul]
    rw [integral_sub (integrable_mul_of_memLp μ hφs hp hf hφc hC hK0)
      (integrable_mul_of_memLp μ hφs hp hg hφc hC hK0), h φ hφ hφs hφΩ, sub_self]

variable {d : ℕ}

/-- Lebesgue measure on `ℝ^{d+1} = ℝ × ℝ^d` is translation invariant. (A theorem, activated
locally with `attribute [local instance]` where needed.) -/
theorem volume_isAddRightInvariant_prod (d : ℕ) :
    (volume : Measure (ℝ × (Fin d → ℝ))).IsAddRightInvariant :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))).IsAddRightInvariant

/-- Lebesgue measure on `ℝ^{d+1} = ℝ × ℝ^d` is an additive Haar measure. -/
theorem volume_isAddHaarMeasure_prod (d : ℕ) :
    (volume : Measure (ℝ × (Fin d → ℝ))).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))).IsAddHaarMeasure

attribute [local instance] volume_isAddRightInvariant_prod

/-- **Krylov, Definition 2.2.1: the Sobolev derivative `∂_t u` is a weak derivative.** For
`u ∈ W^{1,2}_p(Ω)`, `p ≥ 1`, `Ω` open, and a `C^1` test function `φ` with compact support in
`Ω`: `∫_Ω u_t φ = -∫_Ω u ∂_t φ`. -/
theorem IsW12pSobolev.integral_ut_mul {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))}
    (hΩ : IsOpen Ω) {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) :
    ∫ z in Ω, ut z * φ z =
      -∫ z in Ω, u z * (fderiv ℝ φ z ((1 : ℝ), (0 : Fin d → ℝ)) : ℂ) := by
  obtain ⟨hu1, hu2, -, -, v, vt, vx, vxx, hv, hvL, hc1, hc2, -, -⟩ := hu
  exact integral_mul_eq_neg_of_tendsto volume hΩ hp
    (fun n z hz => hasDerivAt_dir_time ((hv n).1 z hz)) (fun n => (hv n).2.2.2.1.2.1)
    (fun n => (hv n).2.2.2.2.1.2.1) (fun n => (hvL n).1) (fun n => (hvL n).2.1) hu1 hu2 hc1 hc2
    hφ hφs hφΩ

/-- **Krylov, Definition 2.2.1: the Sobolev derivative `D_i u` is a weak derivative.**
`∫_Ω (D_i u) φ = -∫_Ω u D_i φ`. -/
theorem IsW12pSobolev.integral_ux_mul {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))}
    (hΩ : IsOpen Ω) {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx) (i : Fin d)
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) :
    ∫ z in Ω, ux i z * φ z =
      -∫ z in Ω, u z * (fderiv ℝ φ z ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) : ℂ) := by
  obtain ⟨hu1, -, hu3, -, v, vt, vx, vxx, hv, hvL, hc1, -, hc3, -⟩ := hu
  exact integral_mul_eq_neg_of_tendsto volume hΩ hp
    (fun n z hz => hasDerivAt_dir_space i ((hv n).2.1 i z hz)) (fun n => (hv n).2.2.2.1.2.1)
    (fun n => ((hv n).2.2.2.2.2.1 i).2.1) (fun n => (hvL n).1) (fun n => (hvL n).2.2.1 i) hu1
    (hu3 i) hc1 (hc3 i) hφ hφs hφΩ

/-- **Krylov, Definition 2.2.1: the Sobolev derivative `D_j D_i u` is a weak derivative.**
`∫_Ω (D_j D_i u) φ = -∫_Ω (D_i u) D_j φ`. -/
theorem IsW12pSobolev.integral_uxx_mul {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))}
    (hΩ : IsOpen Ω) {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    (i j : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) :
    ∫ z in Ω, uxx i j z * φ z =
      -∫ z in Ω, ux i z * (fderiv ℝ φ z ((0 : ℝ), (Pi.single j 1 : Fin d → ℝ)) : ℂ) := by
  obtain ⟨-, -, hu3, hu4, v, vt, vx, vxx, hv, hvL, -, -, hc3, hc4⟩ := hu
  exact integral_mul_eq_neg_of_tendsto volume hΩ hp
    (fun n z hz => hasDerivAt_dir_space j ((hv n).2.2.1 i j z hz))
    (fun n => ((hv n).2.2.2.2.2.1 i).2.1) (fun n => ((hv n).2.2.2.2.2.2 i j).2.1)
    (fun n => (hvL n).2.2.1 i) (fun n => (hvL n).2.2.2 i j) (hu3 i) (hu4 i j) (hc3 i) (hc4 i j)
    hφ hφs hφΩ

/-- **Uniqueness of the Sobolev derivatives** (Krylov, Definition 2.2.1, cf. Definition 1.3.2):
for `Ω` open and `p ≥ 1`, the Sobolev derivatives of `u ∈ W^{1,2}_p(Ω)` are determined
almost everywhere in `Ω` by `u`. -/
theorem IsW12pSobolev.ae_eq {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))}
    (hΩ : IsOpen Ω) {u ut ut' : ℝ × (Fin d → ℝ) → ℂ} {ux ux' : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx uxx' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    (hu' : IsW12pSobolev p Ω u ut' ux' uxx') :
    ut =ᵐ[volume.restrict Ω] ut' ∧ (∀ i, ux i =ᵐ[volume.restrict Ω] ux' i) ∧
      ∀ i j, uxx i j =ᵐ[volume.restrict Ω] uxx' i j := by
  have h1 : ∀ φ : ℝ × (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ → ContDiff ℝ 1 φ :=
    fun φ hφ => hφ.of_le (by exact_mod_cast le_top)
  have hx : ∀ i, ux i =ᵐ[volume.restrict Ω] ux' i := fun i =>
    ae_eq_restrict_of_integral_mul_eq volume hΩ hp (hu.2.2.1 i) (hu'.2.2.1 i)
      fun φ hφ hφs hφΩ => by
        rw [hu.integral_ux_mul hp hΩ i (h1 φ hφ) hφs hφΩ,
          hu'.integral_ux_mul hp hΩ i (h1 φ hφ) hφs hφΩ]
  refine ⟨ae_eq_restrict_of_integral_mul_eq volume hΩ hp hu.2.1 hu'.2.1
    fun φ hφ hφs hφΩ => ?_, hx, fun i j =>
    ae_eq_restrict_of_integral_mul_eq volume hΩ hp (hu.2.2.2.1 i j) (hu'.2.2.2.1 i j)
      fun φ hφ hφs hφΩ => ?_⟩
  · rw [hu.integral_ut_mul hp hΩ (h1 φ hφ) hφs hφΩ, hu'.integral_ut_mul hp hΩ (h1 φ hφ) hφs hφΩ]
  · rw [hu.integral_uxx_mul hp hΩ i j (h1 φ hφ) hφs hφΩ,
      hu'.integral_uxx_mul hp hΩ i j (h1 φ hφ) hφs hφΩ]
    exact congrArg Neg.neg (integral_congr_ae ((hx i).mul EventuallyEq.rfl))

end ReactionDiffusionLib.Krylov

end
