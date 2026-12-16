/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch03.MaximalLp
public import ReactionDiffusionLib.Krylov.Internal.Ch03.Differentiation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Order

/-!
# Krylov, Chapter 3, §1–§2 for complex-valued (and normed-space-valued) functions

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96. By the
notation of the book (p. xv), `𝓛_p(Ω)` is "the set of all Lebesgue measurable complex-valued
functions `f`" with `‖f‖_p < ∞`. The files `Filtration.lean` … `FeffermanStein.lean` treat
real-valued functions; this file and `ComplexFeffermanStein.lean` give the results for
complex-valued functions (for a general real normed space `E` whenever the proof only uses
`|f|`).

* `condAvgV`, `stopAvgV`, `dyadicMaximalV`, `dyadicSharpV`: `f|_n`, `f|_τ`, `𝓜f`, `f^#` for
  `f : Ω → E` (p. 75, p. 78, p. 80 (3)); for `E = ℝ` they are definitionally `condAvgR`,
  `stopAvgR`, `dyadicMaximalR`, `dyadicSharpR` (`condAvgV_real`, …).
* `IsFiltrationOfPartitionsR.lemma_3_1_6_i_complex` (Lemma 3.1.6 (i); `f ≥ 0` in the order of
  `ℂ`, so `f` is real). Lemma 3.1.6 (ii) is about `g ≥ 0`, i.e. a real function, and is
  `lemma_3_1_6_ii` (stated for `g : Ω → ℝ≥0∞`).
* `cor_3_2_1_normed`, `cor_3_2_3_normed`, `thm_3_2_4_normed` (Corollaries 3.2.1, 3.2.3,
  Theorem 3.2.4) for `E`-valued functions, and their `ℂ` forms `…_complex`.
* `ex_3_2_7_complex` (Exercise 3.2.7) for `f : Ω → ℂ`, from the real and imaginary parts.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Krylov, Definition 3.1.4 (ii) (p. 75)** for `E`-valued `f`:
`f|_n(x) = ⨍_{C_n(x)} f(y) μ(dy)`. -/
noncomputable def condAvgV (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (f : Ω → E) (n : ℤ) (x : Ω) :
    E :=
  ⨍ y in partCell C n x, f y ∂μ

/-- **Krylov, Definition 3.1.4 (ii) (p. 75)** for `E`-valued `f`: `f|_τ(x) = f|_{τ(x)}(x)` where
`τ(x) < ∞` and `f|_τ(x) = f(x)` otherwise. -/
noncomputable def stopAvgV (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (f : Ω → E)
    (τ : Ω → WithTop ℤ) (x : Ω) : E :=
  if h : τ x = ⊤ then f x else condAvgV μ C f ((τ x).untop h) x

/-- **Krylov, §3.2:1 (p. 78)** for `E`-valued `f`: `𝓜f(x) = sup_{n<∞} |f|_{|n}(x)`. -/
noncomputable def dyadicMaximalV (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (f : Ω → E) (x : Ω) :
    ℝ≥0∞ :=
  ⨆ n : ℤ, ⨍⁻ y in partCell C n x, ‖f y‖ₑ ∂μ

/-- **Krylov, §3.2, (3) (p. 80)** for `E`-valued `f`:
`f^#(x) = sup_{n<∞} ⨍_{C_n(x)} |f(y) − f|_n(y)| μ(dy)`. -/
noncomputable def dyadicSharpV (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (f : Ω → E) (x : Ω) :
    ℝ≥0∞ :=
  ⨆ n : ℤ, ⨍⁻ y in partCell C n x, ‖f y - condAvgV μ C f n y‖ₑ ∂μ

section Real

variable (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (f : Ω → ℝ)

theorem condAvgV_real : condAvgV μ C f = condAvgR μ C f := rfl

theorem stopAvgV_real : stopAvgV μ C f = stopAvgR μ C f := rfl

theorem dyadicMaximalV_real : dyadicMaximalV μ C f = dyadicMaximalR μ C f := rfl

theorem dyadicSharpV_real : dyadicSharpV μ C f = dyadicSharpR μ C f := rfl

end Real

omit [NormedSpace ℝ E] in
theorem dyadicMaximalV_eq_lMaximal (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (f : Ω → E) :
    dyadicMaximalV μ C f = lMaximal μ C (fun y => ‖f y‖ₑ) := rfl

omit [NormedSpace ℝ E] in
/-- `𝓜f = 𝓜|f|` (p. 78). -/
theorem dyadicMaximalV_eq_dyadicMaximal_norm (μ : Measure Ω) (C : ℤ → Set (Set Ω))
    (f : Ω → E) : dyadicMaximalV μ C f = dyadicMaximalR μ C (fun y => ‖f y‖) := by
  funext x
  simp only [dyadicMaximalV, dyadicMaximalR, eNorm_norm]

/-- `|⨍_s f| ≤ ⨍_s |f|` for `E`-valued `f`. -/
theorem eNorm_setAverage_le_setLAverage (μ : Measure Ω) (s : Set Ω) (f : Ω → E) :
    ‖⨍ y in s, f y ∂μ‖ₑ ≤ ⨍⁻ y in s, ‖f y‖ₑ ∂μ := by
  have hinv : ‖(μ.real s)⁻¹‖ₑ ≤ (μ s)⁻¹ := by
    rcases eq_or_ne (μ s) ∞ with htop | htop
    · simp [Measure.real, htop]
    rcases eq_or_ne (μ s) 0 with h0 | h0
    · simp [Measure.real, h0]
    rw [Real.eNorm_of_nonneg (inv_nonneg.2 measureReal_nonneg), measureReal_def,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_toReal htop]
  rw [setAverage_eq, setLAverage_eq, eNorm_smul, ENNReal.div_eq_inv_mul]
  exact mul_le_mul' hinv (eNorm_integral_le_lintegral_eNorm _)

theorem eNorm_condAvgV_le {μ : Measure Ω} {C : ℤ → Set (Set Ω)} (f : Ω → E) (n : ℤ) (x : Ω) :
    ‖condAvgV μ C f n x‖ₑ ≤ cellLAvg μ C (fun y => ‖f y‖ₑ) n x :=
  eNorm_setAverage_le_setLAverage μ _ f

/-- For a real `g`, `(g : ℂ)|_n = (g|_n : ℂ)`. -/
theorem condAvgV_ofReal (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (g : Ω → ℝ) (n : ℤ) (x : Ω) :
    condAvgV μ C (fun y => (g y : ℂ)) n x = (condAvgR μ C g n x : ℂ) := by
  simp only [condAvgV, condAvgR, setAverage_eq, integral_complex_ofReal, Complex.real_smul,
    smul_eq_mul, Complex.ofReal_mul]

theorem stopAvgV_ofReal (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (g : Ω → ℝ)
    (τ : Ω → WithTop ℤ) (x : Ω) :
    stopAvgV μ C (fun y => (g y : ℂ)) τ x = (stopAvgR μ C g τ x : ℂ) := by
  unfold stopAvgV stopAvgR
  split_ifs
  · rfl
  · exact condAvgV_ofReal μ C g _ x

namespace IsFiltrationOfPartitionsR

variable {μ : Measure Ω} {L : Set (Ω → ℝ)} {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0}
  (h : IsFiltrationOfPartitionsR μ L C N₀)
include h

theorem measurable_condAvgV [MeasurableSpace E] (f : Ω → E) (n : ℤ) :
    Measurable (condAvgV μ C f n) :=
  h.measurable_of_partCell n fun x y hy => by
    simp only [condAvgV, h.partCell_eq_of_mem_partCell hy]

omit [NormedSpace ℝ E] in
theorem measurable_dyadicMaximalV (f : Ω → E) : Measurable (dyadicMaximalV μ C f) :=
  Measurable.iSup fun n => h.measurable_cellLAvg (fun y => ‖f y‖ₑ) n

theorem measurable_dyadicSharpV (f : Ω → E) : Measurable (dyadicSharpV μ C f) := by
  refine Measurable.iSup fun n => h.measurable_of_partCell n fun x y hy => ?_
  simp only [h.partCell_eq_of_mem_partCell hy]

/-- `(f|_n)(x)` for `f : Ω → ℂ` integrable on the cells, in terms of the real and imaginary
parts. -/
theorem condAvgV_eq_re_add_im {f : Ω → ℂ}
    (hf : ∀ A, MeasurableSet A → μ A < ∞ → IntegrableOn f A μ) (n : ℤ) (x : Ω) :
    condAvgV μ C f n x = (condAvgR μ C (fun y => (f y).re) n x : ℂ) +
      (condAvgR μ C (fun y => (f y).im) n x : ℂ) * Complex.I := by
  have hint := hf _ (h.measurableSet_partCell n x) (h.measure_lt_top n _ (h.partCell_mem n x))
  have h1 : (∫ y in partCell C n x, f y ∂μ).re = ∫ y in partCell C n x, (f y).re ∂μ :=
    (integral_re hint).symm
  have h2 : (∫ y in partCell C n x, f y ∂μ).im = ∫ y in partCell C n x, (f y).im ∂μ :=
    (integral_im hint).symm
  apply Complex.ext
  · simp [condAvgV, condAvgR, setAverage_eq, h1]
  · simp [condAvgV, condAvgR, setAverage_eq, h2]

open scoped ComplexOrder in
/-- **Krylov, Lemma 3.1.6 (i) (p. 75)**, complex-valued form. "Let `f ∈ 𝓛_{1,loc}(Ω)`, `f ≥ 0`,
and let `τ` be a stopping time. Then `∫_Ω f|_τ(x) I_{τ<∞} μ(dx) = ∫_Ω f(x) I_{τ<∞} μ(dx)`, (1)
`∫_Ω f|_τ(x) μ(dx) = ∫_Ω f(x) μ(dx)`. (2)"

For `f : Ω → ℂ`, `f ≥ 0` (the order of `ℂ`, `ComplexOrder`) means that `f` is real and
nonnegative; then `f|_τ` is real and nonnegative as well, and the integrals of `f|_τ` and `f`
are the lower integrals of `ENNReal.ofReal` of the real parts. -/
theorem lemma_3_1_6_i_complex {τ : Ω → WithTop ℤ} (hτ : IsStoppingTime C τ) {f : Ω → ℂ}
    (hf : ∀ A, MeasurableSet A → μ A < ∞ → IntegrableOn f A μ) (hf0 : 0 ≤ f) :
    ∫⁻ x in {x | τ x ≠ ⊤}, ENNReal.ofReal (stopAvgV μ C f τ x).re ∂μ =
        ∫⁻ x in {x | τ x ≠ ⊤}, ENNReal.ofReal (f x).re ∂μ ∧
      ∫⁻ x, ENNReal.ofReal (stopAvgV μ C f τ x).re ∂μ = ∫⁻ x, ENNReal.ofReal (f x).re ∂μ := by
  have hfre : f = fun y => ((f y).re : ℂ) := funext fun y =>
    Complex.ext rfl (by simpa using ((Complex.nonneg_iff.1 (hf0 y)).2).symm)
  have hst : ∀ x, (stopAvgV μ C f τ x).re = stopAvgR μ C (fun y => (f y).re) τ x := fun x => by
    have hsame : stopAvgV μ C f τ x = stopAvgV μ C (fun y => ((f y).re : ℂ)) τ x := by
      rw [← hfre]
    rw [hsame, stopAvgV_ofReal, Complex.ofReal_re]
  simp_rw [hst]
  exact h.lemma_3_1_6_i hτ (fun A hA hA' => (hf A hA hA').re)
    fun y => (Complex.nonneg_iff.1 (hf0 y)).1

omit [NormedSpace ℝ E] in
/-- **Krylov, Corollary 3.2.1 (p. 78)** (maximal inequality) for `E`-valued `g`:
`|{x : 𝓜g(x) > λ}| ≤ λ⁻¹ ∫_Ω |g(x)| I_{𝓜g>λ} μ(dx)` (`𝓜g = 𝓜|g|`). -/
theorem cor_3_2_1_normed {g : Ω → E} (hg : Integrable g μ) {lam : ℝ} (hlam : 0 < lam) :
    μ {x | ENNReal.ofReal lam < dyadicMaximalV μ C g x} ≤
      (ENNReal.ofReal lam)⁻¹ *
        ∫⁻ x in {x | ENNReal.ofReal lam < dyadicMaximalV μ C g x}, ‖g x‖ₑ ∂μ := by
  have := h.cor_3_2_1 hg.norm hlam
  simp only [eNorm_norm] at this
  rwa [dyadicMaximalV_eq_dyadicMaximal_norm]

/-- **Krylov, Corollary 3.2.1 (p. 78)** for `g : Ω → ℂ`. -/
theorem cor_3_2_1_complex {g : Ω → ℂ} (hg : Integrable g μ) {lam : ℝ} (hlam : 0 < lam) :
    μ {x | ENNReal.ofReal lam < dyadicMaximalV μ C g x} ≤
      (ENNReal.ofReal lam)⁻¹ *
        ∫⁻ x in {x | ENNReal.ofReal lam < dyadicMaximalV μ C g x}, ‖g x‖ₑ ∂μ :=
  h.cor_3_2_1_normed hg hlam

omit [NormedSpace ℝ E] in
/-- **Krylov, Corollary 3.2.3 (p. 78)** for `E`-valued `g ∈ 𝓛₁(Ω)`:
`‖𝓜g‖_{𝓛_p(Ω)} ≤ q‖g‖_{𝓛_p(Ω)}`, `q = p/(p − 1)`. -/
theorem cor_3_2_3_normed [SigmaFinite μ] {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {g : Ω → E}
    (hg : Integrable g μ) :
    eLpNorm (dyadicMaximalV μ C g) p μ ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) * eLpNorm g p μ := by
  have := h.cor_3_2_3 hp hp' hg.norm
  rwa [eLpNorm_norm _ hg.aestronglyMeasurable, ← dyadicMaximalV_eq_dyadicMaximal_norm] at this

/-- **Krylov, Corollary 3.2.3 (p. 78)** for `g : Ω → ℂ`. -/
theorem cor_3_2_3_complex [SigmaFinite μ] {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {g : Ω → ℂ}
    (hg : Integrable g μ) :
    eLpNorm (dyadicMaximalV μ C g) p μ ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) * eLpNorm g p μ :=
  h.cor_3_2_3_normed hp hp' hg

omit [NormedSpace ℝ E] in
/-- **Krylov, Theorem 3.2.4 (p. 79)** for `E`-valued `g ∈ 𝓛_p(Ω)`:
`‖𝓜g‖_{𝓛_p(Ω)} ≤ q‖g‖_{𝓛_p(Ω)}`, `q = p/(p − 1)`. -/
theorem thm_3_2_4_normed [SigmaFinite μ] {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {g : Ω → E}
    (hg : MemLp g p μ) :
    eLpNorm (dyadicMaximalV μ C g) p μ ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) * eLpNorm g p μ := by
  have := h.thm_3_2_4 hp hp' hg.norm
  rwa [eLpNorm_norm _ hg.aestronglyMeasurable, ← dyadicMaximalV_eq_dyadicMaximal_norm] at this

/-- **Krylov, Theorem 3.2.4 (p. 79)** for `g : Ω → ℂ`. -/
theorem thm_3_2_4_complex [SigmaFinite μ] {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {g : Ω → ℂ}
    (hg : MemLp g p μ) :
    eLpNorm (dyadicMaximalV μ C g) p μ ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) * eLpNorm g p μ :=
  h.thm_3_2_4_normed hp hp' hg

omit h in
/-- `|f| ≤ 𝓜f` a.e. once `f|_n → f` a.e. (`E`-valued `f`). -/
theorem ae_eNorm_le_dyadicMaximalV {f : Ω → E}
    (hf : ∀ᵐ x ∂μ, Tendsto (fun n => condAvgV μ C f n x) atTop (𝓝 (f x))) :
    ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ dyadicMaximalV μ C f x := by
  filter_upwards [hf] with x hx
  refine le_of_tendsto (hx.eNorm) (Eventually.of_forall fun n => ?_)
  exact (eNorm_condAvgV_le f n x).trans (le_iSup (fun n => cellLAvg μ C _ n x) n)

/-- **Krylov, Exercise* 3.2.7 (p. 80)** for `f : Ω → ℂ`. "Let `f ∈ 𝓛_{1,loc}(Ω)`. Prove the
Lebesgue differentiating theorem: `f|_n → f` `μ`-almost everywhere. Conclude that `|f| ≤ 𝓜f`
almost everywhere." Proved from the real case (`ex_3_2_7`) for `Re f` and `Im f`. -/
theorem ex_3_2_7_complex {f : Ω → ℂ}
    (hf : ∀ A, MeasurableSet A → μ A < ∞ → IntegrableOn f A μ) :
    (∀ᵐ x ∂μ, Tendsto (fun n => condAvgV μ C f n x) atTop (𝓝 (f x))) ∧
      ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ dyadicMaximalV μ C f x := by
  have hre := (h.ex_3_2_7 (f := fun y => (f y).re) fun A hA hA' => (hf A hA hA').re).1
  have him := (h.ex_3_2_7 (f := fun y => (f y).im) fun A hA hA' => (hf A hA hA').im).1
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => condAvgV μ C f n x) atTop (𝓝 (f x)) := by
    filter_upwards [hre, him] with x h1 h2
    simp_rw [h.condAvgV_eq_re_add_im hf]
    have := ((Complex.continuous_ofReal.tendsto _).comp h1).add
      (((Complex.continuous_ofReal.tendsto _).comp h2).mul_const Complex.I)
    simpa [Function.comp_def, Complex.re_add_im] using this
  exact ⟨hlim, ae_eNorm_le_dyadicMaximalV hlim⟩

end IsFiltrationOfPartitionsR

end ReactionDiffusionLib.Krylov

end
