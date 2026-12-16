/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsFiltrationOfPartitions
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.StopAvg
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicMaximal
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicSharp
public import ReactionDiffusionLib.Krylov.Internal.Ch03.ComplexMaximal

/-!
# Bridges between the public and the internal filtrations of partitions (Krylov, Ch. 3)

The public `IsFiltrationOfPartitions μ L C N₀` (Definition 3.1.1, `𝕃 = L` a set of
complex-valued functions) and the internal `IsFiltrationOfPartitionsR μ L' C N₀` (real-valued
`𝕃 = L'`) are related as follows.

* `IsFiltrationOfPartitions.toR`: a public filtration is an internal one with
  `L' = reSet L`, the real parts of the elements of `L`.
* `IsFiltrationOfPartitionsR.toComplex`: an internal filtration with `𝕃 = L'` is a public one
  for any `L` whose real and imaginary parts lie in `L'` and which contains `g₁ + i g₂` for
  `g₁, g₂ ∈ L'` (e.g. `L = C_c`, `L' = C_c`).
* `condAvg`, `stopAvg`, `dyadicMaximal`, `dyadicSharp` (public) are definitionally the
  internal `condAvgV`, `stopAvgV`, `dyadicMaximalV`, `dyadicSharpV` at `E = ℂ`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

theorem condAvg_eq_condAvgV (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (f : Ω → ℂ) :
    condAvg μ C f = condAvgV μ C f := rfl

theorem stopAvg_eq_stopAvgV (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (f : Ω → ℂ)
    (τ : Ω → WithTop ℤ) : stopAvg μ C f τ = stopAvgV μ C f τ := rfl

theorem dyadicMaximal_eq_dyadicMaximalV (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (f : Ω → ℂ) :
    dyadicMaximal μ C f = dyadicMaximalV μ C f := rfl

theorem dyadicSharp_eq_dyadicSharpV (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (f : Ω → ℂ) :
    dyadicSharp μ C f = dyadicSharpV μ C f := rfl

/-- The real parts of the elements of `L`. -/
def reSet (L : Set (Ω → ℂ)) : Set (Ω → ℝ) :=
  (fun f x => (f x).re) '' L

theorem re_setAverage {μ : Measure Ω} {s : Set Ω} {f : Ω → ℂ} (hf : IntegrableOn f s μ) :
    (⨍ x in s, f x ∂μ).re = ⨍ x in s, (f x).re ∂μ := by
  rw [setAverage_eq, setAverage_eq, Complex.smul_re]
  exact congrArg _ (integral_re hf).symm

theorem im_setAverage {μ : Measure Ω} {s : Set Ω} {f : Ω → ℂ} (hf : IntegrableOn f s μ) :
    (⨍ x in s, f x ∂μ).im = ⨍ x in s, (f x).im ∂μ := by
  rw [setAverage_eq, setAverage_eq, Complex.smul_im]
  exact congrArg _ (integral_im hf).symm

theorem enorm_re_le_enorm (z : ℂ) : ‖z.re‖ₑ ≤ ‖z‖ₑ := by
  rw [eNorm_le_iff_norm_le, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm z

theorem enorm_im_le_enorm (z : ℂ) : ‖z.im‖ₑ ≤ ‖z‖ₑ := by
  rw [eNorm_le_iff_norm_le, Real.norm_eq_abs]
  exact Complex.abs_im_le_norm z

theorem enorm_le_enorm_re_add_enorm_im (z : ℂ) : ‖z‖ₑ ≤ ‖z.re‖ₑ + ‖z.im‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
    (norm_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (Complex.norm_le_abs_re_add_abs_im z)

variable {μ : Measure Ω} {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0}

/-- A public filtration of partitions (complex `𝕃 = L`) is an internal one with `𝕃 = reSet L`. -/
theorem IsFiltrationOfPartitions.toR {L : Set (Ω → ℂ)}
    (h : IsFiltrationOfPartitions μ L C N₀) : IsFiltrationOfPartitionsR μ (reSet L) C N₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine
    { countable := h1
      pairwiseDisjoint := h2
      exists_mem := h3
      measurableSet := fun n A hA => (h4 n A hA).1
      measure_lt_top := fun n A hA => (h4 n A hA).2
      integrable_of_mem := ?_
      dense := ?_
      tendsto_iInf := h7
      ae_tendsto := ?_
      exists_superset := h9
      measure_le := h10 }
  · rintro _ ⟨f, hf, rfl⟩
    exact (h5 f hf).re
  · intro g hg δ hδ
    obtain ⟨f, hf, hlt⟩ := h6 (fun x => (g x : ℂ)) hg.ofReal δ hδ
    refine ⟨_, ⟨f, hf, rfl⟩, lt_of_le_of_lt (lintegral_mono fun x => ?_) hlt⟩
    have : g x - (f x).re = ((g x : ℂ) - f x).re := by simp
    rw [this]
    exact enorm_re_le_enorm _
  · rintro _ ⟨f, hf, rfl⟩
    filter_upwards [h8 f hf] with x hx
    have := (Complex.continuous_re.tendsto _).comp hx
    simpa only [Function.comp_def, re_setAverage (h5 f hf).integrableOn] using this

/-- An internal filtration of partitions with `𝕃 = L'` is a public one with a complex `𝕃 = L`
whose real and imaginary parts lie in `L'` and which contains `g₁ + i g₂` for `g₁, g₂ ∈ L'`. -/
theorem IsFiltrationOfPartitionsR.toComplex {L' : Set (Ω → ℝ)}
    (h : IsFiltrationOfPartitionsR μ L' C N₀) (L : Set (Ω → ℂ))
    (hre : ∀ f ∈ L, (fun x => (f x).re) ∈ L' ∧ (fun x => (f x).im) ∈ L')
    (hmk : ∀ g₁ ∈ L', ∀ g₂ ∈ L', (fun x => (g₁ x : ℂ) + (g₂ x : ℂ) * Complex.I) ∈ L) :
    IsFiltrationOfPartitions μ L C N₀ := by
  have hint : ∀ f ∈ L, Integrable f μ := fun f hf =>
    Integrable.re_im_iff.1
      ⟨h.integrable_of_mem _ (hre f hf).1, h.integrable_of_mem _ (hre f hf).2⟩
  refine ⟨h.countable, h.pairwiseDisjoint, h.exists_mem,
    fun n A hA => ⟨h.measurableSet n A hA, h.measure_lt_top n A hA⟩, hint, ?_, h.tendsto_iInf,
    ?_, h.exists_superset, h.measure_le⟩
  · intro f hf δ hδ
    have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
    obtain ⟨g₁, hg₁, hlt₁⟩ := h.dense _ hf.re _ hδ2
    obtain ⟨g₂, hg₂, hlt₂⟩ := h.dense _ hf.im _ hδ2
    refine ⟨_, hmk g₁ hg₁ g₂ hg₂, ?_⟩
    calc ∫⁻ x, ‖f x - ((g₁ x : ℂ) + (g₂ x : ℂ) * Complex.I)‖ₑ ∂μ
        ≤ ∫⁻ x, (‖(f x).re - g₁ x‖ₑ + ‖(f x).im - g₂ x‖ₑ) ∂μ := by
          refine lintegral_mono fun x => ?_
          refine (enorm_le_enorm_re_add_enorm_im _).trans (le_of_eq ?_)
          simp
      _ = ∫⁻ x, ‖(f x).re - g₁ x‖ₑ ∂μ + ∫⁻ x, ‖(f x).im - g₂ x‖ₑ ∂μ :=
          lintegral_add_left' ((hf.re.sub (h.integrable_of_mem _ hg₁)).aemeasurable.eNorm) _
      _ < δ / 2 + δ / 2 := ENNReal.add_lt_add hlt₁ hlt₂
      _ = δ := ENNReal.add_halves δ
  · intro f hf
    have hre' := h.ae_tendsto _ (hre f hf).1
    have him' := h.ae_tendsto _ (hre f hf).2
    have hfi : ∀ A, MeasurableSet A → μ A < ∞ → IntegrableOn f A μ :=
      fun A _ _ => (hint f hf).integrableOn
    filter_upwards [hre', him'] with x h1 h2
    have key : ∀ n, ⨍ y in partCell C n x, f y ∂μ = condAvgV μ C f n x := fun _ => rfl
    simp_rw [key, h.condAvgV_eq_re_add_im hfi]
    have := ((Complex.continuous_ofReal.tendsto _).comp h1).add
      (((Complex.continuous_ofReal.tendsto _).comp h2).mul_const Complex.I)
    simpa [Function.comp_def, Complex.re_add_im, condAvgR] using this

end ReactionDiffusionLib.Krylov

end
