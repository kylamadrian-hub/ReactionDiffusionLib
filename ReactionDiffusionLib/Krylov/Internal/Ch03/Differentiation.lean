/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch03.Stopping

/-!
# Krylov, Exercise* 3.2.7: Lebesgue differentiation along a filtration of partitions

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Ch. 3,
p. 80, with the hint on p. 91: "It suffices to concentrate on `f ∈ 𝓛₁(Ω)`. Then observe that
for any `g ∈ 𝕃` we have `lim sup |f|_n − f| ≤ lim sup |(f − g)|_n| + |f − g| ≤ 𝓜(f − g) + |f − g|`.
After that use Corollary 2.1 and the freedom of choice of `g`."

The standing assumption that `𝕃` is a dense subset of `𝓛₁(Ω)` is part of
`IsFiltrationOfPartitionsR` (fields `integrable_of_mem` and `dense`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : Set (Ω → ℝ)}
  {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0}

namespace IsFiltrationOfPartitionsR

variable (h : IsFiltrationOfPartitionsR μ L C N₀)
include h

omit h in
theorem condAvg_sub {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (n : ℤ) (x : Ω) :
    condAvgR μ C f n x - condAvgR μ C g n x = condAvgR μ C (f - g) n x := by
  simp only [condAvgR]
  rw [setAverage_sub hf.integrableOn hg.integrableOn]

/-- The bad set `{x : ¬ (|f|_n(x) − f(x)| ≤ ε eventually)}` is null (`f ∈ 𝓛₁`). -/
theorem measure_bad_eq_zero {f : Ω → ℝ} (hf : Integrable f μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    μ {x | ¬ ∀ᶠ n in atTop, edist (condAvgR μ C f n x) (f x) ≤ ε} = 0 := by
  set B := {x | ¬ ∀ᶠ n in atTop, edist (condAvgR μ C f n x) (f x) ≤ ε}
  set e := ε / 3
  have he : e ≠ 0 := by simp [e, hε]
  have key : ∀ g ∈ L, e * μ B ≤ 2 * ∫⁻ x, ‖f x - g x‖ₑ ∂μ := by
    intro g hgL
    have hg := h.integrable_of_mem g hgL
    have hfg : Integrable (f - g) μ := hf.sub hg
    set D : Ω → ℝ≥0∞ := fun y => ‖(f - g) y‖ₑ
    have hD1 : ∫⁻ y, D y ∂μ ≠ ∞ := hfg.2.ne
    set Ng := {x | ¬ Tendsto (fun n => condAvgR μ C g n x) atTop (𝓝 (g x))}
    have hNg : μ Ng = 0 := by
      simpa [Ng, condAvgR, ae_iff] using h.ae_tendsto g hgL
    have hsub : B ⊆ Ng ∪ {x | e < lMaximal μ C D x} ∪ {x | e ≤ D x} := by
      intro x hx
      by_contra hcon
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le, not_not, Ng] at hcon
      obtain ⟨⟨hconv, hM⟩, hD⟩ := hcon
      have hev : ∀ᶠ n in atTop, edist (condAvgR μ C g n x) (g x) ≤ e :=
        ENNReal.tendsto_nhds_zero.1 (tendsto_iff_edist_tendsto_0.1 hconv) e (pos_iff_ne_zero.2 he)
      refine hx (hev.mono fun n hn => ?_)
      calc edist (condAvgR μ C f n x) (f x)
          ≤ edist (condAvgR μ C f n x) (condAvgR μ C g n x) + edist (condAvgR μ C g n x) (g x) +
              edist (g x) (f x) := edist_triangle4 _ _ _ _
        _ ≤ e + e + e := by
            gcongr
            · rw [eDist_eq_eNorm_sub, condAvg_sub hf hg]
              exact (enorm_condAvg_le _ n x).trans ((le_iSup _ n).trans hM)
            · rw [eDist_eq_eNorm_sub, ← eNorm_neg, neg_sub]
              exact hD.le
        _ = ε := ENNReal.add_thirds ε
    have hM : e * μ {x | e < lMaximal μ C D x} ≤ ∫⁻ y, D y ∂μ :=
      (h.mul_measure_lt_lMaximal_le (h.tendsto_cellLAvg_of_lintegral_ne_top hD1) he).trans
        (setLIntegral_le_lintegral _ _)
    have hC : e * μ {x | e ≤ D x} ≤ ∫⁻ y, D y ∂μ :=
      mul_meas_ge_le_lintegral₀ hfg.aestronglyMeasurable.eNorm e
    calc e * μ B ≤ e * (μ Ng + μ {x | e < lMaximal μ C D x} + μ {x | e ≤ D x}) := by
          gcongr
          exact (measure_mono hsub).trans
            ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
      _ ≤ ∫⁻ y, D y ∂μ + ∫⁻ y, D y ∂μ := by
          rw [hNg, zero_add, mul_add]
          exact add_le_add hM hC
      _ = 2 * ∫⁻ x, ‖f x - g x‖ₑ ∂μ := by rw [two_mul]; rfl
  have hzero : e * μ B = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
    obtain ⟨g, hgL, hg⟩ := h.dense f hf (δ / 2) (by simpa using hδ.ne')
    calc e * μ B ≤ 2 * ∫⁻ x, ‖f x - g x‖ₑ ∂μ := key g hgL
      _ ≤ 2 * (δ / 2) := by gcongr
      _ = 0 + δ := by rw [zero_add, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  exact (mul_eq_zero.1 hzero).resolve_left he

/-- Lebesgue differentiation for `f ∈ 𝓛₁(Ω)`: `f|_n → f` `μ`-a.e. -/
theorem ae_tendsto_condAvg_of_integrable {f : Ω → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => condAvgR μ C f n x) atTop (𝓝 (f x)) := by
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ,
      ∀ᶠ n in atTop, edist (condAvgR μ C f n x) (f x) ≤ (k : ℝ≥0∞)⁻¹ := by
    refine ae_all_iff.2 fun k => ?_
    rw [ae_iff]
    exact h.measure_bad_eq_zero hf (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
  filter_upwards [hall] with x hx
  refine tendsto_iff_edist_tendsto_0.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  exact (hx k).mono fun n hn => hn.trans hk.le

/-- **Krylov, Exercise* 3.2.7 (p. 80).** "Let `f ∈ 𝓛_{1,loc}(Ω)`. Prove the Lebesgue
differentiating theorem: `f|_n → f` `μ`-almost everywhere. Conclude that `|f| ≤ 𝓜f` almost
everywhere."

`f ∈ 𝓛_{1,loc}(Ω)` means `f I_A ∈ 𝓛₁(Ω)` for every `A ∈ 𝓕⁰` (p. 73). -/
theorem ex_3_2_7 {f : Ω → ℝ}
    (hf : ∀ A, MeasurableSet A → μ A < ∞ → IntegrableOn f A μ) :
    (∀ᵐ x ∂μ, Tendsto (fun n => condAvgR μ C f n x) atTop (𝓝 (f x))) ∧
      ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ dyadicMaximalR μ C f x := by
  have hloc : ∀ᵐ x ∂μ, Tendsto (fun n => condAvgR μ C f n x) atTop (𝓝 (f x)) := by
    have hcount : Countable (C 0) := (h.countable 0).to_subtype
    have hA : ∀ A : C 0, ∀ᵐ x ∂μ, x ∈ (A : Set Ω) →
        Tendsto (fun n => condAvgR μ C f n x) atTop (𝓝 (f x)) := by
      rintro ⟨A, hA⟩
      have hmA := h.measurableSet 0 A hA
      have hint : Integrable (A.indicator f) μ :=
        (integrable_indicator_iff hmA).2 (hf A hmA (h.measure_lt_top 0 A hA))
      filter_upwards [h.ae_tendsto_condAvg_of_integrable hint] with x hx hxA
      rw [indicator_of_mem hxA] at hx
      refine hx.congr' (eventually_atTop.2 ⟨0, fun n hn => ?_⟩)
      have hsub : partCell C n x ⊆ A := by
        rw [← h.partCell_eq_of_mem hA hxA]
        exact h.partCell_subset_of_le hn x
      simp only [condAvgR, setAverage_eq, setIntegral_indicator hmA,
        inter_eq_left.2 hsub]
    filter_upwards [ae_all_iff.2 hA] with x hx
    exact hx ⟨partCell C 0 x, h.partCell_mem 0 x⟩ (h.mem_partCell 0 x)
  refine ⟨hloc, ?_⟩
  filter_upwards [hloc] with x hx
  refine le_of_tendsto (hx.eNorm) (Eventually.of_forall fun n => ?_)
  exact (enorm_condAvg_le f n x).trans (le_iSup (fun n => cellLAvg μ C _ n x) n)

end IsFiltrationOfPartitionsR

end ReactionDiffusionLib.Krylov

end
