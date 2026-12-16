/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.LpComp
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Time-dependent changes of the space variables: hypotheses and `L_p` bounds

Time-dependent change of variables. `Ψ(t, x) = (t, Φ(t, x))` (`timeMap`), where the family
`Φ(t, ·)` satisfies (`IsC11Family Φ DΦ Φt K L M H`):

* `Φ(t, ·)` has derivative `DΦ(t, x)`, `‖DΦ‖ ≤ M`, `DΦ(t, ·)` is `K`-Lipschitz, and
  `(t, x) ↦ DΦ(t, x)` is continuous;
* `Φ(t, ·)` is `L`-antilipschitz (uniformly in `t`);
* `Φ` is `H`-Lipschitz in `t`, with time derivative `Φt` almost everywhere, `Φt` measurable,
  `‖Φt‖ ≤ H`.

Results: `Ψ` is continuous (`IsC11Family.continuous_timeMap`), the push-forward of Lebesgue
measure is at most `L^d` times Lebesgue measure (slice-wise in `t`, `map_timeMap_le`), and
`‖f ∘ Ψ‖_{L_p(Ψ⁻¹Ω)} ≤ L^{d/p}‖f‖_{L_p(Ω)}` (`IsC11Family.eLpNorm_comp_le`).

## References

* See also L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  revised ed., CRC Press, 2015.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Hypotheses on a time-dependent `C^{1,1}` family of changes of the space variables. -/
structure IsC11Family (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (K L : ℝ≥0) (M H : ℝ) : Prop where
  /-- `D_xΦ(t, x) = DΦ t x`. -/
  hasFDerivAt : ∀ t x, HasFDerivAt (Φ t) (DΦ t x) x
  /-- `D_xΦ(t, ·)` is `K`-Lipschitz. -/
  lipschitz_deriv : ∀ t, LipschitzWith K (DΦ t)
  /-- `‖D_xΦ‖ ≤ M`. -/
  norm_deriv_le : ∀ t x, ‖DΦ t x‖ ≤ M
  /-- `D_xΦ` is jointly continuous. -/
  continuous_deriv : Continuous fun z : ℝ × (Fin d → ℝ) => DΦ z.1 z.2
  /-- `Φ(t, ·)` is `L`-antilipschitz. -/
  antilipschitz : ∀ t, AntilipschitzWith L (Φ t)
  /-- `Φ` is `H`-Lipschitz in `t`. -/
  lip_time : ∀ t t' x, ‖Φ t x - Φ t' x‖ ≤ H * |t - t'|
  /-- `∂_tΦ = Φt` almost everywhere. -/
  hasDerivAt_time : ∀ᵐ z : ℝ × (Fin d → ℝ),
    HasDerivAt (fun s => Φ s z.2) (Φt z.1 z.2) z.1
  /-- `Φt` is measurable. -/
  measurable_time : Measurable fun z : ℝ × (Fin d → ℝ) => Φt z.1 z.2
  /-- `‖Φt‖ ≤ H`. -/
  norm_time_le : ∀ t x, ‖Φt t x‖ ≤ H

/-- `Ψ(t, x) = (t, Φ(t, x))`. -/
def timeMap (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) :=
  (z.1, Φ z.1 z.2)

namespace IsC11Family

variable {Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {K L : ℝ≥0} {M H : ℝ}

theorem M_nonneg (h : IsC11Family Φ DΦ Φt K L M H) : 0 ≤ M :=
  (norm_nonneg _).trans (h.norm_deriv_le 0 0)

theorem H_nonneg (h : IsC11Family Φ DΦ Φt K L M H) : 0 ≤ H :=
  (norm_nonneg _).trans (h.norm_time_le 0 0)

/-- `Φ(t, ·)` is `M`-Lipschitz. -/
theorem norm_sub_le (h : IsC11Family Φ DΦ Φt K L M H) (t : ℝ) (x y : Fin d → ℝ) :
    ‖Φ t x - Φ t y‖ ≤ M * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (h.hasFDerivAt t x).differentiableAt)
    (fun x _ => by rw [(h.hasFDerivAt t x).fderiv]; exact h.norm_deriv_le t x)
    (mem_univ _) (mem_univ _)

theorem continuous_timeMap (h : IsC11Family Φ DΦ Φt K L M H) : Continuous (timeMap Φ) := by
  refine continuous_fst.prodMk ?_
  rw [Metric.continuous_iff]
  intro z ε hε
  set c := H + M + 1
  have hc : 0 < c := by linarith [h.H_nonneg, h.M_nonneg]
  refine ⟨ε / c, div_pos hε hc, fun w hw => ?_⟩
  rw [dist_eq_norm]
  have hw' : ‖w - z‖ < ε / c := by rwa [dist_eq_norm] at hw
  have h1 : |w.1 - z.1| ≤ ‖w - z‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le (w - z)
  have h2 : ‖w.2 - z.2‖ ≤ ‖w - z‖ := by simpa using norm_snd_le (w - z)
  calc ‖Φ w.1 w.2 - Φ z.1 z.2‖ ≤ ‖Φ w.1 w.2 - Φ z.1 w.2‖ + ‖Φ z.1 w.2 - Φ z.1 z.2‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ H * |w.1 - z.1| + M * ‖w.2 - z.2‖ :=
        add_le_add (h.lip_time _ _ _) (h.norm_sub_le _ _ _)
    _ ≤ H * ‖w - z‖ + M * ‖w - z‖ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 h.H_nonneg)
          (mul_le_mul_of_nonneg_left h2 h.M_nonneg)
    _ ≤ c * ‖w - z‖ := by nlinarith [norm_nonneg (w - z)]
    _ < c * (ε / c) := mul_lt_mul_of_pos_left hw' hc
    _ = ε := by field_simp

theorem measurable_timeMap (h : IsC11Family Φ DΦ Φt K L M H) : Measurable (timeMap Φ) :=
  h.continuous_timeMap.measurable

/-- The push-forward of Lebesgue measure under `Ψ` is at most `L^d` times Lebesgue measure. -/
theorem map_timeMap_le (h : IsC11Family Φ DΦ Φt K L M H) :
    Measure.map (timeMap Φ) volume ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) • (volume : Measure (ℝ × (Fin d → ℝ))) := by
  have hm := h.measurable_timeMap
  have hC : (L : ℝ≥0∞) ^ (d : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply hm hs, smul_apply, smul_eq_mul, Measure.volume_eq_prod,
    Measure.prod_apply (hm hs), Measure.prod_apply hs, ← lintegral_const_mul' _ _ hC]
  refine lintegral_mono fun t => ?_
  have h' := volume_preimage_le_of_antilipschitz (h.antilipschitz t) (Prod.mk t ⁻¹' s)
  exact h'

theorem map_restrict_timeMap_le (h : IsC11Family Φ DΦ Φt K L M H)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω) :
    Measure.map (timeMap Φ) (volume.restrict (timeMap Φ ⁻¹' Ω)) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) • volume.restrict Ω := by
  rw [← Measure.restrict_map h.measurable_timeMap hΩ, ← Measure.restrict_smul]
  exact Measure.restrict_mono subset_rfl h.map_timeMap_le

/-- `f` a.e. strongly measurable on `Ω` implies `f ∘ Ψ` a.e. strongly measurable on `Ψ⁻¹Ω`. -/
theorem aestronglyMeasurable_comp (h : IsC11Family Φ DΦ Φt K L M H)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω) {f : ℝ × (Fin d → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    AEStronglyMeasurable (fun z => f (timeMap Φ z)) (volume.restrict (timeMap Φ ⁻¹' Ω)) :=
  (hf.mono_ac (Measure.absolutelyContinuous_of_le_smul (h.map_restrict_timeMap_le hΩ)))
    |>.comp_aemeasurable h.measurable_timeMap.aemeasurable

/-- `‖f ∘ Ψ‖_{L_p(Ψ⁻¹Ω)} ≤ L^{d/p} ‖f‖_{L_p(Ω)}`. -/
theorem eLpNorm_comp_le (h : IsC11Family Φ DΦ Φt K L M H) {Ω : Set (ℝ × (Fin d → ℝ))}
    (hΩ : MeasurableSet Ω) {p : ℝ≥0∞} (hp : p ≠ ∞) {f : ℝ × (Fin d → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    eLpNorm (fun z => f (timeMap Φ z)) p (volume.restrict (timeMap Φ ⁻¹' Ω)) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal * eLpNorm f p (volume.restrict Ω) := by
  have hle := h.map_restrict_timeMap_le hΩ
  have hf' : AEStronglyMeasurable f
      (Measure.map (timeMap Φ) (volume.restrict (timeMap Φ ⁻¹' Ω))) :=
    hf.mono_ac (Measure.absolutelyContinuous_of_le_smul hle)
  have e := eLpNorm_map_measure (p := p) hf' h.measurable_timeMap.aemeasurable
  rw [Function.comp_def] at e
  rw [← e]
  calc _ ≤ eLpNorm f p (((L : ℝ≥0∞) ^ (d : ℝ)) • volume.restrict Ω) :=
        eLpNorm_mono_measure _ hle
    _ = _ := by rw [eLpNorm_smul_measure_of_ne_top hp _ _ hf, smul_eq_mul]

/-- `f ∈ L_p(Ω)` implies `f ∘ Ψ ∈ L_p(Ψ⁻¹Ω)`. -/
theorem memLp_comp (h : IsC11Family Φ DΦ Φt K L M H) {Ω : Set (ℝ × (Fin d → ℝ))}
    (hΩ : MeasurableSet Ω) {p : ℝ≥0∞} (hp : p ≠ ∞) {f : ℝ × (Fin d → ℝ) → ℂ}
    (hf : MemLp f p (volume.restrict Ω)) :
    MemLp (fun z => f (timeMap Φ z)) p (volume.restrict (timeMap Φ ⁻¹' Ω)) := by
  have hC : (L : ℝ≥0∞) ^ (d : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top
  exact (h.eLpNorm_comp_le hΩ hp hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hC)
      hf.eLpNorm_lt_top)

/-- Points far from the origin are mapped far from the origin. -/
theorem exists_far (h : IsC11Family Φ DΦ Φt K L M H) (R₀ : ℝ) :
    ∃ R : ℝ, ∀ z : ℝ × (Fin d → ℝ), R < ‖z‖ → R₀ < ‖timeMap Φ z‖ := by
  set A := R₀ + ‖Φ 0 0‖ + H * |R₀|
  refine ⟨max R₀ (L * A), fun z hz => ?_⟩
  rw [Prod.norm_def] at hz
  rw [timeMap, Prod.norm_def]
  by_cases ht : R₀ < ‖z.1‖
  · exact lt_max_of_lt_left ht
  refine lt_max_of_lt_right ?_
  rw [not_lt] at ht
  rcases lt_max_iff.1 hz with h1 | h2
  · exact absurd (lt_of_le_of_lt (le_max_left R₀ (L * A)) h1) (not_lt.2 ht)
  by_contra hle
  rw [not_lt] at hle
  have h3 := (h.antilipschitz z.1).le_mul_dist z.2 0
  rw [dist_zero_right, dist_eq_norm] at h3
  have hΦ0 : ‖Φ z.1 0‖ ≤ ‖Φ 0 0‖ + H * |R₀| := by
    have := h.lip_time z.1 0 0
    rw [sub_zero] at this
    have hz1 : |z.1| ≤ |R₀| := by
      rw [Real.norm_eq_abs] at ht; exact ht.trans (le_abs_self _)
    calc ‖Φ z.1 0‖ ≤ ‖Φ 0 0‖ + ‖Φ z.1 0 - Φ 0 0‖ := norm_le_insert' _ _
      _ ≤ ‖Φ 0 0‖ + H * |R₀| := add_le_add le_rfl (this.trans
          (mul_le_mul_of_nonneg_left hz1 h.H_nonneg))
  have h4 : ‖Φ z.1 z.2 - Φ z.1 0‖ ≤ A := (_root_.norm_sub_le _ _).trans (by
    simp only [A]; linarith)
  have h5 : (L : ℝ) * ‖Φ z.1 z.2 - Φ z.1 0‖ ≤ L * A :=
    mul_le_mul_of_nonneg_left h4 L.coe_nonneg
  have : ‖z.2‖ ≤ max R₀ (L * A) := h3.trans (h5.trans (le_max_right _ _))
  linarith

end IsC11Family

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
