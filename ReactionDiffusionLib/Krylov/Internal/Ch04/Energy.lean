/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.CutoffQ
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrals over the slab `(0, S) × ℝ^d`: integrability, the time integral, integration by parts

Infrastructure for the interior energy (Caccioppoli) estimate of `L`-caloric functions, used for
Krylov, GSM 96, Lemma 4.2.5 (p. 102).

* `integrableOn_slab_coef`: `c · h` is integrable on `(0, S) × ℝ^d` if `c` is bounded and
  a.e. strongly measurable and `h` is continuous and vanishes for `x ∉ B_R`.
* `setIntegral_slab_timeDeriv_nonpos`: if `G(t, x) = φ² w²` with `φ(t, x) = 0` for `t ≥ S`, then
  `∫_{(0,S) × ℝ^d} ∂_t G ≤ 0` (the fundamental theorem of calculus in `t`).
* `setIntegral_slab_ibp`: integration by parts in `x^j` on the slab, with a coefficient
  depending only on `t`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff

attribute [local instance] volume_isAddHaarMeasure_prod

variable {d : ℕ}

/-- The slab `(0, S) × ℝ^d`. -/
def slab (d : ℕ) (S : ℝ) : Set (ℝ × (Fin d → ℝ)) := Ioo 0 S ×ˢ univ

theorem measurableSet_slab (S : ℝ) : MeasurableSet (slab d S) :=
  measurableSet_Ioo.prod MeasurableSet.univ

theorem cyl_subset_slab (S R : ℝ) : cyl d S R ⊆ slab d S := prod_mono subset_rfl (subset_univ _)

theorem slab_inter_cyl (S R : ℝ) : slab d S ∩ cyl d S R = cyl d S R :=
  inter_eq_right.2 (cyl_subset_slab S R)

theorem exists_bound_on_cyl {g : ℝ × (Fin d → ℝ) → ℝ} (hg : Continuous g) (S R : ℝ) :
    ∃ M, ∀ z ∈ cyl d S R, |g z| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Fin d → ℝ) R)
    ).exists_bound_of_continuousOn
    (f := g) hg.continuousOn
  exact ⟨M, fun z hz => Real.norm_eq_abs _ ▸ hM z
    ⟨Ioo_subset_Icc_self hz.1, eBall_subset_closedBall R hz.2⟩⟩

theorem aestronglyMeasurable_coef {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, AEMeasurable (fun t => a t i j) volume) (i j : Fin d) :
    AEStronglyMeasurable (fun z : ℝ × (Fin d → ℝ) => a z.1 i j) volume :=
  (ha i j).aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume))

/-- `c · h` is integrable on the slab if `c` is bounded and measurable and `h` is continuous and
vanishes for `x ∉ B_R`. -/
theorem integrableOn_slab_coef {S R : ℝ} {c h : ℝ × (Fin d → ℝ) → ℝ}
    (hc : AEStronglyMeasurable c volume) {K : ℝ} (hcK : ∀ z, |c z| ≤ K) (hh : Continuous h)
    (h0 : ∀ z : ℝ × (Fin d → ℝ), z.2 ∉ eBall d R → h z = 0) :
    IntegrableOn (fun z => c z * h z) (slab d S) := by
  obtain ⟨M, hM⟩ := exists_bound_on_cyl hh S R
  have hcyl : IntegrableOn (fun z => c z * h z) (cyl d S R) := by
    refine Measure.integrableOn_of_bounded (M := K * M) (volume_cyl_lt_top S R).ne
      (hc.mul hh.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem (measurableSet_cyl S R) fun z hz => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hcK z) (hM z hz) (abs_nonneg _) ((abs_nonneg _).trans (hcK z))
  refine hcyl.of_forall_sdiff_eq_zero (measurableSet_slab S) fun z hz => ?_
  have : z.2 ∉ eBall d R := fun h => hz.2 ⟨hz.1.1, h⟩
  simp [h0 z this]

theorem integrableOn_slab_cont {S R : ℝ} {h : ℝ × (Fin d → ℝ) → ℝ} (hh : Continuous h)
    (h0 : ∀ z : ℝ × (Fin d → ℝ), z.2 ∉ eBall d R → h z = 0) : IntegrableOn h (slab d S) := by
  simpa using integrableOn_slab_coef (c := fun _ => 1) aestronglyMeasurable_const
    (fun _ => (abs_one).le) hh h0

/-- Fubini on the slab, `x` outside. -/
theorem setIntegral_slab_eq {S : ℝ} {g : ℝ × (Fin d → ℝ) → ℝ} (hg : IntegrableOn g (slab d S)) :
    ∫ z in slab d S, g z = ∫ x, ∫ t in Ioo 0 S, g (t, x) := by
  have hμ : (volume.restrict (slab d S) : Measure (ℝ × (Fin d → ℝ))) =
      (volume.restrict (Ioo 0 S)).prod (volume : Measure (Fin d → ℝ)) := by
    have h1 : (volume.restrict (Ioo 0 S)).prod (volume : Measure (Fin d → ℝ)) =
        (volume.restrict (Ioo 0 S)).prod (volume.restrict univ) := by
      rw [Measure.restrict_univ]
    rw [h1, Measure.prod_restrict]
    rfl
  have hg' : Integrable g ((volume.restrict (Ioo 0 S)).prod volume) := hμ ▸ hg
  rw [hμ]
  exact integral_prod_symm g hg'

/-- **The time integral.** If `G(S, x) = 0` and `G(0, x) ≥ 0` for all `x`, then
`∫_{(0,S) × ℝ^d} ∂_t G ≤ 0`. -/
theorem setIntegral_slab_timeDeriv_nonpos {S : ℝ} (hS : 0 < S) {G G' : ℝ × (Fin d → ℝ) → ℝ}
    (hG : ∀ z, HasDerivAt (fun s : ℝ => G (s, z.2)) (G' z) z.1) (hG' : Continuous G')
    (hGS : ∀ x, G (S, x) = 0) (hG0 : ∀ x, 0 ≤ G (0, x)) (hint : IntegrableOn G' (slab d S)) :
    ∫ z in slab d S, G' z ≤ 0 := by
  rw [setIntegral_slab_eq hint]
  refine integral_nonpos fun x => ?_
  have hcont : Continuous fun t => G' (t, x) := hG'.comp (by fun_prop)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hS.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => G (s, x))
      (fun t _ => hG (t, x)) (hcont.intervalIntegrable _ _)]
  simp only [hGS, zero_sub]
  exact neg_nonpos.2 (hG0 x)

/-- **Integration by parts in `x^j` on the slab.** For a coefficient `c(t)` depending only on `t`,
`∫ c f ∂_j g = -∫ c (∂_j f) g` on `(0, S) × ℝ^d`, provided the three products are integrable. -/
theorem setIntegral_slab_ibp {S : ℝ} (j : Fin d) {c : ℝ → ℝ} {f g : ℝ × (Fin d → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h1 : IntegrableOn (fun z => c z.1 * f z * dd (dirX j) g z) (slab d S))
    (h2 : IntegrableOn (fun z => c z.1 * dd (dirX j) f z * g z) (slab d S))
    (h3 : IntegrableOn (fun z => c z.1 * f z * g z) (slab d S)) :
    ∫ z in slab d S, c z.1 * f z * dd (dirX j) g z =
      -∫ z in slab d S, c z.1 * dd (dirX j) f z * g z := by
  have hs := measurableSet_slab (d := d) S
  set F : ℝ × (Fin d → ℝ) → ℝ := (slab d S).indicator fun z => c z.1 * f z with hF
  set F' : ℝ × (Fin d → ℝ) → ℝ := (slab d S).indicator fun z => c z.1 * dd (dirX j) f z
    with hF'
  have hshift : ∀ (z : ℝ × (Fin d → ℝ)) (s : ℝ), (z + s • dirX j ∈ slab d S ↔ z ∈ slab d S) := by
    intro z s
    simp [slab, dirX]
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := F) (f' := F') (g := g) (g' := dd (dirX j) g) (v := dirX j)
    (B := ContinuousLinearMap.mul ℝ ℝ) ?_ ?_ ?_ ?_ ?_
  · simp only [ContinuousLinearMap.mul_apply', hF, hF'] at key
    simp only [← indicator_mul_left] at key
    rw [integral_indicator hs, integral_indicator hs] at key
    simpa only [mul_assoc] using key
  · simp only [ContinuousLinearMap.mul_apply', hF', ← indicator_mul_left]
    exact (integrable_indicator_iff hs).2 h2
  · simp only [ContinuousLinearMap.mul_apply', hF, ← indicator_mul_left]
    exact (integrable_indicator_iff hs).2 (by simpa only [mul_assoc] using h1)
  · simp only [ContinuousLinearMap.mul_apply', hF, ← indicator_mul_left]
    exact (integrable_indicator_iff hs).2 h3
  · intro z _
    change HasDerivAt (fun s : ℝ => F (z + s • dirX j)) (F' z) 0
    by_cases hz : z ∈ slab d S
    · have hl : (fun s : ℝ => F (z + s • dirX j)) =
          fun s => c z.1 * f (z + s • dirX j) := by
        funext s
        have h1 : (z + s • dirX j).1 = z.1 := by simp [dirX]
        simp [hF, indicator_of_mem ((hshift z s).2 hz), h1]
      rw [hl]
      have := (hasDerivAt_dd hf z (dirX j) 0).const_mul (c z.1)
      simpa [hF', indicator_of_mem hz] using this
    · have hl : (fun s : ℝ => F (z + s • dirX j)) = fun _ => 0 := by
        funext s
        simp [hF, indicator_of_notMem (fun h => hz ((hshift z s).1 h))]
      rw [hl]
      simpa [hF', indicator_of_notMem hz] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · intro z _
    change HasDerivAt (fun s : ℝ => g (z + s • dirX j)) (dd (dirX j) g z) 0
    simpa using hasDerivAt_dd hg z (dirX j) 0

end ReactionDiffusionLib.Krylov

end
