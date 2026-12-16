/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Lemma4_2_5
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Parabolic scaling `(t, x) ↦ (c² t, c x)`

Infrastructure for Krylov, GSM 96, Theorem 4.2.6 (p. 103): "Notice that `v(t, x) := u(tr², xr)`
satisfies [...] `L(tr²) v(t, x) + v_t(t, x) = r² f(tr², xr)`".

* `scaleCLM c (t, x) = (c² t, c x)`; it maps `Q_{ρ/c}` onto `Q_ρ` (`mem_cylQ_scale`).
* Derivatives: `D_i (u ∘ S) = c (D_i u) ∘ S`, `∂_t (u ∘ S) = c² (∂_t u) ∘ S`.
* `map_scaleCLM_volume`: `S` maps Lebesgue measure to a positive multiple of it; hence averages
  over cylinders are invariant (`setAverage_comp_scale`) and a.e. statements transfer.
* `eq_scale`: if `Lu + u_t = 0` a.e. in `Q_ρ`, then `u ∘ S` solves the equation with coefficients
  `a(c² t)` a.e. in `Q_{ρ/c}`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {d : ℕ}

/-- The parabolic scaling `S_c(t, x) = (c² t, c x)`. -/
noncomputable def scaleCLM (c : ℝ) : (ℝ × (Fin d → ℝ)) →L[ℝ] (ℝ × (Fin d → ℝ)) :=
  (c ^ 2 • ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ (Fin d → ℝ))

@[simp] theorem scaleCLM_apply (c : ℝ) (z : ℝ × (Fin d → ℝ)) :
    scaleCLM c z = (c ^ 2 * z.1, c • z.2) := by
  change ((c ^ 2 • ContinuousLinearMap.id ℝ ℝ) z.1, (c • ContinuousLinearMap.id ℝ _) z.2) = _
  simp

theorem scaleCLM_dirX (c : ℝ) (i : Fin d) : scaleCLM c (dirX i) = c • dirX i := by
  simp [dirX]

theorem scaleCLM_dirT (c : ℝ) : scaleCLM (d := d) c dirT = c ^ 2 • dirT := by
  simp [dirT]

section Deriv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem dd_comp_scale {f : ℝ × (Fin d → ℝ) → F} (hf : Differentiable ℝ f) (c : ℝ)
    (v : ℝ × (Fin d → ℝ)) :
    dd v (fun z => f (scaleCLM c z)) = fun z => dd (scaleCLM c v) f (scaleCLM c z) := by
  funext z
  change fderiv ℝ (f ∘ scaleCLM c) z v = _
  rw [((hf _).hasFDerivAt.comp z (scaleCLM c).hasFDerivAt).fderiv]
  rfl

theorem dd_dirX_comp_scale {f : ℝ × (Fin d → ℝ) → F} (hf : Differentiable ℝ f) (c : ℝ)
    (i : Fin d) :
    dd (dirX i) (fun z => f (scaleCLM c z)) = fun z => c • dd (dirX i) f (scaleCLM c z) := by
  rw [dd_comp_scale hf, scaleCLM_dirX]
  funext z
  simp [dd]

theorem dd_dirT_comp_scale {f : ℝ × (Fin d → ℝ) → F} (hf : Differentiable ℝ f) (c : ℝ) :
    dd dirT (fun z => f (scaleCLM c z)) = fun z => c ^ 2 • dd dirT f (scaleCLM c z) := by
  rw [dd_comp_scale hf, scaleCLM_dirT]
  funext z
  simp [dd]

theorem dxs_comp_scale {f : ℝ × (Fin d → ℝ) → F} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∀ {n : ℕ} (ι : Fin n → Fin d),
      dxs ι (fun z => f (scaleCLM c z)) = fun z => c ^ n • dxs ι f (scaleCLM c z)
  | 0, _ => by simp
  | n + 1, ι => by
    rw [dxs_succ, dxs_comp_scale hf c (Fin.tail ι)]
    have h1 : (fun z => c ^ n • dxs (Fin.tail ι) f (scaleCLM c z)) =
        c ^ n • fun z => dxs (Fin.tail ι) f (scaleCLM c z) := rfl
    have hd : Differentiable ℝ fun z => dxs (Fin.tail ι) f (scaleCLM c z) :=
      (differentiable_of_smooth (contDiff_dxs hf _)).comp (scaleCLM c).differentiable
    rw [h1]
    funext z
    simp only [dd]
    rw [fderiv_const_smul (hd z)]
    have := congrFun (dd_dirX_comp_scale (differentiable_of_smooth (contDiff_dxs hf (Fin.tail ι)))
      c (ι 0)) z
    simp only [dd] at this
    simp only [FunLike.coe_smul, Pi.smul_apply, this, smul_smul, dxs_succ, dd, pow_succ]

theorem dd_const_smul_fun {f : ℝ × (Fin d → ℝ) → F} (hf : Differentiable ℝ f) (c : ℝ)
    (v : ℝ × (Fin d → ℝ)) : dd v (fun z => c • f z) = fun z => c • dd v f z := by
  funext z
  change fderiv ℝ (c • f) z v = _
  rw [fderiv_const_smul (hf z)]
  rfl

end Deriv

theorem dXXc_comp_scale {u : ℝ × (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (c : ℝ) (i j : Fin d)
    (z : ℝ × (Fin d → ℝ)) :
    dXXcF (fun z => u (scaleCLM c z)) i j z = (c ^ 2 : ℝ) • dXXcF u i j (scaleCLM c z) := by
  have hd := fun {f : ℝ × (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) => differentiable_of_smooth hf
  have h2 : Differentiable ℝ fun z => dd (dirX i) u (scaleCLM c z) :=
    (hd (contDiff_dd hu _)).comp (scaleCLM c).differentiable
  change dd (dirX j) (dd (dirX i) fun z => u (scaleCLM c z)) z = _
  rw [dd_dirX_comp_scale (hd hu), dd_const_smul_fun h2,
    dd_dirX_comp_scale (hd (contDiff_dd hu _))]
  simp only [smul_smul, sq]
  rfl

theorem dTc_comp_scale {u : ℝ × (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (c : ℝ)
    (z : ℝ × (Fin d → ℝ)) :
    dTcF (fun z => u (scaleCLM c z)) z = (c ^ 2 : ℝ) • dTcF u (scaleCLM c z) :=
  congrFun (dd_dirT_comp_scale (differentiable_of_smooth hu) c) z

/-! ### Cylinders and measure -/

theorem mem_cylQ_scale {c ρ : ℝ} (hc : 0 < c) (z : ℝ × (Fin d → ℝ)) :
    scaleCLM c z ∈ cylQ d ρ ↔ z ∈ cylQ d (ρ / c) := by
  obtain ⟨t, x⟩ := z
  simp only [scaleCLM_apply, cylQ, mem_prod, mem_Ioo, eBall, mem_ofPred_eq, Pi.smul_apply,
    smul_eq_mul, mul_pow, div_pow]
  have hc2 : 0 < c ^ 2 := by positivity
  have hs : Real.sqrt (∑ i, c ^ 2 * x i ^ 2) = c * Real.sqrt (∑ i, x i ^ 2) := by
    rw [← Finset.mul_sum, Real.sqrt_mul hc2.le, Real.sqrt_sq hc.le]
  rw [hs, lt_div_iff₀ hc, lt_div_iff₀ hc2, mul_comm c, mul_comm (c ^ 2) t]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨pos_of_mul_pos_left h1 hc2.le, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by positivity, h2⟩, h3⟩

theorem measurableSet_cylQ (ρ : ℝ) : MeasurableSet (cylQ d ρ) := measurableSet_cyl _ _

theorem preimage_cylQ_scale {c ρ : ℝ} (hc : 0 < c) :
    scaleCLM c ⁻¹' cylQ d ρ = cylQ d (ρ / c) := by
  ext z; exact mem_cylQ_scale hc z

/-- `S_c` as a linear equivalence. -/
noncomputable def scaleLE (c : ℝ) (hc : c ≠ 0) : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ)) :=
  (LinearEquiv.smulOfNeZero ℝ ℝ (c ^ 2) (pow_ne_zero 2 hc)).prodCongr
    (LinearEquiv.smulOfNeZero ℝ (Fin d → ℝ) c hc)

theorem map_scaleCLM_volume {c : ℝ} (hc : c ≠ 0) :
    ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ⊤ ∧
      Measure.map (scaleCLM (d := d) c) volume = k • volume := by
  set f : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)) := (scaleLE (d := d) c hc).toLinearMap
  have hdet : LinearMap.det f ≠ 0 := (LinearEquiv.isUnit_det' (scaleLE (d := d) c hc)).ne_zero
  have heq : (scaleCLM (d := d) c : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)) = f := by
    funext z; simp [f, scaleLE]
  refine ⟨ENNReal.ofReal |(LinearMap.det f)⁻¹|, ?_, ENNReal.ofReal_ne_top, ?_⟩
  · simpa using hdet
  · rw [heq]
    have := volume_isAddHaarMeasure_prod d
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet

theorem quasiMeasurePreserving_scale {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (scaleCLM (d := d) c) volume volume := by
  obtain ⟨k, -, -, hk⟩ := map_scaleCLM_volume (d := d) hc
  exact ⟨(scaleCLM c).continuous.aemeasurable, hk ▸ Measure.smul_absolutelyContinuous⟩

/-- **Averages over cylinders are invariant under the parabolic scaling.** -/
theorem setAverage_comp_scale {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {c ρ : ℝ} (hc : 0 < c) {F : ℝ × (Fin d → ℝ) → G}
    (hF : Continuous F) :
    ⨍ z in cylQ d (ρ / c), F (scaleCLM c z) = ⨍ y in cylQ d ρ, F y := by
  obtain ⟨k, hk0, hktop, hk⟩ := map_scaleCLM_volume (d := d) hc.ne'
  have hmeas : MeasurableSet (cylQ d ρ) := measurableSet_cylQ ρ
  have hint : ∫ z in cylQ d (ρ / c), F (scaleCLM c z) = k.toReal • ∫ y in cylQ d ρ, F y := by
    rw [← preimage_cylQ_scale hc, ← setIntegral_map hmeas
      (hF.aestronglyMeasurable) (scaleCLM c).continuous.aemeasurable, hk,
      Measure.restrict_smul, integral_smul_measure]
  have hvol : volume.real (cylQ d (ρ / c)) = k.toReal * volume.real (cylQ d ρ) := by
    rw [← preimage_cylQ_scale hc, measureReal_def, ← Measure.map_apply
      (scaleCLM c).continuous.measurable hmeas, hk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, measureReal_def]
  have hk' : k.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hk0, hktop⟩
  rw [setAverage_eq, setAverage_eq, hint, hvol, smul_smul]
  congr 1
  field_simp

/-! ### The equation under scaling -/

theorem isCh4Coeff_scale {κ c : ℝ} (hc : c ≠ 0) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) : IsCh4Coeff κ fun t => a (c ^ 2 * t) := by
  refine ⟨fun i j => ?_, fun t i j => ha.2.1 _ i j, fun t ξ => ha.2.2 _ ξ⟩
  have hq : QuasiMeasurePreserving (fun t : ℝ => c ^ 2 * t) volume volume := by
    have h2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    refine ⟨(measurable_const_mul _).aemeasurable, ?_⟩
    rw [Real.map_volume_mul_left h2]
    exact Measure.smul_absolutelyContinuous
  exact (ha.1 i j).comp_quasiMeasurePreserving hq

theorem eq_scale {c ρ : ℝ} (hc : 0 < c) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {u : ℝ × (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u)
    (h : ∀ᵐ z ∂(volume.restrict (cylQ d ρ)), modelOp a (dXXcF u) z + dTcF u z = 0) :
    ∀ᵐ z ∂(volume.restrict (cylQ d (ρ / c))),
      modelOp (fun t => a (c ^ 2 * t)) (dXXcF fun z => u (scaleCLM c z)) z +
        dTcF (fun z => u (scaleCLM c z)) z = 0 := by
  rw [ae_restrict_iff' (measurableSet_cylQ ρ)] at h
  rw [ae_restrict_iff' (measurableSet_cylQ (ρ / c))]
  filter_upwards [(quasiMeasurePreserving_scale (d := d) hc.ne').ae h] with z hz hzQ
  have he := hz ((mem_cylQ_scale hc z).2 hzQ)
  have h1 : (scaleCLM c z).1 = c ^ 2 * z.1 := by simp
  simp only [modelOp, h1] at he
  simp only [modelOp, dXXc_comp_scale hu, dTc_comp_scale hu]
  have : ∑ i, ∑ j, (a (c ^ 2 * z.1) i j : ℂ) * ((c ^ 2 : ℝ) • dXXcF u i j (scaleCLM c z)) +
      (c ^ 2 : ℝ) • dTcF u (scaleCLM c z) = (c ^ 2 : ℝ) • (∑ i, ∑ j,
        (a (c ^ 2 * z.1) i j : ℂ) * dXXcF u i j (scaleCLM c z) + dTcF u (scaleCLM c z)) := by
    simp only [smul_add, Finset.smul_sum, mul_smul_comm]
  rw [this, he, smul_zero]

end ReactionDiffusionLib.Krylov

end
