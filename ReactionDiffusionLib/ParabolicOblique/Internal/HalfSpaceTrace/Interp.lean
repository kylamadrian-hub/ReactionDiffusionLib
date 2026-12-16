/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.RayLemma

/-!
# A scaled interpolation inequality on sets invariant under forward translations

Let `Ω ⊆ ℝ × ℝ^d` be measurable with `Ω + r e_i ⊆ Ω` for `r ≥ 0` (for instance
`Q_T = {t > T, x_k > 0}` and every `i`), `1 < p < ∞`, `h > 0`. For `u ∈ W^{1,2}_p(Ω)`
(`eLpNorm_ux_le_scaled`):
`‖D_i u‖_{L_p(Ω)} ≤ (2/h) ‖u‖_{L_p(Ω)} + h ‖D_i D_i u‖_{L_p(Ω)}`.
With `h = λ^{-1/2}`: `√λ ‖D_i u‖ ≤ 2λ‖u‖ + ‖D_iD_iu‖` (`sqrt_mul_eLpNorm_ux_le`).

Proof. For a `C^{1,2}` witness `v`, along the segment `z + [0, h] e_i ⊆ Ω`,
`h D_i v(z) = v(z + h e_i) − v(z) − ∫_0^h (D_i v(z + s e_i) − D_i v(z)) ds`, hence
`|D_i v(z)| ≤ (|v(z + h e_i)| + |v(z)|)/h + ∫_0^h |D_iD_i v(z + r e_i)| dr`. The last term has
`L_p(Ω)`-norm at most `h ‖D_iD_i v‖` (Hölder on `(0, h)`, Tonelli, and `Ω + r e_i ⊆ Ω`). This is
the argument of `ReactionDiffusionLib.Krylov.Ch04b.eLpNorm_vx_le` (`h = 1`, `Ω = ℝ^{d+1}`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (interpolation inequalities, Chapter 1).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

attribute [local instance] volume_isAddRightInvariant_prod

section General

variable {Ω : Set (ℝ × (Fin d → ℝ))} {e : ℝ × (Fin d → ℝ)}

/-- Forward translation does not increase integrals over a forward-invariant set. -/
theorem lintegral_comp_add_le_of_invariant (hΩm : MeasurableSet Ω)
    (hΩ : ∀ z ∈ Ω, ∀ r : ℝ, 0 ≤ r → z + r • e ∈ Ω) {r : ℝ} (hr : 0 ≤ r)
    (F : ℝ × (Fin d → ℝ) → ℝ≥0∞) :
    ∫⁻ z in Ω, F (z + r • e) ≤ ∫⁻ z in Ω, F z := by
  rw [← lintegral_indicator hΩm, ← lintegral_indicator hΩm]
  calc ∫⁻ z, Ω.indicator (fun z => F (z + r • e)) z ≤ ∫⁻ z, Ω.indicator F (z + r • e) := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ Ω
        · rw [indicator_of_mem hz, indicator_of_mem (hΩ z hz r hr)]
        · rw [indicator_of_notMem hz]; exact zero_le
    _ = ∫⁻ z, Ω.indicator F z := lintegral_add_right_eq_self (fun z => Ω.indicator F z) (r • e)

theorem quasiMeasurePreserving_add_of_invariant
    (hΩ : ∀ z ∈ Ω, ∀ r : ℝ, 0 ≤ r → z + r • e ∈ Ω) {r : ℝ} (hr : 0 ≤ r) :
    QuasiMeasurePreserving (fun z : ℝ × (Fin d → ℝ) => z + r • e)
      (volume.restrict Ω) (volume.restrict Ω) := by
  have hm : Measurable fun z : ℝ × (Fin d → ℝ) => z + r • e := measurable_add_const _
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]
  rw [Measure.restrict_apply hs] at hs0
  refine measure_mono_null (fun z hz => ?_)
    ((measurePreserving_add_right volume (r • e)).preimage_null hs0)
  exact ⟨hz.1, hΩ z hz.2 r hr⟩

theorem eLpNorm_comp_add_le_of_invariant {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hΩm : MeasurableSet Ω) (hΩ : ∀ z ∈ Ω, ∀ r : ℝ, 0 ≤ r → z + r • e ∈ Ω) {r : ℝ} (hr : 0 ≤ r)
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    eLpNorm (fun z => f (z + r • e)) p (volume.restrict Ω) ≤ eLpNorm f p (volume.restrict Ω) := by
  have hτ : AEStronglyMeasurable (fun z => f (z + r • e)) (volume.restrict Ω) :=
    hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_of_invariant hΩ hr)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hτ,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf]
  exact ENNReal.rpow_le_rpow (lintegral_comp_add_le_of_invariant hΩm hΩ hr
    (fun z => ‖f z‖ₑ ^ p.toReal)) (by positivity)

/-- **Pointwise bound** along the segment `z + [0, h] e ⊆ Ω`. -/
theorem norm_lineDeriv_le {v g g' : ℝ × (Fin d → ℝ) → ℂ}
    (hΩ : ∀ z ∈ Ω, ∀ r : ℝ, 0 ≤ r → z + r • e ∈ Ω)
    (hv : ∀ z ∈ Ω, HasDerivAt (fun s : ℝ => v (z + s • e)) (g z) 0)
    (hg : ∀ z ∈ Ω, HasDerivAt (fun s : ℝ => g (z + s • e)) (g' z) 0)
    (hg'c : ContinuousOn g' Ω) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ Ω) {h : ℝ} (hh : 0 < h) :
    ‖g z‖ ≤ (‖v (z + h • e)‖ + ‖v z‖) / h + ∫ r in (0 : ℝ)..h, ‖g' (z + r • e)‖ := by
  have hshift : ∀ {F F' : ℝ × (Fin d → ℝ) → ℂ},
      (∀ w ∈ Ω, HasDerivAt (fun s : ℝ => F (w + s • e)) (F' w) 0) → ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun r : ℝ => F (z + r • e)) (F' (z + s • e)) s := fun {F F'} hF s hs => by
    have h1 : HasDerivAt (fun r : ℝ => F ((z + s • e) + r • e)) (F' (z + s • e)) (s - s) := by
      rw [sub_self]; exact hF (z + s • e) (hΩ z hz s hs)
    convert h1.comp_sub_const s s using 1
    funext r
    simp only [sub_smul]
    congr 1
    abel
  have h1 := hshift hv
  have h2 := hshift hg
  have hmaps : MapsTo (fun s : ℝ => z + s • e) (Icc 0 h) Ω := fun s hs => hΩ z hz s hs.1
  have c1 : ContinuousOn (fun s : ℝ => g (z + s • e)) (Icc 0 h) := fun s hs =>
    (h2 s hs.1).continuousAt.continuousWithinAt
  have c2 : ContinuousOn (fun r : ℝ => g' (z + r • e)) (Icc 0 h) :=
    hg'c.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hmaps
  have F1 : ∫ s in (0 : ℝ)..h, g (z + s • e) = v (z + h • e) - v z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => h1 s (by rw [uIcc_of_le hh.le] at hs; exact hs.1))
      (c1.intervalIntegrable_of_Icc hh.le)]
    simp
  have F2 : ∀ s ∈ Icc (0 : ℝ) h,
      ∫ r in (0 : ℝ)..s, g' (z + r • e) = g (z + s • e) - g z := fun s hs => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => h2 r (by rw [uIcc_of_le hs.1] at hr; exact hr.1))
      ((c2.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)]
    simp
  set Ψ := ∫ r in (0 : ℝ)..h, ‖g' (z + r • e)‖ with hΨd
  have hint : IntegrableOn (fun r => ‖g' (z + r • e)‖) (Icc 0 h) volume :=
    (c2.norm.integrableOn_compact isCompact_Icc)
  have hb : ∀ s ∈ Icc (0 : ℝ) h, ‖g (z + s • e) - g z‖ ≤ Ψ := by
    intro s hs
    rw [← F2 s hs]
    refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
    rw [intervalIntegral.integral_of_le hs.1, hΨd, intervalIntegral.integral_of_le hh.le]
    exact setIntegral_mono_set (hint.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))
  have hrep : (h : ℂ) * g z =
      (v (z + h • e) - v z) - ∫ s in (0 : ℝ)..h, (g (z + s • e) - g z) := by
    rw [intervalIntegral.integral_sub (c1.intervalIntegrable_of_Icc hh.le)
      intervalIntegrable_const, F1]
    simp
  have hI : ‖∫ s in (0 : ℝ)..h, (g (z + s • e) - g z)‖ ≤ Ψ * h := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := Ψ)
      (f := fun s => g (z + s • e) - g z) fun s hs => hb s (by
        rw [uIoc_of_le hh.le] at hs; exact Ioc_subset_Icc_self hs)
    simpa [abs_of_pos hh] using this
  have hmain : h * ‖g z‖ ≤ (‖v (z + h • e)‖ + ‖v z‖) + Ψ * h := by
    have := congrArg norm hrep
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le] at this
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hI)
  rw [div_add' _ _ _ hh.ne', le_div_iff₀ hh]
  linarith

end General

/-- **The scaled interpolation inequality for witnesses.** -/
theorem eLpNorm_lineDeriv_le {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩm : MeasurableSet Ω) {e : ℝ × (Fin d → ℝ)}
    (hΩ : ∀ z ∈ Ω, ∀ r : ℝ, 0 ≤ r → z + r • e ∈ Ω) {v g g' : ℝ × (Fin d → ℝ) → ℂ}
    (hvm : AEStronglyMeasurable v (volume.restrict Ω)) (hgc : ContinuousOn g Ω)
    (hg'c : ContinuousOn g' Ω)
    (hv : ∀ z ∈ Ω, HasDerivAt (fun s : ℝ => v (z + s • e)) (g z) 0)
    (hg : ∀ z ∈ Ω, HasDerivAt (fun s : ℝ => g (z + s • e)) (g' z) 0) {h : ℝ} (hh : 0 < h) :
    eLpNorm g p (volume.restrict Ω) ≤
      ENNReal.ofReal (2 / h) * eLpNorm v p (volume.restrict Ω) +
        ENNReal.ofReal h * eLpNorm g' p (volume.restrict Ω) := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  set μ := volume.restrict Ω
  set G' := Ω.piecewise g' 0
  have hG'm : Measurable G' := hg'c.measurable_piecewise continuousOn_const hΩm
  set ν := volume.restrict (Ioc (0 : ℝ) h)
  set Ψe : ℝ × (Fin d → ℝ) → ℝ≥0∞ := fun z => ∫⁻ r, ‖G' (z + r • e)‖ₑ ∂ν
  have hFm : Measurable fun q : (ℝ × (Fin d → ℝ)) × ℝ => ‖G' (q.1 + q.2 • e)‖ₑ :=
    (hG'm.comp (measurable_fst.add (measurable_snd.smul_const e))).eNorm
  have mΨ : Measurable Ψe := hFm.lintegral_prod_right'
  set c : ℂ := ((1 / h : ℝ) : ℂ)
  have hc : ‖c‖ₑ = ENNReal.ofReal (1 / h) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- pointwise bound on `Ω`
  have hpt' : ∀ z ∈ Ω, ‖g z‖ₑ ≤ ‖c * v (z + h • e)‖ₑ + ‖c * v z‖ₑ + Ψe z := by
    intro z hz
    have hb := norm_lineDeriv_le hΩ hv hg hg'c hz hh
    have hmaps : MapsTo (fun s : ℝ => z + s • e) (Icc 0 h) Ω := fun s hs => hΩ z hz s hs.1
    have c2 : ContinuousOn (fun r : ℝ => g' (z + r • e)) (Icc 0 h) :=
      hg'c.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hmaps
    have hΨ : ENNReal.ofReal (∫ r in (0 : ℝ)..h, ‖g' (z + r • e)‖) = Ψe z := by
      rw [intervalIntegral.integral_of_le hh.le, ofReal_integral_eq_lintegral_ofReal]
      · refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
        simp only [G', piecewise_eq_of_mem _ _ _ (hΩ z hz r hr.1.le), ofReal_norm]
      · exact (c2.norm.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      · exact Eventually.of_forall fun _ => norm_nonneg _
    have hcn : ∀ w : ℂ, ‖c * w‖ = ‖w‖ / h := fun w => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
    rw [← hΨ, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (intervalIntegral.integral_nonneg hh.le
        fun _ _ => norm_nonneg _), hcn, hcn]
    refine ENNReal.ofReal_le_ofReal (hb.trans (le_of_eq ?_))
    ring
  -- the norm of `Ψe`
  set P := p.toReal
  have hP : 1 ≤ P := by
    have := ENNReal.toReal_mono hpt hp.le; simpa using this
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hg'm : AEStronglyMeasurable g' μ := hg'c.aestronglyMeasurable hΩm
  have hΨn : eLpNorm Ψe p μ ≤ ENNReal.ofReal h * eLpNorm g' p μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt mΨ.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg'm]
    simp only [eNorm_eq_self]
    have key : ∫⁻ z in Ω, Ψe z ^ P ≤ ENNReal.ofReal h ^ P * ∫⁻ z in Ω, ‖g' z‖ₑ ^ P := by
      calc ∫⁻ z in Ω, Ψe z ^ P ≤ ∫⁻ z in Ω, ENNReal.ofReal h ^ (P - 1) *
            ∫⁻ r, ‖G' (z + r • e)‖ₑ ^ P ∂ν :=
            lintegral_mono fun z => lintegral_Ioc_rpow_le hP
              (hFm.comp (measurable_const.prodMk measurable_id)).aemeasurable
        _ = ENNReal.ofReal h ^ (P - 1) * ∫⁻ r, (∫⁻ z in Ω, ‖G' (z + r • e)‖ₑ ^ P) ∂ν := by
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
              ENNReal.ofReal_ne_top), lintegral_lintegral_swap (hFm.pow_const P).aemeasurable]
        _ ≤ ENNReal.ofReal h ^ (P - 1) * ∫⁻ _r, (∫⁻ z in Ω, ‖G' z‖ₑ ^ P) ∂ν :=
            mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc fun r hr =>
              lintegral_comp_add_le_of_invariant hΩm hΩ hr.1.le (fun z => ‖G' z‖ₑ ^ P)) zero_le
        _ = ENNReal.ofReal h ^ (P - 1) * (ENNReal.ofReal h * ∫⁻ z in Ω, ‖g' z‖ₑ ^ P) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
              mul_comm (∫⁻ z in Ω, _)]
            congr 2
            refine setLIntegral_congr_fun hΩm fun z hz => ?_
            simp only [G', piecewise_eq_of_mem _ _ _ hz]
        _ = ENNReal.ofReal h ^ P * ∫⁻ z in Ω, ‖g' z‖ₑ ^ P := by
            rw [← mul_assoc]
            congr 1
            conv_rhs => rw [show P = (P - 1) + 1 by ring]
            rw [ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hh).ne' ENNReal.ofReal_ne_top,
              ENNReal.rpow_one]
    calc (∫⁻ z in Ω, Ψe z ^ P) ^ (1 / P)
        ≤ (ENNReal.ofReal h ^ P * ∫⁻ z in Ω, ‖g' z‖ₑ ^ P) ^ (1 / P) :=
          ENNReal.rpow_le_rpow key (by positivity)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hP0.ne', ENNReal.rpow_one]
  -- conclusion
  have hV1m : AEStronglyMeasurable (fun z => c * v (z + h • e)) μ :=
    aestronglyMeasurable_const.mul
      (hvm.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_of_invariant hΩ hh.le))
  have hV2m : AEStronglyMeasurable (fun z => c * v z) μ := aestronglyMeasurable_const.mul hvm
  have hV1 : eLpNorm (fun z => c * v (z + h • e)) p μ ≤ ENNReal.ofReal (1 / h) * eLpNorm v p μ := by
    rw [show (fun z => c * v (z + h • e)) = c • fun z => v (z + h • e) from rfl,
      eLpNorm_const_smul, hc]
    gcongr
    exact eLpNorm_comp_add_le_of_invariant hp0 hpt hΩm hΩ hh.le hvm
  have hV2 : eLpNorm (fun z => c * v z) p μ = ENNReal.ofReal (1 / h) * eLpNorm v p μ := by
    rw [show (fun z => c * v z) = c • v from rfl, eLpNorm_const_smul, hc]
  calc eLpNorm g p μ
      ≤ eLpNorm (fun z => ‖c * v (z + h • e)‖ₑ + ‖c * v z‖ₑ + Ψe z) p μ := by
        refine eLpNorm_mono_eNorm_ae (hgc.aestronglyMeasurable hΩm) ?_
        filter_upwards [ae_restrict_mem hΩm] with z hz
        simpa only [eNorm_eq_self] using hpt' z hz
    _ ≤ eLpNorm (fun z => ‖c * v (z + h • e)‖ₑ) p μ + eLpNorm (fun z => ‖c * v z‖ₑ) p μ +
          eLpNorm Ψe p μ := by
        refine (eLpNorm_add_le (f := fun z => ‖c * v (z + h • e)‖ₑ + ‖c * v z‖ₑ) (g := Ψe)
          hp.le).trans ?_
        exact add_le_add (eLpNorm_add_le (f := fun z => ‖c * v (z + h • e)‖ₑ)
          (g := fun z => ‖c * v z‖ₑ) hp.le) le_rfl
    _ ≤ ENNReal.ofReal (1 / h) * eLpNorm v p μ + ENNReal.ofReal (1 / h) * eLpNorm v p μ +
          ENNReal.ofReal h * eLpNorm g' p μ := by
        rw [eLpNorm_eNorm _ hV1m, eLpNorm_eNorm _ hV2m, hV2]
        exact add_le_add (add_le_add hV1 le_rfl) hΨn
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 3
        ring

/-- **The scaled interpolation inequality in `W^{1,2}_p(Ω)`**, `1 < p < ∞`, `h > 0`, `Ω`
measurable and invariant under forward translations along `e_i`. -/
theorem eLpNorm_ux_le_scaled {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩm : MeasurableSet Ω) (i : Fin d)
    (hΩ : ∀ z ∈ Ω, ∀ r : ℝ, 0 ≤ r → z + r • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) ∈ Ω)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    {h : ℝ} (hh : 0 < h) :
    eLpNorm (ux i) p (volume.restrict Ω) ≤
      ENNReal.ofReal (2 / h) * eLpNorm u p (volume.restrict Ω) +
        ENNReal.ofReal h * eLpNorm (uxx i i) p (volume.restrict Ω) := by
  obtain ⟨-, -, -, -, v, vt, vx, vxx, hv, hvL, h1, -, h3, h4⟩ := hu
  set μ := volume.restrict Ω
  set a := ENNReal.ofReal (2 / h)
  set b := ENNReal.ofReal h
  have hn : ∀ n, eLpNorm (ux i) p μ ≤ a * eLpNorm u p μ + b * eLpNorm (uxx i i) p μ +
      (a * eLpNorm (v n - u) p μ + b * eLpNorm (vxx n i i - uxx i i) p μ +
        eLpNorm (vx n i - ux i) p μ) := by
    intro n
    have hw := eLpNorm_lineDeriv_le hp hpt hΩm hΩ (hvL n).1.aestronglyMeasurable
      ((hv n).2.2.2.2.2.1 i).2.1 ((hv n).2.2.2.2.2.2 i i).2.1
      (fun z hz => hasDerivAt_dir_space i ((hv n).2.1 i z hz))
      (fun z hz => hasDerivAt_dir_space i ((hv n).2.2.1 i i z hz)) hh
    have t1 : eLpNorm (ux i) p μ ≤ eLpNorm (vx n i) p μ + eLpNorm (vx n i - ux i) p μ := by
      calc eLpNorm (ux i) p μ = eLpNorm (vx n i - (vx n i - ux i)) p μ := by congr 1; abel
        _ ≤ _ := eLpNorm_sub_le hp.le
    have t2 : eLpNorm (v n) p μ ≤ eLpNorm u p μ + eLpNorm (v n - u) p μ := by
      calc eLpNorm (v n) p μ = eLpNorm (u + (v n - u)) p μ := by congr 1; abel
        _ ≤ _ := eLpNorm_add_le hp.le
    have t3 : eLpNorm (vxx n i i) p μ ≤ eLpNorm (uxx i i) p μ +
        eLpNorm (vxx n i i - uxx i i) p μ := by
      calc eLpNorm (vxx n i i) p μ = eLpNorm (uxx i i + (vxx n i i - uxx i i)) p μ := by
            congr 1; abel
        _ ≤ _ := eLpNorm_add_le hp.le
    calc eLpNorm (ux i) p μ ≤ a * eLpNorm (v n) p μ + b * eLpNorm (vxx n i i) p μ +
          eLpNorm (vx n i - ux i) p μ := t1.trans (add_le_add hw le_rfl)
      _ ≤ a * (eLpNorm u p μ + eLpNorm (v n - u) p μ) +
            b * (eLpNorm (uxx i i) p μ + eLpNorm (vxx n i i - uxx i i) p μ) +
            eLpNorm (vx n i - ux i) p μ := by gcongr
      _ = _ := by ring
  have hlim : Tendsto (fun n => a * eLpNorm u p μ + b * eLpNorm (uxx i i) p μ +
      (a * eLpNorm (v n - u) p μ + b * eLpNorm (vxx n i i - uxx i i) p μ +
        eLpNorm (vx n i - ux i) p μ)) atTop
      (𝓝 (a * eLpNorm u p μ + b * eLpNorm (uxx i i) p μ + 0)) := by
    refine tendsto_const_nhds.add ?_
    have e1 := ENNReal.Tendsto.const_mul (a := a) h1 (Or.inr ENNReal.ofReal_ne_top)
    have e2 := ENNReal.Tendsto.const_mul (a := b) (h4 i i) (Or.inr ENNReal.ofReal_ne_top)
    simpa using (e1.add e2).add (h3 i)
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim hn

/-- **`√λ ‖D_i u‖ ≤ 2λ‖u‖ + ‖D_iD_i u‖`** on a forward-invariant `Ω`, `λ > 0`. -/
theorem sqrt_mul_eLpNorm_ux_le {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩm : MeasurableSet Ω) (i : Fin d)
    (hΩ : ∀ z ∈ Ω, ∀ r : ℝ, 0 ≤ r → z + r • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) ∈ Ω)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal (Real.sqrt lam) * eLpNorm (ux i) p (volume.restrict Ω) ≤
      2 * ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω) +
        eLpNorm (uxx i i) p (volume.restrict Ω) := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have H := eLpNorm_ux_le_scaled hp hpt hΩm i hΩ hu (inv_pos.2 hs)
  calc ENNReal.ofReal (Real.sqrt lam) * eLpNorm (ux i) p (volume.restrict Ω)
      ≤ ENNReal.ofReal (Real.sqrt lam) * (ENNReal.ofReal (2 / (Real.sqrt lam)⁻¹) *
          eLpNorm u p (volume.restrict Ω) + ENNReal.ofReal (Real.sqrt lam)⁻¹ *
          eLpNorm (uxx i i) p (volume.restrict Ω)) := by gcongr
    _ = _ := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hs.le,
          ← ENNReal.ofReal_mul hs.le]
        have e1 : Real.sqrt lam * (2 / (Real.sqrt lam)⁻¹) = 2 * lam := by
          rw [div_inv_eq_mul]
          linear_combination 2 * Real.mul_self_sqrt hlam.le
        have e2 : Real.sqrt lam * (Real.sqrt lam)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
        rw [e1, e2, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_mul (by norm_num)]
        simp

/-- `Q_T = {t > T, x_k > 0}` is invariant under forward translations along every `e_i`. -/
theorem neumannCyl_add_mem {k : Fin d} {T : WithBot ℝ} (i : Fin d) {z : ℝ × (Fin d → ℝ)}
    (hz : z ∈ HalfSpaceNeumann.neumannCyl k T) {r : ℝ} (hr : 0 ≤ r) :
    z + r • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) ∈ HalfSpaceNeumann.neumannCyl k T := by
  have h1 : T < (z.1 : WithBot ℝ) := hz.1
  have h2 : 0 < z.2 k := hz.2
  refine ⟨?_, ?_⟩
  · change T < ((z + r • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ))).1 : WithBot ℝ)
    simpa using h1
  · change 0 < (z + r • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ))).2 k
    by_cases hik : k = i
    · subst hik; simp; linarith
    · have e : (z + r • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ))).2 k = z.2 k := by
        simp [Pi.single_eq_of_ne hik]
      rw [e]; exact h2

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

end
