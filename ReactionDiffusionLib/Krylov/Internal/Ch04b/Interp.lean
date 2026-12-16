/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.DissipLim

/-!
# An interpolation inequality: `‖D_i u‖_{L_p} ≤ 2‖u‖_{L_p} + ‖D_i D_i u‖_{L_p}`

Infrastructure for Krylov, GSM 96, proof of Theorem 4.3.8 (p. 109: "the method of continuity").
The norm (1) of `W^{1,2}_p` (Definition 2.2.1) contains the first derivatives `D_i u`, which the
a priori estimate (7) does not control directly; this elementary multiplicative-type inequality
on `ℝ^{d+1}` controls them. For `v ∈ C^{1,2}(ℝ^{d+1})`, along each line in the direction `e_i`,
`D_i v(z) = v(z + e_i) − v(z) − ∫_0^1 (D_i v(z + s e_i) − D_i v(z)) ds`, so
`|D_i v(z)| ≤ |v(z + e_i)| + |v(z)| + ∫_0^1 |D_i D_i v(z + r e_i)| dr`; the last term has `L_p`-norm
at most `‖D_iD_i v‖_{L_p}` (Hölder in `r` and Tonelli).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

theorem hasDerivAt_line_shift' {F F' : ℝ × (Fin d → ℝ) → ℂ} {e : ℝ × (Fin d → ℝ)}
    (h : ∀ w, HasDerivAt (fun r : ℝ => F (w + r • e)) (F' w) 0) (z : ℝ × (Fin d → ℝ)) (s : ℝ) :
    HasDerivAt (fun r : ℝ => F (z + r • e)) (F' (z + s • e)) s := by
  have h1 : HasDerivAt (fun r : ℝ => F ((z + s • e) + r • e)) (F' (z + s • e)) (s - s) := by
    rw [sub_self]; exact h (z + s • e)
  convert h1.comp_sub_const s s using 1
  funext r
  simp only [sub_smul]
  congr 1
  abel

section C12

variable {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
  {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}

/-- The pointwise inequality
`|D_i v(z)| ≤ |v(z + e_i)| + |v(z)| + ∫_0^1 |D_iD_i v(z + r e_i)| dr`. -/
theorem norm_vx_le (hv : IsC12BarWitness univ v vt vx vxx) (i : Fin d)
    (z : ℝ × (Fin d → ℝ)) :
    ‖vx i z‖ ≤ ‖v (z + ((0 : ℝ), Pi.single i 1))‖ + ‖v z‖ +
      ∫ r in (0 : ℝ)..1, ‖vxx i i (z + r • ((0 : ℝ), Pi.single i 1))‖ := by
  set e : ℝ × (Fin d → ℝ) := ((0 : ℝ), Pi.single i 1)
  have cvx : Continuous (vx i) := continuousOn_univ.1 (hv.2.2.2.2.2.1 i).2.1
  have cvxx : Continuous (vxx i i) := continuousOn_univ.1 (hv.2.2.2.2.2.2 i i).2.1
  have h1 : ∀ s, HasDerivAt (fun r : ℝ => v (z + r • e)) (vx i (z + s • e)) s :=
    hasDerivAt_line_shift' (fun w => hasDerivAt_dir_space i (hv.2.1 i w trivial)) z
  have h2 : ∀ s, HasDerivAt (fun r : ℝ => vx i (z + r • e)) (vxx i i (z + s • e)) s :=
    hasDerivAt_line_shift' (fun w => hasDerivAt_dir_space i (hv.2.2.1 i i w trivial)) z
  have c1 : Continuous fun s : ℝ => vx i (z + s • e) := cvx.comp (by fun_prop)
  have c2 : Continuous fun r : ℝ => vxx i i (z + r • e) := cvxx.comp (by fun_prop)
  have F1 : ∫ s in (0 : ℝ)..1, vx i (z + s • e) = v (z + e) - v z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
      (c1.intervalIntegrable 0 1)]
    simp
  have F2 : ∀ s, ∫ r in (0 : ℝ)..s, vxx i i (z + r • e) = vx i (z + s • e) - vx i z := fun s => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h2 r)
      (c2.intervalIntegrable 0 s)]
    simp
  set Ψ := ∫ r in (0 : ℝ)..1, ‖vxx i i (z + r • e)‖ with hΨd
  have hb : ∀ s ∈ uIcc (0 : ℝ) 1, ‖vx i (z + s • e) - vx i z‖ ≤ Ψ := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    rw [← F2 s]
    refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
    rw [intervalIntegral.integral_of_le hs.1, hΨd, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set (c2.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))
  have hrep : vx i z = (v (z + e) - v z) - ∫ s in (0 : ℝ)..1, (vx i (z + s • e) - vx i z) := by
    rw [intervalIntegral.integral_sub (c1.intervalIntegrable 0 1) intervalIntegrable_const, F1]
    simp
  rw [hrep]
  refine (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
  calc ‖∫ s in (0 : ℝ)..1, (vx i (z + s • e) - vx i z)‖ ≤ Ψ * |1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
          hb s (by
            rw [uIcc_of_le zero_le_one]
            exact Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hs))
    _ = Ψ := by simp

/-- **The interpolation inequality for `C^{1,2}(ℝ^{d+1})`**, `p ∈ (1, ∞)`. -/
theorem eLpNorm_vx_le (hv : IsC12BarWitness univ v vt vx vxx) (i : Fin d) {p : ℝ≥0∞}
    (hp : 1 < p) (hpt : p ≠ ∞) :
    eLpNorm (vx i) p volume ≤ 2 * eLpNorm v p volume + eLpNorm (vxx i i) p volume := by
  have : (volume : Measure (ℝ × (Fin d → ℝ))).IsAddRightInvariant :=
    volume_isAddRightInvariant_prod d
  set e : ℝ × (Fin d → ℝ) := ((0 : ℝ), Pi.single i 1)
  have cv : Continuous v := continuousOn_univ.1 hv.2.2.2.1.2.1
  have cvx : Continuous (vx i) := continuousOn_univ.1 (hv.2.2.2.2.2.1 i).2.1
  have cvxx : Continuous (vxx i i) := continuousOn_univ.1 (hv.2.2.2.2.2.2 i i).2.1
  set ν := volume.restrict (Ioc (0 : ℝ) 1)
  set Ψe : ℝ × (Fin d → ℝ) → ℝ≥0∞ := fun z => ∫⁻ r, ‖vxx i i (z + r • e)‖ₑ ∂ν
  have hcont2 : Continuous fun q : (ℝ × (Fin d → ℝ)) × ℝ => ‖vxx i i (q.1 + q.2 • e)‖ₑ :=
    continuous_eNorm.comp (cvxx.comp (by fun_prop))
  have mΨ : Measurable Ψe := hcont2.measurable.lintegral_prod_right'
  -- pointwise bound
  have hpt' : ∀ z, ‖vx i z‖ₑ ≤ ‖v (z + e)‖ₑ + ‖v z‖ₑ + Ψe z := fun z => by
    have h := norm_vx_le hv i z
    have hΨ : ENNReal.ofReal (∫ r in (0 : ℝ)..1, ‖vxx i i (z + r • e)‖) = Ψe z := by
      rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal]
      · exact lintegral_congr fun r => ofReal_norm _
      · exact (cvxx.comp (by fun_prop)).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · exact Eventually.of_forall fun _ => norm_nonneg _
    rw [← hΨ, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (intervalIntegral.integral_nonneg zero_le_one
        fun _ _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h
  -- the norm of `Ψe`
  set P := p.toReal
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hP : 1 < P := by have := ENNReal.toReal_strict_mono hpt hp; simpa using this
  have hPP := Real.HolderConjugate.conjExponent hP
  have hΨP : ∀ z, Ψe z ^ P ≤ ∫⁻ r, ‖vxx i i (z + r • e)‖ₑ ^ P ∂ν := fun z => by
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hPP
      (f := fun r => ‖vxx i i (z + r • e)‖ₑ) (g := fun _ => 1)
      (hcont2.comp (by fun_prop : Continuous fun r : ℝ => (z, r))).aemeasurable
      aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow] at hh
    rw [show ∫⁻ (_ : ℝ), (1 : ℝ≥0∞) ∂ν = 1 by simp [ν, Real.volume_Ioc], ENNReal.one_rpow,
      mul_one] at hh
    calc Ψe z ^ P ≤ ((∫⁻ r, ‖vxx i i (z + r • e)‖ₑ ^ P ∂ν) ^ (1 / P)) ^ P :=
          ENNReal.rpow_le_rpow hh (by linarith)
      _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
  have hΨn : eLpNorm Ψe p volume ≤ eLpNorm (vxx i i) p volume := by
    rw [eLpNorm_eq_lintegral_rpow_of_measurable mΨ.aemeasurable hp0 hpt,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt cvxx.aestronglyMeasurable]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∫⁻ z, Ψe z ^ P ≤ ∫⁻ z, ∫⁻ r, ‖vxx i i (z + r • e)‖ₑ ^ P ∂ν := lintegral_mono hΨP
      _ = ∫⁻ r, (∫⁻ z, ‖vxx i i (z + r • e)‖ₑ ^ P) ∂ν :=
          lintegral_lintegral_swap (hcont2.measurable.pow_const P).aemeasurable
      _ = ∫⁻ r, (∫⁻ z, ‖vxx i i z‖ₑ ^ P) ∂ν := by
          refine lintegral_congr fun r => ?_
          exact lintegral_add_right_eq_self (fun z => ‖vxx i i z‖ₑ ^ P) (r • e)
      _ = ∫⁻ z, ‖vxx i i z‖ₑ ^ P := by
          rw [lintegral_const]; simp [ν, Real.volume_Ioc]
  -- conclusion
  have hshift : eLpNorm (fun z => v (z + e)) p volume = eLpNorm v p volume :=
    eLpNorm_comp_measurePreserving cv.aestronglyMeasurable (measurePreserving_add_right _ e)
  calc eLpNorm (vx i) p volume
      ≤ eLpNorm (fun z => ‖v (z + e)‖ₑ + ‖v z‖ₑ + Ψe z) p volume :=
        eLpNorm_mono_eNorm cvx.aestronglyMeasurable fun z => by
          simpa only [eNorm_eq_self] using hpt' z
    _ ≤ eLpNorm (fun z => ‖v (z + e)‖ₑ) p volume + eLpNorm (fun z => ‖v z‖ₑ) p volume +
          eLpNorm Ψe p volume := by
        refine (eLpNorm_add_le (f := fun z => ‖v (z + e)‖ₑ + ‖v z‖ₑ) (g := Ψe) hp.le).trans ?_
        exact add_le_add (eLpNorm_add_le (f := fun z => ‖v (z + e)‖ₑ) (g := fun z => ‖v z‖ₑ)
          hp.le) le_rfl
    _ ≤ 2 * eLpNorm v p volume + eLpNorm (vxx i i) p volume := by
        have hv1 : eLpNorm (fun z => ‖v (z + e)‖ₑ) p volume =
            eLpNorm (fun z => v (z + e)) p volume :=
          eLpNorm_eNorm _ (cv.comp (continuous_id.add continuous_const)).aestronglyMeasurable
        have hv2 : eLpNorm (fun z => ‖v z‖ₑ) p volume = eLpNorm v p volume :=
          eLpNorm_eNorm _ cv.aestronglyMeasurable
        rw [hv1, hv2, hshift, two_mul]
        exact add_le_add le_rfl hΨn

end C12

/-- **The interpolation inequality on `W^{1,2}_p(ℝ^{d+1})`**, `p ∈ (1, ∞)`:
`‖D_i u‖_{L_p} ≤ 2‖u‖_{L_p} + ‖D_iD_i u‖_{L_p}`. -/
theorem eLpNorm_ux_le_W12p {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p univ u ut ux uxx) (i : Fin d) :
    eLpNorm (ux i) p volume ≤ 2 * eLpNorm u p volume + eLpNorm (uxx i i) p volume := by
  obtain ⟨hu1, -, hu3, hu4, v, vt, vx, vxx, hv, hvL, h1, -, h3, h4⟩ := hu
  simp only [Measure.restrict_univ] at hu1 hu3 hu4 hvL h1 h3 h4
  set e : ℕ → ℝ≥0∞ := fun n => eLpNorm (vx n i - ux i) p volume +
    2 * eLpNorm (v n - u) p volume + eLpNorm (vxx n i i - uxx i i) p volume
  have hb : ∀ n, eLpNorm (ux i) p volume ≤
      2 * eLpNorm u p volume + eLpNorm (uxx i i) p volume + e n := by
    intro n
    have hk := eLpNorm_vx_le (hv n) i hp hpt
    have s1 : eLpNorm (ux i) p volume ≤ eLpNorm (vx n i) p volume +
        eLpNorm (vx n i - ux i) p volume := by
      calc eLpNorm (ux i) p volume = eLpNorm (vx n i - (vx n i - ux i)) p volume := by
            congr 1; abel
        _ ≤ _ := eLpNorm_sub_le hp.le
    have s2 : eLpNorm (v n) p volume ≤ eLpNorm u p volume + eLpNorm (v n - u) p volume := by
      calc eLpNorm (v n) p volume = eLpNorm (u + (v n - u)) p volume := by congr 1; abel
        _ ≤ _ := eLpNorm_add_le hp.le
    have s3 : eLpNorm (vxx n i i) p volume ≤ eLpNorm (uxx i i) p volume +
        eLpNorm (vxx n i i - uxx i i) p volume := by
      calc eLpNorm (vxx n i i) p volume = eLpNorm (uxx i i + (vxx n i i - uxx i i)) p volume := by
            congr 1; abel
        _ ≤ _ := eLpNorm_add_le hp.le
    calc eLpNorm (ux i) p volume ≤ eLpNorm (vx n i) p volume +
          eLpNorm (vx n i - ux i) p volume := s1
      _ ≤ (2 * eLpNorm (v n) p volume + eLpNorm (vxx n i i) p volume) +
          eLpNorm (vx n i - ux i) p volume := add_le_add hk le_rfl
      _ ≤ (2 * (eLpNorm u p volume + eLpNorm (v n - u) p volume) +
          (eLpNorm (uxx i i) p volume + eLpNorm (vxx n i i - uxx i i) p volume)) +
          eLpNorm (vx n i - ux i) p volume := by gcongr
      _ = _ := by simp only [e]; ring
  have he : Tendsto e atTop (𝓝 0) := by
    have := ((h3 i).add (ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞)))).add
      (h4 i i)
    simpa using this
  have hc : Tendsto (fun n => 2 * eLpNorm u p volume + eLpNorm (uxx i i) p volume + e n) atTop
      (𝓝 (2 * eLpNorm u p volume + eLpNorm (uxx i i) p volume)) := by
    simpa using tendsto_const_nhds.add he
  exact ge_of_tendsto' hc hb

end ReactionDiffusionLib.Krylov.Ch04b

end
