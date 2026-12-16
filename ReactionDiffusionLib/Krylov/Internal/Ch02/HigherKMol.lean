/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.HigherKBasic
public import ReactionDiffusionLib.Krylov.Internal.Ch02.SolvCorr

/-!
# Convolution in `x` on `ℝ^{d+1}_T`

Infrastructure for Krylov, GSM 96, Theorem 2.2.12 (p. 56) for `k ≥ 0`. For `g` on
`ℝ^{d+1}_T = (T, ∞) × ℝ^d` and a kernel `h` on `ℝ^d`, the convolution in `x`
`xmol g h (t, y) = ∫ g(t, y − x) h(x) dx`
only uses the values of `g` in `ℝ^{d+1}_T` at points of `ℝ^{d+1}_T`. Here:
* the shifts `(t, y) ↦ (t, y − x)` preserve the measure of `ℝ^{d+1}_T`, and
  `(z, x) ↦ (t, y − x)` is quasi-measure-preserving, so `xmol` respects a.e. equality;
* Young's inequality `‖xmol g h‖_{L_2} ≤ ‖h‖_{L_1} ‖g‖_{L_2}` (Cauchy–Schwarz and Tonelli);
* for `g ∈ L_2`, the integral defining `xmol g h z` converges for a.e. `z`; hence linearity.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.HigherK

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ} {T : WithBot ℝ}

/-- The convolution in `x`: `xmol g h (t, y) = ∫ g(t, y − x) h(x) dx`. -/
noncomputable def xmol (g : ℝ × (Fin d → ℝ) → ℂ) (h : (Fin d → ℝ) → ℝ)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ∫ x, g (z.1, z.2 - x) * (h x : ℂ)

/-- The shift `(t, y) ↦ (t, y − x)`. -/
def xshift (x : Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) := (z.1, z.2 - x)

theorem xshift_eq (x : Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) : xshift x z = z - ((0 : ℝ), x) := by
  ext <;> simp [xshift]

theorem mem_halfSpace_xshift {x : Fin d → ℝ} {z : ℝ × (Fin d → ℝ)} :
    xshift x z ∈ halfSpace d T ↔ z ∈ halfSpace d T := Iff.rfl

theorem measurePreserving_xshift (x : Fin d → ℝ) :
    MeasurePreserving (xshift x) (volume.restrict (halfSpace d T))
      (volume.restrict (halfSpace d T)) := by
  rw [volume_restrict_halfSpace]
  exact (MeasurePreserving.id _).prod (measurePreserving_sub_right volume x)

theorem measurableEmbedding_xshift (x : Fin d → ℝ) : MeasurableEmbedding (xshift (d := d) x) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.subRight x)).measurableEmbedding

theorem lintegral_xshift (x : Fin d → ℝ) (F : ℝ × (Fin d → ℝ) → ℝ≥0∞) :
    ∫⁻ z, F (xshift x z) ∂volume.restrict (halfSpace d T) =
      ∫⁻ z, F z ∂volume.restrict (halfSpace d T) :=
  (measurePreserving_xshift x).lintegral_comp_emb (measurableEmbedding_xshift x) F

theorem measurable_xshift_uncurry :
    Measurable fun p : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) => xshift p.2 p.1 :=
  measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)

/-- `(z, x) ↦ (t, y − x)` is quasi-measure-preserving from `ℝ^{d+1}_T × ℝ^d` to `ℝ^{d+1}_T`. -/
theorem quasiMeasurePreserving_xshift :
    QuasiMeasurePreserving (fun p : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) => xshift p.2 p.1)
      ((volume.restrict (halfSpace d T)).prod volume) (volume.restrict (halfSpace d T)) := by
  refine ⟨measurable_xshift_uncurry.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply measurable_xshift_uncurry hs,
    Measure.prod_apply_symm (measurable_xshift_uncurry hs)]
  have : ∀ x : Fin d → ℝ, (volume.restrict (halfSpace d T))
      ((fun z => (z, x)) ⁻¹' ((fun p : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) =>
        xshift p.2 p.1) ⁻¹' s)) = 0 := fun x => by
    rw [← h0]
    exact (measurePreserving_xshift x).measure_preimage hs.nullMeasurableSet
  simp [this]

/-- For `g = g'` a.e. in `ℝ^{d+1}_T`, for a.e. `z` the slices `x ↦ g(t, y − x)` agree a.e. -/
theorem ae_ae_xshift_eq {g g' : ℝ × (Fin d → ℝ) → ℂ}
    (hg : g =ᵐ[volume.restrict (halfSpace d T)] g') :
    ∀ᵐ z ∂volume.restrict (halfSpace d T), ∀ᵐ x, g (xshift x z) = g' (xshift x z) :=
  Measure.ae_ae_of_ae_prod (QuasiMeasurePreserving.ae quasiMeasurePreserving_xshift hg)

theorem xmol_congr_ae {g g' : ℝ × (Fin d → ℝ) → ℂ}
    (hg : g =ᵐ[volume.restrict (halfSpace d T)] g') (h : (Fin d → ℝ) → ℝ) :
    xmol g h =ᵐ[volume.restrict (halfSpace d T)] xmol g' h := by
  filter_upwards [ae_ae_xshift_eq hg] with z hz
  exact integral_congr_ae (hz.mono fun x hx => by simp only [xshift] at hx; simp [hx])

theorem stronglyMeasurable_xmol {g : ℝ × (Fin d → ℝ) → ℂ} (hg : StronglyMeasurable g)
    {h : (Fin d → ℝ) → ℝ} (hh : Measurable h) : StronglyMeasurable (xmol g h) := by
  refine StronglyMeasurable.integral_prod_right'
    (f := fun p : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) => g (xshift p.2 p.1) * (h p.2 : ℂ)) ?_
  exact (hg.comp_measurable measurable_xshift_uncurry).mul
    (Complex.measurable_ofReal.comp (hh.comp measurable_snd)).stronglyMeasurable

theorem aestronglyMeasurable_xmol {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict (halfSpace d T))) {h : (Fin d → ℝ) → ℝ}
    (hh : Measurable h) : AEStronglyMeasurable (xmol g h) (volume.restrict (halfSpace d T)) :=
  ⟨_, stronglyMeasurable_xmol hg.stronglyMeasurable_mk hh, xmol_congr_ae hg.ae_eq_mk h⟩

/-! ### Young's inequality -/

/-- Cauchy–Schwarz: `(∫ A H)² ≤ (∫ H) (∫ A² H)`. -/
theorem sq_lintegral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {A H : α → ℝ≥0∞}
    (hA : AEMeasurable A μ) (hH : AEMeasurable H μ) :
    (∫⁻ x, A x * H x ∂μ) ^ 2 ≤ (∫⁻ x, H x ∂μ) * ∫⁻ x, A x ^ 2 * H x ∂μ := by
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun x => A x * H x ^ (1 / 2 : ℝ)) (g := fun x => H x ^ (1 / 2 : ℝ))
    (hA.mul (hH.pow_const _)) (hH.pow_const _)
  have e1 : ∀ x, ((fun x => A x * H x ^ (1 / 2 : ℝ)) * fun x => H x ^ (1 / 2 : ℝ)) x =
      A x * H x := by
    intro x
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← sq, sq_rpow_half]
  have e2 : ∀ x, (A x * H x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = A x ^ 2 * H x := by
    intro x
    rw [ENNReal.rpow_two, mul_pow, sq_rpow_half]
  have e3 : ∀ x, (H x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = H x := by
    intro x
    rw [ENNReal.rpow_two, sq_rpow_half]
  simp_rw [e1, e2, e3] at hcs
  calc (∫⁻ x, A x * H x ∂μ) ^ 2 ≤ ((∫⁻ x, A x ^ 2 * H x ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, H x ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, sq_rpow_half, sq_rpow_half, mul_comm]

/-- The majorant `∫ |g(t, y − x)| |h(x)| dx` of `|xmol g h (t, y)|`. -/
noncomputable def xmolBound (g : ℝ × (Fin d → ℝ) → ℂ) (h : (Fin d → ℝ) → ℝ)
    (z : ℝ × (Fin d → ℝ)) : ℝ≥0∞ :=
  ∫⁻ x, ‖g (xshift x z)‖ₑ * ‖(h x : ℂ)‖ₑ

theorem eNorm_xmol_le (g : ℝ × (Fin d → ℝ) → ℂ) (h : (Fin d → ℝ) → ℝ) (z : ℝ × (Fin d → ℝ)) :
    ‖xmol g h z‖ₑ ≤ xmolBound g h z :=
  (eNorm_integral_le_lintegral_eNorm _).trans_eq (by simp_rw [eNorm_mul]; rfl)

theorem measurable_xmolBound {g : ℝ × (Fin d → ℝ) → ℂ} (hg : Measurable g)
    {h : (Fin d → ℝ) → ℝ} (hh : Measurable h) : Measurable (xmolBound g h) :=
  Measurable.lintegral_prod_right' (f := fun p : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) =>
    ‖g (xshift p.2 p.1)‖ₑ * ‖(h p.2 : ℂ)‖ₑ)
    ((hg.comp measurable_xshift_uncurry).eNorm.mul
      (Complex.measurable_ofReal.comp (hh.comp measurable_snd)).eNorm)

/-- **Young's inequality** for the majorant: `∫ B² ≤ ‖h‖²_{L_1} ∫ |g|²` on `ℝ^{d+1}_T`. -/
theorem lintegral_xmolBound_sq_le {g : ℝ × (Fin d → ℝ) → ℂ} (hg : Measurable g)
    {h : (Fin d → ℝ) → ℝ} (hh : Measurable h) :
    ∫⁻ z, xmolBound g h z ^ 2 ∂volume.restrict (halfSpace d T) ≤
      (∫⁻ x, ‖(h x : ℂ)‖ₑ) ^ 2 * ∫⁻ z, ‖g z‖ₑ ^ 2 ∂volume.restrict (halfSpace d T) := by
  set ν := volume.restrict (halfSpace d T)
  set H : (Fin d → ℝ) → ℝ≥0∞ := fun x => ‖(h x : ℂ)‖ₑ
  have hH : Measurable H := (Complex.measurable_ofReal.comp hh).eNorm
  have hm : Measurable (Function.uncurry fun z x => ‖g (xshift x z)‖ₑ ^ 2 * H x) :=
    ((hg.comp measurable_xshift_uncurry).eNorm.pow_const 2).mul (hH.comp measurable_snd)
  calc ∫⁻ z, xmolBound g h z ^ 2 ∂ν
      ≤ ∫⁻ z, (∫⁻ x, H x) * (∫⁻ x, ‖g (xshift x z)‖ₑ ^ 2 * H x) ∂ν :=
        lintegral_mono fun z => sq_lintegral_mul_le volume
          ((hg.comp (measurable_xshift_uncurry.comp
            (measurable_const.prodMk measurable_id))).eNorm.aemeasurable) hH.aemeasurable
    _ = (∫⁻ x, H x) * ∫⁻ x, (∫⁻ z, ‖g (xshift x z)‖ₑ ^ 2 * H x ∂ν) := by
        rw [lintegral_const_mul _ (f := fun z => ∫⁻ x, ‖g (xshift x z)‖ₑ ^ 2 * H x)
          hm.lintegral_prod_right', lintegral_lintegral_swap hm.aemeasurable]
    _ = (∫⁻ x, H x) * ∫⁻ x, H x * (∫⁻ z, ‖g z‖ₑ ^ 2 ∂ν) := by
        congr 1
        refine lintegral_congr fun x => ?_
        rw [lintegral_mul_const' _ _ (by simp [H]), mul_comm,
          lintegral_xshift x (fun z => ‖g z‖ₑ ^ 2)]
    _ = _ := by
        rw [lintegral_mul_const _ hH, sq]
        ring

/-- **Young's inequality** `‖xmol g h‖_{L_2(ℝ^{d+1}_T)} ≤ ‖h‖_{L_1} ‖g‖_{L_2(ℝ^{d+1}_T)}`. -/
theorem eLpNorm_xmol_le {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict (halfSpace d T))) {h : (Fin d → ℝ) → ℝ}
    (hh : Measurable h) :
    eLpNorm (xmol g h) 2 (volume.restrict (halfSpace d T)) ≤
      (∫⁻ x, ‖(h x : ℂ)‖ₑ) * eLpNorm g 2 (volume.restrict (halfSpace d T)) := by
  set g₀ := hg.mk g
  have hg₀ : Measurable g₀ := hg.stronglyMeasurable_mk.measurable
  rw [eLpNorm_congr_ae (xmol_congr_ae hg.ae_eq_mk h), eLpNorm_congr_ae hg.ae_eq_mk,
    ← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow,
    eLpNorm_two_sq (stronglyMeasurable_xmol hg.stronglyMeasurable_mk hh).aestronglyMeasurable,
    eLpNorm_two_sq hg.stronglyMeasurable_mk.aestronglyMeasurable]
  exact (lintegral_mono fun z => pow_le_pow_left' (eNorm_xmol_le g₀ h z) 2).trans
    (lintegral_xmolBound_sq_le hg₀ hh)

/-- `‖h‖_{L_1} < ∞` for continuous compactly supported `h`. -/
theorem lintegral_kernel_lt_top {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    (hs : HasCompactSupport h) : ∫⁻ x, ‖(h x : ℂ)‖ₑ < ⊤ :=
  ((Complex.continuous_ofReal.comp hh).integrable_of_hasCompactSupport
    (hs.comp_left Complex.ofReal_zero)).2

theorem memLp_xmol {g : ℝ × (Fin d → ℝ) → ℂ} (hg : MemLp g 2 (volume.restrict (halfSpace d T)))
    {h : (Fin d → ℝ) → ℝ} (hh : Continuous h) (hs : HasCompactSupport h) :
    MemLp (xmol g h) 2 (volume.restrict (halfSpace d T)) :=
  (eLpNorm_xmol_le hg.aestronglyMeasurable hh.measurable).trans_lt
    (ENNReal.mul_lt_top (lintegral_kernel_lt_top hh hs) hg.eLpNorm_lt_top)

/-- For `g ∈ L_2(ℝ^{d+1}_T)`, the integral defining `xmol g h z` converges for a.e. `z`. -/
theorem ae_integrable_xmol {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : MemLp g 2 (volume.restrict (halfSpace d T))) {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    (hs : HasCompactSupport h) :
    ∀ᵐ z ∂volume.restrict (halfSpace d T),
      Integrable fun x => g (z.1, z.2 - x) * (h x : ℂ) := by
  set g₀ := hg.aestronglyMeasurable.mk g
  have hg₀ : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfin : ∫⁻ z, xmolBound g₀ h z ^ 2 ∂volume.restrict (halfSpace d T) < ⊤ := by
    refine (lintegral_xmolBound_sq_le hg₀ hh.measurable).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top (lintegral_kernel_lt_top hh hs)) ?_)
    rw [← eLpNorm_two_sq hg.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable,
      ← eLpNorm_congr_ae hg.aestronglyMeasurable.ae_eq_mk]
    exact ENNReal.pow_lt_top hg.eLpNorm_lt_top
  have hlt := ae_lt_top ((measurable_xmolBound hg₀ hh.measurable).pow_const 2) hfin.ne
  filter_upwards [hlt, ae_ae_xshift_eq hg.aestronglyMeasurable.ae_eq_mk] with z hz hze
  have hint : Integrable fun x => g₀ (z.1, z.2 - x) * (h x : ℂ) := by
    refine ⟨((hg₀.comp (measurable_const.prodMk (measurable_const.sub measurable_id))).mul
      (Complex.measurable_ofReal.comp hh.measurable)).aestronglyMeasurable, ?_⟩
    have : xmolBound g₀ h z < ⊤ := by
      by_contra hc
      rw [not_lt, top_le_iff] at hc
      simp [hc] at hz
    simpa [HasFiniteIntegral, xmolBound, xshift, eNorm_mul] using this
  exact hint.congr (hze.mono fun x hx => by simp only [xshift] at hx; simp only; rw [hx])

theorem xmol_add_ae {g₁ g₂ : ℝ × (Fin d → ℝ) → ℂ}
    (hg₁ : MemLp g₁ 2 (volume.restrict (halfSpace d T)))
    (hg₂ : MemLp g₂ 2 (volume.restrict (halfSpace d T))) {h : (Fin d → ℝ) → ℝ}
    (hh : Continuous h) (hs : HasCompactSupport h) :
    xmol (g₁ + g₂) h =ᵐ[volume.restrict (halfSpace d T)] xmol g₁ h + xmol g₂ h := by
  filter_upwards [ae_integrable_xmol hg₁ hh hs, ae_integrable_xmol hg₂ hh hs] with z h1 h2
  simp only [xmol, Pi.add_apply, add_mul]
  exact integral_add h1 h2

theorem xmol_sub_ae {g₁ g₂ : ℝ × (Fin d → ℝ) → ℂ}
    (hg₁ : MemLp g₁ 2 (volume.restrict (halfSpace d T)))
    (hg₂ : MemLp g₂ 2 (volume.restrict (halfSpace d T))) {h : (Fin d → ℝ) → ℝ}
    (hh : Continuous h) (hs : HasCompactSupport h) :
    xmol (g₁ - g₂) h =ᵐ[volume.restrict (halfSpace d T)] xmol g₁ h - xmol g₂ h := by
  filter_upwards [ae_integrable_xmol hg₁ hh hs, ae_integrable_xmol hg₂ hh hs] with z h1 h2
  simp only [xmol, Pi.sub_apply, sub_mul]
  exact integral_sub h1 h2

/-- Multiplication by a function of `t` commutes with `xmol`. -/
theorem xmol_mul_time (c : ℝ → ℂ) (g : ℝ × (Fin d → ℝ) → ℂ) (h : (Fin d → ℝ) → ℝ)
    (z : ℝ × (Fin d → ℝ)) : xmol (fun z => c z.1 * g z) h z = c z.1 * xmol g h z := by
  simp only [xmol, mul_assoc]
  exact integral_const_mul _ _

/-- `xmol` is additive in the kernel where both integrals converge. -/
theorem xmol_kernel_sub_ae {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : MemLp g 2 (volume.restrict (halfSpace d T))) {h₁ h₂ : (Fin d → ℝ) → ℝ}
    (hh₁ : Continuous h₁) (hs₁ : HasCompactSupport h₁) (hh₂ : Continuous h₂)
    (hs₂ : HasCompactSupport h₂) :
    xmol g (h₁ - h₂) =ᵐ[volume.restrict (halfSpace d T)] xmol g h₁ - xmol g h₂ := by
  filter_upwards [ae_integrable_xmol hg hh₁ hs₁, ae_integrable_xmol hg hh₂ hs₂] with z h1 h2
  simp only [xmol, Pi.sub_apply, Complex.ofReal_sub, mul_sub]
  exact integral_sub h1 h2

end ReactionDiffusionLib.Krylov.HigherK

end
