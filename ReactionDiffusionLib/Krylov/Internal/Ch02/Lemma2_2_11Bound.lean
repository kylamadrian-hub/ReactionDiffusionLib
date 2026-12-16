/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.GreenOp
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11Kernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The `𝓛_p` bound of Krylov, Lemma 2.2.11 (i), for measurable data

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §2, Lemma 2.2.11 (i), p. 55. For `λ > 0`, `1 ≤ p < ∞` and a measurable `g` on
`ℝ^{d+1}`, with `𝒢_λ` as in Remark 2.1.3, (6) (p. 48):
`∫ |𝒢_λ g|^p ≤ λ^{−p} ∫ |g|^p`.

Proof: Krylov's proof (Remark 2.1.5, pp. 49–50) uses Minkowski's inequality; here the
kernel `λ e^{−λr} p(t, t + r, y)` is a probability density on
`(0, ∞) × ℝ^d` (`lintegral_kern`); Jensen's (here Hölder's) inequality gives
`|𝒢_λ g(t,x)|^p ≤ λ^{−p} ∫∫ λe^{−λr} p(t,t+r,y) |g(t+r, x−y)|^p dy dr`, and integrating in
`(t, x)` (Tonelli, translation invariance, `∫ p dy = 1`) gives the claim (`lintegral_kern_comp`).

## Main results

* `lintegral_kern_comp`: `∫∫ k(t; r, y) G(t + r, x − y) d(r,y) d(t,x) = ∫ G`;
* `eNorm_greenOp_le`: `|𝒢_λ g(z)| ≤ ∫ |integrand|`;
* `lintegral_rpow_greenOp_le`: `∫ |𝒢_λ g|^p ≤ λ^{−p} ∫ |g|^p`;
* `ae_lintegral_integrand_lt_top`: the integrand of (6) is integrable at a.e. point;
* `measurableSet_halfSpace`, `mem_halfSpace_add`: facts on `ℝ^{d+1}_T`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Chapter 2, §1, Remark 2.1.3 and §2, Lemma 2.2.11.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Lemma2211

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The probability density `λ e^{−λr} p(t, t + r, y)` on `(0, ∞) × ℝ^d`. -/
noncomputable def kern (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (lam t : ℝ) (q : ℝ × (Fin d → ℝ)) :
    ℝ≥0∞ :=
  ENNReal.ofReal (lam * Real.exp (-(lam * q.1))) *
    ENNReal.ofReal (heatKernelP a t (t + q.1) q.2)

/-- The integrand of Krylov (6): `e^{−λr} f(t + r, x − y) p(t, t + r, y)`. -/
noncomputable def integrand (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (f : ℝ × (Fin d → ℝ) → ℂ) (z q : ℝ × (Fin d → ℝ)) : ℂ :=
  (Real.exp (-(lam * q.1)) : ℂ) *
    (f (z.1 + q.1, z.2 - q.2) * (heatKernelP a z.1 (z.1 + q.1) q.2 : ℂ))

theorem measurable_kern {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (hκ : 0 < κ) (lam : ℝ) :
    Measurable fun w : ℝ × (ℝ × (Fin d → ℝ)) => kern a lam w.1 w.2 := by
  have hp := (measurable_heatKernelP ha hκ).comp
    (f := fun w : ℝ × (ℝ × (Fin d → ℝ)) => ((w.1, w.1 + w.2.1), w.2.2)) (by fun_prop)
  exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (ENNReal.measurable_ofReal.comp hp)

theorem lintegral_exp_Ioi {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (lam * Real.exp (-(lam * r))) = 1 := by
  have hI : ∫ r in Ioi (0 : ℝ), lam * Real.exp (-(lam * r)) = 1 := by
    rw [integral_const_mul]
    simp_rw [← neg_mul]
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hlam) 0]
    field_simp
    simp
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero (by rw [hI]; exact one_ne_zero))
    (Filter.Eventually.of_forall fun r => by positivity), hI, ENNReal.ofReal_one]

theorem lintegral_heatKernelP {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (hκ : 0 < κ) {t s : ℝ} (hts : t < s) :
    ∫⁻ y, ENNReal.ofReal (heatKernelP a t s y) = 1 := by
  have hI := integral_heatKernelP ha hκ hts
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero (by rw [hI]; exact one_ne_zero))
    (Filter.Eventually.of_forall fun y => heatKernelP_nonneg a t s y), hI, ENNReal.ofReal_one]

/-- `∫∫ k(t; r, y) Φ(t + r) dy dr = ∫ λ e^{−λr} Φ(t + r) dr` (`∫ p dy = 1`). -/
theorem lintegral_kern_mul {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (hκ : 0 < κ) (lam t : ℝ) {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, kern a lam t q * Φ (t + q.1)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ))) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (lam * Real.exp (-(lam * r))) * Φ (t + r) := by
  have hk : Measurable fun q : ℝ × (Fin d → ℝ) => kern a lam t q :=
    (measurable_kern ha hκ lam).comp (f := fun q => (t, q)) (by fun_prop)
  have hm : Measurable fun q : ℝ × (Fin d → ℝ) => kern a lam t q * Φ (t + q.1) :=
    hk.mul (hΦ.comp (by fun_prop))
  rw [lintegral_prod _ hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hp : Measurable fun y : Fin d → ℝ => ENNReal.ofReal (heatKernelP a t (t + r) y) :=
    ENNReal.measurable_ofReal.comp ((measurable_heatKernelP ha hκ).comp
      (f := fun y => ((t, t + r), y)) (by fun_prop))
  simp only [kern]
  simp_rw [mul_right_comm _ (ENNReal.ofReal (heatKernelP a t (t + _) _))]
  rw [lintegral_const_mul _ hp, lintegral_heatKernelP ha hκ (lt_add_of_pos_right t hr), mul_one]

/-- The kernel is a probability density: `∫∫ λ e^{−λr} p(t, t + r, y) dy dr = 1`. -/
theorem lintegral_kern {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (hκ : 0 < κ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ∫⁻ q, kern a lam t q
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ))) = 1 := by
  have h := lintegral_kern_mul ha hκ lam t (Φ := fun _ => 1) measurable_const
  simp only [mul_one] at h
  rw [h, lintegral_exp_Ioi hlam]

/-- Tonelli: `∫_{ℝ^{d+1}} ∫ k(t; r, y) G(t + r, x − y) d(r, y) d(t, x) = ∫_{ℝ^{d+1}} G`. -/
theorem lintegral_kern_comp {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (hκ : 0 < κ) {lam : ℝ} (hlam : 0 < lam) {G : ℝ × (Fin d → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z : ℝ × (Fin d → ℝ), ∫⁻ q, kern a lam z.1 q * G (z.1 + q.1, z.2 - q.2)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ))) =
      ∫⁻ z, G z := by
  set ν := (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ)) with hν
  have hk := measurable_kern ha hκ lam (d := d)
  set Φ : ℝ → ℝ≥0∞ := fun s => ∫⁻ x, G (s, x) with hΦdef
  have hΦ : Measurable Φ := hG.lintegral_prod_right'
  have hF : Measurable fun w : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) =>
      kern a lam w.1.1 w.2 * G (w.1.1 + w.2.1, w.1.2 - w.2.2) :=
    (hk.comp (f := fun w : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) => (w.1.1, w.2))
      (by fun_prop)).mul (hG.comp (by fun_prop))
  -- step 1: integrate in `x` first
  have h1 : ∀ t : ℝ, ∫⁻ x, ∫⁻ q, kern a lam t q * G (t + q.1, x - q.2) ∂ν =
      ∫⁻ q, kern a lam t q * Φ (t + q.1) ∂ν := by
    intro t
    have hm : Measurable fun w : (Fin d → ℝ) × (ℝ × (Fin d → ℝ)) =>
        kern a lam t w.2 * G (t + w.2.1, w.1 - w.2.2) :=
      hF.comp (f := fun w : (Fin d → ℝ) × (ℝ × (Fin d → ℝ)) => ((t, w.1), w.2)) (by fun_prop)
    rw [lintegral_lintegral_swap (f := fun x q => kern a lam t q * G (t + q.1, x - q.2))
      hm.aemeasurable]
    refine lintegral_congr fun q => ?_
    rw [lintegral_const_mul _ (f := fun x => G (t + q.1, x - q.2)) (hG.comp (by fun_prop))]
    congr 1
    exact lintegral_sub_right_eq_self (fun x => G (t + q.1, x)) q.2
  have hL : ∫⁻ z : ℝ × (Fin d → ℝ), ∫⁻ q, kern a lam z.1 q * G (z.1 + q.1, z.2 - q.2) ∂ν =
      ∫⁻ t, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (lam * Real.exp (-(lam * r))) * Φ (t + r) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun t => ?_
    rw [h1 t, lintegral_kern_mul ha hκ lam t hΦ]
  have hm2 : Measurable fun w : ℝ × ℝ =>
      ENNReal.ofReal (lam * Real.exp (-(lam * w.2))) * Φ (w.1 + w.2) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hΦ.comp (by fun_prop))
  rw [hL, lintegral_lintegral_swap
    (f := fun t r => ENNReal.ofReal (lam * Real.exp (-(lam * r))) * Φ (t + r))
    hm2.aemeasurable]
  have h2 : ∀ r : ℝ, ∫⁻ t, ENNReal.ofReal (lam * Real.exp (-(lam * r))) * Φ (t + r) =
      ENNReal.ofReal (lam * Real.exp (-(lam * r))) * ∫⁻ t, Φ t := by
    intro r
    rw [lintegral_const_mul _ (f := fun t => Φ (t + r)) (hΦ.comp (measurable_add_const r)),
      lintegral_add_right_eq_self Φ r]
  simp_rw [h2]
  rw [lintegral_mul_const _ (f := fun r => ENNReal.ofReal (lam * Real.exp (-(lam * r))))
    (ENNReal.measurable_ofReal.comp (by fun_prop)), lintegral_exp_Ioi hlam,
    one_mul, Measure.volume_eq_prod, lintegral_prod _ hG.aemeasurable]

/-- Jensen's inequality for a probability density `k`: `∫ k h ≤ (∫ k h^p)^{1/p}`, `p ≥ 1`. -/
theorem lintegral_mul_le_rpow {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {k h : α → ℝ≥0∞} (hk : Measurable k) (hh : Measurable h) (hk1 : ∫⁻ x, k x ∂μ = 1)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, k x * h x ∂μ ≤ (∫⁻ x, k x * h x ^ p ∂μ) ^ (1 / p) := by
  have : IsProbabilityMeasure (μ.withDensity k) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hk1]⟩
  have H := eLpNorm'_le_eLpNorm'_of_exponent_le one_pos hp (μ.withDensity k)
    hh.aestronglyMeasurable
  simp only [eLpNorm'_eq_lintegral_eNorm, eNorm_eq_self, ENNReal.rpow_one, div_one] at H
  rw [lintegral_withDensity_eq_lintegral_mul _ hk hh,
    lintegral_withDensity_eq_lintegral_mul _ hk (hh.pow_const p)] at H
  exact H

theorem eNorm_ofReal_complex {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ₑ = ENNReal.ofReal x := by
  rw [← ofReal_norm, Complex.norm_of_nonneg hx]

theorem eNorm_integrand {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {lam : ℝ} (hlam : 0 < lam)
    (f : ℝ × (Fin d → ℝ) → ℂ) (z q : ℝ × (Fin d → ℝ)) :
    ‖integrand a lam f z q‖ₑ =
      ENNReal.ofReal lam⁻¹ * (kern a lam z.1 q * ‖f (z.1 + q.1, z.2 - q.2)‖ₑ) := by
  have hc : ENNReal.ofReal lam⁻¹ * ENNReal.ofReal lam = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hlam.le), inv_mul_cancel₀ hlam.ne', ENNReal.ofReal_one]
  have key : ∀ E F P : ℝ≥0∞,
      E * (F * P) = ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal lam * E * P * F) :=
    fun E F P => by
      rw [show ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal lam * E * P * F) =
        (ENNReal.ofReal lam⁻¹ * ENNReal.ofReal lam) * (E * (F * P)) by ring, hc, one_mul]
  simp only [integrand, kern, eNorm_mul]
  rw [eNorm_ofReal_complex (Real.exp_pos _).le, eNorm_ofReal_complex (heatKernelP_nonneg _ _ _ _),
    ENNReal.ofReal_mul hlam.le]
  exact key _ _ _

theorem measurable_integrand {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (hκ : 0 < κ) (lam : ℝ) {g : ℝ × (Fin d → ℝ) → ℂ} (hg : Measurable g) :
    Measurable fun w : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) => integrand a lam g w.1 w.2 := by
  have hp := (measurable_heatKernelP ha hκ).comp
    (f := fun w : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) => ((w.1.1, w.1.1 + w.2.1), w.2.2))
    (by fun_prop)
  exact (Complex.measurable_ofReal.comp (by fun_prop)).mul
    ((hg.comp (by fun_prop)).mul (Complex.measurable_ofReal.comp hp))

/-- `|𝒢_λ g(z)| ≤ ∫∫ |e^{−λr} g(t + r, x − y) p(t, t + r, y)| dy dr`. -/
theorem eNorm_greenOp_le {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (hκ : 0 < κ) (lam : ℝ) {g : ℝ × (Fin d → ℝ) → ℂ} (hg : Measurable g)
    (z : ℝ × (Fin d → ℝ)) :
    ‖greenOp a lam g z‖ₑ ≤ ∫⁻ q, ‖integrand a lam g z q‖ₑ
      ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ))) := by
  have hm : Measurable fun q : ℝ × (Fin d → ℝ) => integrand a lam g z q :=
    (measurable_integrand ha hκ lam hg).comp (f := fun q => (z, q)) (by fun_prop)
  rw [lintegral_prod _ hm.eNorm.aemeasurable]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun r => ?_)
  rw [eNorm_mul]
  simp only [integrand, eNorm_mul]
  rw [lintegral_const_mul' _ _ eNorm_ne_top]
  gcongr
  exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => by
    rw [eNorm_mul])

/-- The pointwise Jensen bound: `|𝒢_λ g(z)| ≤ λ^{−1} (∫∫ k |g(t + r, x − y)|^p)^{1/p}`. -/
theorem lintegral_eNorm_integrand_le {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (hκ : 0 < κ) {lam : ℝ} (hlam : 0 < lam) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : Measurable g) {p : ℝ} (hp : 1 ≤ p) (z : ℝ × (Fin d → ℝ)) :
    ∫⁻ q, ‖integrand a lam g z q‖ₑ
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ))) ≤
      ENNReal.ofReal lam⁻¹ * (∫⁻ q, kern a lam z.1 q * ‖g (z.1 + q.1, z.2 - q.2)‖ₑ ^ p
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ)))) ^ (1 / p) := by
  have hk : Measurable fun q : ℝ × (Fin d → ℝ) => kern a lam z.1 q :=
    (measurable_kern ha hκ lam).comp (f := fun q => (z.1, q)) (by fun_prop)
  have hgm : Measurable fun q : ℝ × (Fin d → ℝ) => ‖g (z.1 + q.1, z.2 - q.2)‖ₑ :=
    (hg.comp (by fun_prop)).eNorm
  have hm : Measurable fun q : ℝ × (Fin d → ℝ) => kern a lam z.1 q * ‖g (z.1 + q.1, z.2 - q.2)‖ₑ :=
    hk.mul hgm
  simp_rw [eNorm_integrand hlam]
  rw [lintegral_const_mul _ hm]
  gcongr
  exact lintegral_mul_le_rpow _ hk hgm (lintegral_kern ha hκ hlam z.1) hp

/-- `|𝒢_λ g(z)|^p ≤ λ^{−p} ∫∫ k(t; r, y) |g(t + r, x − y)|^p d(r, y)`. -/
theorem eNorm_greenOp_rpow_le {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (hκ : 0 < κ) {lam : ℝ} (hlam : 0 < lam) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : Measurable g) {p : ℝ} (hp : 1 ≤ p) (z : ℝ × (Fin d → ℝ)) :
    ‖greenOp a lam g z‖ₑ ^ p ≤
      ENNReal.ofReal lam⁻¹ ^ p * ∫⁻ q, kern a lam z.1 q * ‖g (z.1 + q.1, z.2 - q.2)‖ₑ ^ p
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ))) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  calc ‖greenOp a lam g z‖ₑ ^ p
      ≤ (ENNReal.ofReal lam⁻¹ * (∫⁻ q, kern a lam z.1 q * ‖g (z.1 + q.1, z.2 - q.2)‖ₑ ^ p
          ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ)))) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow ((eNorm_greenOp_le ha hκ lam hg z).trans
          (lintegral_eNorm_integrand_le ha hκ hlam hg hp z)) hp0.le
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, one_div, ENNReal.rpow_inv_rpow hp0.ne']

theorem measurable_lintegral_kern {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (hκ : 0 < κ) (lam : ℝ) {G : ℝ × (Fin d → ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    Measurable fun z : ℝ × (Fin d → ℝ) => ∫⁻ q, kern a lam z.1 q * G (z.1 + q.1, z.2 - q.2)
      ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ))) := by
  have hm : Measurable fun w : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) =>
      kern a lam w.1.1 w.2 * G (w.1.1 + w.2.1, w.1.2 - w.2.2) :=
    ((measurable_kern ha hκ lam).comp
      (f := fun w : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) => (w.1.1, w.2)) (by fun_prop)).mul
      (hG.comp (by fun_prop))
  exact hm.lintegral_prod_right'

/-- **Krylov, Lemma 2.2.11 (i), the estimate on `ℝ^{d+1}`:** `∫ |𝒢_λ g|^p ≤ λ^{−p} ∫ |g|^p`. -/
theorem lintegral_rpow_greenOp_le {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (hκ : 0 < κ) {lam : ℝ} (hlam : 0 < lam) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : Measurable g) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ z, ‖greenOp a lam g z‖ₑ ^ p ≤ ENNReal.ofReal lam⁻¹ ^ p * ∫⁻ z, ‖g z‖ₑ ^ p := by
  have hG : Measurable fun z => ‖g z‖ₑ ^ p := hg.eNorm.pow_const p
  calc ∫⁻ z, ‖greenOp a lam g z‖ₑ ^ p
      ≤ ∫⁻ z, ENNReal.ofReal lam⁻¹ ^ p * ∫⁻ q, kern a lam z.1 q *
          ‖g (z.1 + q.1, z.2 - q.2)‖ₑ ^ p
          ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ))) :=
        lintegral_mono fun z => eNorm_greenOp_rpow_le ha hκ hlam hg hp z
    _ = _ := by
        rw [lintegral_const_mul _ (measurable_lintegral_kern ha hκ lam hG),
          lintegral_kern_comp ha hκ hlam hG]

/-- The integrand of (6) has a finite integral at almost every point, if `∫ |g|^p < ∞`. -/
theorem ae_lintegral_integrand_lt_top {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (hκ : 0 < κ) {lam : ℝ} (hlam : 0 < lam) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : Measurable g) {p : ℝ} (hp : 1 ≤ p) (hgp : ∫⁻ z, ‖g z‖ₑ ^ p < ∞) :
    ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))), ∫⁻ q, ‖integrand a lam g z q‖ₑ
      ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ))) < ∞ := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hG : Measurable fun z => ‖g z‖ₑ ^ p := hg.eNorm.pow_const p
  have hfin := ae_lt_top (measurable_lintegral_kern ha hκ lam hG)
    (by rw [lintegral_kern_comp ha hκ hlam hG]; exact hgp.ne)
  filter_upwards [hfin] with z hz
  refine (lintegral_eNorm_integrand_le ha hκ hlam hg hp z).trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hz.ne)

/-- `ℝ^{d+1}_T` is measurable. -/
theorem measurableSet_halfSpace (d : ℕ) (T : WithBot ℝ) : MeasurableSet (halfSpace d T) := by
  induction T using WithBot.recBotCoe with
  | bot =>
    have : halfSpace d ⊥ = univ := Set.eq_univ_of_forall fun z => WithBot.bot_lt_coe z.1
    rw [this]
    exact MeasurableSet.univ
  | coe T0 =>
    have : halfSpace d (T0 : WithBot ℝ) = Prod.fst ⁻¹' Ioi T0 := by
      ext z
      simp [halfSpace]
    rw [this]
    exact measurable_fst measurableSet_Ioi

/-- `(t, x) ∈ ℝ^{d+1}_T`, `r > 0` ⇒ `(t + r, y) ∈ ℝ^{d+1}_T`. -/
theorem mem_halfSpace_add {d : ℕ} {T : WithBot ℝ} {z : ℝ × (Fin d → ℝ)}
    (hz : z ∈ halfSpace d T) {r : ℝ} (hr : 0 < r) (x : Fin d → ℝ) :
    (z.1 + r, x) ∈ halfSpace d T :=
  lt_trans hz (WithBot.coe_lt_coe.2 (lt_add_of_pos_right _ hr))

end ReactionDiffusionLib.Krylov.Lemma2211

end
