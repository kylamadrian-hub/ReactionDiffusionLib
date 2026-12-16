/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicSobolev.Internal.BoxOscillation
public import ReactionDiffusionLib.ParabolicSobolev.Internal.Campanato
public import ReactionDiffusionLib.ParabolicSobolev.Internal.LpAverage
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Parabolic Hölder estimate of a function by `L_p` norms of its first derivatives

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Lemma 4.2.2 (4) and Exercises 10.1.9, 10.1.14. For `p > d + 2` and `α = 1 − (d+2)/p`: if `f` has
continuous derivatives `∂_t f`, `D_i f` along the coordinate lines on an open `Ω` with
`∂_t f, D_i f ∈ L_p(Ω)`, then for every box `B(c, r) ⊆ Ω` with `r ≤ R` and `z, w ∈ B(c, r)`,
`‖f z − f w‖ ≤ N(d, α) (R ‖∂_t f‖_{L_p(Ω)} + 2 |B_1| Σ_i ‖D_i f‖_{L_p(Ω)}) r^α`.

Steps: mean oscillation ≤ normalised double oscillation
(`ofReal_setAverage_norm_sub_le`), the double oscillation on boxes (`BoxOscillation.lean`),
Hölder's inequality (`LpAverage.lean`), and the Campanato estimate (`Campanato.lean`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory Set Metric
open scoped ENNReal

section Average

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The mean oscillation is at most the normalised double oscillation:
`⨍_s ‖f − f_s‖ ≤ |s|⁻² ∫_s ∫_s ‖f y − f q‖`. -/
theorem ofReal_setAverage_norm_sub_le {s : Set X} (h0 : μ s ≠ 0) (htop : μ s ≠ ∞)
    {f : X → F} (hf : IntegrableOn f s μ) :
    ENNReal.ofReal (⨍ y in s, ‖f y - ⨍ w in s, f w ∂μ‖ ∂μ) ≤
      (μ s)⁻¹ * ((μ s)⁻¹ * ∫⁻ y in s, ∫⁻ q in s, ‖f y - f q‖ₑ ∂μ ∂μ) := by
  set a := ⨍ w in s, f w ∂μ
  have hpos : 0 < μ.real s := ENNReal.toReal_pos h0 htop
  have hinv : ENNReal.ofReal (μ.real s)⁻¹ = (μ s)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hpos, measureReal_def, ENNReal.ofReal_toReal htop]
  have hpt : ∀ y, ‖f y - a‖ₑ ≤ (μ s)⁻¹ * ∫⁻ q in s, ‖f y - f q‖ₑ ∂μ := by
    intro y
    have h1 : f y - a = ⨍ q in s, (f y - f q) ∂μ := by
      rw [setAverage_fun_sub (integrableOn_const htop) hf, setAverage_const h0 htop]
    rw [h1, setAverage_eq]
    refine eNorm_smul_le.trans ?_
    rw [Real.eNorm_eq_ofReal (inv_nonneg.2 measureReal_nonneg), hinv]
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  have hint : Integrable (fun y => f y - a) (μ.restrict s) := hf.sub (integrableOn_const htop)
  rw [setAverage_eq, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.2 measureReal_nonneg), hinv,
    ofReal_integral_norm_eq_lintegral_eNorm hint]
  gcongr
  calc ∫⁻ y in s, ‖f y - a‖ₑ ∂μ ≤ ∫⁻ y in s, (μ s)⁻¹ * ∫⁻ q in s, ‖f y - f q‖ₑ ∂μ ∂μ :=
        lintegral_mono hpt
    _ = _ := lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0)

end Average

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- `|B_1|`, the volume of the unit ball of `ℝ^d` (sup norm), the constant of the Poincaré
inequality on cubes. -/
noncomputable def unitBallVol (d : ℕ) : ℝ := volume.real (ball (0 : Fin d → ℝ) 1)

theorem unitBallVol_nonneg (d : ℕ) : 0 ≤ unitBallVol d := measureReal_nonneg

omit [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] in
/-- Hölder on a box: `∫_B ‖g‖ ≤ |B|^{1−1/p} ‖g‖_{L_p(Ω)}` for `B = B(c, ρ) ⊆ Ω`. -/
theorem lintegral_pbox_eNorm_le {g : ℝ × (Fin d → ℝ) → F} {Ω : Set (ℝ × (Fin d → ℝ))}
    {p : ℝ} (hp : 1 ≤ p) (hg : MemLp g (ENNReal.ofReal p) (volume.restrict Ω))
    {c : ℝ × (Fin d → ℝ)} {ρ : ℝ} (hρ : 0 < ρ) (hB : pbox c ρ ⊆ Ω) :
    ∫⁻ z in pbox c ρ, ‖g z‖ₑ ≤ ENNReal.ofReal ((ρ ^ (d + 2)) ^ (1 - 1 / p) *
      (eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω)).toReal) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have : IsFiniteMeasure (volume.restrict (pbox c ρ)) :=
    isFiniteMeasure_restrict.2 (volume_pbox_ne_top c hρ.le)
  have hle : volume.restrict (pbox c ρ) ≤ volume.restrict Ω := Measure.restrict_mono hB le_rfl
  have hgB : MemLp g (ENNReal.ofReal p) (volume.restrict (pbox c ρ)) := hg.mono_measure hle
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hgB.integrable hp1)]
  refine ENNReal.ofReal_le_ofReal ((setIntegral_norm_le_measureReal_rpow_mul_eLpNorm
    (volume_pbox_ne_top c hρ.le) hp1 hgB).trans ?_)
  rw [measureReal_pbox c hρ.le, ENNReal.toReal_ofReal (by linarith)]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_measure _ hle)) (by positivity)

/-- Mean oscillation on a box by `L_p` norms of the derivatives (explicit form). -/
theorem setAverage_osc_pbox_le {f ft : ℝ × (Fin d → ℝ) → F}
    {fx : Fin d → ℝ × (Fin d → ℝ) → F} {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : IsOpen Ω)
    (hft : ∀ z ∈ Ω, HasDerivAt (fun s => f (s, z.2)) (ft z) z.1)
    (hfx : ∀ i, ∀ z ∈ Ω, HasDerivAt (fun s => f (z.1, Function.update z.2 i s)) (fx i z) (z.2 i))
    (hcf : ContinuousOn f Ω) (hct : ContinuousOn ft Ω) (hcx : ∀ i, ContinuousOn (fx i) Ω)
    (hfm : Measurable f) (hftm : Measurable ft) (hfxm : ∀ i, Measurable (fx i))
    {p : ℝ} (hp : 1 ≤ p) (hftp : MemLp ft (ENNReal.ofReal p) (volume.restrict Ω))
    (hfxp : ∀ i, MemLp (fx i) (ENNReal.ofReal p) (volume.restrict Ω))
    {c : ℝ × (Fin d → ℝ)} {ρ : ℝ} (hρ : 0 < ρ) (hB : pbox c ρ ⊆ Ω) :
    ⨍ y in pbox c ρ, ‖f y - ⨍ w in pbox c ρ, f w‖ ≤
      (ρ ^ (d + 2))⁻¹ * ((ρ ^ (d + 2))⁻¹ * (ρ ^ d * (ρ ^ 2 * ρ ^ 2 *
          ((ρ ^ (d + 2)) ^ (1 - 1 / p) *
            (eLpNorm ft (ENNReal.ofReal p) (volume.restrict Ω)).toReal)) +
        ρ ^ 2 * (2 * ρ ^ d * (unitBallVol d * ρ * ∑ i, (ρ ^ (d + 2)) ^ (1 - 1 / p) *
          (eLpNorm (fx i) (ENNReal.ofReal p) (volume.restrict Ω)).toReal)))) := by
  have hB1 := unitBallVol_nonneg d
  have hfI : IntegrableOn f (pbox c ρ) volume :=
    (hcf.mono hB).integrableOn_compact (isCompact_pbox c ρ)
  have h1 := ofReal_setAverage_norm_sub_le (volume_pbox_pos c hρ) (volume_pbox_ne_top c hρ.le) hfI
  have h2 := lintegral_lintegral_pbox_le hΩ hft hfx hct hcx hfm hftm hfxm hρ hB
  have ht := lintegral_pbox_eNorm_le hp hftp hρ hB
  have hx := fun i => lintegral_pbox_eNorm_le hp (hfxp i) hρ hB
  rw [volume_pbox c hρ.le] at h1
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  refine h1.trans ?_
  have hsum : ∑ i, ∫⁻ z in pbox c ρ, ‖fx i z‖ₑ ≤ ENNReal.ofReal (∑ i, (ρ ^ (d + 2)) ^ (1 - 1 / p) *
      (eLpNorm (fx i) (ENNReal.ofReal p) (volume.restrict Ω)).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    exact Finset.sum_le_sum fun i _ => hx i
  calc (ENNReal.ofReal (ρ ^ (d + 2)))⁻¹ * ((ENNReal.ofReal (ρ ^ (d + 2)))⁻¹ *
        ∫⁻ y in pbox c ρ, ∫⁻ q in pbox c ρ, ‖f y - f q‖ₑ)
      ≤ (ENNReal.ofReal (ρ ^ (d + 2)))⁻¹ * ((ENNReal.ofReal (ρ ^ (d + 2)))⁻¹ *
        (ENNReal.ofReal (ρ ^ d) * (ENNReal.ofReal (ρ ^ 2) * ENNReal.ofReal (ρ ^ 2) *
          ENNReal.ofReal ((ρ ^ (d + 2)) ^ (1 - 1 / p) *
            (eLpNorm ft (ENNReal.ofReal p) (volume.restrict Ω)).toReal)) +
        ENNReal.ofReal (ρ ^ 2) * (2 * ENNReal.ofReal (ρ ^ d) *
          (ENNReal.ofReal (unitBallVol d * ρ) *
            ENNReal.ofReal (∑ i, (ρ ^ (d + 2)) ^ (1 - 1 / p) *
              (eLpNorm (fx i) (ENNReal.ofReal p) (volume.restrict Ω)).toReal))))) := by
        refine mul_le_mul_right (mul_le_mul_right (h2.trans ?_) _) _
        unfold unitBallVol
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
        simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add,
          ← ENNReal.ofReal_ofNat 2]

/-- The algebra of the exponents: the explicit bound of `setAverage_osc_pbox_le` equals
`ρ^α (ρ N_t + 2 |B_1| Σ_i N_i)`, `α = 1 − (d+2)/p`. -/
theorem osc_bound_eq {p ρ Nt u : ℝ} (hρ : 0 < ρ) (Nx : Fin d → ℝ) :
    (ρ ^ (d + 2))⁻¹ * ((ρ ^ (d + 2))⁻¹ * (ρ ^ d * (ρ ^ 2 * ρ ^ 2 *
          ((ρ ^ (d + 2)) ^ (1 - 1 / p) * Nt)) +
        ρ ^ 2 * (2 * ρ ^ d * (u * ρ * ∑ i, (ρ ^ (d + 2)) ^ (1 - 1 / p) * Nx i)))) =
      ρ ^ (1 - (d + 2 : ℝ) / p) * (ρ * Nt + 2 * u * ∑ i, Nx i) := by
  have hA : 0 < ρ ^ (d + 2) := by positivity
  set e := (ρ ^ (d + 2)) ^ (1 - 1 / p) with he
  have he' : e = ρ ^ (d + 2) * (ρ ^ (d + 2)) ^ (-1 / p) := by
    rw [he, show (1 - 1 / p) = 1 + (-1 / p) by ring, Real.rpow_add hA, Real.rpow_one]
  have hρα : ρ ^ (1 - (d + 2 : ℝ) / p) = ρ * (ρ ^ (d + 2)) ^ (-1 / p) := by
    rw [show (1 - (d + 2 : ℝ) / p) = 1 + ((d + 2 : ℕ) : ℝ) * (-1 / p) by push_cast; ring,
      Real.rpow_add hρ, Real.rpow_one, Real.rpow_mul hρ.le, Real.rpow_natCast]
  rw [← Finset.mul_sum, he', hρα]
  field_simp
  ring

/-- **Parabolic Hölder estimate of the values** (Krylov, Exercise 10.1.14 for `u`, `p = q`,
first derivatives only). Let `p > d + 2`, `α = 1 − (d+2)/p`, and `f` with continuous
coordinate-line derivatives `∂_t f = ft`, `D_i f = fx i` on an open `Ω`, with `ft, fx i ∈ L_p(Ω)`.
For a box `B(c, r) ⊆ Ω` with `r ≤ R` and `z, w ∈ B(c, r)`:
`‖f z − f w‖ ≤ 2 N_α (R ‖ft‖_p + 2 |B_1| Σ_i ‖fx i‖_p) r^α`,
`N_α = campanatoConst d α = 2^{d+2}/(1 − 2^{−α})`. -/
theorem norm_sub_le_of_deriv_memLp {f ft : ℝ × (Fin d → ℝ) → F}
    {fx : Fin d → ℝ × (Fin d → ℝ) → F} {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : IsOpen Ω)
    (hft : ∀ z ∈ Ω, HasDerivAt (fun s => f (s, z.2)) (ft z) z.1)
    (hfx : ∀ i, ∀ z ∈ Ω, HasDerivAt (fun s => f (z.1, Function.update z.2 i s)) (fx i z) (z.2 i))
    (hcf : ContinuousOn f Ω) (hct : ContinuousOn ft Ω) (hcx : ∀ i, ContinuousOn (fx i) Ω)
    (hfm : Measurable f) (hftm : Measurable ft) (hfxm : ∀ i, Measurable (fx i))
    {p : ℝ} (hp : (d : ℝ) + 2 < p) (hftp : MemLp ft (ENNReal.ofReal p) (volume.restrict Ω))
    (hfxp : ∀ i, MemLp (fx i) (ENNReal.ofReal p) (volume.restrict Ω))
    {R : ℝ} {c z w : ℝ × (Fin d → ℝ)} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hB : pbox c r ⊆ Ω) (hz : z ∈ pbox c r) (hw : w ∈ pbox c r) :
    ‖f z - f w‖ ≤ 2 * campanatoConst d (1 - (d + 2 : ℝ) / p) *
      (R * (eLpNorm ft (ENNReal.ofReal p) (volume.restrict Ω)).toReal + 2 * unitBallVol d *
        ∑ i, (eLpNorm (fx i) (ENNReal.ofReal p) (volume.restrict Ω)).toReal) *
      r ^ (1 - (d + 2 : ℝ) / p) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hα : 0 < 1 - (d + 2 : ℝ) / p := by
    rw [sub_pos, div_lt_one hp0]; exact hp
  have hR : 0 < R := hr.trans_le hrR
  have hB1 := unitBallVol_nonneg d
  refine norm_sub_le_of_campanato hα (by positivity) hcf (fun c' ρ hρ hρr hB' => ?_) hr hB hz hw
  refine (setAverage_osc_pbox_le hΩ hft hfx hcf hct hcx hfm hftm hfxm hp1 hftp hfxp hρ
    hB').trans ?_
  rw [osc_bound_eq hρ, mul_comm _ (ρ ^ _)]
  gcongr
  exact hρr.trans hrR

end ReactionDiffusionLib.ParabolicSobolev

end
