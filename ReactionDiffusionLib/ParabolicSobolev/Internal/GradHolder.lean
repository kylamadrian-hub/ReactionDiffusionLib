/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicSobolev.Internal.GradBox

/-!
# Parabolic Hölder estimate of a spatial derivative (whole space)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Lemma 4.2.2 (3) and Exercises 10.1.9, 10.1.14: for `p > d + 2`, `α = 1 − (d+2)/p`, and `v` with
continuous derivatives (along the coordinate lines) `∂_t v`, `D_j v = g`, `D_i g` on `ℝ × ℝ^d`,
with `∂_t v, D_i D_j v ∈ L_p`, for `z, w` in any box `B(c, r)`:
`‖g z − g w‖ ≤ 2 N_α (2^{d+1} (‖D_j D_j v‖_p + ‖∂_t v‖_p) + 2 |B_1| Σ_i ‖D_i D_j v‖_p) r^α`,
`N_α = campanatoConst d α`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory Set Metric
open scoped ENNReal

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

omit [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] in
/-- Hölder on a set of finite measure, with the `L_p` norm on the whole space:
`∫_S ‖h‖ ≤ |S|^{1−1/p} ‖h‖_p`. -/
theorem setLIntegral_eNorm_le_of_memLp {S : Set (ℝ × (Fin d → ℝ))} (hS : volume S ≠ ∞)
    {h : ℝ × (Fin d → ℝ) → F} {p : ℝ} (hp : 1 ≤ p) (hh : MemLp h (ENNReal.ofReal p) volume) :
    ∫⁻ z in S, ‖h z‖ₑ ≤ ENNReal.ofReal ((volume.real S) ^ (1 - 1 / p) *
      (eLpNorm h (ENNReal.ofReal p) volume).toReal) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS
  have hle : volume.restrict S ≤ volume := Measure.restrict_le_self
  have hhS : MemLp h (ENNReal.ofReal p) (volume.restrict S) := hh.mono_measure hle
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hhS.integrable hp1)]
  refine ENNReal.ofReal_le_ofReal ((setIntegral_norm_le_measureReal_rpow_mul_eLpNorm
    hS hp1 hhS).trans ?_)
  rw [ENNReal.toReal_ofReal (by linarith)]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hh.eLpNorm_ne_top (eLpNorm_mono_measure _ hle)) (by positivity)

theorem volume_Icc_prod_cube (a : ℝ) (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Icc a (a + r ^ 2) ×ˢ cube c (2 * r)) = ENNReal.ofReal (r ^ 2 * (2 * r) ^ d) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, add_sub_cancel_left,
    volume_cube c (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- Mean oscillation of `D_j v` on a box, explicit form. -/
theorem setAverage_osc_pbox_grad_le {v vt g : ℝ × (Fin d → ℝ) → F}
    {gx : Fin d → ℝ × (Fin d → ℝ) → F} {j : Fin d}
    (hvt : ∀ z : ℝ × (Fin d → ℝ), HasDerivAt (fun s => v (s, z.2)) (vt z) z.1)
    (hv : ∀ z : ℝ × (Fin d → ℝ),
      HasDerivAt (fun s => v (z.1, Function.update z.2 j s)) (g z) (z.2 j))
    (hgx : ∀ i, ∀ z : ℝ × (Fin d → ℝ),
      HasDerivAt (fun s => g (z.1, Function.update z.2 i s)) (gx i z) (z.2 i))
    (hcvt : Continuous vt) (hcg : Continuous g) (hcgx : ∀ i, Continuous (gx i))
    {p : ℝ} (hp : 1 ≤ p) (hvtp : MemLp vt (ENNReal.ofReal p) volume)
    (hgxp : ∀ i, MemLp (gx i) (ENNReal.ofReal p) volume)
    (c : ℝ × (Fin d → ℝ)) {ρ : ℝ} (hρ : 0 < ρ) :
    ⨍ y in pbox c ρ, ‖g y - ⨍ w in pbox c ρ, g w‖ ≤
      (ρ ^ (d + 2))⁻¹ * ((ρ ^ (d + 2))⁻¹ * (ρ ^ d * (2 * (ρ ^ 2 * (ρ *
          ((ρ ^ 2 * (2 * ρ) ^ d) ^ (1 - 1 / p) *
            (eLpNorm (gx j) (ENNReal.ofReal p) volume).toReal))) +
        ρ ^ 2 * ρ ^ 2 * (ρ⁻¹ * (2 * ((ρ ^ 2 * (2 * ρ) ^ d) ^ (1 - 1 / p) *
            (eLpNorm vt (ENNReal.ofReal p) volume).toReal)))) +
        ρ ^ 2 * (2 * ρ ^ d * (unitBallVol d * ρ * ∑ i, (ρ ^ (d + 2)) ^ (1 - 1 / p) *
          (eLpNorm (gx i) (ENNReal.ofReal p) volume).toReal)))) := by
  have hB1 := unitBallVol_nonneg d
  have hfI : IntegrableOn g (pbox c ρ) volume :=
    hcg.continuousOn.integrableOn_compact (isCompact_pbox c ρ)
  have h1 := ofReal_setAverage_norm_sub_le (volume_pbox_pos c hρ) (volume_pbox_ne_top c hρ.le) hfI
  have h2 := lintegral_lintegral_pbox_grad_le (c := c) hvt hv hgx hcvt hcg hcgx hρ
  have hB'top : volume (Icc c.1 (c.1 + ρ ^ 2) ×ˢ cube c.2 (2 * ρ)) ≠ ∞ := by
    rw [volume_Icc_prod_cube c.1 c.2 hρ.le]; exact ENNReal.ofReal_ne_top
  have hB'real : volume.real (Icc c.1 (c.1 + ρ ^ 2) ×ˢ cube c.2 (2 * ρ)) =
      ρ ^ 2 * (2 * ρ) ^ d := by
    rw [measureReal_def, volume_Icc_prod_cube c.1 c.2 hρ.le,
      ENNReal.toReal_ofReal (by positivity)]
  have hj := setLIntegral_eNorm_le_of_memLp hB'top hp (hgxp j)
  have ht := setLIntegral_eNorm_le_of_memLp hB'top hp hvtp
  have hx := fun i => setLIntegral_eNorm_le_of_memLp (volume_pbox_ne_top c hρ.le) hp (hgxp i)
  rw [hB'real] at hj ht
  simp only [measureReal_pbox c hρ.le] at hx
  rw [volume_pbox c hρ.le] at h1
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  refine h1.trans ?_
  have hsum : ∑ i, ∫⁻ z in pbox c ρ, ‖gx i z‖ₑ ≤ ENNReal.ofReal (∑ i, (ρ ^ (d + 2)) ^ (1 - 1 / p) *
      (eLpNorm (gx i) (ENNReal.ofReal p) volume).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    exact Finset.sum_le_sum fun i _ => hx i
  calc (ENNReal.ofReal (ρ ^ (d + 2)))⁻¹ * ((ENNReal.ofReal (ρ ^ (d + 2)))⁻¹ *
        ∫⁻ y in pbox c ρ, ∫⁻ q in pbox c ρ, ‖g y - g q‖ₑ)
      ≤ (ENNReal.ofReal (ρ ^ (d + 2)))⁻¹ * ((ENNReal.ofReal (ρ ^ (d + 2)))⁻¹ *
        (ENNReal.ofReal (ρ ^ d) * (2 * (ENNReal.ofReal (ρ ^ 2) * (ENNReal.ofReal ρ *
          ENNReal.ofReal ((ρ ^ 2 * (2 * ρ) ^ d) ^ (1 - 1 / p) *
            (eLpNorm (gx j) (ENNReal.ofReal p) volume).toReal))) +
        ENNReal.ofReal (ρ ^ 2) * ENNReal.ofReal (ρ ^ 2) * (ENNReal.ofReal ρ⁻¹ *
          (2 * ENNReal.ofReal ((ρ ^ 2 * (2 * ρ) ^ d) ^ (1 - 1 / p) *
            (eLpNorm vt (ENNReal.ofReal p) volume).toReal)))) +
        ENNReal.ofReal (ρ ^ 2) * (2 * ENNReal.ofReal (ρ ^ d) *
          (ENNReal.ofReal (unitBallVol d * ρ) *
            ENNReal.ofReal (∑ i, (ρ ^ (d + 2)) ^ (1 - 1 / p) *
              (eLpNorm (gx i) (ENNReal.ofReal p) volume).toReal))))) := by
        refine mul_le_mul_right (mul_le_mul_right (h2.trans ?_) _) _
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
        simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add,
          ← ENNReal.ofReal_ofNat 2]

/-- The exponent algebra: the explicit bound is at most
`ρ^α (2^{d+1} (N_j + N_t) + 2 |B_1| Σ_i N_i)`, `α = 1 − (d+2)/p`. -/
theorem grad_osc_bound_le {p ρ Nj Nt u : ℝ} (hp : 1 ≤ p) (hρ : 0 < ρ) (hNj : 0 ≤ Nj)
    (hNt : 0 ≤ Nt) (Nx : Fin d → ℝ) :
    (ρ ^ (d + 2))⁻¹ * ((ρ ^ (d + 2))⁻¹ * (ρ ^ d * (2 * (ρ ^ 2 * (ρ *
          ((ρ ^ 2 * (2 * ρ) ^ d) ^ (1 - 1 / p) * Nj))) +
        ρ ^ 2 * ρ ^ 2 * (ρ⁻¹ * (2 * ((ρ ^ 2 * (2 * ρ) ^ d) ^ (1 - 1 / p) * Nt)))) +
        ρ ^ 2 * (2 * ρ ^ d * (u * ρ * ∑ i, (ρ ^ (d + 2)) ^ (1 - 1 / p) * Nx i)))) ≤
      ρ ^ (1 - (d + 2 : ℝ) / p) * (2 ^ (d + 1) * (Nj + Nt) + 2 * u * ∑ i, Nx i) := by
  have hA : 0 < ρ ^ (d + 2) := by positivity
  set e := (ρ ^ (d + 2)) ^ (1 - 1 / p) with hedef
  set e' := (ρ ^ 2 * (2 * ρ) ^ d) ^ (1 - 1 / p) with he'def
  have he : e = ρ ^ (d + 2) * (ρ ^ (d + 2)) ^ (-1 / p) := by
    rw [hedef, show (1 - 1 / p) = 1 + (-1 / p) by ring, Real.rpow_add hA, Real.rpow_one]
  have hρα : ρ ^ (1 - (d + 2 : ℝ) / p) = ρ * (ρ ^ (d + 2)) ^ (-1 / p) := by
    rw [show (1 - (d + 2 : ℝ) / p) = 1 + ((d + 2 : ℕ) : ℝ) * (-1 / p) by push_cast; ring,
      Real.rpow_add hρ, Real.rpow_one, Real.rpow_mul hρ.le, Real.rpow_natCast]
  have hexp : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hp
  have he' : e' ≤ 2 ^ d * e := by
    rw [he'def, hedef, show ρ ^ 2 * (2 * ρ) ^ d = 2 ^ d * ρ ^ (d + 2) by ring,
      Real.mul_rpow (by positivity) hA.le]
    gcongr
    calc ((2 : ℝ) ^ d) ^ (1 - 1 / p) ≤ ((2 : ℝ) ^ d) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
            (by linarith [one_div_nonneg.2 (zero_le_one.trans hp)])
      _ = 2 ^ d := Real.rpow_one _
  have hpos : 0 ≤ (ρ ^ (d + 2))⁻¹ * ρ := by positivity
  calc _ = (ρ ^ (d + 2))⁻¹ * ρ * (2 * e' * (Nj + Nt) + 2 * u * (e * ∑ i, Nx i)) := by
        rw [← Finset.mul_sum]
        field_simp
        ring
    _ ≤ (ρ ^ (d + 2))⁻¹ * ρ * (2 * (2 ^ d * e) * (Nj + Nt) + 2 * u * (e * ∑ i, Nx i)) := by
        gcongr
    _ = (ρ ^ (d + 2))⁻¹ * e * ρ * (2 ^ (d + 1) * (Nj + Nt) + 2 * u * ∑ i, Nx i) := by ring
    _ = _ := by
        rw [hρα, he]
        field_simp

/-- **Parabolic Hölder estimate of a spatial derivative** (Krylov, Lemma 4.2.2 (3),
Exercise 10.1.14, whole space). -/
theorem norm_sub_le_grad_of_memLp {v vt g : ℝ × (Fin d → ℝ) → F}
    {gx : Fin d → ℝ × (Fin d → ℝ) → F} {j : Fin d}
    (hvt : ∀ z : ℝ × (Fin d → ℝ), HasDerivAt (fun s => v (s, z.2)) (vt z) z.1)
    (hv : ∀ z : ℝ × (Fin d → ℝ),
      HasDerivAt (fun s => v (z.1, Function.update z.2 j s)) (g z) (z.2 j))
    (hgx : ∀ i, ∀ z : ℝ × (Fin d → ℝ),
      HasDerivAt (fun s => g (z.1, Function.update z.2 i s)) (gx i z) (z.2 i))
    (hcvt : Continuous vt) (hcg : Continuous g) (hcgx : ∀ i, Continuous (gx i))
    {p : ℝ} (hp : (d : ℝ) + 2 < p) (hvtp : MemLp vt (ENNReal.ofReal p) volume)
    (hgxp : ∀ i, MemLp (gx i) (ENNReal.ofReal p) volume)
    {c z w : ℝ × (Fin d → ℝ)} {r : ℝ} (hr : 0 < r) (hz : z ∈ pbox c r) (hw : w ∈ pbox c r) :
    ‖g z - g w‖ ≤ 2 * campanatoConst d (1 - (d + 2 : ℝ) / p) *
      (2 ^ (d + 1) * ((eLpNorm (gx j) (ENNReal.ofReal p) volume).toReal +
        (eLpNorm vt (ENNReal.ofReal p) volume).toReal) + 2 * unitBallVol d *
        ∑ i, (eLpNorm (gx i) (ENNReal.ofReal p) volume).toReal) *
      r ^ (1 - (d + 2 : ℝ) / p) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hα : 0 < 1 - (d + 2 : ℝ) / p := by
    rw [sub_pos, div_lt_one hp0]; exact hp
  have hB1 := unitBallVol_nonneg d
  refine norm_sub_le_of_campanato (S := univ) hα (by positivity) hcg.continuousOn
    (fun c' ρ hρ _ _ => ?_) hr (subset_univ _) hz hw
  refine (setAverage_osc_pbox_grad_le hvt hv hgx hcvt hcg hcgx hp1 hvtp hgxp c' hρ).trans ?_
  exact (grad_osc_bound_le hp1 hρ ENNReal.toReal_nonneg ENNReal.toReal_nonneg _).trans_eq
    (mul_comm _ _)

end ReactionDiffusionLib.ParabolicSobolev

end
