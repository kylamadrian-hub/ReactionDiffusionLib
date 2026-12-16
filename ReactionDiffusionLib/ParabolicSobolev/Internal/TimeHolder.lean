/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicSobolev.Internal.SobolevPassage
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The `(1+α)/2` time-Hölder estimate for `C^{1,2}(ℝ̄^{d+1})`

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Exercise 10.1.14 (`u ∈ C^{1+α, (1+α)/2}`). For `v ∈ C^{1,2}(ℝ̄^{d+1})`, `p > d + 2`,
`α = 1 − (d+2)/p`, and `t, s ∈ ℝ`, `x ∈ ℝ^d`:
`|v(t,x) − v(s,x)| ≤ (2^d ‖∂_t v‖_p + Σ_j C_j) |t − s|^{(1+α)/2}`,
where `C_j` is the constant of the Hölder estimate of `D_j v`
(`IsC12BarWitness.norm_sub_le_grad_of_memLp`).

Proof, with `h = |t − s|^{1/2}` and the cube `P = Π[x_i, x_i + h]`: for `y ∈ P`, the mean value
inequality along `[x, y]` applied to `w = v(t,·) − v(s,·)` and the Hölder estimate of `∇v` give
`|w(x) − w(y)| ≤ Σ_j C_j h^{1+α}`; averaging over `P`, `|w(x)| ≤ ⨍_P |w| + Σ_j C_j h^{1+α}`, and
`∫_P |w| ≤ ∫_{[s,t] × P'} |∂_t v| ≤ (2^d h^{d+2})^{1−1/p} ‖∂_t v‖_p`, where `P'` is the
doubled cube.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

/-- The constant of the Hölder estimate of `D_j v`. -/
noncomputable def gradHolderConst (p : ℝ) (vt : ℝ × (Fin d → ℝ) → ℂ)
    (vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (j : Fin d) : ℝ :=
  2 * campanatoConst d (1 - (d + 2 : ℝ) / p) *
    (2 ^ (d + 1) * ((eLpNorm (vxx j j) (ENNReal.ofReal p) volume).toReal +
      (eLpNorm vt (ENNReal.ofReal p) volume).toReal) + 2 * unitBallVol d *
      ∑ i, (eLpNorm (vxx j i) (ENNReal.ofReal p) volume).toReal)

theorem gradHolderConst_nonneg {p : ℝ} (hp : (d : ℝ) + 2 < p) (vt : ℝ × (Fin d → ℝ) → ℂ)
    (vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (j : Fin d) :
    0 ≤ gradHolderConst p vt vxx j := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hNα : 0 ≤ campanatoConst d (1 - (d + 2 : ℝ) / p) :=
    campanatoConst_nonneg d (by rw [sub_pos, div_lt_one (by linarith)]; exact hp)
  have hB1 := unitBallVol_nonneg d
  unfold gradHolderConst
  positivity

/-- **Time-Hölder estimate** for `C^{1,2}(ℝ̄^{d+1})`. -/
theorem IsC12BarWitness.norm_time_sub_le {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness univ v vt vx vxx) {p : ℝ} (hp : (d : ℝ) + 2 < p)
    (hvt : MemLp vt (ENNReal.ofReal p) volume)
    (hvxx : ∀ j i, MemLp (vxx j i) (ENNReal.ofReal p) volume) (t s : ℝ) (x : Fin d → ℝ) :
    ‖v (t, x) - v (s, x)‖ ≤ (2 ^ d * (eLpNorm vt (ENNReal.ofReal p) volume).toReal +
      ∑ j, gradHolderConst p vt vxx j) * |t - s| ^ ((1 + (1 - (d + 2 : ℝ) / p)) / 2) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hα : 0 < 1 - (d + 2 : ℝ) / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  set α := 1 - (d + 2 : ℝ) / p with hαdef
  set Nt := (eLpNorm vt (ENNReal.ofReal p) volume).toReal with hNt
  have hCg := fun j => gradHolderConst_nonneg hp vt vxx j
  have hK : 0 ≤ 2 ^ d * Nt + ∑ j, gradHolderConst p vt vxx j :=
    add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hCg j)
  rcases eq_or_ne t s with rfl | hts
  · simp only [sub_self, norm_zero, abs_zero]
    rw [Real.zero_rpow (by linarith)]
    simp
  have hvt' := hv.1
  have hvx' := hv.2.1
  have hcv : ∀ i, Continuous (vx i) := fun i => continuousOn_univ.1 (hv.2.2.2.2.2.1 i).2.1
  have hcvt : Continuous vt := continuousOn_univ.1 hv.2.2.2.2.1.2.1
  have hcv0 : Continuous v := continuousOn_univ.1 hv.2.2.2.1.2.1
  set h := Real.sqrt |t - s| with hhdef
  have hh : 0 < h := Real.sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 hts))
  have hh2 : h ^ 2 = |t - s| := Real.sq_sqrt (abs_nonneg _)
  set a := min t s
  set b := max t s
  have hab : b = a + h ^ 2 := by
    rw [hh2]; rcases le_total t s with hle | hle
    · simp [a, b, hle, abs_of_nonpos (sub_nonpos.2 hle)]
    · simp [a, b, hle, abs_of_nonneg (sub_nonneg.2 hle)]
  have hta : t ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hsa : s ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  set P := cube x h
  set w : (Fin d → ℝ) → ℂ := fun y => v (t, y) - v (s, y)
  -- Step 1: `|w x − w y| ≤ Σ_j C_j h^{1+α}` on `P`
  have hwD : ∀ y, HasFDerivAt w (partialsCLM fun i => vx i (t, y) - vx i (s, y)) y := by
    intro y
    refine hasFDerivAt_of_hasDerivAt_update (U := univ) isOpen_univ (fun i y _ => ?_)
      (fun i => ((hcv i).comp (Continuous.prodMk_right t)).continuousOn.sub
        ((hcv i).comp (Continuous.prodMk_right s)).continuousOn) (mem_univ y)
    exact (hvx' i (t, y) (mem_univ _)).sub (hvx' i (s, y) (mem_univ _))
  have hmemB : ∀ ξ ∈ P, ∀ τ ∈ Icc a b, (τ, ξ) ∈ pbox (a, x) h := fun ξ hξ τ hτ => by
    refine ⟨⟨hτ.1, ?_⟩, hξ⟩
    rw [← hab]; exact hτ.2
  have hgrad : ∀ ξ ∈ P, ∀ i, ‖vx i (t, ξ) - vx i (s, ξ)‖ ≤ gradHolderConst p vt vxx i * h ^ α :=
    fun ξ hξ i => IsC12BarWitness.norm_sub_le_grad_of_memLp hv i hp hvt (hvxx i) hh
      (hmemB ξ hξ t hta) (hmemB ξ hξ s hsa)
  set S := ∑ j, gradHolderConst p vt vxx j with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => hCg j
  have hξmem : ∀ y ∈ P, ∀ θ ∈ Icc (0 : ℝ) 1, x + θ • (y - x) ∈ P := by
    intro y hy θ hθ i _
    have hyi := hy i (mem_univ _)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mem_Icc]
    constructor <;> nlinarith [hyi.1, hyi.2, hθ.1, hθ.2]
  have hstep1 : ∀ y ∈ P, ‖w x - w y‖ ≤ S * h ^ α * h := by
    intro y hy
    let φ : ℝ → ℂ := fun θ => w (x + θ • (y - x))
    have hφ : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ
        ((partialsCLM fun i => vx i (t, x + θ • (y - x)) - vx i (s, x + θ • (y - x)))
          (y - x)) (Icc 0 1) θ := by
      intro θ _
      have hl : HasDerivAt (fun θ : ℝ => x + θ • (y - x)) (y - x) θ := by
        simpa using ((hasDerivAt_id θ).smul_const (y - x)).const_add x
      exact ((hwD _).comp_hasDerivAt θ hl).hasDerivWithinAt
    have hyx : ‖y - x‖ ≤ h := by
      refine (pi_norm_le_iff_of_nonneg hh.le).2 fun i => ?_
      have hyi := hy i (mem_univ _)
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hyi.1, hyi.2]
    have hbound : ∀ θ ∈ Icc (0 : ℝ) 1,
        ‖(partialsCLM fun i => vx i (t, x + θ • (y - x)) - vx i (s, x + θ • (y - x)))
          (y - x)‖ ≤ S * h ^ α * h := by
      intro θ hθ
      have hξ := hξmem y hy θ hθ
      calc _ ≤ ‖partialsCLM fun i => vx i (t, x + θ • (y - x)) - vx i (s, x + θ • (y - x))‖ *
            ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (∑ i, ‖vx i (t, x + θ • (y - x)) - vx i (s, x + θ • (y - x))‖) * h :=
            mul_le_mul (norm_partialsCLM_le _) hyx (norm_nonneg _)
              (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        _ ≤ (∑ i, gradHolderConst p vt vxx i * h ^ α) * h := by
            gcongr with i
            exact hgrad _ hξ i
        _ = S * h ^ α * h := by simp only [hSdef, Finset.sum_mul]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ hbound (convex_Icc 0 1)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    have e1 : φ 1 = w y := by simp [φ]
    have e0 : φ 0 = w x := by simp [φ]
    rw [e1, e0, sub_zero, norm_one, mul_one, norm_sub_rev] at hmv
    exact hmv
  -- Step 2: averaging over `P`
  have hvolP : volume.real P = h ^ d := measureReal_cube x hh.le
  have hPtop : volume P ≠ ∞ := by rw [volume_cube x hh.le]; exact ENNReal.ofReal_ne_top
  have hwc : Continuous w :=
    (hcv0.comp (Continuous.prodMk_right t)).sub (hcv0.comp (Continuous.prodMk_right s))
  have hPc : IsCompact P := isCompact_univ_pi fun _ => isCompact_Icc
  have hintw : IntegrableOn (fun y => ‖w y‖) P volume :=
    hwc.norm.continuousOn.integrableOn_compact hPc
  have hstep2 : h ^ d * ‖w x‖ ≤ (∫ y in P, ‖w y‖) + h ^ d * (S * h ^ α * h) := by
    calc h ^ d * ‖w x‖ = ∫ _ in P, ‖w x‖ := by rw [setIntegral_const, hvolP, smul_eq_mul]
      _ ≤ ∫ y in P, (‖w y‖ + S * h ^ α * h) :=
          setIntegral_mono_on (integrableOn_const hPtop) (hintw.add (integrableOn_const hPtop))
            (measurableSet_cube _ _) fun y hy => by
              linarith [hstep1 y hy, norm_sub_norm_le (w x) (w y)]
      _ = _ := by
          rw [integral_add hintw (integrableOn_const hPtop), setIntegral_const, hvolP,
            smul_eq_mul]
  -- Step 3: `∫_P |w| ≤ (h² (2h)^d)^{1−1/p} ‖∂_t v‖_p`
  have hS3 : volume (Icc a (a + h ^ 2) ×ˢ cube x (2 * h)) ≠ ∞ := by
    rw [volume_Icc_prod_cube a x hh.le]; exact ENNReal.ofReal_ne_top
  have hreal3 : volume.real (Icc a (a + h ^ 2) ×ˢ cube x (2 * h)) = h ^ 2 * (2 * h) ^ d := by
    rw [measureReal_def, volume_Icc_prod_cube a x hh.le, ENNReal.toReal_ofReal (by positivity)]
  have h3 : ENNReal.ofReal (∫ y in P, ‖w y‖) ≤
      ENNReal.ofReal ((h ^ 2 * (2 * h) ^ d) ^ (1 - 1 / p) * Nt) := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm (hwc.continuousOn.integrableOn_compact hPc)]
    calc ∫⁻ y in P, ‖w y‖ₑ ≤ ∫⁻ y in cube x h, ∫⁻ τ in Icc a (a + h ^ 2), ‖vt (τ, y + 0)‖ₑ := by
          refine setLIntegral_mono' (measurableSet_cube _ _) fun y _ => ?_
          have hc1 : Continuous fun τ => vt (τ, y) := hcvt.comp (Continuous.prodMk_left y)
          have h1 := norm_sub_le_integral_norm_deriv (g := fun τ => v (τ, y))
            (g' := fun τ => vt (τ, y)) (fun τ _ => hvt' (τ, y) (mem_univ _))
            hc1.continuousOn hta hsa
          rw [← hab, add_zero, ← ofReal_norm, ← ofReal_integral_norm_eq_lintegral_eNorm
            (hc1.continuousOn.integrableOn_compact isCompact_Icc)]
          exact ENNReal.ofReal_le_ofReal h1
      _ ≤ ∫⁻ z in Icc a (a + h ^ 2) ×ˢ cube x (2 * h), ‖vt z‖ₑ :=
          lintegral_cube_lintegral_time_le (H := fun z => ‖vt z‖ₑ) hcvt.measurable.eNorm _ _
            (fun y hy => by
              rw [add_zero]
              exact fun i _ => ⟨(hy i (mem_univ _)).1, by linarith [(hy i (mem_univ _)).2]⟩)
      _ ≤ _ := by
          have := setLIntegral_eNorm_le_of_memLp hS3 hp1 hvt
          rwa [hreal3] at this
  have hint3 : ∫ y in P, ‖w y‖ ≤ (h ^ 2 * (2 * h) ^ d) ^ (1 - 1 / p) * Nt :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  -- Step 4: exponents
  set E := (h ^ (d + 2)) ^ (-1 / p) with hE
  have hhd : 0 < h ^ (d + 2) := by positivity
  have hα1 : h ^ (1 + α) = h ^ 2 * E := by
    rw [hE, ← Real.rpow_natCast h (d + 2), ← Real.rpow_mul hh.le, ← Real.rpow_natCast h 2,
      ← Real.rpow_add hh]
    congr 1; rw [hαdef]; push_cast; ring
  have hαh : h ^ α * h = h ^ (1 + α) := by
    rw [Real.rpow_add hh, Real.rpow_one, mul_comm]
  have hexp : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one hp0]; exact hp1
  have he : (h ^ 2 * (2 * h) ^ d) ^ (1 - 1 / p) ≤ 2 ^ d * (h ^ (d + 2) * E) := by
    rw [show h ^ 2 * (2 * h) ^ d = 2 ^ d * h ^ (d + 2) by ring,
      Real.mul_rpow (by positivity) hhd.le, hE, show (1 - 1 / p) = 1 + (-1 / p) by ring,
      Real.rpow_add hhd, Real.rpow_one]
    gcongr
    calc ((2 : ℝ) ^ d) ^ (1 + -1 / p) ≤ ((2 : ℝ) ^ d) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
            (by linarith [one_div_nonneg.2 hp0.le, show -1 / p = -(1 / p) by ring])
      _ = 2 ^ d := Real.rpow_one _
  have hts' : |t - s| ^ ((1 + α) / 2) = h ^ (1 + α) := by
    rw [hhdef, Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  have hNt : 0 ≤ Nt := ENNReal.toReal_nonneg
  have key : h ^ d * ‖w x‖ ≤ h ^ d * ((2 ^ d * Nt + S) * h ^ (1 + α)) := by
    calc h ^ d * ‖w x‖ ≤ 2 ^ d * (h ^ (d + 2) * E) * Nt + h ^ d * (S * h ^ α * h) := by
          nlinarith [hstep2, hint3, mul_le_mul_of_nonneg_right he hNt]
      _ = h ^ d * ((2 ^ d * Nt + S) * h ^ (1 + α)) := by
          rw [mul_assoc S, hαh, hα1, pow_add]; ring
  rw [hts']
  exact le_of_mul_le_mul_left key (by positivity)

end ReactionDiffusionLib.ParabolicSobolev

end
