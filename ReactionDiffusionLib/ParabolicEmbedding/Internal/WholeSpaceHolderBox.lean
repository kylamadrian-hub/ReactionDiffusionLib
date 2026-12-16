/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicSobolev.Internal.Campanato
public import ReactionDiffusionLib.ParabolicSobolev.Internal.LpAverage
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Morrey decay of box averages from a mean-oscillation bound (internal)

For the parabolic Sobolev embedding with `0 < m = 2 − (d+2)/p < 1` the spatial gradient is not
Hölder continuous: its mean oscillation over a box `B(c, r)` is only bounded by `K r^β` with
`β = 1 − (d+2)/p < 0`. Comparing the averages over the boxes `B(c, ρ) ⊆ B(c, 2ρ) ⊆ …` up to
size `1`, where the average is at most the `L_p` norm, gives the Morrey-type bound
`|g_{B(c,ρ)}| ≤ (‖g‖_p + 2^{d+2} K / (1 − 2^β)) ρ^β` for `0 < ρ ≤ 1`
(`norm_setAverage_pbox_le_of_osc`), hence `∫_{B(c,ρ)} |g| ≤ ρ^{d+2} M ρ^β`.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80, inequality (3.16).
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  Exercises 10.1.9, 10.1.14.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set ReactionDiffusionLib.ParabolicSobolev
open scoped ENNReal

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- On a box of size `ρ ≥ 1` the average is at most the `L_p` norm: `|g_B| ≤ ‖g‖_p`. -/
theorem norm_setAverage_pbox_le_eLpNorm {g : ℝ × (Fin d → ℝ) → F} {p : ℝ} (hp : 1 ≤ p)
    (hg : MemLp g (ENNReal.ofReal p) volume) (c : ℝ × (Fin d → ℝ)) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ‖⨍ y in pbox c ρ, g y‖ ≤ (eLpNorm g (ENNReal.ofReal p) volume).toReal := by
  have hρ0 : 0 < ρ := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have htop := volume_pbox_ne_top c hρ0.le
  have hV1 : 1 ≤ ρ ^ (d + 2) := one_le_pow₀ hρ
  have hL := setIntegral_norm_le_measureReal_rpow_mul_eLpNorm htop hp1
    (hg.mono_measure Measure.restrict_le_self)
  rw [ENNReal.toReal_ofReal (by linarith), measureReal_pbox c hρ0.le] at hL
  have hL' : (eLpNorm g (ENNReal.ofReal p) (volume.restrict (pbox c ρ))).toReal ≤
      (eLpNorm g (ENNReal.ofReal p) volume).toReal :=
    ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hpow : (ρ ^ (d + 2)) ^ (1 - 1 / p) ≤ ρ ^ (d + 2) := by
    have : 0 ≤ 1 / p := by positivity
    calc _ ≤ (ρ ^ (d + 2)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
      _ = _ := Real.rpow_one _
  rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg),
    measureReal_pbox c hρ0.le]
  have hN : 0 ≤ (eLpNorm g (ENNReal.ofReal p) volume).toReal := ENNReal.toReal_nonneg
  calc (ρ ^ (d + 2))⁻¹ * ‖∫ y in pbox c ρ, g y‖
      ≤ (ρ ^ (d + 2))⁻¹ * (ρ ^ (d + 2) * (eLpNorm g (ENNReal.ofReal p) volume).toReal) := by
        gcongr
        refine (norm_integral_le_integral_norm _).trans (hL.trans ?_)
        exact mul_le_mul hpow hL' ENNReal.toReal_nonneg (by positivity)
    _ = _ := by field_simp

/-- One dyadic step: `|g_{B(c,ρ)}| ≤ |g_{B(c,2ρ)}| + 2^{d+2} ⨍_{B(c,2ρ)} |g − g_{B(c,2ρ)}|`. -/
theorem norm_setAverage_pbox_le_double {g : ℝ × (Fin d → ℝ) → F} (hg : Continuous g)
    (c : ℝ × (Fin d → ℝ)) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖⨍ y in pbox c ρ, g y‖ ≤ ‖⨍ y in pbox c (2 * ρ), g y‖ +
      2 ^ (d + 2) * ⨍ y in pbox c (2 * ρ), ‖g y - ⨍ w in pbox c (2 * ρ), g w‖ := by
  have h2ρ : 0 < 2 * ρ := by positivity
  have hsub : pbox c ρ ⊆ pbox c (2 * ρ) := by
    intro z hz
    rw [mem_pbox] at hz ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    refine ⟨⟨h1, by nlinarith⟩, fun i => ⟨(h3 i).1, by linarith [(h3 i).2]⟩⟩
  have h := norm_setAverage_sub_setAverage_le (μ := volume) hsub (volume_pbox_pos c hρ)
    (volume_pbox_ne_top c h2ρ.le)
    (hg.continuousOn.integrableOn_compact (isCompact_pbox c (2 * ρ)))
  have hratio : volume.real (pbox c (2 * ρ)) / volume.real (pbox c ρ) = 2 ^ (d + 2) := by
    rw [measureReal_pbox c h2ρ.le, measureReal_pbox c hρ.le, mul_pow]
    field_simp
  rw [hratio] at h
  calc ‖⨍ y in pbox c ρ, g y‖ ≤ ‖⨍ y in pbox c (2 * ρ), g y‖ +
        ‖(⨍ y in pbox c ρ, g y) - ⨍ y in pbox c (2 * ρ), g y‖ := norm_le_insert' _ _
    _ ≤ _ := by gcongr

/-- **Morrey decay of box averages.** Let `g` be continuous with `|g_{B(c,ρ)}| ≤ N` for
`ρ ≥ 1` and mean oscillation `⨍_{B(c,r)} |g − g_{B(c,r)}| ≤ K r^β` for all boxes, `β < 0`.
Then `|g_{B(c,ρ)}| ≤ (N + 2^{d+2} K / (1 − 2^β)) ρ^β` for `0 < ρ ≤ 1`. -/
theorem norm_setAverage_pbox_le_of_osc {g : ℝ × (Fin d → ℝ) → F} (hg : Continuous g)
    {N K β : ℝ} (hβ : β < 0) (hK : 0 ≤ K)
    (hN : ∀ c ρ, 1 ≤ ρ → ‖⨍ y in pbox c ρ, g y‖ ≤ N)
    (hosc : ∀ c r, 0 < r →
      ⨍ y in pbox c r, ‖g y - ⨍ w in pbox c r, g w‖ ≤ K * r ^ β)
    (c : ℝ × (Fin d → ℝ)) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ‖⨍ y in pbox c ρ, g y‖ ≤ (N + 2 ^ (d + 2) * K / (1 - (2 : ℝ) ^ β)) * ρ ^ β := by
  have hq1 : (2 : ℝ) ^ β < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hβ
  have hq0 : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN c 1 le_rfl)
  set M := N + 2 ^ (d + 2) * K / (1 - (2 : ℝ) ^ β) with hMdef
  have hγ : 2 ^ (d + 2) * K ≤ 2 ^ (d + 2) * K / (1 - (2 : ℝ) ^ β) :=
    le_div_self (by positivity) (by linarith) (by linarith)
  have hγ' : (1 - (2 : ℝ) ^ β) * (2 ^ (d + 2) * K / (1 - (2 : ℝ) ^ β)) = 2 ^ (d + 2) * K := by
    field_simp
  have h2pow : ∀ r : ℝ, 0 < r → (2 * r) ^ β = 2 ^ β * r ^ β := fun r hr =>
    Real.mul_rpow (by norm_num) hr.le
  -- the step from `2ρ`
  have hstep : ∀ r : ℝ, 0 < r → ‖⨍ y in pbox c r, g y‖ ≤
      ‖⨍ y in pbox c (2 * r), g y‖ + 2 ^ (d + 2) * K * (2 ^ β * r ^ β) := fun r hr => by
    refine (norm_setAverage_pbox_le_double hg c hr).trans ?_
    rw [← h2pow r hr, mul_assoc]
    gcongr
    exact hosc c (2 * r) (by positivity)
  -- the case `ρ ≥ 1/2`
  have hbig : ∀ r : ℝ, 1 / 2 ≤ r → r ≤ 1 → ‖⨍ y in pbox c r, g y‖ ≤ M * r ^ β := by
    intro r hr hr1
    have hr0 : 0 < r := by linarith
    have hrβ : 1 ≤ r ^ β := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 hβ.le
    refine (hstep r hr0).trans ?_
    have h1 := hN c (2 * r) (by linarith)
    have h2 : 2 ^ (d + 2) * K * (2 ^ β * r ^ β) ≤
        2 ^ (d + 2) * K / (1 - (2 : ℝ) ^ β) * r ^ β := by
      rw [← mul_assoc]
      gcongr
      calc 2 ^ (d + 2) * K * 2 ^ β ≤ 2 ^ (d + 2) * K * 1 := by gcongr
        _ ≤ _ := by rw [mul_one]; exact hγ
    have h3 : N ≤ N * r ^ β := le_mul_of_one_le_right hN0 hrβ
    rw [hMdef, add_mul]
    linarith
  -- induction on the dyadic scale
  have hind : ∀ k : ℕ, ∀ r : ℝ, (1 / 2 : ℝ) ^ (k + 1) < r → r ≤ 1 →
      ‖⨍ y in pbox c r, g y‖ ≤ M * r ^ β := by
    intro k
    induction k with
    | zero => exact fun r hr hr1 => hbig r (by simpa using hr.le) hr1
    | succ k ih =>
      intro r hr hr1
      rcases le_or_gt (1 / 2) r with h | h
      · exact hbig r h hr1
      have hr0 : 0 < r := lt_trans (by positivity) hr
      refine (hstep r hr0).trans ?_
      have h1 := ih (2 * r) (by rw [pow_succ] at hr; linarith) (by linarith)
      rw [h2pow r hr0] at h1
      have hrβ : 0 < r ^ β := Real.rpow_pos_of_pos hr0 β
      have key : 2 ^ β * (M + 2 ^ (d + 2) * K) ≤ M := by
        have : 2 ^ β * (2 ^ (d + 2) * K) ≤ 2 ^ (d + 2) * K :=
          mul_le_of_le_one_left (by positivity) hq1.le
        nlinarith
      calc ‖⨍ y in pbox c (2 * r), g y‖ + 2 ^ (d + 2) * K * (2 ^ β * r ^ β)
          ≤ M * (2 ^ β * r ^ β) + 2 ^ (d + 2) * K * (2 ^ β * r ^ β) := by linarith
        _ = 2 ^ β * (M + 2 ^ (d + 2) * K) * r ^ β := by ring
        _ ≤ M * r ^ β := by gcongr
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hρ (by norm_num : (1 / 2 : ℝ) < 1)
  exact hind k ρ (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.le_succ k)) hk) hρ1

omit [CompleteSpace F] in
/-- From averages to integrals: `∫_{B(c,ρ)} |g| ≤ ρ^{d+2} (|g_B| + ⨍_B |g − g_B|)`. -/
theorem integral_norm_pbox_le {g : ℝ × (Fin d → ℝ) → F} (hg : Continuous g)
    (c : ℝ × (Fin d → ℝ)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ y in pbox c ρ, ‖g y‖ ≤ ρ ^ (d + 2) * (‖⨍ y in pbox c ρ, g y‖ +
      ⨍ y in pbox c ρ, ‖g y - ⨍ w in pbox c ρ, g w‖) := by
  set a := ⨍ w in pbox c ρ, g w
  have htop := volume_pbox_ne_top c hρ.le
  have hint : IntegrableOn g (pbox c ρ) volume :=
    hg.continuousOn.integrableOn_compact (isCompact_pbox c ρ)
  have hint' : IntegrableOn (fun y => ‖g y - a‖) (pbox c ρ) volume :=
    (hint.sub (integrableOn_const htop)).norm
  have hV : volume.real (pbox c ρ) = ρ ^ (d + 2) := measureReal_pbox c hρ.le
  have hV0 : ρ ^ (d + 2) ≠ 0 := by positivity
  calc ∫ y in pbox c ρ, ‖g y‖ ≤ ∫ y in pbox c ρ, (‖a‖ + ‖g y - a‖) := by
        refine setIntegral_mono_on hint.norm ((integrableOn_const htop).add hint')
          (measurableSet_pbox c ρ) fun y _ => ?_
        simpa using norm_le_insert' (g y) a
    _ = ρ ^ (d + 2) * ‖a‖ + ∫ y in pbox c ρ, ‖g y - a‖ := by
        rw [integral_add (integrableOn_const htop) hint', setIntegral_const, hV, smul_eq_mul]
    _ = _ := by
        rw [setAverage_eq, hV, smul_eq_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hV0,
          one_mul]

end ReactionDiffusionLib.ParabolicEmbedding

end
