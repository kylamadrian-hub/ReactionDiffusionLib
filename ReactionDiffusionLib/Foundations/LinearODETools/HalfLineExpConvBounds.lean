/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Convolution with one exponential on a half-line

Bounds for `ξ ↦ ∫_{ξ₀}^{ξ} e^{−m(ξ−s)} h(s) ds` when `|h(s)| ≤ H (1+s)^k e^{−σ s}` on
`[ξ₀, ξ]`, `0 ≤ ξ₀ ≤ ξ`, in the three regimes `σ > m`, `σ = m`, `σ < m`. Such integrals are
the building blocks of the solution operators of constant-coefficient linear second-order
equations on a right half-line (variation of constants).
-/

public section

namespace ReactionDiffusionLib.ODE

open intervalIntegral Real

/-- `∫_{a}^{b} e^{δ s} ds = (e^{δ b} − e^{δ a}) / δ`. -/
theorem integral_exp_mul_eq {δ : ℝ} (hδ : δ ≠ 0) (a b : ℝ) :
    ∫ s in a..b, exp (δ * s) = (exp (δ * b) - exp (δ * a)) / δ := by
  have h : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun s => exp (δ * s) / δ) (exp (δ * x)) x := by
    intro x _
    have := (((hasDerivAt_id' x).const_mul δ).exp).div_const δ
    convert this using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun s => exp (δ * s)).intervalIntegrable a b)]
  ring

/-- Polynomial times exponential: `(1+s)^k e^{−δ s} ≤ C e^{−(δ/2) s}` for `s ≥ −1`. -/
theorem pow_mul_exp_neg_le (k : ℕ) {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : -1 ≤ s) :
    (1 + s) ^ k * exp (-(δ * s)) ≤
      (k.factorial * (2 / δ) ^ k * exp (δ / 2)) * exp (-(δ / 2 * s)) := by
  have h1 : 0 ≤ δ / 2 * (1 + s) := mul_nonneg (by linarith) (by linarith)
  have h2 := Real.pow_div_factorial_le_exp (x := δ / 2 * (1 + s)) h1 k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  -- `(1+s)^k ≤ k! (2/δ)^k e^{δ(1+s)/2}`
  have h3 : (1 + s) ^ k ≤ k.factorial * (2 / δ) ^ k * exp (δ / 2 * (1 + s)) := by
    rw [div_le_iff₀ hf, mul_pow] at h2
    have h4 : (2 / δ) ^ k * (δ / 2) ^ k = 1 := by
      rw [← mul_pow]; field_simp; simp
    calc (1 + s) ^ k = (2 / δ) ^ k * ((δ / 2) ^ k * (1 + s) ^ k) := by
          rw [← mul_assoc, h4, one_mul]
      _ ≤ (2 / δ) ^ k * (exp (δ / 2 * (1 + s)) * k.factorial) := by gcongr
      _ = _ := by ring
  calc (1 + s) ^ k * exp (-(δ * s))
      ≤ k.factorial * (2 / δ) ^ k * exp (δ / 2 * (1 + s)) * exp (-(δ * s)) := by gcongr
    _ = _ := by
      rw [mul_assoc, ← exp_add, mul_assoc, mul_assoc, mul_assoc, ← exp_add]
      congr 3; ring

/-- Basic comparison: if `|h s| ≤ H (1+s)^k e^{−σ s}` on `[ξ₀, ξ]`, then
`|∫_{ξ₀}^{ξ} e^{−m(ξ−s)} h s ds| ≤ H e^{−mξ} ∫_{ξ₀}^{ξ} (1+s)^k e^{(m−σ)s} ds`. -/
theorem abs_expConv_le {m σ H ξ₀ ξ : ℝ} {k : ℕ} {h : ℝ → ℝ} (hξ : ξ₀ ≤ ξ) (hh : Continuous h)
    (hb : ∀ s ∈ Set.Icc ξ₀ ξ, |h s| ≤ H * (1 + s) ^ k * exp (-(σ * s))) :
    |∫ s in ξ₀..ξ, exp (-(m * (ξ - s))) * h s| ≤
      H * exp (-(m * ξ)) * ∫ s in ξ₀..ξ, (1 + s) ^ k * exp ((m - σ) * s) := by
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs hξ).trans
    (integral_mono_on hξ ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs => ?_)
  rw [abs_mul, abs_of_pos (exp_pos _)]
  calc exp (-(m * (ξ - s))) * |h s| ≤ exp (-(m * (ξ - s))) * (H * (1 + s) ^ k * exp (-(σ * s))) :=
        mul_le_mul_of_nonneg_left (hb s hs) (exp_pos _).le
    _ = H * exp (-(m * ξ)) * ((1 + s) ^ k * exp ((m - σ) * s)) := by
        have : exp (-(m * (ξ - s))) * exp (-(σ * s)) = exp (-(m * ξ)) * exp ((m - σ) * s) := by
          rw [← exp_add, ← exp_add]; ring_nf
        linear_combination (H * (1 + s) ^ k) * this

/-- Regime `σ = m`: `∫_{ξ₀}^{ξ} (1+s)^k ds ≤ (1+ξ)^{k+1}/(k+1)` for `0 ≤ ξ₀`. -/
theorem integral_pow_le {ξ₀ ξ : ℝ} (k : ℕ) (h₀ : 0 ≤ ξ₀) :
    ∫ s in ξ₀..ξ, (1 + s) ^ k ≤ (1 + ξ) ^ (k + 1) / (k + 1) := by
  rw [intervalIntegral.integral_comp_add_left (fun s => s ^ k), integral_pow]
  have : 0 ≤ (1 + ξ₀) ^ (k + 1) := by positivity
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [div_le_div_iff_of_pos_right hk]
  linarith

/-- Regime `σ < m` (growth `δ = m − σ > 0`):
`∫_{ξ₀}^{ξ} (1+s)^k e^{δ s} ds ≤ (1+ξ)^k e^{δ ξ}/δ` for `0 ≤ ξ₀ ≤ ξ`. -/
theorem integral_pow_mul_exp_le {ξ₀ ξ δ : ℝ} (k : ℕ) (hδ : 0 < δ) (h₀ : 0 ≤ ξ₀) (hξ : ξ₀ ≤ ξ) :
    ∫ s in ξ₀..ξ, (1 + s) ^ k * exp (δ * s) ≤ (1 + ξ) ^ k * exp (δ * ξ) / δ := by
  calc ∫ s in ξ₀..ξ, (1 + s) ^ k * exp (δ * s) ≤ ∫ s in ξ₀..ξ, (1 + ξ) ^ k * exp (δ * s) := by
        refine integral_mono_on hξ ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs => ?_
        have : 0 ≤ 1 + s := by linarith [hs.1]
        gcongr; linarith [hs.2]
    _ = (1 + ξ) ^ k * ((exp (δ * ξ) - exp (δ * ξ₀)) / δ) := by
        rw [integral_const_mul, integral_exp_mul_eq hδ.ne']
    _ ≤ (1 + ξ) ^ k * exp (δ * ξ) / δ := by
        rw [mul_div_assoc]
        have h1 : 0 ≤ (1 + ξ) ^ k := pow_nonneg (by linarith) k
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by linarith [exp_pos (δ * ξ₀)]) hδ.le) h1

/-- Regime `σ > m` (decay `δ = σ − m > 0`): with `C = k! (2/δ)^k e^{δ/2} (2/δ)`,
`∫_{ξ₀}^{ξ} (1+s)^k e^{−δ s} ds ≤ C e^{−(δ/2) ξ₀}` for `0 ≤ ξ₀ ≤ ξ`. -/
theorem integral_pow_mul_exp_neg_le {ξ₀ ξ δ : ℝ} (k : ℕ) (hδ : 0 < δ) (h₀ : 0 ≤ ξ₀)
    (hξ : ξ₀ ≤ ξ) :
    ∫ s in ξ₀..ξ, (1 + s) ^ k * exp (-(δ * s)) ≤
      (k.factorial * (2 / δ) ^ k * exp (δ / 2)) * (2 / δ) * exp (-(δ / 2 * ξ₀)) := by
  set C := (k.factorial * (2 / δ) ^ k * exp (δ / 2)) with hC
  have hC0 : 0 ≤ C := by positivity
  calc ∫ s in ξ₀..ξ, (1 + s) ^ k * exp (-(δ * s)) ≤ ∫ s in ξ₀..ξ, C * exp ((-(δ / 2)) * s) := by
        refine integral_mono_on hξ ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs => ?_
        have := pow_mul_exp_neg_le k hδ (s := s) (by linarith [hs.1])
        simpa [neg_mul] using this
    _ = C * ((exp (-(δ / 2) * ξ) - exp (-(δ / 2) * ξ₀)) / (-(δ / 2))) := by
        rw [integral_const_mul, integral_exp_mul_eq (by linarith)]
    _ ≤ C * (2 / δ) * exp (-(δ / 2 * ξ₀)) := by
        have hξe : 0 < exp (-(δ / 2) * ξ) := exp_pos _
        have ha : 0 < δ / 2 := by positivity
        have e1 : (exp (-(δ / 2) * ξ) - exp (-(δ / 2) * ξ₀)) / (-(δ / 2)) =
            (exp (-(δ / 2) * ξ₀) - exp (-(δ / 2) * ξ)) / (δ / 2) := by
          rw [div_neg, ← neg_div, neg_sub]
        have : (exp (-(δ / 2) * ξ) - exp (-(δ / 2) * ξ₀)) / (-(δ / 2)) ≤
            (2 / δ) * exp (-(δ / 2 * ξ₀)) := by
          rw [e1]
          calc (exp (-(δ / 2) * ξ₀) - exp (-(δ / 2) * ξ)) / (δ / 2)
              ≤ exp (-(δ / 2) * ξ₀) / (δ / 2) :=
                div_le_div_of_nonneg_right (by linarith) ha.le
            _ = (2 / δ) * exp (-(δ / 2 * ξ₀)) := by
                rw [neg_mul]; field_simp
        calc C * ((exp (-(δ / 2) * ξ) - exp (-(δ / 2) * ξ₀)) / (-(δ / 2)))
            ≤ C * ((2 / δ) * exp (-(δ / 2 * ξ₀))) := mul_le_mul_of_nonneg_left this hC0
          _ = _ := by ring

/-- Kernel bound, regime `σ = m`:
`|∫_{ξ₀}^{ξ} e^{−m(ξ−s)} h s ds| ≤ H (1+ξ)^{k+1}/(k+1) · e^{−mξ}`. -/
theorem abs_expConv_le_of_eq {m H ξ₀ ξ : ℝ} {k : ℕ} {h : ℝ → ℝ} (hH : 0 ≤ H) (h₀ : 0 ≤ ξ₀)
    (hξ : ξ₀ ≤ ξ) (hh : Continuous h)
    (hb : ∀ s ∈ Set.Icc ξ₀ ξ, |h s| ≤ H * (1 + s) ^ k * exp (-(m * s))) :
    |∫ s in ξ₀..ξ, exp (-(m * (ξ - s))) * h s| ≤
      H * ((1 + ξ) ^ (k + 1) / (k + 1)) * exp (-(m * ξ)) := by
  refine (abs_expConv_le hξ hh hb).trans ?_
  have e : ∫ s in ξ₀..ξ, (1 + s) ^ k * exp ((m - m) * s) = ∫ s in ξ₀..ξ, (1 + s) ^ k := by
    simp
  rw [e]
  have := integral_pow_le k h₀ (ξ := ξ)
  have hx : 0 ≤ H * exp (-(m * ξ)) := by positivity
  calc H * exp (-(m * ξ)) * ∫ s in ξ₀..ξ, (1 + s) ^ k
      ≤ H * exp (-(m * ξ)) * ((1 + ξ) ^ (k + 1) / (k + 1)) :=
        mul_le_mul_of_nonneg_left this hx
    _ = _ := by ring

/-- Kernel bound, regime `σ < m`:
`|∫_{ξ₀}^{ξ} e^{−m(ξ−s)} h s ds| ≤ H (1+ξ)^k e^{−σξ}/(m−σ)`. -/
theorem abs_expConv_le_of_lt {m σ H ξ₀ ξ : ℝ} {k : ℕ} {h : ℝ → ℝ} (hσ : σ < m) (hH : 0 ≤ H)
    (h₀ : 0 ≤ ξ₀) (hξ : ξ₀ ≤ ξ) (hh : Continuous h)
    (hb : ∀ s ∈ Set.Icc ξ₀ ξ, |h s| ≤ H * (1 + s) ^ k * exp (-(σ * s))) :
    |∫ s in ξ₀..ξ, exp (-(m * (ξ - s))) * h s| ≤
      H * (1 + ξ) ^ k * exp (-(σ * ξ)) / (m - σ) := by
  refine (abs_expConv_le hξ hh hb).trans ?_
  have := integral_pow_mul_exp_le k (sub_pos.mpr hσ) h₀ hξ
  have hx : 0 ≤ H * exp (-(m * ξ)) := by positivity
  calc H * exp (-(m * ξ)) * ∫ s in ξ₀..ξ, (1 + s) ^ k * exp ((m - σ) * s)
      ≤ H * exp (-(m * ξ)) * ((1 + ξ) ^ k * exp ((m - σ) * ξ) / (m - σ)) :=
        mul_le_mul_of_nonneg_left this hx
    _ = H * (1 + ξ) ^ k * (exp (-(m * ξ)) * exp ((m - σ) * ξ)) / (m - σ) := by ring
    _ = _ := by rw [← exp_add]; ring_nf

/-- Kernel bound, regime `σ > m`, with the gain `e^{−(σ−m)ξ₀/2}`:
`|∫_{ξ₀}^{ξ} e^{−m(ξ−s)} h s ds| ≤ H · C_k(σ−m) · e^{−(σ−m)ξ₀/2} e^{−mξ}`. -/
theorem abs_expConv_le_of_gt {m σ H ξ₀ ξ : ℝ} {k : ℕ} {h : ℝ → ℝ} (hσ : m < σ) (hH : 0 ≤ H)
    (h₀ : 0 ≤ ξ₀) (hξ : ξ₀ ≤ ξ) (hh : Continuous h)
    (hb : ∀ s ∈ Set.Icc ξ₀ ξ, |h s| ≤ H * (1 + s) ^ k * exp (-(σ * s))) :
    |∫ s in ξ₀..ξ, exp (-(m * (ξ - s))) * h s| ≤
      H * ((k.factorial * (2 / (σ - m)) ^ k * exp ((σ - m) / 2)) * (2 / (σ - m)) *
        exp (-((σ - m) / 2 * ξ₀))) * exp (-(m * ξ)) := by
  refine (abs_expConv_le hξ hh hb).trans ?_
  have e : ∫ s in ξ₀..ξ, (1 + s) ^ k * exp ((m - σ) * s) =
      ∫ s in ξ₀..ξ, (1 + s) ^ k * exp (-((σ - m) * s)) := by
    congr 1; ext s; ring_nf
  rw [e]
  have := integral_pow_mul_exp_neg_le k (sub_pos.mpr hσ) h₀ hξ
  have hx : 0 ≤ H * exp (-(m * ξ)) := by positivity
  calc H * exp (-(m * ξ)) * ∫ s in ξ₀..ξ, (1 + s) ^ k * exp (-((σ - m) * s))
      ≤ H * exp (-(m * ξ)) * ((k.factorial * (2 / (σ - m)) ^ k * exp ((σ - m) / 2)) *
          (2 / (σ - m)) * exp (-((σ - m) / 2 * ξ₀))) :=
        mul_le_mul_of_nonneg_left this hx
    _ = _ := by ring

open MeasureTheory in
/-- Tail kernel: if `σ + ρ > 0`, `0 ≤ ξ` and `|h s| ≤ H (1+s)^k e^{−σ s}` for `s ≥ ξ`, then
`s ↦ e^{ρ(ξ−s)} h s` is integrable on `(ξ, ∞)` and
`|∫_{ξ}^{∞} e^{ρ(ξ−s)} h s ds| ≤ H (1+ξ)^k e^{−σξ} · C_k(σ+ρ) · 2/(σ+ρ)`. -/
theorem abs_expTail_le {ρ σ H ξ : ℝ} {k : ℕ} {h : ℝ → ℝ} (hδ : 0 < σ + ρ) (hH : 0 ≤ H)
    (hξ : 0 ≤ ξ) (hh : Continuous h)
    (hb : ∀ s, ξ ≤ s → |h s| ≤ H * (1 + s) ^ k * exp (-(σ * s))) :
    IntegrableOn (fun s => exp (ρ * (ξ - s)) * h s) (Set.Ioi ξ) ∧
      |∫ s in Set.Ioi ξ, exp (ρ * (ξ - s)) * h s| ≤
        H * (1 + ξ) ^ k * exp (-(σ * ξ)) *
          ((k.factorial * (2 / (σ + ρ)) ^ k * exp ((σ + ρ) / 2)) * (2 / (σ + ρ))) := by
  set δ := σ + ρ with hδdef
  set Ck := k.factorial * (2 / δ) ^ k * exp (δ / 2) with hCk
  set K := H * (1 + ξ) ^ k * exp (-(σ * ξ)) * Ck * exp (δ / 2 * ξ) with hK
  have hneg : -(δ / 2) < 0 := by linarith
  have hg : IntegrableOn (fun s => K * exp (-(δ / 2) * s)) (Set.Ioi ξ) :=
    (integrableOn_exp_mul_Ioi hneg ξ).const_mul K
  have hpt : ∀ s ∈ Set.Ioi ξ, ‖exp (ρ * (ξ - s)) * h s‖ ≤ K * exp (-(δ / 2) * s) := by
    intro s hs
    have hs' : ξ ≤ s := le_of_lt hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have h1 : (1 + s) ^ k ≤ (1 + ξ) ^ k * (1 + (s - ξ)) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by nlinarith) k
    have h2 := pow_mul_exp_neg_le k (by linarith : 0 < δ) (s := s - ξ) (by linarith)
    have e1 : exp (ρ * (ξ - s)) * exp (-(σ * s)) = exp (-(σ * ξ)) * exp (-(δ * (s - ξ))) := by
      rw [← exp_add, ← exp_add, hδdef]; ring_nf
    have e2 : exp (-(δ / 2 * (s - ξ))) = exp (δ / 2 * ξ) * exp (-(δ / 2) * s) := by
      rw [← exp_add]; ring_nf
    have hA : 0 ≤ H * (1 + ξ) ^ k * exp (-(σ * ξ)) := by positivity
    calc exp (ρ * (ξ - s)) * |h s| ≤ exp (ρ * (ξ - s)) * (H * (1 + s) ^ k * exp (-(σ * s))) :=
          mul_le_mul_of_nonneg_left (hb s hs') (exp_pos _).le
      _ = H * (1 + s) ^ k * (exp (ρ * (ξ - s)) * exp (-(σ * s))) := by ring
      _ = H * (1 + s) ^ k * (exp (-(σ * ξ)) * exp (-(δ * (s - ξ)))) := by rw [e1]
      _ ≤ H * ((1 + ξ) ^ k * (1 + (s - ξ)) ^ k) * (exp (-(σ * ξ)) * exp (-(δ * (s - ξ)))) := by
          gcongr
      _ = (H * (1 + ξ) ^ k * exp (-(σ * ξ))) * ((1 + (s - ξ)) ^ k * exp (-(δ * (s - ξ)))) := by
          ring
      _ ≤ (H * (1 + ξ) ^ k * exp (-(σ * ξ))) * (Ck * exp (-(δ / 2 * (s - ξ)))) :=
          mul_le_mul_of_nonneg_left h2 hA
      _ = K * exp (-(δ / 2) * s) := by rw [e2]; ring
  have hmeas : AEStronglyMeasurable (fun s => exp (ρ * (ξ - s)) * h s)
      (volume.restrict (Set.Ioi ξ)) := (by fun_prop : Continuous _).aestronglyMeasurable
  have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioi ξ)),
      ‖exp (ρ * (ξ - s)) * h s‖ ≤ K * exp (-(δ / 2) * s) :=
    ae_restrict_of_forall_mem measurableSet_Ioi hpt
  refine ⟨Integrable.mono' hg hmeas hae, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg hae).trans (le_of_eq ?_)
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi hneg]
  have e3 : exp (δ / 2 * ξ) * exp (-(δ / 2) * ξ) = 1 := by rw [← exp_add]; ring_nf; simp
  have hδ0 : δ ≠ 0 := by linarith
  have e4 : -exp (-(δ / 2) * ξ) / -(δ / 2) = 2 / δ * exp (-(δ / 2) * ξ) := by
    field_simp
  rw [e4]
  calc K * (2 / δ * exp (-(δ / 2) * ξ))
      = H * (1 + ξ) ^ k * exp (-(σ * ξ)) * Ck * (2 / δ) *
          (exp (δ / 2 * ξ) * exp (-(δ / 2) * ξ)) := by rw [hK]; ring
    _ = _ := by rw [e3, hCk]; ring

end ReactionDiffusionLib.ODE

end
