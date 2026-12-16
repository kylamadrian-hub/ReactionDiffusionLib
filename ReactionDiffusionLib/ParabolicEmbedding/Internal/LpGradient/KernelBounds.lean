/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# The heat kernel is dominated by the product kernel (internal)

Let `K_t(x) = (4πt)^{-n/2} e^{-|x|²/(4t)}` be the heat kernel on `ℝⁿ` (`TauCeti.heatKernel`).
For `m ≥ 0` and `γ = (2 − m)/(n + 2)` the `m`-th spatial derivative satisfies
`|D^m K_t(x)| ≤ C t^{γ − 1} |x|^{nγ − n}` for `t > 0` (`exists_enorm_iteratedFDeriv_heatKernel_le`).
For `m = 0` (`γ = 2/(n+2)`) and `m = 1` (`γ = 1/(n+2)`) this dominates the kernels of the heat
potentials of `u` and of `D_i u` by the product kernel of `prodPotential`, whose `L^p → L^q`
bound is `exists_eLpNorm_prodPotential_le`.

The proof combines the scale-invariant Gaussian bound
`|D^m K_t(x)| |x|^α ≤ C t^{(α − m)/2} K_{4t}(x)`
(`TauCeti.exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le`) with `K_{4t} ≤ (16πt)^{-n/2}`.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §2.3.1.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.LpGradient

open MeasureTheory Module Real TauCeti
open scoped ENNReal NNReal

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Weighted sup bound for the derivatives of the heat kernel.** For every order `m` and every
`α ≥ 0` there is `C > 0` with `‖D^m K_t(x)‖ ‖x‖^α ≤ C t^{(α − m − d)/2}`, `d = dim E`, for all
`t > 0` and all `x`. -/
theorem exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le_rpow (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ t, 0 < t → ∀ x : E, ‖iteratedFDeriv ℝ m (heatKernel t) x‖ * ‖x‖ ^ α ≤
      C * t ^ ((α - m - (finrank ℝ E : ℝ)) / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) m hα
  set d : ℝ := (finrank ℝ E : ℝ)
  refine ⟨C * (16 * π) ^ (-d / 2), by positivity, fun t ht x => ?_⟩
  have hK : heatKernel (4 * t) x ≤ (16 * π) ^ (-d / 2) * t ^ (-d / 2) := by
    refine (heatKernel_le (by positivity) x).trans_eq ?_
    rw [show 4 * π * (4 * t) = 16 * π * t by ring, mul_rpow (by positivity) ht.le]
  calc ‖iteratedFDeriv ℝ m (heatKernel t) x‖ * ‖x‖ ^ α
      ≤ C * t ^ ((α - m) / 2) * heatKernel (4 * t) x := hC t ht x
    _ ≤ C * t ^ ((α - m) / 2) * ((16 * π) ^ (-d / 2) * t ^ (-d / 2)) := by
        gcongr
    _ = C * (16 * π) ^ (-d / 2) * (t ^ ((α - m) / 2) * t ^ (-d / 2)) := by ring
    _ = C * (16 * π) ^ (-d / 2) * t ^ ((α - m - d) / 2) := by
        rw [← rpow_add ht]; congr 2; ring

end General

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The derivatives of the heat kernel are dominated by the product kernel.** Let `n ≥ 1`,
`m ≥ 0` and `γ (n + 2) = 2 − m`. Then `|D^m K_t(x)| ≤ C t^{γ − 1} |x|^{nγ − n}` for all `t > 0`
and all `x ∈ ℝⁿ` (the right side is `+∞` at `x = 0`). -/
theorem exists_enorm_iteratedFDeriv_heatKernel_le (hn : 0 < n) (m : ℕ) {γ : ℝ}
    (hγ : γ * (n + 2) = 2 - m) :
    ∃ C : ℝ≥0, ∀ t : ℝ, 0 < t → ∀ x : 𝔼, ‖iteratedFDeriv ℝ m (heatKernel t) x‖ₑ ≤
      C * (‖t‖ₑ ^ (γ - 1) * ‖x‖ₑ ^ (n * γ - n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hγ1 : γ < 1 := by
    by_contra h
    push Not at h
    have : (m : ℝ) ≥ 0 := Nat.cast_nonneg m
    nlinarith
  set α : ℝ := n - n * γ
  have hα : 0 < α := by
    simp only [α]
    nlinarith
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le_rpow
    (E := 𝔼) m hα.le
  have hexp : (α - m - finrank ℝ 𝔼) / 2 = γ - 1 := by
    rw [finrank_euclideanSpace_fin]
    simp only [α]
    linarith
  refine ⟨C.toNNReal, fun t ht x => ?_⟩
  have htpos : 0 < ‖t‖ₑ ^ (γ - 1) := by
    rw [Real.eNorm_eq_ofReal ht.le]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht) ENNReal.ofReal_ne_top
  rcases eq_or_ne x 0 with rfl | hx
  · have hneg : n * γ - n < 0 := by simp only [α] at hα; linarith
    rw [eNorm_zero, ENNReal.zero_rpow_of_neg hneg, ENNReal.mul_top htpos.ne',
      ENNReal.mul_top (ENNReal.coe_ne_zero.2 (Real.toNNReal_pos.2 hC0).ne')]
    exact le_top
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hreal : ‖iteratedFDeriv ℝ m (heatKernel t) x‖ ≤
      C * (t ^ (γ - 1) * ‖x‖ ^ (n * γ - n)) := by
    have h := hC t ht x
    rw [hexp] at h
    have hxα : ‖x‖ ^ (n * γ - n) = (‖x‖ ^ α)⁻¹ := by
      rw [← Real.rpow_neg hxpos.le]; congr 1; simp only [α]; ring
    rw [hxα, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h
  calc ‖iteratedFDeriv ℝ m (heatKernel t) x‖ₑ
      = ENNReal.ofReal ‖iteratedFDeriv ℝ m (heatKernel t) x‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (C * (t ^ (γ - 1) * ‖x‖ ^ (n * γ - n))) := ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
        rw [ENNReal.ofReal_mul hC0.le, ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_rpow_of_pos hxpos,
          ← Real.eNorm_eq_ofReal ht.le, ofReal_norm]
        rfl

/-- **The heat kernel is dominated by the product kernel.** For `n ≥ 1` and `γ = 2/(n+2)`,
`K_t(x) ≤ C t^{γ − 1} |x|^{nγ − n}` for all `t > 0` and `x ∈ ℝⁿ`. -/
theorem exists_enorm_heatKernel_le (hn : 0 < n) :
    ∃ C : ℝ≥0, ∀ t : ℝ, 0 < t → ∀ x : 𝔼, ‖heatKernel t x‖ₑ ≤
      C * (‖t‖ₑ ^ (2 / (n + 2 : ℝ) - 1) * ‖x‖ₑ ^ (n * (2 / (n + 2 : ℝ)) - n)) := by
  obtain ⟨C, hC⟩ := exists_enorm_iteratedFDeriv_heatKernel_le (n := n) hn 0
    (γ := 2 / (n + 2 : ℝ)) (by rw [div_mul_cancel₀ _ (by positivity)]; simp)
  refine ⟨C, fun t ht x => ?_⟩
  have h := hC t ht x
  rwa [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm] at h

/-- **The spatial derivatives of the heat kernel are dominated by the product kernel.** For
`n ≥ 1`, `γ = 1/(n+2)` and `‖v‖ ≤ 1`, `|D_v K_t(x)| ≤ C t^{γ − 1} |x|^{nγ − n}` for all `t > 0`
and `x ∈ ℝⁿ`. -/
theorem exists_enorm_fderiv_heatKernel_le (hn : 0 < n) :
    ∃ C : ℝ≥0, ∀ t : ℝ, 0 < t → ∀ x v : 𝔼, ‖v‖ ≤ 1 → ‖fderiv ℝ (heatKernel t) x v‖ₑ ≤
      C * (‖t‖ₑ ^ (1 / (n + 2 : ℝ) - 1) * ‖x‖ₑ ^ (n * (1 / (n + 2 : ℝ)) - n)) := by
  obtain ⟨C, hC⟩ := exists_enorm_iteratedFDeriv_heatKernel_le (n := n) hn 1
    (γ := 1 / (n + 2 : ℝ)) (by rw [div_mul_cancel₀ _ (by positivity)]; norm_num)
  refine ⟨C, fun t ht x v hv => ?_⟩
  refine le_trans ?_ (hC t ht x)
  rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_one]
  refine ENNReal.ofReal_le_ofReal ?_
  exact ((fderiv ℝ (heatKernel t) x).le_opNorm v).trans
    (mul_le_of_le_one_right (norm_nonneg _) hv)

end ReactionDiffusionLib.ParabolicEmbedding.LpGradient

end

end
