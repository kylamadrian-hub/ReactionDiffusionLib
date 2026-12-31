/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linearised stability within a set (for Lam–Lou, Lemma E.1.14)

Two auxiliary facts used in Steps 1–2 of the proof of Lam–Lou, Lemma E.1.14:

* if the Gelfand radius `r(a) = lim ‖aᵏ‖^{1/k}` is `< ρ`, then `‖a^N‖ < ρ^N` for some `N ≥ 1`;
* if `g(x) = x`, `g` maps `s` into itself and has derivative `A` at `x` within `s` with
  `‖A‖ < 1`, then the iterates `gᵏ(y)` converge to `x` for every `y ∈ s` close to `x`
  (applied with `g = Sᵐ`, whose derivative within `C` is `DS(E₂)ᵐ` by the chain rule
  `HasFDerivWithinAt.iterate`).

## Main results

* `ReactionDiffusionLib.LamLou.AppE.exists_norm_pow_lt_pow_of_gelfandRadius_lt`
* `ReactionDiffusionLib.LamLou.AppE.exists_tendsto_iterate_of_hasFDerivWithinAt`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Lemma E.1.14 (Steps 1–2 of the proof).
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE

open Set Filter Topology

/-- If `r(a) < ρ`, then `‖a^N‖ < ρ^N` for some `N ≥ 1` (Gelfand's formula). -/
theorem exists_norm_pow_lt_pow_of_gelfandRadius_lt {A : Type*} [SeminormedRing A]
    [NormedAlgebra ℝ A] (a : A) {ρ : ℝ} (hρ : gelfandRadius a < ρ) :
    ∃ N : ℕ, 1 ≤ N ∧ ‖a ^ N‖ < ρ ^ N := by
  have h := (tendsto_gelfandRadius a).eventually (eventually_lt_nhds hρ)
  obtain ⟨N, hN, hN1⟩ := (h.and (eventually_ge_atTop 1)).exists
  refine ⟨N, hN1, ?_⟩
  have hN0 : N ≠ 0 := by omega
  have := pow_lt_pow_left₀ hN (by positivity) hN0
  rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) hN0] at this

/-- **Linearised stability within a set.** If `g(x) = x`, `g(s) ⊂ s` and `g` has derivative `A`
at `x` within `s` with `‖A‖ < 1`, then `gᵏ(y) → x` for all `y ∈ s` near `x`. -/
theorem exists_tendsto_iterate_of_hasFDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → E} {s : Set E} {x : E} {A : E →L[ℝ] E}
    (hg : HasFDerivWithinAt g A s x) (hx : g x = x) (hs : MapsTo g s s) (hA : ‖A‖ < 1) :
    ∃ δ > 0, ∀ y ∈ s, ‖y - x‖ < δ → Tendsto (fun k : ℕ => g^[k] y) atTop (𝓝 x) := by
  set θ : ℝ := (‖A‖ + 1) / 2 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by linarith
  have hAθ : ‖A‖ < θ := by linarith
  have hev := hg.isLittleO.def (sub_pos.2 hAθ)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hstep : ∀ y ∈ s, ‖y - x‖ < δ → ‖g y - x‖ ≤ θ * ‖y - x‖ := by
    intro y hy hyδ
    have h : ‖g y - g x - A (y - x)‖ ≤ (θ - ‖A‖) * ‖y - x‖ :=
      hball ⟨mem_ball_iff_norm.2 hyδ, hy⟩
    rw [hx] at h
    calc ‖g y - x‖ = ‖(g y - x - A (y - x)) + A (y - x)‖ := by rw [sub_add_cancel]
      _ ≤ ‖g y - x - A (y - x)‖ + ‖A (y - x)‖ := norm_add_le _ _
      _ ≤ (θ - ‖A‖) * ‖y - x‖ + ‖A‖ * ‖y - x‖ := add_le_add h (A.le_opNorm _)
      _ = θ * ‖y - x‖ := by ring
  refine ⟨δ, hδ, fun y hy hyδ => ?_⟩
  have hk : ∀ k : ℕ, g^[k] y ∈ s ∧ ‖g^[k] y - x‖ ≤ θ ^ k * ‖y - x‖ := by
    intro k
    induction k with
    | zero => simp [hy]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hlt : ‖g^[k] y - x‖ < δ := by
        refine ih.2.trans_lt (lt_of_le_of_lt ?_ hyδ)
        calc θ ^ k * ‖y - x‖ ≤ 1 * ‖y - x‖ :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hθ0 hθ1.le) (norm_nonneg _)
          _ = ‖y - x‖ := one_mul _
      refine ⟨hs ih.1, ?_⟩
      calc ‖g (g^[k] y) - x‖ ≤ θ * ‖g^[k] y - x‖ := hstep _ ih.1 hlt
        _ ≤ θ * (θ ^ k * ‖y - x‖) := mul_le_mul_of_nonneg_left ih.2 hθ0
        _ = θ ^ (k + 1) * ‖y - x‖ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => (hk k).2) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const ‖y - x‖

end ReactionDiffusionLib.LamLou.AppE

end
