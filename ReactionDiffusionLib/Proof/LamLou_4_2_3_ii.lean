/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import ReactionDiffusionLib.LamLou.Ch04.IsCoeffX
public import ReactionDiffusionLib.LamLou.Ch04.IsParabolicHolderTwoPlus
public import ReactionDiffusionLib.LamLou.Ch04.IsDivNormalizedFloquetBundle
public import ReactionDiffusionLib.LamLou.Ch04.IsDivAdjointBundle
public import ReactionDiffusionLib.LamLou.Ch04.IsDivClassicalSolutionFrom
import ReactionDiffusionLib.LamLou.Ch04.Thm4_2_2_harnack
import ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep.TimeInv

/-!
# Provider of Lam–Lou, Remark 4.2.3(ii)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_4_2_3_ii`. Exports
`ReactionDiffusionLib.Proof.lamlou_rem_4_2_3_ii` with exactly the type of that statement.

Proof: the bounds of Theorem 4.2.2(1); for time-independent coefficients `H ≡ H(0)`
(`Internal.Ch04ExpSep.H_eq_H_zero`, from exponential separation applied to the time translates of
`φ`); then `w = e^{H(0) t} u` solves (4.23) with initial value `u₀`
(`Internal.Ch04ExpSep.timeWeight_solution`), and exponential separation
(`Internal.Ch04ExpSep.exp_separation`, `t₀ = 0`) gives `|u| ≤ C₂ e^{−(H(0) + γ) t} M`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 4.2.3, p. 85; Theorem 4.2.2(3), p. 82.
-/

public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_rem_4_2_3_ii` (Lam–Lou, Remark 4.2.3(ii)). -/
theorem lamlou_rem_4_2_3_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (hβ : 0 < β ∧ β < 1) (hA : IsCoeffX β Ω a b c p0)
    (hat : ∀ x ∈ closure Ω, ∀ t : ℝ, a (x, t) = a (x, 0) ∧ b (x, t) = b (x, 0) ∧
      c (x, t) = c (x, 0)) (hp0t : ∀ x ∈ frontier Ω, ∀ t : ℝ, p0 (x, t) = p0 (x, 0))
    {φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {H : ℝ → ℝ}
    (hφ : IsParabolicHolderTwoPlus β Ω Set.univ φ) (hψ : IsParabolicHolderTwoPlus β Ω Set.univ ψ)
    (hH : (∃ M : ℝ, ∀ t, |H t| ≤ M) ∧ ∃ L : ℝ, ∀ t s, |H t - H s| ≤ L * |t - s| ^ (β / 2))
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) :
    ∃ C2 γ : ℝ, 0 < C2 ∧ 0 < γ ∧
      ∀ (u₀ : EuclideanSpace ℝ (Fin N) → ℝ), ContinuousOn u₀ (closure Ω) →
        (∫ x in Ω, ψ (x, 0) * u₀ x) = 0 →
      ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        IsDivClassicalSolutionFrom Ω a b c p0 (fun _ => 0) 0 u₀ u →
      ∀ M : ℝ, (∀ y ∈ closure Ω, |u₀ y| ≤ M) →
        ∀ t : ℝ, 0 < t → ∀ x ∈ closure Ω, |u (x, t)| ≤ C2 * Real.exp (-(H 0 + γ) * t) * M :=
  by
  obtain ⟨C1, hC1, hbd⟩ := lamlou_thm_4_2_2_harnack hΩ hβ hA hφ hψ hH h418 h419
  have hHc : ∀ t, H t = H 0 :=
    Internal.Ch04ExpSep.H_eq_H_zero hΩ hβ hA hat hp0t h418 h419 hH.1 hC1 hbd
  obtain ⟨C2, γ, hC2, hγ, hES⟩ :=
    Internal.Ch04ExpSep.exp_separation hΩ hβ hA h418 h419 hH.1 hC1 hbd
  refine ⟨C2, γ, hC2, hγ, fun u₀ hu₀ h0 u hu M hM t ht x hx => ?_⟩
  set g : ℝ → ℝ := fun τ => Real.exp (H 0 * τ) with hg
  have hgC : ContDiff ℝ 1 g := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hg0 : g 0 = 1 := by simp [hg]
  have hgd : ∀ τ, deriv g τ = (H τ - (fun _ => (0 : ℝ)) τ) * g τ := fun τ => by
    have hd : HasDerivAt g (g τ * H 0) τ := by
      have := ((hasDerivAt_id τ).const_mul (H 0)).exp
      simpa [hg] using this
    rw [hd.deriv, hHc τ, sub_zero]
    ring
  have hw := Internal.Ch04ExpSep.timeWeight_solution (H' := H) hΩ hgC hg0 hgd hu hu₀
  have h := hES 0 t ht u₀ hu₀ h0 _ hw M hM x hx
  simp only at h
  have e1 : |u (x, t)| = Real.exp (-(H 0 * t)) * |g t * u (x, t)| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
  have e2 : C2 * Real.exp (-(H 0 + γ) * t) * M =
      Real.exp (-(H 0 * t)) * (C2 * Real.exp (-γ * (t - 0)) * M) := by
    rw [sub_zero, show -(H 0 + γ) * t = -(H 0 * t) + -γ * t by ring, Real.exp_add]
    ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

end ReactionDiffusionLib.Proof

end
