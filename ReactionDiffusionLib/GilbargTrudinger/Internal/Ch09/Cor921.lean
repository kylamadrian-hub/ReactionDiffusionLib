/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.Thm920

/-!
# Gilbarg–Trudinger Corollary 9.21 (the estimate (9.50))

"By replacement of `u` with `−u`" in Theorem 9.20
(`ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_20_core`); for `Lu = f` both one-sided bounds
hold and `|u| = max(u, −u)`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_21_core`: the statement of
  `ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_21`.
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open MeasureTheory Metric
open scoped ENNReal

variable {n : ℕ}

/-- `−u ∈ W^{2,p}(Ω)` with weak derivatives `−Du`, `−D2u`. -/
theorem HasW2pWeakDerivs.neg {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (h : HasW2pWeakDerivs Ω p u Du D2u) :
    HasW2pWeakDerivs Ω p (fun x ↦ -u x) (fun i x ↦ -Du i x) (fun i j x ↦ -D2u i j x) := by
  obtain ⟨hp, hu, hDu, hD2u, h1, h2⟩ := h
  refine ⟨hp, hu.neg, fun i ↦ (hDu i).neg, fun i j ↦ (hD2u i j).neg,
    fun φ hφ hc hs i ↦ ?_, fun φ hφ hc hs i j ↦ ?_⟩
  · simp only [mul_neg, neg_mul, integral_neg, h1 φ hφ hc hs i]
  · simp only [mul_neg, neg_mul, integral_neg, h2 φ hφ hc hs i j]

/-- `L(−u) = −Lu`. -/
theorem strongOp_neg {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    strongOp a b c (fun x ↦ -u x) (fun i x ↦ -Du i x) (fun i j x ↦ -D2u i j x) x =
      -strongOp a b c u Du D2u x := by
  simp only [strongOp, mul_neg, Finset.sum_neg_distrib]
  ring

/-- **Gilbarg–Trudinger Corollary 9.21** (p. 246), the statement of
`ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_21`. -/
theorem gt_cor_9_21_core {n : ℕ} (hn : 0 < n) (γ K p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x ≤ f x) →
        MemLp f n (volume.restrict Ω) →
        ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K →
        ∀ᵐ x ∂(volume.restrict (ball y R)),
          ENNReal.ofReal (-u x) ≤ ENNReal.ofReal C *
            (((volume (ball y (2 * R)))⁻¹ *
                ∫⁻ z in ball y (2 * R), ENNReal.ofReal (-u z) ^ p) ^ p⁻¹ +
              ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R))))) ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x = f x) →
        MemLp f n (volume.restrict Ω) →
        ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K →
        ∀ᵐ x ∂(volume.restrict (ball y R)),
          ENNReal.ofReal |u x| ≤ ENNReal.ofReal C *
            (((volume (ball y (2 * R)))⁻¹ *
                ∫⁻ z in ball y (2 * R), ENNReal.ofReal |u z| ^ p) ^ p⁻¹ +
              ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) := by
  obtain ⟨C, hC, H⟩ := gt_thm_9_20_core hn γ K p hp
  -- The bound for `−u` when `Lu ≤ f`.
  have hneg : ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
      {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
      {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
      {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
      {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
      {y : EuclideanSpace ℝ (Fin n)},
      IsOpen Ω → Condition947 Ω a b c lam γ ν →
      HasW2pWeakDerivs Ω n u Du D2u →
      (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x ≤ f x) →
      MemLp f n (volume.restrict Ω) →
      ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K →
      ∀ᵐ x ∂(volume.restrict (ball y R)),
        ENNReal.ofReal (-u x) ≤ ENNReal.ofReal C *
          (((volume (ball y (2 * R)))⁻¹ *
              ∫⁻ z in ball y (2 * R), ENNReal.ofReal (-u z) ^ p) ^ p⁻¹ +
            ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) := by
    intro Ω a b c u f Du D2u lam ν R y hΩ hcond hu hLu hf hB hK
    have h := H (f := fun x ↦ -f x) hΩ hcond hu.neg
      (hLu.mono fun x hx ↦ by rw [strongOp_neg]; linarith) hf.neg hB hK
    have e : eLpNorm (fun x ↦ -f x) n (volume.restrict (ball y (2 * R))) =
        eLpNorm f n (volume.restrict (ball y (2 * R))) := eLpNorm_neg f _ _
    rwa [e] at h
  refine ⟨C, hC, fun hΩ hcond hu hLu hf hB hK ↦ hneg hΩ hcond hu hLu hf hB hK, ?_⟩
  intro Ω a b c u f Du D2u lam ν R y hΩ hcond hu hLu hf hB hK
  have h1 := H hΩ hcond hu (hLu.mono fun x hx ↦ hx.ge) hf hB hK
  have h2 := hneg hΩ hcond hu (hLu.mono fun x hx ↦ hx.le) hf hB hK
  filter_upwards [h1, h2] with x hx1 hx2
  rw [abs_eq_max_neg, ENNReal.ofReal_max]
  refine max_le (hx1.trans ?_) (hx2.trans ?_)
  · gcongr with z
    exact le_abs_self _
  · gcongr with z
    exact neg_le_abs _

end ReactionDiffusionLib.GilbargTrudinger

end
