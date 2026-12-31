/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv

/-!
# The shifted operator `L + k` and linear combinations of strong solutions

Lam–Lou, proof of Theorem 1.3.6 (p. 16): "by adding a constant to `c` if necessary, we may
assume `c ≤ −1`". With `L u = −(aⁱʲDᵢⱼu + bⁱDᵢu + cu)`, the operator `L + k` is the operator of
the same form with `c` replaced by `c − k`, and the setting of Chapter 1 is preserved.
* `setting_sub_const`: `(a, b, c − k, p, p₀)` is again an `IsObliqueEllipticSetting`;
* `isObliqueStrongSolution_sub_const_iff`: `L u = f` iff `(L + k) u = f + k u`;
* `IsObliqueStrongSolution.add`, `.const_mul`: strong solutions form a linear space.

## Main statements

* `setting_sub_const`, `isObliqueStrongSolution_sub_const_iff`
* `IsObliqueStrongSolution.add`, `IsObliqueStrongSolution.const_mul`
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

open ReactionDiffusionLib.GilbargTrudinger

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- The setting of Chapter 1 is preserved by `c ↦ c − k`. -/
theorem setting_sub_const (h : IsObliqueEllipticSetting Ω a b c p p0) (k : ℝ) :
    IsObliqueEllipticSetting Ω a b (fun x => c x - k) p p0 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.sub continuousOn_const, h.2.2.2.2⟩

theorem strongOp_sub_const (k : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (Du : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    strongOp a b (fun x => c x - k) u Du D2u x = strongOp a b c u Du D2u x - k * u x := by
  simp only [strongOp]; ring

/-- `L u = f` iff `(L + k) u = f + k u` (strong solutions, oblique boundary condition). -/
theorem isObliqueStrongSolution_sub_const_iff (k : ℝ) {u f : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsObliqueStrongSolution Ω a b c p p0 u f ↔
      IsObliqueStrongSolution Ω a b (fun x => c x - k) p p0 u (fun x => f x + k * u x) := by
  constructor
  · rintro ⟨hc, Du, D2u, hW, hD, he, hB⟩
    refine ⟨hc, Du, D2u, hW, hD, he.mono fun x hx => ?_, hB⟩
    rw [strongOp_sub_const]
    change _ = f x + k * u x
    linarith
  · rintro ⟨hc, Du, D2u, hW, hD, he, hB⟩
    refine ⟨hc, Du, D2u, hW, hD, he.mono fun x hx => ?_, hB⟩
    rw [strongOp_sub_const] at hx; linarith

/-- The sum of two strong solutions solves the problem with the sum of the right-hand sides. -/
theorem IsObliqueStrongSolution.add {w₁ w₂ f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h₁ : IsObliqueStrongSolution Ω a b c p p0 w₁ f₁)
    (h₂ : IsObliqueStrongSolution Ω a b c p p0 w₂ f₂) :
    IsObliqueStrongSolution Ω a b c p p0 (fun x => w₁ x + w₂ x) (fun x => f₁ x + f₂ x) := by
  obtain ⟨hc₁, D₁, E₁, hW₁, hD₁, he₁, hB₁⟩ := h₁
  obtain ⟨hc₂, D₂, E₂, hW₂, hD₂, he₂, hB₂⟩ := h₂
  refine ⟨hc₁.add hc₂, fun i x => D₁ i x + D₂ i x, fun i j x => E₁ i j x + E₂ i j x,
    fun q hq hq' => StrongMax.HasW2pWeakDerivs.add (hW₁ q hq hq') (hW₂ q hq hq'),
    fun i => (hD₁ i).add (hD₂ i), ?_, fun x hx => ?_⟩
  · filter_upwards [he₁, he₂] with x h1 h2
    rw [← h1, ← h2]; simp only [strongOp]
    simp only [mul_add, Finset.sum_add_distrib]; ring
  · have h1 := hB₁ x hx
    have h2 := hB₂ x hx
    simp only [mul_add, Finset.sum_add_distrib]; linarith

/-- A multiple of a strong solution solves the problem with the multiple of the right-hand
side. -/
theorem IsObliqueStrongSolution.const_mul {w f : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : IsObliqueStrongSolution Ω a b c p p0 w f) (t : ℝ) :
    IsObliqueStrongSolution Ω a b c p p0 (fun x => t * w x) (fun x => t * f x) := by
  obtain ⟨hc, D, E, hW, hD, he, hB⟩ := h
  refine ⟨continuousOn_const.mul hc, fun i x => t * D i x, fun i j x => t * E i j x,
    fun q hq hq' => StrongMax.HasW2pWeakDerivs.const_mul (hW q hq hq') t,
    fun i => continuousOn_const.mul (hD i), ?_, fun x hx => ?_⟩
  · filter_upwards [he] with x h1
    have : strongOp a b c (fun x => t * w x) (fun i x => t * D i x) (fun i j x => t * E i j x) x =
        t * strongOp a b c w D E x := by
      simp only [strongOp, mul_add, Finset.mul_sum, mul_left_comm t]
    change _ = t * f x
    rw [this, ← h1]; ring
  · have h1 := hB x hx
    have : ∑ i, p x i * (t * D i x) + p0 x * (t * w x) =
        t * (∑ i, p x i * D i x + p0 x * w x) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring
    rw [this, h1, mul_zero]

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
