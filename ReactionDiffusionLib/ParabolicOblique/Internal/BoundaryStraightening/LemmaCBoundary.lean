/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ExtMul
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LipschitzApprox

/-!
# Lemma C: the boundary identity and sums in `W̊^{0,1}_p`

Boundary-straightening argument, Lemma C. For `f = η · (x_k E_ψ m)(t, |x_k|, x′)` (`extMul`):
* `extMul_boundary`, `dX_extMul_boundary`: on `{x_k = 0}`, `f = 0` and
  `D_k f = η · m(t, x′)`; so `D_k(f u) − η m u = (D_k f − η m) u + f D_k u` is a sum of
  boundary-vanishing Lipschitz factors times `u`, `D_k u`, to which Lemma W
  (`isW01pZero_lipschitz_mul`) applies;
* `IsW01pZero.add`: `W̊^{0,1}_p(Q)` is closed under addition.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {n : ℕ} {θ K L H : ℝ} {m ψ : ℝ × (Fin n → ℝ) → ℝ}

theorem extMul_boundary (η : ℝ × (Fin (n + 1) → ℝ) → ℝ) (k : Fin (n + 1)) (t : ℝ)
    {x : Fin (n + 1) → ℝ} (hx : x k = 0) : extMul ψ m η k (t, x) = 0 := by
  simp [extMul, extProd, splitMap_apply, hx]

/-- On `{x_k = 0}`: `D_k f = η · m(t, x′)`. -/
theorem dX_extMul_boundary (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : Differentiable ℝ η) (k : Fin (n + 1)) (t : ℝ)
    {x : Fin (n + 1) → ℝ} (hx : x k = 0) :
    dX (extMul ψ m η k) k (t, x) = η (t, x) * m (t, fun j => x (k.succAbove j)) := by
  rw [dX_extMul hm hθ hψ hψc hψ1 hη k k (t, x)]
  have h0 : scaleMollify (scaleKernel ψ) m t 0 (fun j => x (k.succAbove j)) = 0 := by
    rw [scaleMollify_zero_scale, integral_scaleKernel hψ hψc, mul_zero]
  have h2 : (fun _ : Fin n => (0 : ℝ)) = 0 := rfl
  simp [extMulCoef, extProd, extProdCr, splitMap_apply, hx, h0, h2, scaleMollify_zero_scale,
    hψ1]

theorem IsW01pZero.add {d : ℕ} {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {h₁ h₂ : ℝ × (Fin d → ℝ) → ℂ} (h₁0 : IsW01pZero p Q h₁)
    (h₂0 : IsW01pZero p Q h₂) : IsW01pZero p Q (h₁ + h₂) := by
  obtain ⟨m₁, hx₁, φ₁, hx₁L, hφ₁, c₁, d₁⟩ := h₁0
  obtain ⟨m₂, hx₂, φ₂, hx₂L, hφ₂, c₂, d₂⟩ := h₂0
  refine ⟨m₁.add m₂, fun i => hx₁ i + hx₂ i, fun n => φ₁ n + φ₂ n,
    fun i => (hx₁L i).add (hx₂L i), fun n => ⟨(hφ₁ n).1.add (hφ₂ n).1,
      (hφ₁ n).2.1.add (hφ₂ n).2.1,
      (tsupport_add _ _).trans (union_subset (hφ₁ n).2.2 (hφ₂ n).2.2)⟩,
    tendsto_eLpNorm_add_sub_add c₁ c₂, fun i => ?_⟩
  have hd : ∀ n z, fderiv ℝ (φ₁ n + φ₂ n) z (0, Pi.single i 1) =
      fderiv ℝ (φ₁ n) z (0, Pi.single i 1) + fderiv ℝ (φ₂ n) z (0, Pi.single i 1) := by
    intro n z
    rw [fderiv_add ((hφ₁ n).1.differentiable (by simp) z)
      ((hφ₂ n).1.differentiable (by simp) z)]
    rfl
  have := tendsto_eLpNorm_add_sub_add (d₁ i) (d₂ i)
  refine this.congr fun n => ?_
  congr 1
  funext z
  simp only [Pi.sub_apply, Pi.add_apply, hd]

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
