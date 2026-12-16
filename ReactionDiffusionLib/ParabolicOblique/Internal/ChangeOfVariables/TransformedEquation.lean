/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.ChainRule
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.OperatorTransform

/-!
# The transformed equation for `w = u ∘ Ψ`

With the Sobolev derivatives of `w = u ∘ Ψ` given by `IsW12pSobolev.comp_spaceMap`
(`chainDT`, `chainDX`, `chainDXX`), at every point `z`

`w_t + a^{ij} D_{ij}w + b^i D_i w + c w = [u_t + ã^{kl} D_{kl}u + b̃^k D_k u + c u](Ψ z)`

with `ã^{kl} = Σ_{ij} a^{ij} D_iΦ^k D_jΦ^l`, `b̃^k = Σ_i b^i D_iΦ^k + Σ_{ij} a^{ij} D_jD_iΦ^k`,
all coefficients taken at `z` (`chain_equation_eq`). Only this pointwise identity is proved
here; transferring an a.e. equation for `u` to one for `w` (or back, which needs the inverse
map) is left to the consumer.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

variable {d : ℕ}

/-- The second- and first-order part of the operator under `Ψ`. -/
theorem chain_operator_eq (a : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (z : ℝ × (Fin d → ℝ)) :
    (∑ i, ∑ j, a i j z * chainDXX ux uxx Φ DΦ i j z) + ∑ i, b i z * chainDX ux Φ DΦ i z =
      (∑ k, ∑ l, transA (fun i j => a i j z) (fun i k => dPhi DΦ i k z.2) k l *
        uxx k l (spaceMap Φ z)) +
      ∑ k, transB (fun i j => a i j z) (fun i => b i z) (fun i k => dPhi DΦ i k z.2)
        (fun i j k => d2Phi DΦ i j k z.2) k * ux k (spaceMap Φ z) :=
  trans_operator_eq _ _ _ _ _ _

/-- **The transformed equation** (pointwise). -/
theorem chain_equation_eq (a : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℂ) (c : ℝ × (Fin d → ℝ) → ℂ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (Φ : (Fin d → ℝ) → Fin d → ℝ) (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (z : ℝ × (Fin d → ℝ)) :
    chainDT ut Φ z + ((∑ i, ∑ j, a i j z * chainDXX ux uxx Φ DΦ i j z) +
      ∑ i, b i z * chainDX ux Φ DΦ i z) + c z * u (spaceMap Φ z) =
    ut (spaceMap Φ z) + ((∑ k, ∑ l, transA (fun i j => a i j z) (fun i k => dPhi DΦ i k z.2) k l *
        uxx k l (spaceMap Φ z)) +
      ∑ k, transB (fun i j => a i j z) (fun i => b i z) (fun i k => dPhi DΦ i k z.2)
        (fun i j k => d2Phi DΦ i j k z.2) k * ux k (spaceMap Φ z)) +
      c z * u (spaceMap Φ z) := by
  rw [chain_operator_eq]
  rfl

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
