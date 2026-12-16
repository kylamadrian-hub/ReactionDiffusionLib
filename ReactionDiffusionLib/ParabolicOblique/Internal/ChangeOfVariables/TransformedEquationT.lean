/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.ChainRuleT
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.OperatorTransform

/-!
# The transformed equation for `w = u ∘ Ψ`, time-dependent `Ψ`

Time-dependent change of variables. With the Sobolev derivatives of `w = u ∘ Ψ` from
`IsW12pSobolev.comp_timeMap`, at every point `z`

`w_t + a^{ij} D_{ij}w + b^i D_i w + c w = [u_t + ã^{kl} D_{kl}u + (b̃^k + ∂_tΦ^k) D_k u + c u](Ψ z)`

with `ã^{kl} = Σ_{ij} a^{ij} D_iΦ^k D_jΦ^l`, `b̃^k = Σ_i b^i D_iΦ^k + Σ_{ij} a^{ij} D_jD_iΦ^k`
(`chain_equation_eqT`): the drift `∂_tΦ` of the time-dependent map is added to the first-order
coefficient, as in the boundary-straightening argument:
`b̃^k = ∂_tΦ^k + b^iD_iΦ^k + a^{ij}D_{ij}Φ^k`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

variable {d : ℕ}

/-- `b̃^k + ∂_tΦ^k`: the first-order coefficient of the transformed equation. -/
def transBT (a : Fin d → Fin d → ℂ) (b : Fin d → ℂ) (P : Fin d → Fin d → ℝ)
    (Q : Fin d → Fin d → Fin d → ℝ) (V : Fin d → ℝ) (k : Fin d) : ℂ :=
  V k + transB a b P Q k

/-- **The transformed equation, time-dependent `Ψ`** (pointwise). -/
theorem chain_equation_eqT (a : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℂ) (c : ℝ × (Fin d → ℝ) → ℂ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (z : ℝ × (Fin d → ℝ)) :
    chainDTT ut ux Φ Φt z + ((∑ i, ∑ j, a i j z * chainDXXT ux uxx Φ DΦ i j z) +
      ∑ i, b i z * chainDXT ux Φ DΦ i z) + c z * u (timeMap Φ z) =
    ut (timeMap Φ z) + ((∑ k, ∑ l, transA (fun i j => a i j z)
        (fun i k => dPhiT DΦ i k z) k l * uxx k l (timeMap Φ z)) +
      ∑ k, transBT (fun i j => a i j z) (fun i => b i z) (fun i k => dPhiT DΦ i k z)
        (fun i j k => d2PhiT DΦ i j k z) (Φt z.1 z.2) k * ux k (timeMap Φ z)) +
      c z * u (timeMap Φ z) := by
  have h := trans_operator_eq (fun i j => a i j z) (fun i => b i z)
    (fun i k => dPhiT DΦ i k z) (fun i j k => d2PhiT DΦ i j k z)
    (fun k => ux k (timeMap Φ z)) (fun k l => uxx k l (timeMap Φ z))
  have h' : (∑ i, ∑ j, a i j z * chainDXXT ux uxx Φ DΦ i j z) +
      ∑ i, b i z * chainDXT ux Φ DΦ i z = (∑ k, ∑ l, transA (fun i j => a i j z)
        (fun i k => dPhiT DΦ i k z) k l * uxx k l (timeMap Φ z)) +
      ∑ k, transB (fun i j => a i j z) (fun i => b i z) (fun i k => dPhiT DΦ i k z)
        (fun i j k => d2PhiT DΦ i j k z) k * ux k (timeMap Φ z) := h
  have hs : ∑ k, transBT (fun i j => a i j z) (fun i => b i z) (fun i k => dPhiT DΦ i k z)
        (fun i j k => d2PhiT DΦ i j k z) (Φt z.1 z.2) k * ux k (timeMap Φ z) =
      ∑ k, ux k (timeMap Φ z) * (Φt z.1 z.2 k : ℂ) +
        ∑ k, transB (fun i j => a i j z) (fun i => b i z) (fun i k => dPhiT DΦ i k z)
          (fun i j k => d2PhiT DΦ i j k z) k * ux k (timeMap Φ z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [transBT]
    ring
  rw [h', hs, chainDTT]
  ring

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
