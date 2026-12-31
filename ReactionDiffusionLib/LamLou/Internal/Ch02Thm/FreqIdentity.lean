/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.FreqMono

/-!
# The derivative identity (2.32) for the frequency eigenvalue (internal)

Lam–Lou, proof of Theorem 2.2.13 (p. 49), identity (2.32):
`λ'(τ₀) ∫∫ φ ψ = (2 τ₀)⁻¹ ∫∫ φ ψ |∇ log(ψ/φ)|²` for the rescaled principal eigenfunction `φ` and
adjoint eigenfunction `ψ` at `τ₀` (period `1`, diffusion `τ₀⁻¹`, potential `τ₀⁻¹ c`), stated
with the eigenfunctions, their regularity and their equations (`exists_hasDerivAt_lam_freq_eq`).
The computation is the one of `Ch02Adj2.hasDerivAt_lam_freq_nonneg`, which records only the sign.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm.exists_hasDerivAt_lam_freq_eq`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- **Identity (2.32)** with the eigenfunctions: `λ'(τ₀) ∫∫ φ ψ = (2 τ₀)⁻¹ ∫∫ φ ψ |∇w|²`,
`w = log ψ − log φ`. -/
theorem exists_hasDerivAt_lam_freq_eq (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {lam : ℝ → ℝ}
    (hlam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam τ))
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ (φ ψ : E × ℝ → ℝ) (Dφ Dψ : E × ℝ → E →L[ℝ] ℝ) (φxx ψxx : Fin N → Fin N → E × ℝ → ℝ)
      (φt ψt : E × ℝ → ℝ) (D : ℝ), PerData Ω (cyl Ω hΩ.isOpen) φ Dφ φxx φt ∧
      PerData Ω (cyl Ω hΩ.isOpen) ψ Dψ ψxx ψt ∧
      (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X) ∧
      (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) ∧
      (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        φt X - ∑ i, τ₀⁻¹ * φxx i i X - τ₀⁻¹ * c X * φ X = τ₀⁻¹ * lam τ₀ * φ X) ∧
      (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        -ψt X - ∑ i, τ₀⁻¹ * ψxx i i X - τ₀⁻¹ * c X * ψ X = τ₀⁻¹ * lam τ₀ * ψ X) ∧
      HasDerivAt lam D τ₀ ∧
      D * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * ψ X) = (2 * τ₀)⁻¹ * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        φ X * ψ X * ∑ i, (Dwlogq φ ψ Dφ Dψ X (EuclideanSpace.single i 1)) ^ 2 := by
  obtain ⟨φ, ψ, Dφ, Dψ, φxx, ψxx, φt, ψt, hφD, hψD, hφpos, hψpos, hφeq, hψeq, hder⟩ :=
    exists_hasDerivAt_lam_freq hN hΩ hc hcper hlam hτ₀
  refine ⟨φ, ψ, Dφ, Dψ, φxx, ψxx, φt, ψt, _, hφD, hψD, hφpos, hψpos, hφeq, hψeq, hder, ?_⟩
  have hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    hc.mono (prod_mono subset_rfl (subset_univ _))
  set I := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * ψ X with hI
  set K := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * (c X * ψ X) with hK
  set G := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
    ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) with hG
  set S := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
    φ X * ψ X * ∑ i, (Dwlogq φ ψ Dφ Dψ X (EuclideanSpace.single i 1)) ^ 2 with hSdef
  have hIpos : 0 < I := integral_pos_of_pos hΩ (hφD.cont.mul hψD.cont) fun X hX =>
    mul_pos (hφpos X hX) (hψpos X hX)
  have hSeq := integral_sq_eq_time hΩ hφD hψD hφpos hψpos (c := fun X => τ₀⁻¹ * c X)
    hφeq hψeq
  -- `∫∫ ψ φ_t` from the equation of `φ`
  have hlapG : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψ X * ∑ i, φxx i i X = -G := by
    rw [hφD.integral_mul_lap_eq hΩ hψD.cont hψD.contD hψD.hasFDeriv, hG]
    congr 2
    funext X
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have I1 := hφD.integrableOn_mul_lap hψD.cont
  have I2 : IntegrableOn (fun X => φ X * (c X * ψ X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hφD.bdd (hφD.cont.mul (hcc.mul hψD.cont))
  have I3 : IntegrableOn (fun X => φ X * ψ X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hφD.bdd (hφD.cont.mul hψD.cont)
  have J1 : IntegrableOn (fun X => τ₀⁻¹ * (ψ X * ∑ i, φxx i i X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    I1.const_mul _
  have J2 : IntegrableOn (fun X => τ₀⁻¹ * (φ X * (c X * ψ X))) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    I2.const_mul _
  have J3 : IntegrableOn (fun X => τ₀⁻¹ * lam τ₀ * (φ X * ψ X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    I3.const_mul _
  have hae : (fun X => ψ X * φt X) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 1)] fun X =>
      τ₀⁻¹ * (ψ X * ∑ i, φxx i i X) + τ₀⁻¹ * (φ X * (c X * ψ X)) +
        τ₀⁻¹ * lam τ₀ * (φ X * ψ X) := by
    filter_upwards [hφeq] with X h
    rw [← Finset.mul_sum] at h
    linear_combination ψ X * h
  have hψφ : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψ X * φt X =
      τ₀⁻¹ * (-G) + τ₀⁻¹ * K + τ₀⁻¹ * lam τ₀ * I := by
    have J12 : IntegrableOn (fun X => τ₀⁻¹ * (ψ X * ∑ i, φxx i i X) +
        τ₀⁻¹ * (φ X * (c X * ψ X))) (Ω ×ˢ Ioo (0 : ℝ) 1) := J1.add J2
    rw [integral_congr_ae hae, integral_add J12 J3, integral_add J1 J2,
      integral_const_mul, integral_const_mul, integral_const_mul, hlapG]
  have hVI : (τ₀⁻¹ * lam τ₀ + τ₀ * ((K - G) / (τ₀ ^ 2 * I))) * I =
      τ₀⁻¹ * lam τ₀ * I + τ₀⁻¹ * (K - G) := by
    field_simp
  have h2 : τ₀⁻¹ * S = 2 * (τ₀⁻¹ * (-G) + τ₀⁻¹ * K + τ₀⁻¹ * lam τ₀ * I) := by
    rw [← hψφ]; exact hSeq
  rw [hVI]
  rw [mul_inv]
  linear_combination (-(1 : ℝ) / 2) * h2

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm

end
