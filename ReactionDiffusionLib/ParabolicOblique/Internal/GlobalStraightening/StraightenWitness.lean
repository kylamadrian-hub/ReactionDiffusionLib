/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.StraightenTransport
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Non-vacuity of the uniform straightening and its change of variables

The hypotheses of `exists_isC11Family_straightenGlob` and `exists_straightenGlob_transport` are
satisfiable: a normalised smooth bump on `ℝ × ℝⁿ` is a `C²` probability kernel
(`exists_probKernel`), and the constant boundary coefficients `V¹ = v` with `1 + v > 0`,
`V′ = 0` belong to `M_θ(|v|, 0, 0)` (`isBoundaryCoeff_const`). With `v ≠ 0` the boundary
Jacobian `I + v e₁ᵀ` is not the identity: for `v = 1` the frozen matrix `A₀` is not the
identity (`straightenA_one_ne_id`), and the uniform family exists and transports
`W^{1,2}_p(halfCyl 0)` (`straightenGlob_witness`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, §8.3 (domains of class `C^k`; flattening of the
  boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory ChangeOfVariables ReactionDiffusionLib.Krylov
open scoped NNReal ENNReal

variable {n : ℕ}

/-- A `C²` probability kernel with compact support on `ℝ × ℝⁿ`. -/
theorem exists_probKernel :
    ∃ ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧
      (∀ q, 0 ≤ ψ q) ∧ ∫ q, ψ q = 1 := by
  let f : ContDiffBump (0 : ℝ × EuclideanSpace ℝ (Fin n)) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed,
    f.nonneg_normed, f.integral_normed⟩

/-- Constant coefficients lie in `M_θ(|v|, 0, 0)`. -/
theorem isBoundaryCoeff_const {E : Type*} [NormedAddCommGroup E] (θ v : ℝ) :
    IsBoundaryCoeff θ |v| 0 0 (fun _ : ℝ × E => v) where
  abs_le _ := le_rfl
  lip _ _ _ := by simp
  hol _ _ _ := by simp

/-- For `V¹ ≡ 1`, `V′ ≡ 0` the frozen matrix `A₀ = e⁻¹(I + e₁e₁ᵀ)e` is not the identity. -/
theorem straightenA_one_ne_id {ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) (t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) :
    straightenA ψ (fun _ => 1) (fun _ _ => 0) t₀ y₀ ≠ ContinuousLinearMap.id ℝ _ := by
  have hV := isBoundaryCoeff_const (E := EuclideanSpace ℝ (Fin n)) 1 1
  have hV' : ∀ _ : Fin n, IsBoundaryCoeff 1 |(1 : ℝ)| 0 0
      (fun _ : ℝ × EuclideanSpace ℝ (Fin n) => (0 : ℝ)) := fun _ => by
    have h := isBoundaryCoeff_const (E := EuclideanSpace ℝ (Fin n)) 1 0
    exact ⟨fun _ => by simp, h.lip, h.hol⟩
  intro h
  have h1 := congrArg (fun T : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) =>
    T (Pi.single 0 1) 0) h
  simp only [straightenA_eq hV hV' one_pos hψ hψc hψ1, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.id_apply] at h1
  rw [eLi_apply_zero, boundaryJac_apply] at h1
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
    finToProd_fst] at h1
  norm_num at h1

/-- **Witness.** For `V¹ ≡ 1`, `V′ ≡ 0` (boundary Jacobian `I + e₁e₁ᵀ`, i.e. `β = e₁/2`) and a
normalised bump kernel, the uniform family exists and transports `W^{1,2}_p(halfCyl 0)`. -/
theorem straightenGlob_witness :
    ∃ ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧ ∃ (K' L' : ℝ≥0) (M' H' : ℝ),
        ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)),
          IsC11Family (straightenGlob ψ (fun _ => 1) (fun _ _ => 0) r τ t₀ y₀)
            (straightenGlobD ψ (fun _ => 1) (fun _ _ => 0) r τ t₀ y₀)
            (straightenGlobT ψ (fun _ => 1) (fun _ _ => 0) r τ t₀ y₀) K' L' M' H' ∧
          (∀ t x, 0 < straightenGlob ψ (fun _ => 1) (fun _ _ => 0) r τ t₀ y₀ t x 0 ↔
            0 < x 0) ∧
          ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ}
            {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
            {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
            IsW12pSobolev p (halfCyl 0) u ut ux uxx →
            IsW12pSobolev p (halfCyl 0)
              (fun z => u (timeMap (straightenGlob ψ (fun _ => 1) (fun _ _ => 0) r τ t₀ y₀) z))
              (chainDTT ut ux (straightenGlob ψ (fun _ => 1) (fun _ _ => 0) r τ t₀ y₀)
                (straightenGlobT ψ (fun _ => 1) (fun _ _ => 0) r τ t₀ y₀))
              (chainDXT ux (straightenGlob ψ (fun _ => 1) (fun _ _ => 0) r τ t₀ y₀)
                (straightenGlobD ψ (fun _ => 1) (fun _ _ => 0) r τ t₀ y₀))
              (chainDXXT ux uxx (straightenGlob ψ (fun _ => 1) (fun _ _ => 0) r τ t₀ y₀)
                (straightenGlobD ψ (fun _ => 1) (fun _ _ => 0) r τ t₀ y₀)) := by
  obtain ⟨ψ, hψ, hψc, hψ0, hψ1⟩ := exists_probKernel (n := n)
  have hV := isBoundaryCoeff_const (E := EuclideanSpace ℝ (Fin n)) 1 1
  have hV' : ∀ _ : Fin n, IsBoundaryCoeff 1 |(1 : ℝ)| 0 0
      (fun _ : ℝ × EuclideanSpace ℝ (Fin n) => (0 : ℝ)) := fun _ => by
    have h := isBoundaryCoeff_const (E := EuclideanSpace ℝ (Fin n)) 1 0
    exact ⟨fun _ => by simp, h.lip, h.hol⟩
  obtain ⟨r, τ, hr0, hr3, hτ0, K', L', M', H', h⟩ :=
    exists_straightenGlob_transport (V' := fun _ _ => 0) hV hV' (by norm_num) le_rfl le_rfl
      hψ hψc hψ0 hψ1 (c := 1) one_pos (fun _ => by norm_num)
  exact ⟨ψ, r, τ, hr0, hr3, hτ0, K', L', M', H', h⟩

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
