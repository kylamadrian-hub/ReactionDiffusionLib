/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pUnique
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Symmetry of the Sobolev Hessian

For `u ∈ W^{1,2}_p(Ω)` (Krylov, Definition 2.2.1), `Ω` open, `p ≥ 1`, the Sobolev derivatives
satisfy `D_j D_i u = D_i D_j u` almost everywhere in `Ω` (`IsW12pSobolev.uxx_symm`): both are
weak derivatives, `∫ (D_j D_i u) φ = ∫ u D_i D_j φ` for test functions `φ`, and the second
derivative of a smooth `φ` is symmetric. This is needed to recover all second derivatives from
`D(D_ℓ u)` and the tangential ones (the algebraic step of the oblique half-space estimate).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal ContDiff

variable {d : ℕ}

theorem fderiv_fderiv_apply_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (z e e' : E) :
    fderiv ℝ (fun w => fderiv ℝ φ w e) z e' = fderiv ℝ (fun w => fderiv ℝ φ w e') z e := by
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h1 : ∀ v w : E, fderiv ℝ (fun y => fderiv ℝ φ y v) z w = fderiv ℝ (fderiv ℝ φ) z w v :=
    fun v w => by
      rw [fderiv_clm_apply (hd z) (differentiableAt_const v)]
      simp
  rw [h1, h1]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) e' e

/-- `∫_Ω (D_j D_i u) φ = ∫_Ω u D_i D_j φ` for smooth `φ` with compact support in `Ω`. -/
theorem IsW12pSobolev.integral_uxx_mul_eq {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : IsOpen Ω) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) (i j : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    ∫ z in Ω, uxx i j z * φ z =
      ∫ z in Ω, u z * (fderiv ℝ (fun w => fderiv ℝ φ w ((0 : ℝ), (Pi.single j 1 : Fin d → ℝ)))
        z ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) : ℂ) := by
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  set ψ : ℝ × (Fin d → ℝ) → ℝ := fun w => fderiv ℝ φ w ((0 : ℝ), (Pi.single j 1 : Fin d → ℝ))
    with hψ
  have hψc : ContDiff ℝ 1 ψ :=
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).of_le
      (by exact_mod_cast le_top)
  have hψs : HasCompactSupport ψ := hφs.fderiv_apply (𝕜 := ℝ) _
  have hψΩ : tsupport ψ ⊆ Ω := (tsupport_fderiv_apply_subset (𝕜 := ℝ) _).trans hφΩ
  rw [hu.integral_uxx_mul hp hΩ i j h1 hφs hφΩ, hu.integral_ux_mul hp hΩ i hψc hψs hψΩ,
    neg_neg]

/-- **Symmetry of the Sobolev Hessian**: `D_j D_i u = D_i D_j u` a.e. in `Ω`. -/
theorem IsW12pSobolev.uxx_symm {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))}
    (hΩ : IsOpen Ω) {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    (i j : Fin d) : uxx i j =ᵐ[volume.restrict Ω] uxx j i := by
  refine ae_eq_restrict_of_integral_mul_eq volume hΩ hp (hu.2.2.2.1 i j) (hu.2.2.2.1 j i)
    fun φ hφ hφs hφΩ => ?_
  rw [IsW12pSobolev.integral_uxx_mul_eq hp hΩ hu i j hφ hφs hφΩ,
    IsW12pSobolev.integral_uxx_mul_eq hp hΩ hu j i hφ hφs hφΩ]
  simp_rw [fderiv_fderiv_apply_comm hφ]

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
