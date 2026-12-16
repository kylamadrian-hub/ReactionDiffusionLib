/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
import ReactionDiffusionLib.Krylov.Internal.Ch02.Thm2_2_8

/-!
# Provider of Krylov, Theorem 2.2.8 (p. 54)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_thm_2_2_8`;
it exports `ReactionDiffusionLib.Proof.krylov_thm_2_2_8` with exactly the
type of that statement.

Solvability and uniqueness from `krylov_thm_2_2_8_core`, the estimate (5) from
`krylov_thm_2_2_8_estimate`.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.Krylov
open MeasureTheory
open scoped NNReal ENNReal

/-- Krylov, Theorem 2.2.8 (p. 54) (provider). -/
theorem krylov_thm_2_2_8 (d : ℕ) (T : WithBot ℝ) :
    (∀ lam : ℝ, 0 < lam → ∀ f : ℝ × (Fin d → ℝ) → ℂ,
      MemLp f 2 (volume.restrict (halfSpace d T)) →
      (∃ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
          (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
          IsW12pSobolev 2 (halfSpace d T) u ut ux uxx ∧
          ∀ᵐ z ∂(volume.restrict (halfSpace d T)),
            ut z + ∑ i, uxx i i z - (lam : ℂ) * u z = f z) ∧
      ∀ (u ut u' ut' : ℝ × (Fin d → ℝ) → ℂ) (ux ux' : Fin d → ℝ × (Fin d → ℝ) → ℂ)
        (uxx uxx' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
        IsW12pSobolev 2 (halfSpace d T) u ut ux uxx →
        IsW12pSobolev 2 (halfSpace d T) u' ut' ux' uxx' →
        (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
          ut z + ∑ i, uxx i i z - (lam : ℂ) * u z = f z) →
        (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
          ut' z + ∑ i, uxx' i i z - (lam : ℂ) * u' z = f z) →
        u' =ᵐ[volume.restrict (halfSpace d T)] u) ∧
    ∃ N : ℝ≥0, ∀ lam : ℝ, 0 < lam → ∀ (u ut : ℝ × (Fin d → ℝ) → ℂ)
      (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsW12pSobolev 2 (halfSpace d T) u ut ux uxx →
      eLpNorm ut 2 (volume.restrict (halfSpace d T)) +
          eLpNorm (hessNorm uxx) 2 (volume.restrict (halfSpace d T)) +
          ENNReal.ofReal lam * eLpNorm u 2 (volume.restrict (halfSpace d T)) ≤
        (N : ℝ≥0∞) * eLpNorm (fun z => ut z + ∑ i, uxx i i z - (lam : ℂ) * u z) 2
          (volume.restrict (halfSpace d T)) :=
  by
  refine ⟨fun lam hlam f hf => ?_, ?_⟩
  · obtain ⟨⟨u, ut, ux, uxx, hu, h⟩, huniq⟩ := krylov_thm_2_2_8_core d hlam T hf
    exact ⟨⟨u, ut, ux, uxx, hu, h⟩, fun u ut u' ut' ux ux' uxx uxx' hu hu' h1 h2 =>
      (huniq u ut u' ut' ux ux' uxx uxx' hu hu' h1 h2).symm⟩
  · obtain ⟨N, hN⟩ := krylov_thm_2_2_8_estimate d
    exact ⟨N, fun lam hlam u ut ux uxx hu => hN lam hlam.le T u ut ux uxx hu⟩

end ReactionDiffusionLib.Proof

end
