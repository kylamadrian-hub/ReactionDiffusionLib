/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.DualEnd

/-!
# Krylov, Theorem 4.3.8(i) (p. 109)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Theorem 4.3.8(i): "Let `p ∈ (1,∞)`, `λ > 0`, `T ∈ [−∞,∞)`. Then for any `f ∈ 𝓛_p(ℝ^{d+1}_T)`
there is a unique `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` such that `Lu + u_t − λu = f`. (6) Furthermore, for
an `N = N(d,κ,p)` and any `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` we have `‖u_t‖ + ‖u_xx‖ + λ‖u‖ ≤
N‖Lu + u_t − λu‖` in `𝓛_p(ℝ^{d+1}_T)`. (7)"

This is part (i) of the statement `krylov_thm_4_3_8`, in the same form.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory
open scoped NNReal ENNReal

/-- **Krylov, Theorem 4.3.8(i) (p. 109).** -/
theorem krylov_thm_4_3_8_i (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) :
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ lam : ℝ, 0 < lam → ∀ T : WithBot ℝ,
        (∀ f : ℝ × (Fin d → ℝ) → ℂ, MemLp f p (volume.restrict (halfSpace d T)) →
          ∃ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx ∧
            (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
              modelOp a uxx z + ut z - (lam : ℂ) * u z = f z) ∧
            ∀ u' ut' ux' uxx', IsW12pSobolev p (halfSpace d T) u' ut' ux' uxx' →
              (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
                modelOp a uxx' z + ut' z - (lam : ℂ) * u' z = f z) →
              u' =ᵐ[volume.restrict (halfSpace d T)] u) ∧
        ∀ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx →
          eLpNorm ut p (volume.restrict (halfSpace d T)) +
              eLpNorm (hessNorm uxx) p (volume.restrict (halfSpace d T)) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict (halfSpace d T)) ≤
            (N : ℝ≥0∞) * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
              (volume.restrict (halfSpace d T)) :=
  part_i_of_testEst hκ hp hp' (testEst_all hκ hp hp'.ne)

end ReactionDiffusionLib.Krylov.Ch04b

end
