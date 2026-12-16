/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch01_Elliptic.IsW2pSobolev
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ModelOperator
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ConstantOperator
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
import ReactionDiffusionLib.Krylov.Internal.Ch04b.Thm438i
import ReactionDiffusionLib.Krylov.Internal.Ch04c.Thm438ii

/-!
# Provider of Krylov, Theorem 4.3.8

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_thm_4_3_8`; it exports
`ReactionDiffusionLib.Proof.krylov_thm_4_3_8` with exactly the type of that statement (copied
verbatim from the statement file).

Part (i) is `ReactionDiffusionLib.Krylov.Ch04b.krylov_thm_4_3_8_i` (`Internal/Ch04b/Thm438i.lean`);
part (ii) is `ReactionDiffusionLib.Krylov.Ch04c.krylov_thm_4_3_8_ii`
(`Internal/Ch04c/Thm438ii.lean`), obtained from part (i) by lifting `u(x)` to `e^{−μt}u(x)`
(estimate (8)), and by the method of continuity in `W^2_p(ℝ^d)` (existence).
-/

public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory ReactionDiffusionLib.Krylov
open scoped NNReal ENNReal

/-- **Krylov, Theorem 4.3.8 (p. 109)** (provider). -/
theorem krylov_thm_4_3_8 (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) :
    (∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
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
              (volume.restrict (halfSpace d T))) ∧
    (∃ N : ℝ≥0, ∀ A : Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ lam : ℝ, 0 < lam →
        (∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
          ∃ u ux uxx, IsW2pSobolev p u ux uxx ∧
            (∀ᵐ x ∂volume, constOp A uxx x - (lam : ℂ) * u x = f x) ∧
            ∀ u' ux' uxx', IsW2pSobolev p u' ux' uxx' →
              (∀ᵐ x ∂volume, constOp A uxx' x - (lam : ℂ) * u' x = f x) →
              u' =ᵐ[volume] u) ∧
        ∀ u ux uxx, IsW2pSobolev p u ux uxx →
          eLpNorm (hessNorm uxx) p volume + ENNReal.ofReal lam * eLpNorm u p volume ≤
            (N : ℝ≥0∞) * eLpNorm (fun x => constOp A uxx x - (lam : ℂ) * u x) p volume) :=
  ⟨Ch04b.krylov_thm_4_3_8_i d hκ hp hp', Ch04c.krylov_thm_4_3_8_ii d hκ hp hp'⟩

end ReactionDiffusionLib.Proof

end
