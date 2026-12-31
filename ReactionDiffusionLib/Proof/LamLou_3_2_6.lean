/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import ReactionDiffusionLib.LamLou.Internal.Ch03.MetzlerPerronFrobenius

/-!
# Provider of Lam–Lou, Theorem 3.2.6 (Perron–Frobenius)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_6`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_3_2_6` with exactly the type of that statement.

The proof is `ReactionDiffusionLib.LamLou.metzler_perronFrobenius` on `Fin N` (nonempty since
`1 ≤ N`), which rests on PaperLib's Perron–Frobenius theory for Metzler matrices
(`Matrix.IsMetzler.exists_mulVec_eq_smul_spectralBound`, `Matrix.IsIrreducibleMetzler`) and
Tau Ceti's simplicity of the Perron root (`Matrix.IsIrreducible.rootMultiplicity_charpoly_eq_one`).
-/

public section

namespace ReactionDiffusionLib.Proof

open scoped Matrix

/-- Lam–Lou, Theorem 3.2.6 (Perron–Frobenius) (provider). -/
theorem lamlou_thm_3_2_6 {N : ℕ} (hN : 1 ≤ N) (C : Matrix (Fin N) (Fin N) ℝ)
    (hC : ∀ i j, i ≠ j → 0 ≤ C i j) :
    ∃ Λ : ℝ, (∃ v : Fin N → ℝ, v ≠ 0 ∧ C *ᵥ v = Λ • v) ∧
      (∀ μ : ℂ, (∃ v : Fin N → ℂ, v ≠ 0 ∧ C.map ((↑) : ℝ → ℂ) *ᵥ v = μ • v) → μ.re ≤ Λ) ∧
      ((∃ m : ℕ, 1 ≤ m ∧ ∃ α : ℝ, 0 < α ∧
          ∀ i j, 0 < ((α • (1 : Matrix (Fin N) (Fin N) ℝ) + C) ^ m) i j) →
        Polynomial.rootMultiplicity Λ C.charpoly = 1 ∧
        (∀ μ : ℂ, (∃ v : Fin N → ℂ, v ≠ 0 ∧ C.map ((↑) : ℝ → ℂ) *ᵥ v = μ • v) →
          μ ≠ (Λ : ℂ) → μ.re < Λ) ∧
        (∃ v : Fin N → ℝ, (∀ i, 0 < v i) ∧ C *ᵥ v = Λ • v) ∧
        (∀ lam : ℝ, ∀ v : Fin N → ℝ, v ≠ 0 → (∀ i, 0 ≤ v i) → C *ᵥ v = lam • v →
          lam = Λ)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact ReactionDiffusionLib.LamLou.metzler_perronFrobenius C hC

end ReactionDiffusionLib.Proof

end
