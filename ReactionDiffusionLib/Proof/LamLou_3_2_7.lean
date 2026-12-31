/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReactionDiffusionLib.LamLou.Ch03.IsPerronFrobeniusEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch03Max.SpectralRadius

/-!
# Provider of Lam–Lou, Rem 3.2.7

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_3_2_7`. Exports
`ReactionDiffusionLib.Proof.lamlou_rem_3_2_7` with exactly the type of that statement.

Proof: `LamLou.Internal.Ch03Max.tendsto_seminorm_pow_rpow`, by the Perron root of a matrix with
nonnegative off-diagonal entries and Gelfand's formula, transported to any matrix norm by norm
equivalence.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 3.2.7.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou
open Filter Topology

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_rem_3_2_7`. -/
theorem lamlou_rem_3_2_7 {N : ℕ} (hN : 1 ≤ N) (C : Matrix (Fin N) (Fin N) ℝ)
    (hC : ∀ i j, i ≠ j → 0 ≤ C i j) (hCd : ∀ i, 0 ≤ C i i) {Λ : ℝ}
    (hΛ : IsPerronFrobeniusEigenvalue C Λ) (q : Seminorm ℝ (Matrix (Fin N) (Fin N) ℝ))
    (hq : ∀ A, q A = 0 → A = 0) :
    Tendsto (fun m : ℕ => q (C ^ m) ^ (1 / (m : ℝ))) atTop (𝓝 Λ) :=
  LamLou.Internal.Ch03Max.tendsto_seminorm_pow_rpow hN C hC hCd hΛ q hq

end ReactionDiffusionLib.Proof

end
