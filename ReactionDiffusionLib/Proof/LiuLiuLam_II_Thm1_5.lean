/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.II15Final

/-!
# Provider of Liu–Liu–Lam II, Theorem 1.5

Provider of the theorem `LiuLiuLam.II.thm1_5`.
Exports `ReactionDiffusionLib.Proof.LiuLiuLam.II.thm1_5`
with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof.LiuLiuLam.II

/-- Liu–Liu–Lam II, Theorem 1.5 (the case `σ₁ = σ₂`); see `LiuLiuLam.II.thm1_5`. -/
theorem thm1_5 : type_of% @_root_.LiuLiuLam.Internal.PartII.thm1_5_internal :=
  @_root_.LiuLiuLam.Internal.PartII.thm1_5_internal

end ReactionDiffusionLib.Proof.LiuLiuLam.II

end
