/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.II13Final

/-!
# Provider of Liu–Liu–Lam II, Theorem 1.3

Provider of the theorem `LiuLiuLam.II.thm1_3`.
Exports `ReactionDiffusionLib.Proof.LiuLiuLam.II.thm1_3`
with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof.LiuLiuLam.II

/-- Liu–Liu–Lam II, Theorem 1.3 (the case `σ₁ > σ₂`); see `LiuLiuLam.II.thm1_3`. -/
theorem thm1_3 : type_of% @_root_.LiuLiuLam.Internal.PartII.thm1_3_internal :=
  @_root_.LiuLiuLam.Internal.PartII.thm1_3_internal

end ReactionDiffusionLib.Proof.LiuLiuLam.II

end
