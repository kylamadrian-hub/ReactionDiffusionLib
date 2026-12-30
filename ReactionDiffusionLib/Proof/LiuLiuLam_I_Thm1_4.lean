/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.I14Final

/-!
# Provider of Liu–Liu–Lam I, Theorem 1.4

Provider of the theorem `LiuLiuLam.I.thm1_4`.
Exports `ReactionDiffusionLib.Proof.LiuLiuLam.I.thm1_4`
with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof.LiuLiuLam.I

/-- Liu–Liu–Lam I, Theorem 1.4 (the case `dr = 1`); see `LiuLiuLam.I.thm1_4`. -/
theorem thm1_4 : type_of% @_root_.LiuLiuLam.Internal.PartI.thm1_4_internal :=
  @_root_.LiuLiuLam.Internal.PartI.thm1_4_internal

end ReactionDiffusionLib.Proof.LiuLiuLam.I

end
