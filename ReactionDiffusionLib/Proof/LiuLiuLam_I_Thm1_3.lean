/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.I13Final

/-!
# Provider of Liu–Liu–Lam I, Theorem 1.3

Provider of the theorem `LiuLiuLam.I.thm1_3`.
Exports `ReactionDiffusionLib.Proof.LiuLiuLam.I.thm1_3`
with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof.LiuLiuLam.I

/-- Liu–Liu–Lam I, Theorem 1.3 (three fronts for `dr > 1`); see `LiuLiuLam.I.thm1_3`. -/
theorem thm1_3 : type_of% @_root_.LiuLiuLam.Internal.PartI.thm1_3_internal :=
  @_root_.LiuLiuLam.Internal.PartI.thm1_3_internal

end ReactionDiffusionLib.Proof.LiuLiuLam.I

end
