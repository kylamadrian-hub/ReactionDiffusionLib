/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Thm12Left

/-!
# Provider of Liu–Liu–Lam III, Theorem 1.2

Provider of the theorem `LiuLiuLam.III.thm1_2`.
Exports `ReactionDiffusionLib.Proof.LiuLiuLam.III.thm1_2`
with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof.LiuLiuLam.III

/-- Liu–Liu–Lam III, Theorem 1.2 (the spreading speeds of the two weak competitors); see
`LiuLiuLam.III.thm1_2`. -/
theorem thm1_2 : type_of% @_root_.LiuLiuLam.Internal.ThmB.thm1_2_internal :=
  @_root_.LiuLiuLam.Internal.ThmB.thm1_2_internal

end ReactionDiffusionLib.Proof.LiuLiuLam.III

end
