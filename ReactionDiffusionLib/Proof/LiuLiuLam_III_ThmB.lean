/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBFinal

/-!
# Provider of Liu–Liu–Lam III, Theorem B

Provider of the theorem `LiuLiuLam.III.thmB`.
Exports `ReactionDiffusionLib.Proof.LiuLiuLam.III.thmB`
with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof.LiuLiuLam.III

/-- Liu–Liu–Lam III, Theorem B (the final zone when `u₃` is a strong competitor); see
`LiuLiuLam.III.thmB`. -/
theorem thmB : type_of% @_root_.LiuLiuLam.Internal.ThmB.thmB_internal :=
  @_root_.LiuLiuLam.Internal.ThmB.thmB_internal

end ReactionDiffusionLib.Proof.LiuLiuLam.III

end
