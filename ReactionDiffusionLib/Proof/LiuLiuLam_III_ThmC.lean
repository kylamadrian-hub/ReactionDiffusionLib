/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCInternal2

/-!
# Provider of Liu–Liu–Lam III, Theorem C

Provider of the theorem `LiuLiuLam.III.thmC`.
Exports `ReactionDiffusionLib.Proof.LiuLiuLam.III.thmC`
with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof.LiuLiuLam.III

/-- Liu–Liu–Lam III, Theorem C (explicit formula for `s_nlp`); see `LiuLiuLam.III.thmC`. -/
theorem thmC : type_of% @_root_.LiuLiuLam.Internal.thmC_internal :=
  @_root_.LiuLiuLam.Internal.thmC_internal

end ReactionDiffusionLib.Proof.LiuLiuLam.III

end
