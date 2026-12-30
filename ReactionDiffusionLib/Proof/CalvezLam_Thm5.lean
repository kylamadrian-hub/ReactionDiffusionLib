/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm5Final

/-!
# Provider of Calvez–Lam, Theorem 9 of arXiv:1809.05317v1

Provider of the theorem `CalvezLam.thm5`.
It exports `ReactionDiffusionLib.Proof.CalvezLam.thm5` with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof.CalvezLam

/-- Calvez–Lam, Theorem 9 (pessimization principle); see `CalvezLam.thm5`. -/
theorem thm5 : type_of% @_root_.CalvezLam.Internal.thm5_internal :=
  @_root_.CalvezLam.Internal.thm5_internal

end ReactionDiffusionLib.Proof.CalvezLam

end
