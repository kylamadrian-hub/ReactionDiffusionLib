/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm1Final

/-!
# Provider of Calvez–Lam, Theorem 1

Provider of the theorem `CalvezLam.thm1`.
It exports `ReactionDiffusionLib.Proof.CalvezLam.thm1` with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof.CalvezLam

/-- Calvez–Lam, Theorem 1 (uniqueness of the pair `(I, V)`); see `CalvezLam.thm1`. -/
theorem thm1 : type_of% @_root_.CalvezLam.Internal.thm1_internal :=
  @_root_.CalvezLam.Internal.thm1_internal

end ReactionDiffusionLib.Proof.CalvezLam

end
