/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm2Final

/-!
# Provider of Calvez–Lam, Theorem 2 (non-negative solutions)

Provider of the theorem `CalvezLam.thm2_v2`.
It exports `ReactionDiffusionLib.Proof.CalvezLam.thm2_v2` with exactly the type of that
statement.
-/

public section

namespace ReactionDiffusionLib.Proof.CalvezLam

/-- Calvez–Lam, Theorem 2 with non-negative solutions; see `CalvezLam.thm2_v2`. -/
theorem thm2_v2 : type_of% @_root_.CalvezLam.Internal.thm2_v2_internal :=
  @_root_.CalvezLam.Internal.thm2_v2_internal

end ReactionDiffusionLib.Proof.CalvezLam

end
