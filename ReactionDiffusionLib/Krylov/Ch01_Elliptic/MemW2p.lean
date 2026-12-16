/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch01_Elliptic.IsW2pSobolev

/-!
# Membership in `W^2_p = W^2_p(ℝ^d)` (Krylov, Definition 1.3.1, p. 8)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

Definition 1.3.1 (p. 8): "For a function `u ∈ L_p(Ω)` we write `u ∈ W^k_p(Ω)` if there exists
a sequence `u^n ∈ C^k(Ω̄)` [a defining sequence for `u`] [...] Denote `W^k_p = W^k_p(ℝ^d)`."
Here `k = 2`, `Ω = ℝ^d`: `u ∈ W^2_p` iff `u` has generalized derivatives `ux`, `uxx` in the
sense of `IsW2pSobolev`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `u ∈ W^2_p = W^2_p(ℝ^d)` (Krylov, Definition 1.3.1, p. 8). -/
def MemW2p (p : ENNReal) (u : (Fin d → ℝ) → ℂ) : Prop :=
  ∃ ux uxx, IsW2pSobolev p u ux uxx

end ReactionDiffusionLib.Krylov

end
