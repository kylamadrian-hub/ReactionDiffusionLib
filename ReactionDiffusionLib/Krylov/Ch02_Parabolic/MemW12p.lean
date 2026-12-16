/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev

/-!
# Membership in `W^{1,2}_p(Ω)` (Krylov, Definition 2.2.1, p. 51)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

Definition 2.2.1 (p. 51): "For a function `u ∈ L_p(Ω)` we write `u ∈ W^{r,k+2r}_p(Ω)` if there
exists a sequence `u^j ∈ C^{r,k+2r}(Ω̄)` such that [...]". Here `r = 1`, `k = 0`: `u ∈ W^{1,2}_p(Ω)`
iff `u` has Sobolev derivatives `ut`, `ux`, `uxx` in the sense of `IsW12pSobolev`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `u ∈ W^{1,2}_p(Ω)` (Krylov, Definition 2.2.1, p. 51, `r = 1`, `k = 0`). -/
def MemW12p (p : ENNReal) (Ω : Set (ℝ × (Fin d → ℝ))) (u : ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  ∃ ut ux uxx, IsW12pSobolev p Ω u ut ux uxx

end ReactionDiffusionLib.Krylov

end
