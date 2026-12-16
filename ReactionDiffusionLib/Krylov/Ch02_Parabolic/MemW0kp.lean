/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW0kpSobolev

/-!
# Membership in `W^{0,k}_p(Ω)` (Krylov, Definition 2.2.1, p. 51)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

Definition 2.2.1 (p. 51): "For a function `u ∈ L_p(Ω)` we write `u ∈ W^{r,k+2r}_p(Ω)` if there
exists a sequence `u^j ∈ C^{r,k+2r}(Ω̄)` such that [...]". Here `r = 0`: `f ∈ W^{0,k}_p(Ω)` iff
`f` has Sobolev derivatives `D^α f`, `|α| ≤ k`, in the sense of `IsW0kpSobolev`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `f ∈ W^{0,k}_p(Ω)` (Krylov, Definition 2.2.1, p. 51, `r = 0`). -/
def MemW0kp (p : ENNReal) (k : ℕ) (Ω : Set (ℝ × (Fin d → ℝ))) (f : ℝ × (Fin d → ℝ) → ℂ) :
    Prop :=
  ∃ D, IsW0kpSobolev p k Ω D ∧ D 0 = f

end ReactionDiffusionLib.Krylov

end
