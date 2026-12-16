/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.SpaceDerivs
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.SpaceDeriv2

/-!
# The pointwise quantity `|D^m u_xx|²` (Krylov, Lemma 4.2.5, p. 102)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Lemma 4.2.5 (p. 102) bounds `|D^m u_xx|² + |D^m u_t|²`; Preface, p. xiv: "By `|D^n u(x)|` we
mean any fixed norm of `D^n u(x)`".

The Euclidean norm over ordered tuples is fixed here:
`|D^m u_xx|²(z) = Σ_{β ∈ {1..d}^m} Σ_{i,j} |D^β u_{x^i x^j}(z)|²` (for `m = 0`, `|u_xx|²`, the
square of `hessNorm`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `|D^m u_xx|²(z) = Σ_β Σ_{i,j} |D^β u_{x^i x^j}(z)|²`, `β` over `Fin m → Fin d` (Krylov,
Lemma 4.2.5; Preface, p. xiv). -/
noncomputable def normSqDmUxx (m : ℕ) (u : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  ∑ β : Fin m → Fin d, ∑ i, ∑ j, ‖dxsC β (dXXc u i j) z‖ ^ 2

end ReactionDiffusionLib.Krylov

end
