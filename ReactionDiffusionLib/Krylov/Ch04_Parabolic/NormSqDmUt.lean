/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.SpaceDerivs
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.TimeDeriv

/-!
# The pointwise quantity `|D^m u_t|²` (Krylov, Lemma 4.2.5, p. 102)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Lemma 4.2.5 (p. 102) bounds `|D^m u_xx|² + |D^m u_t|²`; Preface, p. xiv: "any fixed norm".

The Euclidean norm over ordered tuples is fixed here:
`|D^m u_t|²(z) = Σ_{β ∈ {1..d}^m} |D^β u_t(z)|²`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `|D^m u_t|²(z) = Σ_β |D^β u_t(z)|²`, `β` over `Fin m → Fin d` (Krylov, Lemma 4.2.5;
Preface, p. xiv). -/
noncomputable def normSqDmUt (m : ℕ) (u : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  ∑ β : Fin m → Fin d, ‖dxsC β (dTc u) z‖ ^ 2

end ReactionDiffusionLib.Krylov

end
