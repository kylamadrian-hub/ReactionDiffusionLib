/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Order.WithBot
public import Mathlib.Basic.Real.Basic

/-!
# The half-space `ℝ^{d+1}_T` (Krylov, §2.1, p. 46)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, p. 46: "For `T ∈ [−∞, ∞)` introduce `ℝ^{d+1}_T = {(t, x) ∈ ℝ^{d+1} : t > T}`."
Here `ℝ^{d+1} = {(t, x) : t ∈ ℝ, x ∈ ℝ^d}` (p. 45), encoded as `ℝ × (Fin d → ℝ)`, and
`T ∈ [−∞, ∞)` as `T : WithBot ℝ` (`⊥ = −∞`, so `ℝ^{d+1}_{−∞} = ℝ^{d+1}`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

/-- **Krylov, p. 46.** `ℝ^{d+1}_T = {(t, x) ∈ ℝ^{d+1} : t > T}` for `T ∈ [−∞, ∞)`. -/
def halfSpace (d : ℕ) (T : WithBot ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  {z | T < (z.1 : WithBot ℝ)}

end ReactionDiffusionLib.Krylov

end
