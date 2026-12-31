/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import ReactionDiffusionLib.LamLou.Ch01.IsC21On
public import ReactionDiffusionLib.LamLou.Ch01.ParabolicOp

/-!
# Strict generalized subsolutions `u_t + L u < f(x, t, u, Du)` (Lam–Lou)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.1, Remark
1.1.2(1) (p. 5). In the book, `u_t + L u < f(x, t, u, Du)` holds in `Ω_T` in the generalized
sense when part 3 of Definition 1.1.1 holds with the inequality (1.6) made strict.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsParabolicGenStrictSubsolution`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  1.1.1 and Remark 1.1.2, pp. 4–5.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Remark 1.1.2(1) (p. 5).** `u_t + L u < f(x, t, u, Du)` in `S` in the generalized
sense: `IsParabolicGenSubsolution` with the inequality (1.6) strict. Here `S ⊆ ℝ^N × ℝ` is the set
on which the inequality is imposed (`S = Ω_T = Ω × (0, T]` in Definition 1.1.1; `S = A ∩ Ω_T` in
Remark 1.1.2(5); `S = P_R`, `Q` in Theorem 1.1.7, Lemma 1.1.8); the neighbourhood `U` of `X_0` in
`S` is `V ∩ S` with `V` open in `ℝ^N × ℝ`, and `ũ ∈ C^{2,1}(Ū)` is read as `θ` of class `C^{2,1}`
on `V` (`IsC21On`). `θ_t + L θ = parabolicOp a b c θ`, and `f(x_0, t_0, θ, Dθ)` is evaluated at
`θ(X_0)` and the spatial gradient of `θ(·, t_0)` at `x_0`. The continuity `u ∈ C(Ω̄_T)` is not part
of the definition; statements assume it separately. -/
def IsParabolicGenStrictSubsolution {N : ℕ} (S : Set (EuclideanSpace ℝ (Fin N) × ℝ))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ∀ X₀ ∈ S, ∃ V : Set (EuclideanSpace ℝ (Fin N) × ℝ), X₀ ∈ V ∧
    ∃ θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, IsC21On V θ ∧
      (∀ X ∈ V ∩ S, θ X ≤ u X) ∧ θ X₀ = u X₀ ∧
      parabolicOp a b c θ X₀ <
        f X₀ (θ X₀) (gradient (fun y => θ (y, X₀.2)) X₀.1)

end ReactionDiffusionLib.LamLou

end
