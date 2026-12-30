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
# Classical subsolutions of `u_t + L u ≤ f(x, t, u, Du)` (Lam–Lou)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.1,
Definition 1.1.1(1) (p. 4): "We say that `u ∈ C^{2,1}(Ω_T)` satisfies (1.5) `u_t + L u ≤ f(x, t, u,
Du)` in `Ω_T` in the classical sense if the inequality is satisfied everywhere in `Ω_T`. In this
case, we call `u` a classical subsolution of `u_t + L u = f` in `Ω_T`."

## Main definitions

* `ReactionDiffusionLib.LamLou.IsParabolicClassicalSubsolution`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  1.1.1 and Remark 1.1.2, pp. 4–5.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Definition 1.1.1(1) (p. 4).** `u ∈ C^{2,1}(S)` satisfies `u_t + L u ≤ f(x, t, u,
Du)` everywhere in `S`. Encoding: `S = Ω_T` in Definition 1.1.1; for every `X_0 ∈ S` there are an
open `V ∋ X_0` and `θ ∈ C^{2,1}(V)` (`IsC21On`) equal to `u` on `V ∩ S`, with the inequality for
`θ` at `X_0`. For `S = Ω_T` this is `u ∈ C^{2,1}(Ω_T)` (at `t = T` with one-sided time derivative,
by the reflection `θ(x, t) = 2u(x, T) − u(x, 2T − t)` for `t > T`) with the inequality everywhere
in `Ω_T`; the derivatives of `θ` at `X_0` are those of `u`, as they are determined by the values on
`V ∩ Ω_T`. -/
def IsParabolicClassicalSubsolution {N : ℕ} (S : Set (EuclideanSpace ℝ (Fin N) × ℝ))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ∀ X₀ ∈ S, ∃ V : Set (EuclideanSpace ℝ (Fin N) × ℝ), X₀ ∈ V ∧
    ∃ θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, IsC21On V θ ∧
      Set.EqOn θ u (V ∩ S) ∧
      parabolicOp a b c θ X₀ ≤ f X₀ (θ X₀) (gradient (fun y => θ (y, X₀.2)) X₀.1)

end ReactionDiffusionLib.LamLou

end
