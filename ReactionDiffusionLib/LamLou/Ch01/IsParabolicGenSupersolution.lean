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
# Generalized supersolutions of `u_t + L u ≥ f(x, t, u, Du)` (Lam–Lou)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.1,
Definition 1.1.1 (4) (p. 4): "We say that `u ∈ C(Ω̄_T)` satisfies `u_t + L u ≥ f(x, t, u, Du)` in
`Ω_T` in the generalized sense if, for each `(x_0, t_0) ∈ Ω_T`, there exist a neighborhood `U` of
`(x_0, t_0)` in `Ω_T`, and `ũ ∈ C^{2,1}(Ū)` such that `ũ ≥ u` in `U`, `ũ(x_0, t_0) = u(x_0, t_0)`
and (1.7) `ũ_t(x_0, t_0) + L ũ(x_0, t_0) ≥ f(x_0, t_0, ũ(x_0, t_0), Dũ(x_0, t_0))`. In such a case,
we say that `u` is a generalized supersolution of `u_t + L u = f` in `Ω_T`."

## Main definitions

* `ReactionDiffusionLib.LamLou.IsParabolicGenSupersolution`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  1.1.1 and Remark 1.1.2, pp. 4–5.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Definition 1.1.1(4) (p. 4).** `u_t + L u ≥ f(x, t, u, Du)` in `S` in the generalized
sense: for every `X_0 ∈ S` there are an open `V ∋ X_0` and `θ ∈ C^{2,1}(V)` with `u ≤ θ` on `V ∩
S`, `θ(X_0) = u(X_0)` and `θ_t(X_0) + L θ(X_0) ≥ f(X_0, θ(X_0), Dθ(X_0))`. Here `S ⊆ ℝ^N × ℝ` is
the set on which the inequality is imposed (`S = Ω_T = Ω × (0, T]` in Definition 1.1.1; `S = A ∩
Ω_T` in Remark 1.1.2(5); `S = P_R`, `Q` in Theorem 1.1.7, Lemma 1.1.8); the neighbourhood `U` of
`X_0` in `S` is `V ∩ S` with `V` open in `ℝ^N × ℝ`, and `ũ ∈ C^{2,1}(Ū)` is read as `θ` of class
`C^{2,1}` on `V` (`IsC21On`). `θ_t + L θ = parabolicOp a b c θ`, and `f(x_0, t_0, θ, Dθ)` is
evaluated at `θ(X_0)` and the spatial gradient of `θ(·, t_0)` at `x_0`. The continuity `u ∈
C(Ω̄_T)` is not part of the definition; statements assume it separately. -/
def IsParabolicGenSupersolution {N : ℕ} (S : Set (EuclideanSpace ℝ (Fin N) × ℝ))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ∀ X₀ ∈ S, ∃ V : Set (EuclideanSpace ℝ (Fin N) × ℝ), X₀ ∈ V ∧
    ∃ θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, IsC21On V θ ∧
      (∀ X ∈ V ∩ S, u X ≤ θ X) ∧ θ X₀ = u X₀ ∧
      f X₀ (θ X₀) (gradient (fun y => θ (y, X₀.2)) X₀.1) ≤ parabolicOp a b c θ X₀

end ReactionDiffusionLib.LamLou

end
