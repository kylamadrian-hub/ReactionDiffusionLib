/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsC21On

/-!
# Generalized boundary inequality `B u ≥ g` on `SΩ_T` (Lam–Lou, Definition 1.1.1(6))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.1,
Definition 1.1.1(6) (pp. 4–5). In the book: `u ∈ C(Ω̄_T)` satisfies
(1.9) `u_t + L u ≥ f(x, t, u, Du)` in `Ω_T` and `B u ≥ g(x, t)` on `SΩ_T`
in the generalized sense when every `(x_0, t_0) ∈ Ω̄ × (0, T]` has a neighborhood `U` in `Ω̄_T`
with a function `ũ ∈ C^{2,1}(Ū)` such that `ũ ≥ u` in `U`, `ũ(x_0, t_0) = u(x_0, t_0)`, and
`ũ` satisfies (1.7) when `(x_0, t_0) ∈ Ω_T`, `B ũ(x_0, t_0) ≥ g(x_0, t_0)` when
`(x_0, t_0) ∈ SΩ_T`. This module encodes the boundary half; the
interior half is `IsParabolicGenSupersolution` on `Ω_T` (a neighbourhood of a point of
`Ω_T` in `Ω̄_T` is, near the point, a neighbourhood in `Ω_T`).

## Main definitions

* `ReactionDiffusionLib.LamLou.IsParabolicGenBoundarySupersolution`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  1.1.1(6), pp. 4–5; (1.14), p. 10.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Definition 1.1.1(6), boundary part (pp. 4–5).** `B u ≥ g` on `Γ` in the
generalized sense, with touching in `R`: for every `X_0 ∈ Γ` there are an open `V ∋ X_0` and
`θ ∈ C^{2,1}(V)` (`IsC21On`) with `u ≤ θ` on `V ∩ R`, `θ(X_0) = u(X_0)` and
`B θ(X_0) = p(X_0) · D_x θ(X_0) + p^0(X_0) θ(X_0) ≥ g(X_0)`, where `D_x θ(X_0)` is the derivative
of `θ(·, t_0)` at `x_0`. In Definition 1.1.1, `Γ = SΩ_T = ∂Ω × (0, T]` and `R = Ω̄_T`; in
Remark 1.1.2(5), `Γ = A ∩ SΩ_T` and `R = A ∩ Ω̄_T`. `ũ ∈ C^{2,1}(Ū)` is read as `θ` of
class `C^{2,1}` on an open neighbourhood of `X_0` in `ℝ^N × ℝ`. -/
def IsParabolicGenBoundarySupersolution {N : ℕ} (Γ R : Set (EuclideanSpace ℝ (Fin N) × ℝ))
    (p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ∀ X₀ ∈ Γ, ∃ V : Set (EuclideanSpace ℝ (Fin N) × ℝ), X₀ ∈ V ∧
    ∃ θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, IsC21On V θ ∧
      (∀ X ∈ V ∩ R, u X ≤ θ X) ∧ θ X₀ = u X₀ ∧
      g X₀ ≤ fderiv ℝ (fun y => θ (y, X₀.2)) X₀.1 (p X₀) + p0 X₀ * θ X₀

end ReactionDiffusionLib.LamLou

end
