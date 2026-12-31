/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary

/-!
# The standing setting of Lam–Lou, §4.1

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §4.1 (p. 75):
`Ω ⊂ ℝ^N` is a smooth bounded domain, and the linear parabolic operator in non-divergence form
(4.1) `∂_t ψ + L_t ψ = ∂_t ψ − a^{ij}(x, t) D_{ij} ψ − b^j(x, t) D_j ψ − c(x, t) ψ` comes with
the oblique boundary condition (4.2) `B_t ψ = p^i(x, t) D_i ψ + p^0(x, t) ψ` (summation over
repeated indices from 1 to `N`). The coefficients `a^{ij}, b^j, c, p^i` are continuous in `x, t`
and, for some `Λ > 1`, satisfy (4.3) `(1/Λ)|ξ|² ≤ a^{ij}(x, t) ξ_i ξ_j ≤ Λ|ξ|²` for `x ∈ Ω`,
`t ∈ ℝ`, `ξ ∈ ℝ^N`, together with `inf_{∂Ω×ℝ} p_0(x, t) ≥ 0` and
`inf_{∂Ω×ℝ} n_i(x) p^i(x, t) > 0`, `n(x) = (n_i(x))_{i=1}^N` being the outward unit normal on
`∂Ω`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsFloquetSetting`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §4.1, (4.1)–
  (4.3), p. 75.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE

/-- **Lam–Lou, §4.1, (4.1)–(4.3) (p. 75), the standing setting of Chapter 4** (all times
`t ∈ ℝ`):
* `Ω` is a bounded domain (open, connected) with smooth boundary (`IsSmoothConnectedDomain`);
* `a^{ij}, b^j, c` are continuous on `Ω̄ × ℝ` and `p^i` on `∂Ω × ℝ`;
* (4.3) for some `Λ > 1`: `(1/Λ)|ξ|² ≤ a^{ij} ξ_i ξ_j ≤ Λ |ξ|²` in `Ω × ℝ`;
* `inf_{∂Ω×ℝ} p^0 ≥ 0`, i.e. `p^0 ≥ 0` on `∂Ω × ℝ`;
* `inf_{∂Ω×ℝ} n_i p^i > 0`, i.e. some `δ > 0` has `δ ≤ p · n` on `∂Ω × ℝ`
  (`n = −inwardUnitNormal Ω`). -/
def IsFloquetSetting {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  IsSmoothConnectedDomain Ω ∧ ContinuousOn a (closure Ω ×ˢ Set.univ) ∧
    ContinuousOn b (closure Ω ×ˢ Set.univ) ∧ ContinuousOn c (closure Ω ×ˢ Set.univ) ∧
    ContinuousOn p (frontier Ω ×ˢ Set.univ) ∧
    (∃ Λ : ℝ, 1 < Λ ∧ ∀ X ∈ Ω ×ˢ (Set.univ : Set ℝ), ∀ ξ : EuclideanSpace ℝ (Fin N),
      1 / Λ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a X i j * ξ i * ξ j ≤ Λ * ‖ξ‖ ^ 2) ∧
    (∀ X ∈ frontier Ω ×ˢ (Set.univ : Set ℝ), 0 ≤ p0 X) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ X ∈ frontier Ω ×ˢ (Set.univ : Set ℝ),
      δ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1)

end ReactionDiffusionLib.LamLou

end
