/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

/-!
# The standing setting of Lam–Lou, §1.1, for parabolic operators

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.1
(pp. 3–4): "Let `Ω` be a bounded domain in `ℝ^N` with smooth boundary `∂Ω` [...]. For `T > 0`,
define `Ω_T = Ω × (0, T]`, `Ω̄_T = Ω̄ × [0, T]`, `SΩ_T = ∂Ω × (0, T]`, `PΩ_T = Ω̄_T \ Ω_T`.
Consider the linear parabolic operator in non-divergence form with continuous coefficients
(1.1) [...] In this chapter, we assume `a^{ij}, b^i, c ∈ C^0(Ω̄_T)` and the uniform ellipticity
condition; i.e. there exists some constant `λ_0 > 0` such that (1.3)
`λ_0 |ξ|² ≤ a^{ij}(x, t) ξ_i ξ_j` for all `ξ ∈ ℝ^N`, `(x, t) ∈ Ω_T`."

## Main definitions

* `ReactionDiffusionLib.LamLou.IsParabolicSetting`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.1,
  (1.1), (1.3), pp. 3–4.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE

/-- **Lam–Lou, §1.1 (pp. 3–4), the standing setting without boundary operator.** Points of
`ℝ^N × ℝ` are `X = (x, t)`; `Ω_T = Ω × (0, T]`, `Ω̄_T = Ω̄ × [0, T]`:
* `Ω` is a bounded domain (open, connected) with smooth boundary (`IsSmoothConnectedDomain`);
* `T > 0`;
* `a^{ij}, b^i, c ∈ C^0(Ω̄_T)`;
* uniform ellipticity (1.3): some `λ_0 > 0` with `λ_0 |ξ|² ≤ a^{ij}(x, t) ξ_i ξ_j` for all `ξ`
  and all `(x, t) ∈ Ω_T`. -/
def IsParabolicSetting {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  IsSmoothConnectedDomain Ω ∧ 0 < T ∧
    ContinuousOn a (closure Ω ×ˢ Set.Icc 0 T) ∧ ContinuousOn b (closure Ω ×ˢ Set.Icc 0 T) ∧
    ContinuousOn c (closure Ω ×ˢ Set.Icc 0 T) ∧
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j

end ReactionDiffusionLib.LamLou

end
