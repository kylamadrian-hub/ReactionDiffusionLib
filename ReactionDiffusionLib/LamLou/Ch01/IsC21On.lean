/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The class `C^{2,1}` on an open set of `ℝ^N × ℝ` (Lam–Lou, §1.1)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.1
(pp. 4–5), Definition 1.1.1: "We say that `u ∈ C^{2,1}(Ω_T)` satisfies ...", and the touching
functions "`ũ ∈ C^{2,1}(Ū)`" of Definition 1.1.1(3)–(6). `C^{2,1}` is the class of functions of
`(x, t)` with continuous `u`, `u_t`, `D_i u`, `D_{ij} u`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsC21On`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  1.1.1, pp. 4–5.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Definition 1.1.1 (pp. 4–5), the class `C^{2,1}(V)`** for an open set
`V ⊆ ℝ^N × ℝ` (points `X = (x, t)`): `θ`, `θ_t`, `D_i θ` and `D_{ij} θ` exist and are continuous
in `V`. Encoding:
* `V` is open;
* `θ` is `C¹` on `V` jointly in `(x, t)` (equivalent to continuity of `θ`, `θ_t`, `D_i θ` on the
  open set `V`, since continuous partial derivatives give a continuous Fréchet derivative);
* the spatial derivative `y ↦ D_x θ(y, t)` is differentiable at `x` for every `(x, t) ∈ V`;
* the spatial Hessian `(x, t) ↦ D_x² θ(x, t)` is continuous on `V`.
No second time derivative and no mixed derivative is required. -/
def IsC21On {N : ℕ} (V : Set (EuclideanSpace ℝ (Fin N) × ℝ))
    (θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  IsOpen V ∧ ContDiffOn ℝ 1 θ V ∧
    (∀ X ∈ V, DifferentiableAt ℝ (fderiv ℝ (fun y => θ (y, X.2))) X.1) ∧
    ContinuousOn (fun X => fderiv ℝ (fderiv ℝ (fun y => θ (y, X.2))) X.1) V

end ReactionDiffusionLib.LamLou

end
