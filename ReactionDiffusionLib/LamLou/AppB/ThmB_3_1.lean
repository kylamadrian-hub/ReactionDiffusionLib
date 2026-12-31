/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import ReactionDiffusionLib.LamLou.AppB.IsTotalCone
import ReactionDiffusionLib.Proof.LamLou_B_3_1

/-!
# Krein–Rutman theorem, weak form (Lam–Lou, Theorem B.3.1, p. 258)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Theorem B.3.1 (Krein and Rutman, weak form). In the book: let `X` be a real ordered Banach
space whose order is induced by the cone `K`, and let `T : X → X` be a compact linear operator
with `T(K) ⊂ K`. If `r = r(T) > 0` and `K` is a total cone, then some `x₀ ∈ K \ {0}` and
`f₀ ∈ K* \ {0}` satisfy `Tx₀ = rx₀` and `T*f₀ = rf₀`; here `T*` is the adjoint of `T` and `K*`
is the adjoint cone `K* = {f ∈ X* : f(x) ≥ 0 for all x ∈ K}`.

The same statement is printed as Theorem 1.3.3 (p. 14).

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_B_3_1`
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem B.3.1** (Krein and Rutman, weak form; p. 258). In the book: let
`X` be a real ordered Banach space whose order is induced by the cone `K`, and let `T : X → X`
be a compact linear operator with `T(K) ⊂ K`. If `r = r(T) > 0` and `K` is a total cone, then
some `x₀ ∈ K \ {0}` and `f₀ ∈ K* \ {0}` satisfy `Tx₀ = rx₀` and `T*f₀ = rf₀`; here `T*` is the
adjoint of `T` and `K*` is the adjoint cone `K* = {f ∈ X* : f(x) ≥ 0 for all x ∈ K}`.

Encoding.
* `X` is a real Banach space; "`K` is a total cone" (Definition B.2.1(2)) includes "`K` is a
  cone".
* A compact linear operator is bounded, so `T : X →L[ℝ] X` with `IsCompactOperator T`
  (bounded sets have relatively compact images).
* `r(T)` is the spectral radius (B.1), `lim ‖Tⁿ‖^{1/n}` with the operator norm:
  `gelfandRadius T` (`tendsto_gelfandRadius`).
* `X*` is the dual `StrongDual ℝ X = X →L[ℝ] ℝ`; the adjoint is `T*f = f ∘ T`. -/
theorem lamlou_thm_B_3_1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {K : Set X} {T : X →L[ℝ] X} (hT : IsCompactOperator T)
    (hTK : T '' K ⊆ K) (hr : 0 < gelfandRadius T) (hK : IsTotalCone K) :
    ∃ x₀ ∈ K \ {0}, ∃ f₀ ∈ {f : StrongDual ℝ X | ∀ x ∈ K, 0 ≤ f x} \ {0},
      T x₀ = gelfandRadius T • x₀ ∧ f₀.comp T = gelfandRadius T • f₀ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_B_3_1 hT hTK hr hK
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
