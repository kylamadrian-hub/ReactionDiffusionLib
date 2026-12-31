/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_1_3_20

/-!
# Monotonicity of `μ_1` in the drift on an interval (Lam–Lou, Lemma 1.3.20)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, p. 27: on the
one-dimensional domain `Ω = (0, L)`, the dependence of `μ_1` on the drift. Lemma 1.3.20, in the
book: let `μ_1` be the principal eigenvalue of `dψ'' + αψ' + cψ + μ_1 ψ = 0` in `(0, L)`,
`ψ'(0) = ψ'(L) = 0`; if `c(x)` is nonconstant and nonincreasing, then `∂μ_1/∂α > 0` for every
`α ∈ ℝ`. Proof: "Refer to [20, Lemma 5.2] or Lemma 8.3.7
in Chapter 8."

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_1_3_20`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 1.3.20,
  p. 27; Lemmas 8.3.6–8.3.7, p. 190.
-/

public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma 1.3.20** (p. 27). For `Ω = (0, L)`, in the book: let `μ_1` be the
principal eigenvalue of `dψ'' + αψ' + cψ + μ_1 ψ = 0` in `(0, L)`, `ψ'(0) = ψ'(L) = 0`; if
`c(x)` is nonconstant and nonincreasing, then `∂μ_1/∂α > 0` for every `α ∈ ℝ`.

Encoding.
* `N = 1`: `Ω = {x ∈ ℝ¹ : 0 < x_0 < L}`, `L > 0`. The problem is (1.23) with `a = d` (`d > 0`, the
  diffusion rate, as in (1.37)), `b = α` (drift), `c(x) = c(x_0)`, `p = n = −inwardUnitNormal Ω`
  (`ψ'(0) = ψ'(L) = 0` is `n · ∇ψ = 0` at both ends), `p^0 = 0`: `L ψ = −dψ'' − αψ' − cψ = μψ`.
* `c` continuous on `[0, L]` (the standing assumption of Chapter 1), nonincreasing on `(0, L)`,
  and nonconstant on `(0, L)`.
* `μ_1 = μ_1(α)`: any function with `μ_1(α)` the principal eigenvalue
  (`IsObliquePrincipalEigenvalue`) for every `α ∈ ℝ`. "`∂μ_1/∂α > 0`": `μ_1` is differentiable
  at every `α` and `deriv μ_1 α > 0`. -/
theorem lamlou_lem_1_3_20 {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : Ω = {x | 0 < x 0 ∧ x 0 < L})
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 L)) (hc_anti : AntitoneOn c (Set.Ioo 0 L))
    (hc_ne : ∃ x ∈ Set.Ioo 0 L, ∃ y ∈ Set.Ioo 0 L, c x ≠ c y)
    {μ1 : ℝ → ℝ}
    (hμ1 : ∀ α : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => α • EuclideanSpace.single 0 1) (fun x => c (x 0))
      (fun x => -inwardUnitNormal Ω x) 0 (μ1 α)) :
    ∀ α : ℝ, DifferentiableAt ℝ μ1 α ∧ 0 < deriv μ1 α :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_1_3_20 hL hd hΩ hc_cont hc_anti hc_ne hμ1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
