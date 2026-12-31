/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
import ReactionDiffusionLib.Proof.LamLou_1_2_1_v2

/-!
# Comparison principle (Lam–Lou, Corollary 1.2.1), with `v ∈ C^{1,0}`

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.2
(pp. 9–10). The book considers the semilinear parabolic problem (1.13),
`u_t + L u = f(x, t, u, Du)` in `Ω_T`, `B u = 0` on `SΩ_T`, with `L` a non-divergence form
operator with continuous coefficients, `B` the oblique boundary operator, and `f(x, t, s, p)`
of class `C^α` in `x`, `C^{α/2}` in `t` (`α ∈ (0, 1)`) and `C¹` in `(s, p)`.
Corollary 1.2.1 (p. 10): let `u, v ∈ C(Ω̄_T)` satisfy (1.14),
`u_t + L u ≤ f(x, t, u, Du)` and `v_t + L v ≥ f(x, t, v, Dv)` in `Ω_T`, with `B(u − v) ≤ 0` on
`SΩ_T` in the generalized sense; if `u(x, 0) ≤ v(x, 0)` in `Ω`, then `u ≤ v` in `Ω_T`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_cor_1_2_1_v2`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  (1.13), p. 9; Corollary 1.2.1, (1.14), p. 10; Problem 1.4.2, p. 28.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Corollary 1.2.1** (p. 10). Standing assumptions of §§1.1–1.2:
`IsParabolicObliqueSetting`; `f` continuous on `Ω̄_T × ℝ × ℝ^N` and `C¹` in `(s, p)` with
`D_{(s,p)} f` continuous on `Ω̄_T × ℝ × ℝ^N` (the Hölder continuity in `(x, t)` is not assumed:
weaker hypothesis). In addition `∂_s f` is bounded above on `Ω̄_T × [−M, M] × ℝ^N` for every
`M`, uniformly in the gradient variable `p` (a deviation: the route of Problem 1.4.2(a),
reduction to `f` decreasing in `u` by `e^{−Kt}`, uses it, because the gradients of the touching
functions are not a priori bounded; the statement with `f` only `C¹` in `(s, p)` is not
formalized here). `u` is a generalized subsolution and `v` a generalized supersolution in
`Ω_T`; "`B(u − v) ≤ 0` in `SΩ_T` in the generalized sense" is the boundary part of
Definition 1.1.1(5) for `w = u − v` (`IsParabolicGenBoundarySubsolution`, `g = 0`).
In addition `v ∈ C^{1,0}(Ω̄ × (0, T])` (`hv_C10`): there is `Dv`, continuous on
`Ω̄ × (0, T]`, which is the derivative of `v(·, t)` at `x` for every `(x, t) ∈ Ω × (0, T]` (the
encoding of `C^{1,0}` in `IsParabolicClassicalBoundarySubsolution`, with `I = (0, T]` as in
Corollary 1.2.4). -/
theorem lamlou_cor_1_2_1_v2 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn
      (fun z : (EuclideanSpace ℝ (Fin N) × ℝ) × ℝ × EuclideanSpace ℝ (Fin N) => f z.1 z.2.1 z.2.2)
      ((closure Ω ×ˢ Icc 0 T) ×ˢ univ))
    (hf_diff : ∀ X ∈ (closure Ω ×ˢ Icc 0 T),
      Differentiable ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin N) => f X q.1 q.2))
    (hf_C1 : ContinuousOn
      (fun z : (EuclideanSpace ℝ (Fin N) × ℝ) × ℝ × EuclideanSpace ℝ (Fin N) =>
        fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin N) => f z.1 q.1 q.2) z.2)
      ((closure Ω ×ˢ Icc 0 T) ×ˢ univ))
    (hf_s : ∀ M : ℝ, ∃ K : ℝ, ∀ X ∈ (closure Ω ×ˢ Icc 0 T), ∀ s ∈ Icc (-M) M,
      ∀ ξ : EuclideanSpace ℝ (Fin N), deriv (fun σ => f X σ ξ) s ≤ K)
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hv_cont : ContinuousOn v (closure Ω ×ˢ Icc 0 T))
    (hv_C10 : ∃ Dv : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
      ContinuousOn Dv (closure Ω ×ˢ Ioc 0 T) ∧
        ∀ X ∈ (Ω ×ˢ Ioc 0 T), HasFDerivAt (fun y => v (y, X.2)) (Dv X) X.1)
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c f u)
    (hv : IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) a b c f v)
    (hB : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T) (closure Ω ×ˢ Icc 0 T) p p0
      (fun _ => 0) (fun X => u X - v X))
    (h0 : ∀ x ∈ Ω, u (x, 0) ≤ v (x, 0)) :
    ∀ X ∈ (Ω ×ˢ Ioc 0 T), u X ≤ v X :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_cor_1_2_1_v2
      hset hf_cont hf_diff hf_C1 hf_s hu_cont hv_cont hv_C10 hu hv hB h0
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
