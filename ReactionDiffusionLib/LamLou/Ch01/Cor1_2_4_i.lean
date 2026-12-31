/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
import ReactionDiffusionLib.Proof.LamLou_1_2_4_i

/-!
# Monotone iteration: monotonicity in time (Lam–Lou, Corollary 1.2.4, first part)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Corollary
1.2.4 (Monotone iteration method due to D. Sattinger) (p. 11). In the book: let
`f = f(x, u, p)` be independent of `t`, and let
`u ∈ C^{2,1}(Ω_T) ∩ C^{1,0}(Ω̄ × (0, T]) ∩ C(Ω̄_T)` be a classical solution of
`u_t + L u = f(x, u, Du)` whose initial value `u_0(x)` is a subequilibrium (resp.
superequilibrium) in the generalized sense. Then `t ↦ u(x, t)` is nondecreasing (resp.
nonincreasing) for every `x ∈ Ω`. Moreover, when `T = ∞`, `sup_{t≥0} ‖u(·, t)‖_{L^∞(Ω)} < +∞`
and `limsup_{t→∞} ‖f(·, u(·, t), Du(·, t))‖_{L^∞(Ω)} < +∞`, the limit
`u_∞(x) := lim_{t→∞} u(x, t)` exists in `C(Ω̄)`, `u_∞ ∈ W^{2,p}(Ω)` satisfies `B u_∞ = 0` in the
classical sense, and `u_∞` is a strong solution of (1.16) `L u_∞ = f(x, u_∞, Du_∞)` in `Ω`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_cor_1_2_4_i`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Corollary 1.2.4, p. 11.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Corollary 1.2.4, first part** (p. 11). Coefficients independent of time (forced by
the proof, which compares `u(·, · + t_0)` with `u`): the elliptic standing setting
`IsObliqueEllipticSetting`; `f = f(x, s, ξ)` with the regularity of §1.2 as in Corollary 1.2.1,
including the bound of `∂_s f` from above on `Ω̄ × [−M, M] × ℝ^N` for every `M`, uniformly in `ξ`
(an additional hypothesis; the book assumes only that `f` is `C¹`). `T > 0` finite (the case
`T = ∞` follows by applying this to every finite `T`). Classical solution of (1.13): classical
sub- and supersolution in `Ω_T` and `B u = 0` on `SΩ_T` classically with
`u ∈ C^{1,0}(Ω̄ × (0, T])`. `u_0 = u(·, 0)`. Conclusion: `t ↦ u(x, t)` nondecreasing (resp.
nonincreasing) on `[0, T]` for every `x ∈ Ω`. -/
theorem lamlou_cor_1_2_4_i {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {f : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) => f z.1 z.2.1 z.2.2)
      (closure Ω ×ˢ univ))
    (hf_diff : ∀ x ∈ closure Ω,
      Differentiable ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin N) => f x q.1 q.2))
    (hf_C1 : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) =>
        fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin N) => f z.1 q.1 q.2) z.2)
      (closure Ω ×ˢ univ))
    (hf_s : ∀ M : ℝ, ∃ K : ℝ, ∀ x ∈ closure Ω, ∀ s ∈ Icc (-M) M,
      ∀ ξ : EuclideanSpace ℝ (Fin N), deriv (fun σ => f x σ ξ) s ≤ K)
    {T : ℝ} (hT : 0 < T) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hu_sol : IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T)
        (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
        (fun X s q => f X.1 s q) u ∧
      IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T)
        (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
        (fun X s q => f X.1 s q) u ∧
      IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T)
        (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) u ∧
      IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T)
        (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) u) :
    (IsObliqueGenSubequilibrium Ω a b c p p0 f (fun x => u (x, 0)) →
      ∀ x ∈ Ω, MonotoneOn (fun t => u (x, t)) (Icc 0 T)) ∧
    (IsObliqueGenSuperequilibrium Ω a b c p p0 f (fun x => u (x, 0)) →
      ∀ x ∈ Ω, AntitoneOn (fun t => u (x, t)) (Icc 0 T)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_cor_1_2_4_i
      hset hf_cont hf_diff hf_C1 hf_s hT hu_cont hu_sol
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
