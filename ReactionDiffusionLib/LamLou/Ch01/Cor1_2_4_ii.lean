/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import ReactionDiffusionLib.Proof.LamLou_1_2_4_ii

/-!
# Monotone iteration: convergence to an equilibrium (Lam–Lou, Corollary 1.2.4, second part)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Corollary
1.2.4 (Monotone iteration method due to D. Sattinger) (p. 11). In the book: let
`f = f(x, u, p)` not depend on `t`, and let
`u ∈ C^{2,1}(Ω_T) ∩ C^{1,0}(Ω̄ × (0, T]) ∩ C(Ω̄_T)` be a classical solution of
`u_t + L u = f(x, u, Du)` whose initial value `u_0` is a generalized subequilibrium (resp.
superequilibrium). Then `t ↦ u(x, t)` is nondecreasing (resp. nonincreasing) for each `x ∈ Ω`.
The second part: if moreover `T = ∞`, `sup_{t≥0} ‖u(·, t)‖_{L^∞(Ω)} < +∞` and
`limsup_{t→∞} ‖f(·, u(·, t), Du(·, t))‖_{L^∞(Ω)} < +∞`, then `u(·, t)` converges in `C(Ω̄)` to
`u_∞(x) := lim_{t→∞} u(x, t)`, and `u_∞ ∈ W^{2,p}(Ω)` satisfies `B u_∞ = 0` classically and is
a strong solution of (1.16) `L u_∞ = f(x, u_∞, Du_∞)` in `Ω`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_cor_1_2_4_ii`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Corollary 1.2.4, (1.16), p. 11.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Filter

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Corollary 1.2.4, second part** (p. 11). `T = ∞`: `u ∈ C(Ω̄ × [0, ∞))` is a classical
solution on `Ω_T` for every finite `T > 0`; `u_0` is a generalized sub- or superequilibrium; the
two bounds (`limsup < ∞` as eventual boundedness, `‖·‖_{L^∞(Ω)}` as the supremum over `Ω` of a
continuous function). Conclusion: a limit `u_∞ ∈ C(Ω̄)` with `u(·, t) → u_∞` uniformly on `Ω̄`,
`u_∞` differentiable in `Ω` (so that `Du_∞` in `f(x, u_∞, Du_∞)` is the classical gradient), and
`u_∞` a strong solution of (1.16) with `B u_∞ = 0` classically (see
`IsObliqueStrongSolution`: `u_∞ ∈ W^{2,q}(Ω)` for all `1 < q < ∞`).

Two deviations from the printed statement:
* `p` and `p^0` are `C¹` on `∂Ω`: each agrees on
  `∂Ω` with a `C¹` function on `ℝ^N`. Since `∂Ω` is a compact smooth hypersurface, this is the
  same as `C¹` on the manifold `∂Ω` (extend by the nearest-point projection on a tubular
  neighbourhood and a cut-off), and the values of `p, p^0` off `∂Ω` play no role. Reason: with
  only a modulus of continuity (or Hölder continuity) of `p^0` the conclusion can fail (example:
  unit disk, `∂_n U = −ψ` with `ψ ∈ C^α` only; then `U ∉ W^{2,q}` for `q > 2/(1 − α)`), and
  the `W^{2,q}` estimates up to the boundary (Agmon–Douglis–Nirenberg `L^q` theory) assume
  `C¹` coefficients in the boundary operator (Lipschitz coefficients also suffice).
* The bound of `∂_s f` from above on `Ω̄ × [−M, M] × ℝ^N` for every `M`, uniformly in `ξ`, as in
  the first part: the proof goes through the monotonicity of the first part. The version with
  `f` only `C¹` is left open here. -/
theorem lamlou_cor_1_2_4_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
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
    (hp_C1 : ∃ P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 1 P ∧ EqOn p P (frontier Ω))
    (hp0_C1 : ∃ P0 : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 P0 ∧ EqOn p0 P0 (frontier Ω))
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu_cont : ContinuousOn u (closure Ω ×ˢ Ici 0))
    (hu_sol : ∀ T : ℝ, 0 < T →
      IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T)
          (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
          (fun X s q => f X.1 s q) u ∧
        IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T)
          (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
          (fun X s q => f X.1 s q) u ∧
        IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T)
          (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) u ∧
        IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T)
          (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) u)
    (h0 : IsObliqueGenSubequilibrium Ω a b c p p0 f (fun x => u (x, 0)) ∨
      IsObliqueGenSuperequilibrium Ω a b c p p0 f (fun x => u (x, 0)))
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, |u (x, t)| ≤ M)
    (hfbdd : ∃ M t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, t₁ ≤ t → ∀ x ∈ Ω,
      |f x (u (x, t)) (gradient (fun y => u (y, t)) x)| ≤ M) :
    ∃ uinf : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn uinf (closure Ω) ∧
      TendstoUniformlyOn (fun t x => u (x, t)) uinf atTop (closure Ω) ∧
      (∀ x ∈ Ω, DifferentiableAt ℝ uinf x) ∧
      IsObliqueStrongSolution Ω a b c p p0 uinf
        (fun x => f x (uinf x) (gradient uinf x)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_cor_1_2_4_ii
      hset hf_cont hf_diff hf_C1 hf_s hp_C1 hp0_C1 hu_cont hu_sol h0 hbdd hfbdd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
