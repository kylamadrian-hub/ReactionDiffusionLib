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
import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Sattinger

/-!
# Provider of Lam–Lou, Corollary 1.2.4, first part

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_cor_1_2_4_i`. Exports
`ReactionDiffusionLib.Proof.lamlou_cor_1_2_4_i` with exactly the type of that statement.

Proof: comparison of `u(·, 0)` with `u` and of `u` with `u(·, · + τ)` through the comparison
core with mixed local data (touching functions for the equilibrium, classical `C^{1,0}` data for
`u` and its time translate); the gradient of `u(·, t)` is bounded on `Ω̄ × [t₁, T]`, `t₁ > 0`
(`Internal.Ch01Cmp.monotoneOn_of_subequilibrium`, `antitoneOn_of_superequilibrium`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Corollary 1.2.4, first part, p. 11.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

/-- **Lam–Lou, Corollary 1.2.4, first part** (provider). -/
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
    (_hf_C1 : ContinuousOn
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
      ∀ x ∈ Ω, AntitoneOn (fun t => u (x, t)) (Icc 0 T)) := by
  obtain ⟨hsub, hsup, hBsub, hBsup⟩ := hu_sol
  exact ⟨fun heq => monotoneOn_of_subequilibrium hset hf_cont hf_diff hf_s hT hu_cont hsub hsup
      hBsub hBsup heq,
    fun heq => antitoneOn_of_superequilibrium hset hf_cont hf_diff hf_s hT hu_cont hsub hsup
      hBsub hBsup heq⟩

end ReactionDiffusionLib.Proof

end
