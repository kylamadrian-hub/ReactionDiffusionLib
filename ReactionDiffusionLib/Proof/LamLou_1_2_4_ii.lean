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
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.Limit
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.Dim0
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.AverageCalc
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.InteriorHolder
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.C21
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting

/-!
# Provider of Lam–Lou, Corollary 1.2.4, second part

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_cor_1_2_4_ii`. Exports
`ReactionDiffusionLib.Proof.lamlou_cor_1_2_4_ii` with exactly the type of that statement.

Proof: for `N = 0`, `Internal.Ch01Lim.lamlou_cor_1_2_4_ii_dim_zero` (ODE argument). For `N ≥ 1`:
uniform interior `C^{1+α}` bounds of `u(·, s)` (`Internal.Ch01Lim.exists_interior_gradient_holder`,
interior parabolic `W^{1,2}_p` estimates and the parabolic Sobolev imbedding), then the
identification of the limit through the time averages `∫_t^{t+1} u(·, s) ds` and the elliptic
`W^{2,q}` theory (`Internal.Ch01Lim.limit_identification_of_interior`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Corollary 1.2.4, second part, p. 11.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Filter ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal
  ReactionDiffusionLib.LamLou.Internal.Ch01Lim

/-- **Lam–Lou, Corollary 1.2.4, second part** (p. 11): convergence of `u(·, t)` to a strong
solution `u_∞` of (1.16) with `B u_∞ = 0`. -/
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
    (_hf_C1 : ContinuousOn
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
        (fun x => f x (uinf x) (gradient uinf x)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact lamlou_cor_1_2_4_ii_dim_zero hset hf_cont hf_diff hf_s hu_cont hu_sol h0 hbdd
  have hΩo : IsOpen Ω := PrincipalEigen.setting_isOpen hset
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨Mf, t₁, ht₁, hMf⟩ := hfbdd
  have hC21 : IsC21On (Ω ×ˢ Ioi t₁) u :=
    Ch01Gen.IsC21On.mono (isC21On_of_classical hΩo fun T hT => (hu_sol T hT).1)
      (hΩo.prod isOpen_Ioi) (prod_mono le_rfl (Ioi_subset_Ioi ht₁.le))
  have hMX : ∀ X ∈ Ω ×ˢ Ioi t₁, |u X| ≤ M := fun X hX =>
    hM X.2 (ht₁.le.trans hX.2.le) X.1 hX.1
  have hFX : ∀ X ∈ Ω ×ˢ Ioi t₁,
      |parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1) u X| ≤ Mf := by
    intro X hX
    rw [parabolicOp_eq_of_classical hΩo (fun T hT => (hu_sol T hT).1)
      (fun T hT => (hu_sol T hT).2.1) ⟨hX.1, mem_Ioi.2 (ht₁.trans hX.2)⟩]
    exact hMf X.2 hX.2.le X.1 hX.1
  exact limit_identification_of_interior hset hN hf_cont hf_diff hf_s hp_C1 hp0_C1 hu_cont
    hu_sol h0 ⟨M, hM⟩ ⟨Mf, t₁, ht₁, hMf⟩ (s₀ := t₁) fun K hK hKΩ =>
      exists_interior_gradient_holder hset hN hp_C1 hC21 hMX hFX hK hKΩ

end ReactionDiffusionLib.Proof

end
