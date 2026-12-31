/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import ReactionDiffusionLib.LamLou.Ch01.ParabolicOp
public import ReactionDiffusionLib.LamLou.Ch04.IsC21UpToBoundary
import ReactionDiffusionLib.LamLou.Internal.Ch05b.Stationary

/-!
# Lam–Lou, Corollary 5.1.9 (internal proof in the form of the statement)

In the book: suppose (5.7) has a unique positive equilibrium `θ`, globally asymptotically
stable among all nonnegative, nontrivial solutions of (5.1) [...]. Then 1. `θ(x) ≥ θ̲(x)` in
`Ω` for every nonnegative subequilibrium `θ̲`; 2. `θ(x) ≤ θ̄(x)` in `Ω` for every positive
superequilibrium `θ̄`; in both items classical and generalized ones are allowed.

`lamlou_cor_5_1_9_internal` has the binders and the statement of
`ReactionDiffusionLib.LamLou.lamlou_cor_5_1_9` (not imported). Route: if `θ̲ ≡ 0` in `Ω` the claim
is `0 ≤ θ`. Otherwise the solution `u` with `u(·, 0) = θ̲` (given by the hypothesis) satisfies
`θ̲ ≤ u(·, t)` for all `t` by comparison with the stationary subequilibrium
(`Ch05b.le_of_subequilibrium_of_supersolution`; the book uses the monotonicity of Proposition
5.1.6, which gives the same inequality), and `u(·, t) → θ`. Symmetrically for `θ̄` (`θ̄ > 0`, so the
solution is nontrivial). The uniqueness hypothesis and the equilibrium property of `θ` are not
used.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.lamlou_cor_5_1_9_internal`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

/-- **Lam–Lou, Corollary 5.1.9** (p. 98), in the form of the statement `lamlou_cor_5_1_9`. -/
theorem lamlou_cor_5_1_9_internal {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {α : ℝ≥0} (_hα : 0 < α) (_hα1 : α < 1)
    (_ha : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K α (fun x => a x i j) Ω)
    (_hb : ∃ K : ℝ≥0, HolderOnWith K α b Ω) (_hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (_hp : ContinuousOn p (closure Ω) ∧ ContDiffOn ℝ 1 p Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p) Ω)
    (_hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p0 x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p0) Ω)
    {F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {β : ℝ} (hβ : 0 < β ∧ β < 1)
    (hF : ∀ R : ℝ, ∃ C₁ : ℝ, ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ∀ s₁ ∈ Icc 0 R, ∀ s₂ ∈ Icc 0 R,
      |F x₁ s₁ - F x₂ s₂| ≤ C₁ * (‖x₁ - x₂‖ ^ β + |s₁ - s₂|))
    {θ : EuclideanSpace ℝ (Fin N) → ℝ}
    (_hθ : (IsObliqueClassicalSubequilibrium Ω a b c p p0 (fun x s
        _ => F x s) θ ∧
        IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) θ))
    (hθ_pos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ x)
    (_hθ_unique : ∀ θ' : EuclideanSpace ℝ (Fin N) → ℝ,
      (IsObliqueClassicalSubequilibrium Ω a b c p p0
        (fun x s _ => F x s) θ' ∧
        IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) θ') →
      (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ' x) → ∀ x ∈ Ω, θ' x = θ x)
    (hθ_gas : (∀ u₀ : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn u₀ (closure Ω) →
      (∀ x ∈ closure Ω, 0 ≤ u₀ x) → (∃ x ∈ Ω, u₀ x ≠ 0) →
      ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, ((∀ X ∈ closure Ω ×ˢ Ici 0, 0 ≤ u X) ∧
          ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 < T →
            IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X
                => c X.1) (fun X s _ => F X.1 s) u ∧
            IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun
                X => c X.1) (fun X s _ => F X.1 s) u ∧
            IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
                p0 X.1) (fun _ => 0) u ∧
            IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X
                => p0 X.1) (fun _ => 0) u) ∧
        ∀ x ∈ closure Ω, u (x, 0) = u₀ x) ∧
    ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, ((∀ X ∈ closure Ω ×ˢ Ici 0, 0 ≤ u X) ∧
        ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 < T →
          IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X =>
              c X.1) (fun X s _ => F X.1 s) u ∧
          IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X
              => c X.1) (fun X s _ => F X.1 s) u ∧
          IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
              p0 X.1) (fun _ => 0) u ∧
          IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X =>
              p0 X.1) (fun _ => 0) u) →
      ((∀ x ∈ closure Ω, 0 ≤ u (x, 0)) ∧ ∃ x ∈ Ω, u (x, 0) ≠ 0) →
      TendstoUniformlyOn (fun t x => u (x, t)) θ atTop Ω) :
    (∀ θl : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn θl (closure Ω) → (∀ x ∈ closure Ω, 0 ≤ θl x)
        →
      (IsObliqueClassicalSubequilibrium Ω a b c p p0 (fun x s _ => F x s) θl ∨
        IsObliqueGenSubequilibrium Ω a b c p p0 (fun x s _ => F x s) θl) →
      ∀ x ∈ Ω, θl x ≤ θ x) ∧
    (∀ θu : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn θu (closure Ω) → (∀ x ∈ closure Ω, 0 < θu x)
        →
      (IsObliqueClassicalSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) θu ∨
        IsObliqueGenSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) θu) →
      ∀ x ∈ Ω, θ x ≤ θu x) := by
  have hΩ := hset.1
  have hne : Ω.Nonempty := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  obtain ⟨hex, hconv⟩ := hθ_gas
  refine ⟨fun θl hθl_c hθl_nn hθl => ?_, fun θu hθu_c hθu_pos hθu => ?_⟩
  · by_cases htriv : ∀ x ∈ Ω, θl x = 0
    · intro x hx
      obtain ⟨δ, hδ, hδθ⟩ := hθ_pos
      rw [htriv x hx]
      linarith [hδθ x hx]
    push Not at htriv
    obtain ⟨x₁, hx₁, hx₁ne⟩ := htriv
    obtain ⟨u, ⟨hnn, hcont, hsol⟩, hu0⟩ := hex θl hθl_c hθl_nn ⟨x₁, hx₁, hx₁ne⟩
    have hlim := hconv u ⟨hnn, hcont, hsol⟩ ⟨fun x hx => by rw [hu0 x hx]; exact hθl_nn x hx,
      x₁, hx₁, by rw [hu0 x₁ (subset_closure hx₁)]; exact hx₁ne⟩
    intro x hx
    have hle : ∀ t : ℝ, 0 < t → θl x ≤ u (x, t) := fun t ht => by
      obtain ⟨-, h2, -, h4⟩ := hsol t ht
      have := le_of_subequilibrium_of_supersolution hset hβ.1 hF ht
        (fun X hX => hnn X ⟨subset_closure hX.1, hX.2.1.le⟩)
        (hcont.mono (prod_mono subset_rfl Icc_subset_Ici_self)) h2 h4 hθl_c hθl_nn hθl
        (fun y hy => (hu0 y (subset_closure hy)).ge) (x, t) ⟨subset_closure hx, ht.le, le_rfl⟩
      simpa using this
    exact ge_of_tendsto (hlim.tendsto_at hx) ((eventually_gt_atTop 0).mono hle)
  · have hθu_nn : ∀ x ∈ closure Ω, 0 ≤ θu x := fun x hx => (hθu_pos x hx).le
    obtain ⟨x₁, hx₁⟩ := hne
    have hx₁ne : θu x₁ ≠ 0 := (hθu_pos x₁ (subset_closure hx₁)).ne'
    obtain ⟨u, ⟨hnn, hcont, hsol⟩, hu0⟩ := hex θu hθu_c hθu_nn ⟨x₁, hx₁, hx₁ne⟩
    have hlim := hconv u ⟨hnn, hcont, hsol⟩ ⟨fun x hx => by rw [hu0 x hx]; exact hθu_nn x hx,
      x₁, hx₁, by rw [hu0 x₁ (subset_closure hx₁)]; exact hx₁ne⟩
    intro x hx
    have hle : ∀ t : ℝ, 0 < t → u (x, t) ≤ θu x := fun t ht => by
      obtain ⟨h1, -, h3, -⟩ := hsol t ht
      have := le_of_subsolution_of_superequilibrium hset hβ.1 hF ht
        (fun X hX => hnn X ⟨subset_closure hX.1, hX.2.1.le⟩)
        (hcont.mono (prod_mono subset_rfl Icc_subset_Ici_self)) h1 h3 hθu_c hθu_nn hθu
        (fun y hy => (hu0 y (subset_closure hy)).le) (x, t) ⟨subset_closure hx, ht.le, le_rfl⟩
      simpa using this
    exact le_of_tendsto (hlim.tendsto_at hx) ((eventually_gt_atTop 0).mono hle)

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
