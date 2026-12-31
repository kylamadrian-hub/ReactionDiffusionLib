/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySupersolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Operator

/-!
# Provider of Lam–Lou, Remark 1.2.3

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_1_2_3`.
Exports `ReactionDiffusionLib.Proof.lamlou_rem_1_2_3` with exactly the type of that statement.

Proof: a time-independent `C²` function `(x, t) ↦ φ(x)` is `C^{2,1}` on `V × ℝ`
(`Internal.Ch01Gen.isC21On_comp_fst`), and for time-independent coefficients
`θ_t + L θ = −L φ` (`Internal.Ch01Gen.parabolicOp_comp_fst`). The classical boundary inequality
uses the continuous extension `Dθ` of the derivative; the generalized ones use the elliptic
touching functions `φ` lifted to `V × ℝ`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 1.2.3, p. 10.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Gen

/-- The classical boundary data of a time-independent function. -/
private theorem classicalBoundary_comp_fst {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) {θ : EuclideanSpace ℝ (Fin N) → ℝ} (hθ2 : ContDiffOn ℝ 2 θ Ω)
    (hθc : ContinuousOn θ (closure Ω))
    {Dθ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ}
    (hDc : ContinuousOn Dθ (closure Ω))
    (hDeq : Set.EqOn Dθ (fderiv ℝ θ) Ω) (T : ℝ) :
    ContinuousOn (fun X : EuclideanSpace ℝ (Fin N) × ℝ => θ X.1)
        (closure Ω ×ˢ Icc 0 T) ∧
      ContinuousOn (fun X : EuclideanSpace ℝ (Fin N) × ℝ => Dθ X.1)
        (closure Ω ×ˢ Icc 0 T) ∧
      ∀ X ∈ Ω ×ˢ Icc 0 T, HasFDerivAt (fun y => θ y) (Dθ X.1) X.1 := by
  refine ⟨hθc.comp continuousOn_fst fun X hX => hX.1,
    hDc.comp continuousOn_fst fun X hX => hX.1, fun X hX => ?_⟩
  rw [hDeq hX.1]
  exact ((hθ2.differentiableOn (by norm_num) _ hX.1).differentiableAt
    (hΩ.mem_nhds hX.1)).hasFDerivAt

/-- **Lam–Lou, Remark 1.2.3** (provider): classical/generalized sub- and super-equilibria of the
elliptic problem are, as time-independent functions, classical/generalized sub- and
supersolutions of the parabolic problem. -/
theorem lamlou_rem_1_2_3 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {θ : EuclideanSpace ℝ (Fin N) → ℝ} (T : ℝ) :
    (IsObliqueClassicalSubequilibrium Ω a b c p p0 f θ →
      IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T)
        (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
        (fun X s q => f X.1 s q) (fun X => θ X.1) ∧
      IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T)
        (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) (fun X => θ X.1)) ∧
    (IsObliqueClassicalSuperequilibrium Ω a b c p p0 f θ →
      IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T)
        (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
        (fun X s q => f X.1 s q) (fun X => θ X.1) ∧
      IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T)
        (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) (fun X => θ X.1)) ∧
    (IsObliqueGenSubequilibrium Ω a b c p p0 f θ →
      IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T)
        (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
        (fun X s q => f X.1 s q) (fun X => θ X.1) ∧
      IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T) (closure Ω ×ˢ Icc 0 T)
        (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) (fun X => θ X.1)) ∧
    (IsObliqueGenSuperequilibrium Ω a b c p p0 f θ →
      IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T)
        (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
        (fun X s q => f X.1 s q) (fun X => θ X.1) ∧
      IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Ioc 0 T) (closure Ω ×ˢ Icc 0 T)
        (fun X => p X.1)
        (fun X => p0 X.1) (fun _ => 0) (fun X => θ X.1)) := by
  have hC : ContDiffOn ℝ 2 θ Ω → IsC21On (Ω ×ˢ (univ : Set ℝ)) (fun X => θ X.1) :=
    isC21On_comp_fst hΩ
  refine ⟨fun ⟨hθ2, hθc, Dθ, hDc, hDeq, hint, hbd⟩ => ?_,
    fun ⟨hθ2, hθc, Dθ, hDc, hDeq, hint, hbd⟩ => ?_, fun hgen => ⟨?_, ?_⟩,
    fun hgen => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := classicalBoundary_comp_fst hΩ hθ2 hθc hDc hDeq T
    refine ⟨fun X₀ hX₀ => ⟨Ω ×ˢ univ, ⟨hX₀.1, mem_univ _⟩, fun X => θ X.1, hC hθ2,
      fun _ _ => rfl, ?_⟩, h1, fun X => Dθ X.1, h2, h3, fun X hX => hbd X.1 hX.1⟩
    rw [parabolicOp_comp_fst]
    exact hint X₀.1 hX₀.1
  · obtain ⟨h1, h2, h3⟩ := classicalBoundary_comp_fst hΩ hθ2 hθc hDc hDeq T
    refine ⟨fun X₀ hX₀ => ⟨Ω ×ˢ univ, ⟨hX₀.1, mem_univ _⟩, fun X => θ X.1, hC hθ2,
      fun _ _ => rfl, ?_⟩, h1, fun X => Dθ X.1, h2, h3, fun X hX => hbd X.1 hX.1⟩
    rw [parabolicOp_comp_fst]
    exact hint X₀.1 hX₀.1
  · intro X₀ hX₀
    obtain ⟨V, hV, hx₀V, φ, hφ, hle, heq, hL, -⟩ := hgen X₀.1 (subset_closure hX₀.1)
    refine ⟨V ×ˢ univ, ⟨hx₀V, mem_univ _⟩, fun X => φ X.1, isC21On_comp_fst hV hφ,
      fun X hX => hle X.1 ⟨hX.1.1, subset_closure hX.2.1⟩, heq, ?_⟩
    rw [parabolicOp_comp_fst]
    exact hL hX₀.1
  · intro X₀ hX₀
    obtain ⟨V, hV, hx₀V, φ, hφ, hle, heq, -, hB⟩ :=
      hgen X₀.1 (frontier_subset_closure hX₀.1)
    exact ⟨V ×ˢ univ, ⟨hx₀V, mem_univ _⟩, fun X => φ X.1, isC21On_comp_fst hV hφ,
      fun X hX => hle X.1 ⟨hX.1.1, hX.2.1⟩, heq, hB hX₀.1⟩
  · intro X₀ hX₀
    obtain ⟨V, hV, hx₀V, φ, hφ, hle, heq, hL, -⟩ := hgen X₀.1 (subset_closure hX₀.1)
    refine ⟨V ×ˢ univ, ⟨hx₀V, mem_univ _⟩, fun X => φ X.1, isC21On_comp_fst hV hφ,
      fun X hX => hle X.1 ⟨hX.1.1, subset_closure hX.2.1⟩, heq, ?_⟩
    rw [parabolicOp_comp_fst]
    exact hL hX₀.1
  · intro X₀ hX₀
    obtain ⟨V, hV, hx₀V, φ, hφ, hle, heq, -, hB⟩ :=
      hgen X₀.1 (frontier_subset_closure hX₀.1)
    exact ⟨V ×ˢ univ, ⟨hx₀V, mem_univ _⟩, fun X => φ X.1, isC21On_comp_fst hV hφ,
      fun X hX => hle X.1 ⟨hX.1.1, hX.2.1⟩, heq, hB hX₀.1⟩

end ReactionDiffusionLib.Proof

end
