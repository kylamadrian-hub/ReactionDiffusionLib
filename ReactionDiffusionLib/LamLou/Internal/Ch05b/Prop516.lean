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
public import ReactionDiffusionLib.LamLou.Internal.Ch05b.Compare

/-!
# Lam–Lou, Proposition 5.1.6, first part (internal proof in the form of the statement)

In the book: if `u ∈ C^{2,1}(Ω_T) ∩ C^{1,0}(Ω̄ × (0, T]) ∩ C(Ω̄_T)` is a classical solution of
(5.1) whose initial value `u_0` is a superequilibrium (resp. subequilibrium) in the generalized
sense, then `u` is nonincreasing (resp. nondecreasing) in `t`.

`lamlou_prop_5_1_6_i_internal` has the binders and the statement of
`ReactionDiffusionLib.LamLou.lamlou_prop_5_1_6_i` (not imported). Route: Corollary 1.2.4(1)
(comparison of `u(·, · + τ)` with `u`), in the form of `Ch05b.Compare` for nonlinearities that are
only one-sided Lipschitz in `s`, applied to the truncation `F̃(x, s) = F(x, max(s, 0))` (`x ∈ Ω`),
which agrees with `F` along the nonnegative solution and satisfies the one-sided Lipschitz bound
on every `[−M, M]` by (5.4) on `[0, M]`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.lamlou_prop_5_1_6_i_internal`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

open Classical in
/-- The truncation `F̃(x, s) = F(x, max(s, 0))` for `x ∈ Ω`, `0` outside `Ω`, as a nonlinearity
independent of the gradient. -/
@[expose] noncomputable def truncF (Ω : Set E) (F : E → ℝ → ℝ) : E → ℝ → E → ℝ :=
  fun x s _ => if x ∈ Ω then F x (max s 0) else 0

theorem truncF_indep (Ω : Set E) (F : E → ℝ → ℝ) (x : E) (s : ℝ) (q q' : E) :
    truncF Ω F x s q = truncF Ω F x s q' := rfl

theorem truncF_of_mem {Ω : Set E} {F : E → ℝ → ℝ} {x : E} (hx : x ∈ Ω) {s : ℝ} (hs : 0 ≤ s)
    (q : E) : truncF Ω F x s q = F x s := by
  simp [truncF, hx, max_eq_left hs]

/-- (5.4) on `[0, M]` gives the one-sided Lipschitz bound of `F̃` on `[−M, M]`. -/
theorem truncF_lip {Ω : Set E} {F : E → ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hF : ∀ R : ℝ, ∃ C₁ : ℝ, ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ∀ s₁ ∈ Icc 0 R, ∀ s₂ ∈ Icc 0 R,
      |F x₁ s₁ - F x₂ s₂| ≤ C₁ * (‖x₁ - x₂‖ ^ β + |s₁ - s₂|)) :
    ∀ M : ℝ, ∃ K : ℝ, ∀ x ∈ closure Ω, ∀ q : E, ∀ s₁ ∈ Icc (-M) M,
      ∀ s₂ ∈ Icc (-M) M, s₂ ≤ s₁ → truncF Ω F x s₁ q - truncF Ω F x s₂ q ≤ K * (s₁ - s₂) := by
  intro M
  obtain ⟨C₁, hC₁⟩ := hF M
  refine ⟨max C₁ 0, fun x _ q s₁ hs₁ s₂ hs₂ hle => ?_⟩
  have hM : 0 ≤ M := by linarith [hs₁.1, hs₁.2]
  have hK : 0 ≤ max C₁ 0 := le_max_right _ _
  by_cases hx : x ∈ Ω
  · simp only [truncF, hx, ite_true]
    have h1 : max s₁ 0 ∈ Icc 0 M := ⟨le_max_right _ _, max_le hs₁.2 hM⟩
    have h2 : max s₂ 0 ∈ Icc 0 M := ⟨le_max_right _ _, max_le hs₂.2 hM⟩
    have h := hC₁ x hx x hx _ h1 _ h2
    rw [sub_self, norm_zero, Real.zero_rpow hβ.ne', zero_add] at h
    have hmm : max s₂ 0 ≤ max s₁ 0 := max_le_max hle le_rfl
    have hd : max s₁ 0 - max s₂ 0 ≤ s₁ - s₂ := by
      have := abs_max_sub_max_le_abs s₁ s₂ 0
      rw [abs_of_nonneg (sub_nonneg.2 hle)] at this
      exact (le_abs_self _).trans this
    rw [abs_of_nonneg (sub_nonneg.2 hmm)] at h
    calc F x (max s₁ 0) - F x (max s₂ 0) ≤ |F x (max s₁ 0) - F x (max s₂ 0)| := le_abs_self _
      _ ≤ C₁ * (max s₁ 0 - max s₂ 0) := h
      _ ≤ max C₁ 0 * (max s₁ 0 - max s₂ 0) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 hmm)
      _ ≤ max C₁ 0 * (s₁ - s₂) := mul_le_mul_of_nonneg_left hd hK
  · simp only [truncF, hx, ite_false, sub_self]
    exact mul_nonneg hK (sub_nonneg.2 hle)

variable {Ω : Set E} {F : E → ℝ → ℝ} {S : Set (E × ℝ)}
  {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ} {u : E × ℝ → ℝ}

theorem isParabolicClassicalSubsolution_truncF (hSΩ : ∀ X ∈ S, X.1 ∈ Ω)
    (hu : ∀ X ∈ S, 0 ≤ u X)
    (h : IsParabolicClassicalSubsolution S a b c (fun X s _ => F X.1 s) u) :
    IsParabolicClassicalSubsolution S a b c (fun X s q => truncF Ω F X.1 s q) u := by
  intro X₀ hX₀
  obtain ⟨V, hV, θ, hθ, heq, hineq⟩ := h X₀ hX₀
  have h0 : θ X₀ = u X₀ := heq ⟨hV, hX₀⟩
  refine ⟨V, hV, θ, hθ, heq, ?_⟩
  dsimp only at hineq ⊢
  rw [h0, truncF_of_mem (hSΩ X₀ hX₀) (hu X₀ hX₀)]
  rwa [h0] at hineq

theorem isParabolicClassicalSupersolution_truncF (hSΩ : ∀ X ∈ S, X.1 ∈ Ω)
    (hu : ∀ X ∈ S, 0 ≤ u X)
    (h : IsParabolicClassicalSupersolution S a b c (fun X s _ => F X.1 s) u) :
    IsParabolicClassicalSupersolution S a b c (fun X s q => truncF Ω F X.1 s q) u := by
  intro X₀ hX₀
  obtain ⟨V, hV, θ, hθ, heq, hineq⟩ := h X₀ hX₀
  have h0 : θ X₀ = u X₀ := heq ⟨hV, hX₀⟩
  refine ⟨V, hV, θ, hθ, heq, ?_⟩
  dsimp only at hineq ⊢
  rw [h0, truncF_of_mem (hSΩ X₀ hX₀) (hu X₀ hX₀)]
  rwa [h0] at hineq

variable {a' : E → Matrix (Fin N) (Fin N) ℝ} {b' p : E → E} {c' p0 : E → ℝ} {g : E → ℝ}

theorem isObliqueGenSubequilibrium_truncF (hg : ∀ x ∈ closure Ω, 0 ≤ g x)
    (h : IsObliqueGenSubequilibrium Ω a' b' c' p p0 (fun x s _ => F x s) g) :
    IsObliqueGenSubequilibrium Ω a' b' c' p p0 (truncF Ω F) g := by
  intro x₀ hx₀
  obtain ⟨V, hV, hxV, φ, hφ, hle, heq, hint, hbd⟩ := h x₀ hx₀
  refine ⟨V, hV, hxV, φ, hφ, hle, heq, fun hxΩ => ?_, hbd⟩
  rw [heq, truncF_of_mem hxΩ (hg x₀ hx₀)]
  have := hint hxΩ
  rwa [heq] at this

theorem isObliqueGenSuperequilibrium_truncF (hg : ∀ x ∈ closure Ω, 0 ≤ g x)
    (h : IsObliqueGenSuperequilibrium Ω a' b' c' p p0 (fun x s _ => F x s) g) :
    IsObliqueGenSuperequilibrium Ω a' b' c' p p0 (truncF Ω F) g := by
  intro x₀ hx₀
  obtain ⟨V, hV, hxV, φ, hφ, hle, heq, hint, hbd⟩ := h x₀ hx₀
  refine ⟨V, hV, hxV, φ, hφ, hle, heq, fun hxΩ => ?_, hbd⟩
  rw [heq, truncF_of_mem hxΩ (hg x₀ hx₀)]
  have := hint hxΩ
  rwa [heq] at this

/-- **Lam–Lou, Proposition 5.1.6, first part** (p. 97), in the form of the statement
`lamlou_prop_5_1_6_i`. -/
theorem lamlou_prop_5_1_6_i_internal {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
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
    {T : ℝ} (hT : 0 < T) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : (∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ u X) ∧
      ContinuousOn u (closure Ω ×ˢ Icc 0 T) ∧
      IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X => c
          X.1) (fun X s _ => F X.1 s) u ∧
      IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X => c
          X.1) (fun X s _ => F X.1 s) u ∧
      IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X => p0
          X.1) (fun _ => 0) u ∧
      IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1) (fun X => p0
          X.1) (fun _ => 0) u) :
    (IsObliqueGenSuperequilibrium Ω a b c p p0 (fun x s _ => F x s) (fun x => u (x, 0)) →
      ∀ x ∈ Ω, AntitoneOn (fun t => u (x, t)) (Icc 0 T)) ∧
    (IsObliqueGenSubequilibrium Ω a b c p p0 (fun x s _ => F x s) (fun x => u (x, 0)) →
      ∀ x ∈ Ω, MonotoneOn (fun t => u (x, t)) (Icc 0 T)) := by
  obtain ⟨hnn, hcont, hsub, hsup, hBsub, hBsup⟩ := hu
  have hS : ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ u X := fun X hX =>
    hnn X ⟨subset_closure hX.1, hX.2.1.le, hX.2.2⟩
  have hSΩ : ∀ X ∈ Ω ×ˢ Ioc 0 T, X.1 ∈ Ω := fun X hX => hX.1
  have hg : ∀ x ∈ closure Ω, 0 ≤ u (x, 0) := fun x hx => hnn _ ⟨hx, le_rfl, hT.le⟩
  have hsub' := isParabolicClassicalSubsolution_truncF hSΩ hS hsub
  have hsup' := isParabolicClassicalSupersolution_truncF hSΩ hS hsup
  exact ⟨fun h => antitoneOn_of_superequilibrium_indep hset (truncF_indep Ω F)
      (truncF_lip hβ.1 hF) hT hcont hsub' hsup' hBsub hBsup
      (isObliqueGenSuperequilibrium_truncF hg h),
    fun h => monotoneOn_of_subequilibrium_indep hset (truncF_indep Ω F)
      (truncF_lip hβ.1 hF) hT hcont hsub' hsup' hBsub hBsup
      (isObliqueGenSubequilibrium_truncF hg h)⟩

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
