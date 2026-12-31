/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.VarDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Cut-off functions and bounds for the localization step (internal)

Smooth compactly supported functions are Lipschitz and bounded; products `ψ(x) ζ(t)` of such
functions are parabolically Hölder; their partial derivatives vanish off the topological
support. For `u ∈ C^{2,1}(U)` and a compact `K ⊆ U`, the functions `u`, `u_t`, `D u`, `D²u` are
bounded on `K`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.exists_lip_bdd`
* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.parHolderOn_mul_cutoff`
* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.exists_bounds_of_isC21On`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

open Set Metric Filter Topology ReactionDiffusionLib.ParabolicEmbedding

/-- A `C¹` function with compact support is Lipschitz and bounded. -/
theorem exists_lip_bdd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : F → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    ∃ L B : ℝ, 0 ≤ L ∧ (∀ x y, |ψ x - ψ y| ≤ L * ‖x - y‖) ∧ ∀ x, |ψ x| ≤ B := by
  obtain ⟨C, hC⟩ := hψ.lipschitzWith_of_hasCompactSupport hs one_ne_zero
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hψ.continuous
  refine ⟨C, B, C.2, fun x y ↦ ?_, fun x ↦ by simpa using hB x⟩
  have := hC.dist_le_mul x y
  rwa [Real.dist_eq, dist_eq_norm] at this

/-- The partial derivative `x ↦ Dψ(x) v` of a smooth compactly supported function. -/
theorem contDiff_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : F → ℝ}
    {n : WithTop ℕ∞} (hψ : ContDiff ℝ (n + 1) ψ) (v : F) :
    ContDiff ℝ n fun x ↦ fderiv ℝ ψ x v :=
  (hψ.fderiv_right le_rfl).clm_apply contDiff_const

theorem hasCompactSupport_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : F → ℝ} (hs : HasCompactSupport ψ) (v : F) :
    HasCompactSupport fun x ↦ fderiv ℝ ψ x v :=
  (hs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : F →L[ℝ] ℝ ↦ L v) rfl

theorem fderiv_eq_zero_of_notMem_tsupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : F → ℝ} {x : F} (hx : x ∉ tsupport ψ) : fderiv ℝ ψ x = 0 := by
  by_contra h
  exact hx (support_fderiv_subset ℝ h)

theorem fderiv_fderiv_eq_zero_of_notMem_tsupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ψ : F → ℝ} {x : F} (hx : x ∉ tsupport ψ) :
    fderiv ℝ (fderiv ℝ ψ) x = 0 := by
  by_contra h
  exact hx (tsupport_fderiv_subset ℝ (support_fderiv_subset ℝ h))

/-- A product `ψ(x) ζ(t)` of bounded Lipschitz functions is parabolically Hölder and bounded. -/
theorem parHolderOn_mul_cutoff {E : Type*} [NormedAddCommGroup E] {ψ : E → ℝ} {ζ : ℝ → ℝ}
    {L₁ B₁ L₂ B₂ α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hψ : ∀ x y, |ψ x - ψ y| ≤ L₁ * ‖x - y‖) (hψb : ∀ x, |ψ x| ≤ B₁)
    (hζ : ∀ s t, |ζ s - ζ t| ≤ L₂ * ‖s - t‖) (hζb : ∀ t, |ζ t| ≤ B₂) (S : Set (E × ℝ)) :
    ParHolderOn α S (fun X ↦ ψ X.1 * ζ X.2) ∧ BddOn S (fun X ↦ ψ X.1 * ζ X.2) := by
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (hψb 0)
  have hB₂ : 0 ≤ B₂ := (abs_nonneg _).trans (hζb 0)
  have hb : ∀ X ∈ S, |ψ X.1 * ζ X.2| ≤ B₁ * B₂ := fun X _ ↦ by
    rw [abs_mul]; exact mul_le_mul (hψb _) (hζb _) (abs_nonneg _) hB₁
  refine ⟨parHolderOn_of_lip (L := B₁ * L₂ + B₂ * L₁) hα hα1 (by positivity)
    (fun X _ Y _ ↦ ?_) hb, ⟨_, hb⟩⟩
  have h1 := hψ X.1 Y.1
  have h2 := hζ X.2 Y.2
  rw [Real.norm_eq_abs] at h2
  calc |ψ X.1 * ζ X.2 - ψ Y.1 * ζ Y.2|
      = |ψ X.1 * (ζ X.2 - ζ Y.2) + ζ Y.2 * (ψ X.1 - ψ Y.1)| := by ring_nf
    _ ≤ |ψ X.1| * |ζ X.2 - ζ Y.2| + |ζ Y.2| * |ψ X.1 - ψ Y.1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ B₁ * (L₂ * |X.2 - Y.2|) + B₂ * (L₁ * ‖X.1 - Y.1‖) :=
        add_le_add (mul_le_mul (hψb _) h2 (abs_nonneg _) hB₁)
          (mul_le_mul (hζb _) h1 (abs_nonneg _) hB₂)
    _ ≤ (B₁ * L₂ + B₂ * L₁) * (‖X.1 - Y.1‖ + |X.2 - Y.2|) := by
        nlinarith [norm_nonneg (X.1 - Y.1), abs_nonneg (X.2 - Y.2), mul_nonneg hB₁ hL₂,
          mul_nonneg hB₂ hL₁]

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

variable {U : Set (EuclideanSpace ℝ (Fin N) × ℝ)} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

theorem fderiv_slice_eq (hu : IsC21On U u) {X : E × ℝ} (hX : X ∈ U) :
    fderiv ℝ (fun y ↦ u (y, X.2)) X.1 = (fderiv ℝ u X).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  have hd : HasFDerivAt u (fderiv ℝ u X) (X.1, X.2) :=
    ((hu.2.1.differentiableOn one_ne_zero).differentiableAt (hu.1.mem_nhds hX)).hasFDerivAt
  exact (hd.comp X.1 (hasFDerivAt_prodMk_left X.1 X.2)).fderiv

theorem deriv_time_eq (hu : IsC21On U u) {X : E × ℝ} (hX : X ∈ U) :
    deriv (fun s ↦ u (X.1, s)) X.2 = fderiv ℝ u X (0, 1) := by
  have hd : HasFDerivAt u (fderiv ℝ u X) (X.1, X.2) :=
    ((hu.2.1.differentiableOn one_ne_zero).differentiableAt (hu.1.mem_nhds hX)).hasFDerivAt
  have h2 := (hd.comp X.2 (hasFDerivAt_prodMk_right X.1 X.2)).hasDerivAt.deriv
  rw [Function.comp_def] at h2
  rw [h2]
  simp

/-- **Bounds on a compact set.** For `u ∈ C^{2,1}(U)` and a compact `K ⊆ U`, the functions `u`,
`u_t`, `D u` and `D²u` are bounded on `K`. -/
theorem exists_bounds_of_isC21On (hu : IsC21On U u) {K : Set (E × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ M₀ M₁ MD M₂ : ℝ, (∀ X ∈ K, |u X| ≤ M₀) ∧
      (∀ X ∈ K, |deriv (fun s ↦ u (X.1, s)) X.2| ≤ M₁) ∧
      (∀ X ∈ K, ‖fderiv ℝ (fun y ↦ u (y, X.2)) X.1‖ ≤ MD) ∧
      ∀ X ∈ K, ‖fderiv ℝ (fderiv ℝ fun y ↦ u (y, X.2)) X.1‖ ≤ M₂ := by
  have hfd : ContinuousOn (fderiv ℝ u) U :=
    hu.2.1.continuousOn_fderiv_of_isOpen hu.1 le_rfl
  obtain ⟨M₀, h₀⟩ := hK.exists_bound_of_continuousOn (hu.2.1.continuousOn.mono hKU)
  obtain ⟨M₁, h₁⟩ := hK.exists_bound_of_continuousOn
    (f := fun X ↦ fderiv ℝ u X (0, 1))
    ((hfd.mono hKU).clm_apply continuousOn_const)
  obtain ⟨MD, hD⟩ := hK.exists_bound_of_continuousOn
    (f := fun X ↦ (fderiv ℝ u X).comp (ContinuousLinearMap.inl ℝ E ℝ))
    ((hfd.mono hKU).clm_comp continuousOn_const)
  have hc2 : ContinuousOn (fun X : E × ℝ ↦ fderiv ℝ (fderiv ℝ fun y ↦ u (y, X.2)) X.1) K :=
    hu.2.2.2.mono hKU
  obtain ⟨M₂, h₂⟩ := hK.exists_bound_of_continuousOn
    (f := fun X : E × ℝ ↦ fderiv ℝ (fderiv ℝ fun y ↦ u (y, X.2)) X.1) (by exact hc2)
  refine ⟨M₀, M₁, MD, M₂, fun X hX ↦ by simpa using h₀ X hX, fun X hX ↦ ?_,
    fun X hX ↦ ?_, fun X hX ↦ h₂ X hX⟩
  · rw [deriv_time_eq hu (hKU hX)]
    simpa using h₁ X hX
  · rw [fderiv_slice_eq hu (hKU hX)]
    exact hD X hX

end ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

end
