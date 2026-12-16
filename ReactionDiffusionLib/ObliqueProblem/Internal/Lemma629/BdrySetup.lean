/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Defs
public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Trace
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.FreezeF
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Interp
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Shape

/-!
# Boundary values of `u`, `Du`, `D²u` on a flat portion

On `G = B_ρ(x₀) ∩ ℝⁿ₊` (`x₀ₙ = 0`) with flat part `T' = ι⁻¹ B_ρ(x₀)`: the coordinate second
derivatives extend `α`-Hölder (same constant, same sup bound) to `closure G`; with these
extensions `Z`, `u ∘ ι` and `Dᵢ u ∘ ι` are `C¹` on `T'` with derivatives `Du(ι x') ∘ ι` and
`Σₖ Zₖᵢ(ι x') eₖ* ∘ ι`; `|u|`, `|Du|` bounds pass to `ι(T')` by continuity.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.bdry_setup`
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric
open scoped NNReal

variable {m : ℕ}

/-- `C¹` from a continuous derivative on an open set. -/
theorem contDiffOn_one_of_hasFDerivAt {k : ℕ} {s : Set (EuclideanSpace ℝ (Fin k))}
    (hs : IsOpen s) {f : EuclideanSpace ℝ (Fin k) → ℝ}
    {f' : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ}
    (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) (hc : ContinuousOn f' s) : ContDiffOn ℝ 1 f s := by
  have : ContDiffOn ℝ (0 + 1) f s :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hs).2 ⟨fun x hx ↦
      (hf x hx).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 (hc.congr fun x hx ↦ (hf x hx).fderiv)⟩
  simpa using this

/-- Bounds pass to the closure by continuity. -/
theorem abs_le_of_mem_closure {X : Type*} [TopologicalSpace X] {f : X → ℝ} {s t : Set X}
    {B : ℝ} (hf : ContinuousOn f t) (hst : s ⊆ t) (hB : ∀ x ∈ s, |f x| ≤ B) {x : X}
    (hx : x ∈ t) (hxs : x ∈ closure s) : |f x| ≤ B := by
  have h1 : ContinuousWithinAt f s x := (hf x hx).mono hst
  have h2 := h1.mem_closure_image hxs
  have hcl : IsClosed {y : ℝ | |y| ≤ B} := isClosed_le continuous_abs continuous_const
  exact hcl.closure_subset_iff.2 (by rintro _ ⟨z, hz, rfl⟩; exact hB z hz) h2

theorem flatEmbed_mem_closure_halfBall {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {ρ : ℝ}
    {x' : EuclideanSpace ℝ (Fin m)} (hx' : Lemma627.flatEmbed m x' ∈ ball x₀ ρ) :
    Lemma627.flatEmbed m x' ∈ closure (ball x₀ ρ ∩ upper m) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  rw [mem_ball] at hx'
  set t := min ε (ρ - dist (Lemma627.flatEmbed m x') x₀) / 2 with ht
  have ht0 : 0 < t := by have := lt_min hε (sub_pos.2 hx'); positivity
  have h1 : t < ε := by have := min_le_left ε (ρ - dist (Lemma627.flatEmbed m x') x₀); linarith
  have h2 : t < ρ - dist (Lemma627.flatEmbed m x') x₀ := by
    have := min_le_right ε (ρ - dist (Lemma627.flatEmbed m x') x₀)
    have := sub_pos.2 hx'
    linarith
  have hd : dist (Lemma627.flatEmbed m x') (Lemma627.flatEmbed m x' + t • eN m) = t := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_single_last, abs_one,
      mul_one, Real.norm_eq_abs, abs_of_pos ht0]
  refine ⟨_, ⟨?_, ?_⟩, hd.trans_lt h1⟩
  · rw [mem_ball]
    have := dist_triangle (Lemma627.flatEmbed m x' + t • eN m) (Lemma627.flatEmbed m x') x₀
    rw [dist_comm] at hd
    linarith
  · change 0 < (Lemma627.flatEmbed m x' + t • eN m) (Fin.last m)
    simp [ht0]

/-- **Boundary values on the flat portion.** -/
theorem bdry_setup {α : ℝ≥0} (hα : 0 < α) {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {M₀ U₁ U₂ H₂ : ℝ} (hH₂ : 0 ≤ H₂)
    (hu : ContDiffOn ℝ 2 u (ball x₀ ρ ∩ upper m))
    (hcu : ContinuousOn u
      (ball x₀ ρ ∩ upper m ∪ Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ ρ)))
    (hcDu : ContinuousOn Du
      (ball x₀ ρ ∩ upper m ∪ Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ ρ)))
    (hDu : EqOn Du (fderiv ℝ u) (ball x₀ ρ ∩ upper m))
    (hu0 : ∀ x ∈ ball x₀ ρ ∩ upper m, |u x| ≤ M₀)
    (hU1 : ∀ x ∈ ball x₀ ρ ∩ upper m, ∀ i, |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ U₁)
    (hU2 : ∀ x ∈ ball x₀ ρ ∩ upper m, ∀ i j, |d2 u x i j| ≤ U₂)
    (hH : ∀ i j, ∀ y ∈ ball x₀ ρ ∩ upper m, ∀ z ∈ ball x₀ ρ ∩ upper m,
      |d2 u y i j - d2 u z i j| ≤ H₂ * dist y z ^ (α : ℝ)) :
    ∃ Z : Fin (m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      (∀ k i, ∀ y ∈ closure (ball x₀ ρ ∩ upper m), |Z k i y| ≤ U₂) ∧
      (∀ k i, ∀ y ∈ closure (ball x₀ ρ ∩ upper m), ∀ z ∈ closure (ball x₀ ρ ∩ upper m),
        |Z k i y - Z k i z| ≤ H₂ * dist y z ^ (α : ℝ)) ∧
      (∀ k i, ContinuousOn (Z k i) (closure (ball x₀ ρ ∩ upper m))) ∧
      (∀ x' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ,
        HasFDerivAt (fun y' ↦ u (Lemma627.flatEmbed m y'))
          ((Du (Lemma627.flatEmbed m x')).comp (flatL m)) x') ∧
      (∀ i, ∀ x' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ,
        HasFDerivAt (fun y' ↦ Du (Lemma627.flatEmbed m y') (EuclideanSpace.single i 1))
          ((∑ k, Z k i (Lemma627.flatEmbed m x') •
            (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)).comp
              (flatL m)) x') ∧
      (∀ x' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ, |u (Lemma627.flatEmbed m x')| ≤ M₀) ∧
      (∀ i, ∀ x' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ,
        |Du (Lemma627.flatEmbed m x') (EuclideanSpace.single i 1)| ≤ U₁) := by
  set G := ball x₀ ρ ∩ upper m with hG
  set D := G ∪ Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ ρ) with hD
  have hGo : IsOpen G := isOpen_ball.inter (isOpen_lt continuous_const
    (PiLp.continuous_apply 2 _ _))
  have hDcl : D ⊆ closure G := union_subset subset_closure (by
    rintro _ ⟨x', hx', rfl⟩; exact flatEmbed_mem_closure_halfBall hx')
  choose Z hZe hZc hZH hZb using fun k i ↦
    exists_holder_ext (s := G) (f := fun x ↦ d2 u x k i) hα hH₂ (hH k i)
      (fun y hy ↦ hU2 y hy k i)
  have hD' : ∀ x ∈ G, HasFDerivAt (fun y ↦ fderiv ℝ u y) (fderiv ℝ (fderiv ℝ u) x) x := by
    intro x hx
    have hc := hu.contDiffAt (hGo.mem_nhds hx)
    exact ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  -- the derivative of `Dᵢ u` in terms of `Z`
  set W' : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := fun i y ↦
    ∑ k, Z k i y • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) with hW'
  have hW'G : ∀ i, ∀ x ∈ G, W' i x =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp
        (fderiv ℝ (fderiv ℝ u) x) := by
    intro i x hx
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [apply_eq_sum_single (W' i x), apply_eq_sum_single (_ : _ →L[ℝ] ℝ) v]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have e1 : W' i x (EuclideanSpace.single k 1) = Z k i x := by
      simp only [hW']
      simp
    rw [e1, hZe k i hx]
    simp [d2_eq_fderiv]
  have hcW' : ∀ i, ContinuousOn (W' i) D := fun i ↦
    continuousOn_finsetSum _ fun k _ ↦ ((hZc k i).mono hDcl).smul continuousOn_const
  refine ⟨Z, fun k i ↦ hZb k i, fun k i ↦ hZH k i, fun k i ↦ hZc k i, ?_, ?_, ?_, ?_⟩
  · intro x' hx'
    exact hasFDerivAt_comp_flatEmbed hcu hcDu (fun x hx ↦ by
      rw [hDu hx]
      exact ((hu.contDiffAt (hGo.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt)
      hx'
  · intro i x' hx'
    refine hasFDerivAt_comp_flatEmbed (W := fun y ↦ Du y (EuclideanSpace.single i 1))
      (W' := W' i) ?_ (hcW' i) (fun x hx ↦ ?_) hx'
    · exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
        hcDu
    · rw [hW'G i x hx]
      have h1 := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x
        (hD' x hx)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hGo.mem_nhds hx] with y hy
      simp [hDu hy]
  · intro x' hx'
    exact abs_le_of_mem_closure hcu subset_union_left hu0 (Or.inr ⟨x', hx', rfl⟩)
      (flatEmbed_mem_closure_halfBall hx')
  · intro i x' hx'
    have hc : ContinuousOn (fun y ↦ Du y (EuclideanSpace.single i 1)) D :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
        hcDu
    exact abs_le_of_mem_closure hc subset_union_left (fun x hx ↦ by
      rw [hDu hx]; exact hU1 x hx i) (Or.inr ⟨x', hx', rfl⟩)
      (flatEmbed_mem_closure_halfBall hx')

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
