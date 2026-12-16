/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Defs
public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Unit
public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Shape
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.BdrySetup
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.FreezeF
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.FreezePhi
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Interp
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.LocalNum
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.LocalPrep
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.UnitApply

/-!
# The local estimate: interior balls and half-balls

Lemma 6.28 (as `UnitEstAt`) applied to the frozen problem on `G_{3R/2}`: interior balls
(`2R ≤ x₀ₙ`, no boundary condition) and half-balls (`x₀ₙ = 0`, boundary condition
`Du·b̃ = φ₀`).

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.local_interior`
* `ReactionDiffusionLib.ObliqueProblem.Lemma629.local_boundary`
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric TauCeti.PDE
open scoped NNReal

variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}
  {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
  {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
  {c u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {β : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))}
  {γ φ : EuclideanSpace ℝ (Fin m) → ℝ}
  {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
  {M₀ Mφ Mf : ℝ} {α : ℝ≥0} {lam Lam κ : ℝ}

theorem halfBall_union_subset {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ} (hR : 0 < R)
    (hB : ball x₀ (2 * R) ∩ upper m ⊆ Ω) (hT : Lemma627.flatEmbed m ⁻¹' ball x₀ (2 * R) ⊆ T) :
    ball x₀ (3 / 2 * R) ∩ upper m ∪
      Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ (3 / 2 * R)) ⊆
      Ω ∪ Lemma627.flatEmbed m '' T := by
  have hb : ball x₀ (3 / 2 * R) ⊆ ball x₀ (2 * R) := ball_subset_ball (by linarith)
  exact union_subset_union (fun x hx ↦ hB ⟨hb hx.1, hx.2⟩)
    (image_mono fun x' hx' ↦ hT (hb hx'))

/-- **Interior balls.** -/
theorem local_interior (hα1 : α < 1) (hlam : 0 < lam) (hLam : 0 ≤ Lam) {C₁ : ℝ}
    (HU : UnitEstAt m α lam ((m + 1) * Lam + lam) 1 C₁)
    (hH : Hyp α lam Lam κ Ω T a b c u β γ φ Du M₀ Mφ Mf) {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {R H₂ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hint : 2 * R ≤ x₀ (Fin.last m))
    (hB : ball x₀ (2 * R) ∩ upper m ⊆ Ω) (hT : Lemma627.flatEmbed m ⁻¹' ball x₀ (2 * R) ⊆ T)
    (hH₂ : 0 ≤ H₂)
    (hHol : ∀ i j, ∀ y ∈ ball x₀ (2 * R) ∩ upper m, ∀ z ∈ ball x₀ (2 * R) ∩ upper m,
      |d2 u y i j - d2 u z i j| ≤ H₂ * dist y z ^ (α : ℝ)) :
    ∀ y ∈ ball x₀ R ∩ upper m, ∀ i j,
      R * |fderiv ℝ u y (EuclideanSpace.single i 1)| ≤ C₁ * (M₀ + 4 * 0 / ‖eN m‖ +
        4 * (Mf + 81920 * (m + 1) ^ 2 * (Lam + 1) * R ^ (α : ℝ) *
          (M₀ + R ^ (2 + (α : ℝ)) * H₂))) ∧
      R ^ 2 * |d2 u y i j| ≤ C₁ * (M₀ + 4 * 0 / ‖eN m‖ +
        4 * (Mf + 81920 * (m + 1) ^ 2 * (Lam + 1) * R ^ (α : ℝ) *
          (M₀ + R ^ (2 + (α : ℝ)) * H₂))) ∧
      ∀ z ∈ ball x₀ R ∩ upper m, R ^ (2 + (α : ℝ)) * |d2 u y i j - d2 u z i j| ≤
        C₁ * (M₀ + 4 * 0 / ‖eN m‖ + 4 * (Mf + 81920 * (m + 1) ^ 2 * (Lam + 1) *
          R ^ (α : ℝ) * (M₀ + R ^ (2 + (α : ℝ)) * H₂))) * dist y z ^ (α : ℝ) := by
  have hx₀ : 0 ≤ x₀ (Fin.last m) := by linarith
  obtain ⟨hGsub, hx₁, -, -, hf0, hf1, hA⟩ :=
    local_prep hα1 hlam hLam hH hR hR1 hx₀ hB hH₂ hHol
  have hGΩ := hGsub.trans hB
  have hU := halfBall_union_subset hR hB hT
  have hTe : ∀ x' : EuclideanSpace ℝ (Fin m),
      x' ∉ Lemma627.flatEmbed m ⁻¹' ball x₀ (3 / 2 * R) := by
    intro x' hx'
    rw [mem_preimage, mem_ball] at hx'
    have := PiLp.dist_apply_le (Lemma627.flatEmbed m x') x₀ (Fin.last m)
    rw [Lemma627.flatEmbed_last, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hx₀] at this
    linarith
  have heN : (eN m) (Fin.last m) = 1 := by simp
  have hneN : ‖eN m‖ = 1 := by rw [norm_single_last, abs_one]
  have hW : 0 ≤ M₀ + R ^ (2 + (α : ℝ)) * H₂ := by have := hH.hM₀; positivity
  exact unit_apply hα1 HU (b := eN m) (φ := fun _ ↦ 0) (Pφ := 0) hR
    (Or.inr (by linarith)) (by rw [heN]; norm_num) (by rw [heN, hneN]; norm_num) hA
    (hH.hu.mono hGΩ) (hH.hcu.mono hU) (hH.hcDu.mono hU) (hH.hDu.mono hGΩ)
    (fun x _ ↦ rfl) contDiffOn_const (fun x' hx' ↦ absurd hx' (hTe x')) hH.hM₀ le_rfl
    (by have := hH.hMf; positivity) (fun x hx ↦ hH.hu0 x (hGΩ hx))
    (fun x' hx' ↦ absurd hx' (hTe x')) (fun j ↦ ⟨fun x' hx' ↦ absurd hx' (hTe x'),
      fun x' hx' ↦ absurd hx' (hTe x')⟩) hf0 hf1

/-- **Half-balls on the flat portion.** -/
theorem local_boundary (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hLam : 0 ≤ Lam) {C : ℝ}
    {σ : ℝ} (hσ : |σ| = 1) {bt : EuclideanSpace ℝ (Fin (m + 1))} (hbt : 0 < bt (Fin.last m))
    (HU : UnitEstAt m α lam ((m + 1) * Lam + lam) (bt (Fin.last m) / ‖bt‖) C)
    (hH : Hyp α lam Lam κ Ω T a b c u β γ φ Du M₀ Mφ Mf) {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {R H₂ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hx₀ : x₀ (Fin.last m) = 0)
    (hB : ball x₀ (2 * R) ∩ upper m ⊆ Ω) (hT : Lemma627.flatEmbed m ⁻¹' ball x₀ (2 * R) ⊆ T)
    (hH₂ : 0 ≤ H₂)
    (hHol : ∀ i j, ∀ y ∈ ball x₀ (2 * R) ∩ upper m, ∀ z ∈ ball x₀ (2 * R) ∩ upper m,
      |d2 u y i j - d2 u z i j| ≤ H₂ * dist y z ^ (α : ℝ)) :
    ∀ y ∈ ball x₀ R ∩ upper m, ∀ i j,
      R * |fderiv ℝ u y (EuclideanSpace.single i 1)| ≤ C * (M₀ + 4 * (Mφ + Lam * M₀ +
        65536 * (m + 1) ^ 2 * (Lam + 1) * (R + (m * Lam * (2 * R) +
          ‖σ • β (Lemma627.tangential x₀) - bt‖)) * (M₀ + R ^ (2 + (α : ℝ)) * H₂)) / ‖bt‖ +
        4 * (Mf + 81920 * (m + 1) ^ 2 * (Lam + 1) * R ^ (α : ℝ) *
          (M₀ + R ^ (2 + (α : ℝ)) * H₂))) ∧
      R ^ 2 * |d2 u y i j| ≤ C * (M₀ + 4 * (Mφ + Lam * M₀ +
        65536 * (m + 1) ^ 2 * (Lam + 1) * (R + (m * Lam * (2 * R) +
          ‖σ • β (Lemma627.tangential x₀) - bt‖)) * (M₀ + R ^ (2 + (α : ℝ)) * H₂)) / ‖bt‖ +
        4 * (Mf + 81920 * (m + 1) ^ 2 * (Lam + 1) * R ^ (α : ℝ) *
          (M₀ + R ^ (2 + (α : ℝ)) * H₂))) ∧
      ∀ z ∈ ball x₀ R ∩ upper m, R ^ (2 + (α : ℝ)) * |d2 u y i j - d2 u z i j| ≤
        C * (M₀ + 4 * (Mφ + Lam * M₀ +
        65536 * (m + 1) ^ 2 * (Lam + 1) * (R + (m * Lam * (2 * R) +
          ‖σ • β (Lemma627.tangential x₀) - bt‖)) * (M₀ + R ^ (2 + (α : ℝ)) * H₂)) / ‖bt‖ +
        4 * (Mf + 81920 * (m + 1) ^ 2 * (Lam + 1) * R ^ (α : ℝ) *
          (M₀ + R ^ (2 + (α : ℝ)) * H₂))) * dist y z ^ (α : ℝ) := by
  obtain ⟨hGsub, hx₁, hU1, hU2, hf0, hf1, hA⟩ :=
    local_prep hα1 hlam hLam hH hR hR1 hx₀.ge hB hH₂ hHol
  have hGΩ := hGsub.trans hB
  have hU := halfBall_union_subset hR hB hT
  set W := M₀ + R ^ (2 + (α : ℝ)) * H₂ with hW
  have hM₀ := hH.hM₀
  have hW0 : 0 ≤ W := by positivity
  set U₁ := 4096 * W / R with hU₁
  set U₂ := 4096 * W / R ^ 2 with hU₂
  have hP1 : R * U₁ ≤ 4096 * W := by rw [hU₁]; field_simp; rfl
  have hP2 : R ^ 2 * U₂ ≤ 4096 * W := by rw [hU₂]; field_simp; rfl
  set G := ball x₀ (3 / 2 * R) ∩ upper m with hG
  set T' := Lemma627.flatEmbed m ⁻¹' ball x₀ (3 / 2 * R) with hT'
  have hT'T : T' ⊆ T := fun x' hx' ↦ hT (ball_subset_ball (by linarith) hx')
  have hU1' : ∀ x ∈ G, ∀ i, |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ U₁ :=
    fun x hx i ↦ by rw [hU₁, le_div_iff₀ hR, mul_comm]; exact hU1 x hx i
  have hU2' : ∀ x ∈ G, ∀ i j, |d2 u x i j| ≤ U₂ :=
    fun x hx i j ↦ by rw [hU₂, le_div_iff₀ (by positivity), mul_comm]; exact hU2 x hx i j
  obtain ⟨Z, hZb, hZH, hZc, hdU0, hdV, hU0b, hV0b⟩ := bdry_setup hα (x₀ := x₀)
    (ρ := 3 / 2 * R) hH₂ (hH.hu.mono hGΩ) (hH.hcu.mono hU) (hH.hcDu.mono hU)
    (hH.hDu.mono hGΩ) (fun x hx ↦ hH.hu0 x (hGΩ hx)) hU1' hU2'
    (fun i j y hy z hz ↦ hHol i j y (hGsub hy) z (hGsub hz))
  have hT'o : IsOpen T' := isOpen_ball.preimage continuous_flatEmbed
  have hT'c : Convex ℝ T' := (convex_ball x₀ _).linear_preimage (flatL m).toLinearMap
  have hιT' : ∀ x' ∈ T', Lemma627.flatEmbed m x' ∈ G ∪ Lemma627.flatEmbed m '' T' :=
    fun x' hx' ↦ Or.inr ⟨x', hx', rfl⟩
  have hιcl : ∀ x' ∈ T', Lemma627.flatEmbed m x' ∈ closure G :=
    fun x' hx' ↦ flatEmbed_mem_closure_halfBall hx'
  have hdiam : ∀ x ∈ T', ∀ y ∈ T', dist x y ≤ 3 * R := fun x hx y hy ↦ by
    rw [← dist_flatEmbed]
    have := dist_triangle (Lemma627.flatEmbed m x) x₀ (Lemma627.flatEmbed m y)
    have h1 : dist (Lemma627.flatEmbed m x) x₀ < 3 / 2 * R := hx
    have h2 : dist (Lemma627.flatEmbed m y) x₀ < 3 / 2 * R := hy
    rw [dist_comm x₀] at this
    linarith
  set x₀' := Lemma627.tangential x₀ with hx₀'
  have hιx₀ : Lemma627.flatEmbed m x₀' = x₀ := (eq_flatEmbed_of_last_eq_zero hx₀).symm
  have hx₀'T : x₀' ∈ T' := by
    rw [hT', mem_preimage, hιx₀, mem_ball, dist_self]; positivity
  set η := ‖σ • β x₀' - bt‖ with hη
  -- Lipschitz bound for `β`
  have hβ1 : ∀ i, ContDiffOn ℝ 1 (fun y ↦ β y i) T' := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hH.hβ1.mono hT'T)
  have hEb : ∀ i, ∀ x ∈ T', |σ * β x i - bt i| ≤ m * Lam * (2 * R) + η := by
    intro i x hx
    have hlip := abs_sub_le_of_hasFDerivAt hT'c (F := fun y ↦ β y i)
      (fun z hz ↦ (((hβ1 i).contDiffAt (hT'o.mem_nhds hz)).differentiableAt
        (by norm_num)).hasFDerivAt)
      (fun z hz k ↦ ((hH.hβ i).2 k).1 z (hT'T hz)) hx hx₀'T
    have hd : dist x x₀' ≤ 2 * R := by
      have := hdiam x hx x₀' hx₀'T
      rw [← dist_flatEmbed, hιx₀] at this ⊢
      have : dist (Lemma627.flatEmbed m x) x₀ < 3 / 2 * R := hx
      linarith
    have hc : |σ * β x₀' i - bt i| ≤ η := by
      have := PiLp.norm_apply_le (σ • β x₀' - bt) i
      simpa [Real.norm_eq_abs] using this
    have e : σ * β x i - bt i = σ * (β x i - β x₀' i) + (σ * β x₀' i - bt i) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hσ, one_mul]
    have : (m : ℝ) * Lam * dist x x₀' ≤ m * Lam * (2 * R) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    linarith
  have hη0 : 0 ≤ η := norm_nonneg _
  obtain ⟨hφ₀1, hφ₀0, hφ₀D⟩ := phi0_bound (T' := T') (α := α) hT'o hT'c hσ (bt := bt)
    (φ := φ) (γ := γ) (U0 := fun y' ↦ u (Lemma627.flatEmbed m y')) (β := β)
    (V := fun i y' ↦ Du (Lemma627.flatEmbed m y') (EuclideanSpace.single i 1))
    (Zt := fun k i y' ↦ Z k i (Lemma627.flatEmbed m y'))
    (U0' := fun x' ↦ (Du (Lemma627.flatEmbed m x')).comp (flatL m))
    (V' := fun i x' ↦ (∑ k, Z k i (Lemma627.flatEmbed m x') •
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)).comp (flatL m))
    (R := R) (W := W) (Λ := Lam) (M₀ := M₀) (Mφ := Mφ) (U₁ := U₁) (U₂ := U₂) (H₂ := H₂)
    (Eb := m * Lam * (2 * R) + η) hR hR1 hα1 hLam hdiam
    (hH.hφ1.mono hT'T) (hH.hγ1.mono hT'T) hβ1 hdU0
    (((hH.hcDu.mono hU).comp continuous_flatEmbed.continuousOn hιT').clm_comp
      continuousOn_const)
    (fun x hx j ↦ by simp [flatEmbed_single]) hdV
    (fun i ↦ (continuousOn_finsetSum _ fun k _ ↦ (((hZc k i).comp
      continuous_flatEmbed.continuousOn hιcl).smul continuousOn_const)).clm_comp
        continuousOn_const)
    (fun i x hx j ↦ by
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, flatL_apply,
        flatEmbed_single]
      simp)
    (fun x hx ↦ hH.hφ0 x (hT'T hx))
    (fun j ↦ bh_of_holder hH.hMφ hT'T (hH.hφ j).1 (hH.hφ j).2)
    (fun x hx ↦ hH.hγ0 x (hT'T hx))
    (fun j ↦ bh_of_holder hLam hT'T (hH.hγ j).1 (hH.hγ j).2)
    (fun i j ↦ bh_of_holder hLam hT'T ((hH.hβ i).2 j).1 ((hH.hβ i).2 j).2)
    hU0b hV0b (fun k i x hx ↦ hZb k i _ (hιcl x hx))
    (fun k i x hx y hy ↦ by
      have := hZH k i _ (hιcl x hx) _ (hιcl y hy)
      rwa [dist_flatEmbed] at this)
    hEb hM₀ hH.hMφ hH₂ (by positivity) hP1 hP2 (le_add_of_nonneg_left hM₀)
    (by positivity) (by positivity)
  -- the boundary condition
  have hbc : ∀ x' ∈ T', Du (Lemma627.flatEmbed m x') bt =
      σ * φ x' - σ * (γ x' * u (Lemma627.flatEmbed m x')) -
        ∑ i, Du (Lemma627.flatEmbed m x') (EuclideanSpace.single i 1) *
          (σ * β x' i - bt i) := by
    intro x' hx'
    have h := hH.hbc x' (hT'T hx')
    rw [apply_eq_sum_single (Du (Lemma627.flatEmbed m x')) (β x')] at h
    rw [apply_eq_sum_single (Du (Lemma627.flatEmbed m x')) bt]
    have hsum : ∑ i, Du (Lemma627.flatEmbed m x') (EuclideanSpace.single i 1) *
        (σ * β x' i - bt i) = σ * ∑ i, β x' i *
          Du (Lemma627.flatEmbed m x') (EuclideanSpace.single i 1) -
        ∑ i, bt i * Du (Lemma627.flatEmbed m x') (EuclideanSpace.single i 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    linear_combination σ * h
  have hpos : 0 ≤ Mφ + Lam * M₀ + 65536 * (m + 1) ^ 2 * (Lam + 1) *
      (R + (m * Lam * (2 * R) + η)) * W := by
    have := hH.hMφ; positivity
  exact unit_apply hα1 HU (b := bt) hR (Or.inl hx₀) hbt rfl hA
    (hH.hu.mono hGΩ) (hH.hcu.mono hU) (hH.hcDu.mono hU) (hH.hDu.mono hGΩ)
    (fun x _ ↦ rfl) hφ₀1 hbc hM₀ hpos (by have := hH.hMf; positivity)
    (fun x hx ↦ hH.hu0 x (hGΩ hx)) hφ₀0 hφ₀D hf0 hf1

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
