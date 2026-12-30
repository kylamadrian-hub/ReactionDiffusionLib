/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm2Sub
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm2ExistSub
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm2ExistSuper
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm2Step
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm2Continuation
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesG
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL1
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL2

/-!
# Theorem 2 (non-negative solutions), internal form

Calvez–Lam (arXiv:1809.05317v1), Theorem 2 (p. 5) with non-negative solutions in the
uniqueness clause. `thm2_v2_internal` has the hypotheses and the conclusion of
`CalvezLam.thm2_v2`.

Route:
* existence: `V` is finite and locally Lipschitz (`ValueLipschitz`), a subsolution in the sense
  of Lions–Perthame (9) and a supersolution in the sense of Definition 13 (`Thm2ExistSub`,
  `Thm2ExistSuper`), and `V(0, ·) = g`;
* `u ≤ V` (`Thm2Sub`): Rademacher, the equation at points of differentiability, integration
  along translates of a Lipschitz minimiser (Fubini), as in Proposition 12;
* `V ≤ u` for `u ≥ 0` (`Thm2InfConv`, `Thm2Step`, `Thm2Continuation`): the spatial
  inf-convolution `w = inf_z (u(t, z) + κ ‖x − z‖²)` (well defined since `u ≥ 0`) satisfies a
  local backward step from Definition 13; a continuation argument along Lipschitz curves, kept in
  a compact set by (L3) and `w ≥ 0`, gives `w(t, x) + η t ≥ w(0, γ(0)) + ∫ L`; then `κ → ∞`,
  `η → 0`. This replaces the viability argument of Proposition 14 (Steps #1–#6) and the Lipschitz
  approximation of `I`.
(L1) and (L2) are not used.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set ReactionDiffusionLib.Viscosity
open scoped NNReal

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

/-- **`V ≤ u`** for a non-negative locally Lipschitz supersolution (Definition 13) with
`u(0, ·) = g`. -/
theorem variationalSolution_le_coe_of_supersolution {H : ℝ → 𝔼 → 𝔼 → ℝ} {g : 𝔼 → ℝ} {T : ℝ}
    {I : ℝ → ℝ} {u : ℝ → 𝔼 → ℝ}
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (hL3 : SatisfiesL3 (lagrangian H)) (hI : BoundedVariationOn I (Ioo 0 T))
    (hu0 : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ u t x)
    (hu : LocallyLipschitzOn (Ico 0 T ×ˢ univ) (fun z : ℝ × 𝔼 ↦ u z.1 z.2))
    (hsup : IsTimeMeasurableHJSupersolution (fun t x p ↦ H (I t) x p) T u)
    (hug : ∀ x, u 0 x = g x) :
    ∀ t ∈ Ico 0 T, ∀ x, variationalSolution (lagrangian H) I g t x ≤ ((u t x : ℝ) : EReal) := by
  intro t ht x
  rcases ht.1.eq_or_lt with h0 | hpos
  · subst h0
    rw [variationalSolution_zero, hug]
  have hLc := continuous_lagrangian hH hH1
  have hT : 0 < T := hpos.trans ht.2
  have ht₀ : t ∈ Ioo 0 T := ⟨hpos, ht.2⟩
  obtain ⟨K, hK⟩ := exists_radius_continuation hH hH1 hL3 hI ht₀ x (u t x)
  obtain ⟨R₁, hR₁⟩ := exists_step_infConv hH hH1 hL3 hI hu0 hu hsup ht.2 K
  have key : ∀ η ∈ Ioc (0 : ℝ) 1, ∀ ε > 0,
      variationalSolution (lagrangian H) I g t x ≤ ((u t x + η * t + ε : ℝ) : EReal) := by
    intro η hη ε hε
    obtain ⟨κ₁, hκ₁, hstep⟩ := hR₁ η hη.1
    obtain ⟨κ₂, hκ₂, hg0⟩ := exists_sub_le_infConv_zero hu0 hu hT hug K ε hε
    set κ : ℝ := max κ₁ κ₂ with hκdef
    have hκ : 0 < κ := lt_max_of_lt_left hκ₁
    have hIcc : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    obtain ⟨γ, ⟨R, hγ⟩, hγt, hγ0, hineq⟩ := hK η hη (infConv u κ)
      (fun s hs y ↦ infConv_nonneg hu0 hu hκ (hIcc hs) y)
      (fun s hs ↦ continuous_infConv hu0 hu hκ (hIcc hs))
      (fun K' ↦ infConv_le_infConv_add hu0 hu hκ ht.2 K')
      (infConv_le hu0 hu hκ ht x)
      ⟨R₁, fun τ hτ y hy ↦ hstep κ (le_max_left _ _) τ hτ y hy⟩
    have h1 := hg0 κ (le_max_right _ _) (γ 0) hγ0
    have h2 := infConv_le hu0 hu hκ ht x
    have hV := variationalSolution_le (L := lagrangian H) (I := I) (g := g)
      hγ.lipschitzOnWith.absolutelyContinuousOnInterval hγt
      (intervalIntegrable_action_of_lipschitzWith hLc hI ht hγ)
    refine hV.trans (EReal.coe_le_coe_iff.mpr ?_)
    linarith
  have hfin := coe_toReal_variationalSolution hLc hL3 (g := g) ?_ hI ht x
  · rw [← hfin, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set η : ℝ := min 1 (ε / (2 * t)) with hηdef
    have hη : η ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
    have h1 := key η hη (ε / 4) (by positivity)
    rw [← hfin, EReal.coe_le_coe_iff] at h1
    have h2 : η * t ≤ ε / 2 := by
      have h3 : η ≤ ε / (2 * t) := min_le_right _ _
      have h4 : η * t ≤ ε / (2 * t) * t := mul_le_mul_of_nonneg_right h3 hpos.le
      have h5 : ε / (2 * t) * t = ε / 2 := by field_simp
      linarith
    linarith
  · intro y
    have := hu0 0 ⟨le_rfl, hT⟩ y
    rwa [hug] at this

/-- **Theorem 2** with non-negative solutions in the uniqueness clause (internal form: the
hypotheses and the conclusion of `CalvezLam.thm2_v2`). -/
theorem thm2_v2_internal {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (I : ℝ → ℝ)
    (hH : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => H z.1 z.2.1 z.2.2))
    (hH1 : SatisfiesH1 H)
    (_hL1 : SatisfiesL1 (lagrangian H)) (_hL2 : SatisfiesL2 (lagrangian H))
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hg : SatisfiesG g)
    (hI : BoundedVariationOn I (Set.Ioo 0 T)) :
    (∃ v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Set.Ico 0 T, ∀ x, variationalSolution (lagrangian H) I g t x = v t x) ∧
      LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ)
        (fun z : ℝ × EuclideanSpace ℝ (Fin d) => v z.1 z.2) ∧
      IsTimeMeasurableHJSubsolution (fun t x p => H (I t) x p) T v ∧
      IsTimeMeasurableHJSupersolution (fun t x p => H (I t) x p) T v ∧
      ∀ x, v 0 x = g x) ∧
    ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Set.Ico 0 T, ∀ x, 0 ≤ u t x) →
      LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ)
        (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u z.1 z.2) →
      IsTimeMeasurableHJSubsolution (fun t x p => H (I t) x p) T u →
      IsTimeMeasurableHJSupersolution (fun t x p => H (I t) x p) T u →
      (∀ x, u 0 x = g x) →
      ∀ t ∈ Set.Ico 0 T, ∀ x, variationalSolution (lagrangian H) I g t x = u t x := by
  have hLc := continuous_lagrangian hH hH1
  refine ⟨⟨fun t x ↦ (variationalSolution (lagrangian H) I g t x).toReal,
    fun t ht x ↦ (coe_toReal_variationalSolution hLc hL3 hg.2.1 hI ht x).symm,
    locallyLipschitzOn_toReal_variationalSolution hLc
      (fun i v ↦ differentiable_lagrangian_x hH hH1 i v) hL3 hL4 hg.1 hg.2.1 hI,
    isTimeMeasurableHJSubsolution_variationalSolution hH hH1 hL3 hL4 hg.1 hg.2.1 hI,
    isTimeMeasurableHJSupersolution_variationalSolution hH hH1 hL3 hL4 hg.1 hg.2.1 hI,
    fun x ↦ by simp [variationalSolution_zero]⟩, ?_⟩
  intro u hu0 hu hsub hsup hug t ht x
  exact le_antisymm
    (variationalSolution_le_coe_of_supersolution hH hH1 hL3 hI hu0 hu hsup hug t ht x)
    (coe_le_variationalSolution_of_subsolution hH hH1 hL3 hL4 hg.1 hg.2.1 hI hu hsub hug t ht x)

end CalvezLam.Internal
