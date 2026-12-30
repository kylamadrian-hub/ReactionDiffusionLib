/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ConstrainedMin
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.XShift
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The value function of the Lipschitz-constrained problem

`V_R(t, x)` is the minimum of the action `∫₀ᵗ L(I(s), γ(s), γ̇(s)) ds + g(γ(0))` over the
`R`-Lipschitz curves `γ` with `γ(t) = x` (`constrainedValue`). It is the auxiliary object in the
proof of the existence of minimising curves for (1.4), on which Section 2 of Calvez–Lam
(arXiv:1809.05317v1, p. 7) works ("any minimizing curve `γ` in (1.4)").

* `exists_constrainedValue_eq`: the minimum is attained;
* `constrainedValue_le`, `constrainedValue_anti`: `V_R` is below the action of every `R`-Lipschitz
  curve, and is non-increasing in `R`;
* `variationalSolution_le_constrainedValue`: `V ≤ V_R`;
* `exists_constrainedValue_le_add_mul`: `V_R(t, ·)` is Lipschitz on every ball, with a constant
  independent of `R` and of `t ∈ [0, T)` (translation of the minimising curve and (L4)).
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {L : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {g : 𝔼 → ℝ} {T t : ℝ} {R : ℝ≥0} {x : 𝔼}

/-- The actions of the `R`-Lipschitz curves ending at `x` at time `t`. -/
@[expose] def constrainedActions (L : ℝ → 𝔼 → 𝔼 → ℝ) (I : ℝ → ℝ) (g : 𝔼 → ℝ) (R : ℝ≥0) (t : ℝ)
    (x : 𝔼) : Set ℝ :=
  {a | ∃ η : ℝ → 𝔼, LipschitzWith R η ∧ η t = x ∧
    a = (∫ s in (0 : ℝ)..t, L (I s) (η s) (deriv η s)) + g (η 0)}

/-- The value `V_R(t, x)` of the problem (1.4) restricted to `R`-Lipschitz curves. -/
@[expose] noncomputable def constrainedValue (L : ℝ → 𝔼 → 𝔼 → ℝ) (I : ℝ → ℝ) (g : 𝔼 → ℝ)
    (R : ℝ≥0) (t : ℝ) (x : 𝔼) : ℝ :=
  sInf (constrainedActions L I g R t x)

/-- The action integrand of a Lipschitz curve is integrable. -/
theorem intervalIntegrable_action_of_lipschitzWith
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hI : BoundedVariationOn I (Ioo 0 T)) (ht : t ∈ Ico 0 T) {η : ℝ → 𝔼}
    (hη : LipschitzWith R η) :
    IntervalIntegrable (fun s ↦ L (I s) (η s) (deriv η s)) volume 0 t :=
  intervalIntegrable_comp_of_bounded hL hI ht hη.continuous.aestronglyMeasurable
    (measurable_deriv η).aestronglyMeasurable
    (fun _ hs ↦ norm_le_of_lipschitzWith_of_eq hη rfl ⟨hs.1.le, hs.2⟩)
    (fun _ _ ↦ norm_deriv_le_of_lipschitz hη)

section Existence

variable (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2)) {p : ℝ → 𝔼 → 𝔼 → 𝔼}
  (hp : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ p z.1 z.2.1 z.2.2))
  (hsub : ∀ i y v v', L i y v + ⟪p i y v, v' - v⟫_ℝ ≤ L i y v') (hg : Continuous g)
  (hI : BoundedVariationOn I (Ioo 0 T))

include hL hp hsub hg hI

/-- The constrained minimum is attained. -/
theorem exists_constrainedValue_eq (ht : t ∈ Ico 0 T) (R : ℝ≥0) (x : 𝔼) :
    ∃ γ : ℝ → 𝔼, LipschitzWith R γ ∧ γ t = x ∧
      (∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + g (γ 0) = constrainedValue L I g R t x := by
  obtain ⟨γ, hγ, hγx, hmin⟩ := exists_lipschitzWith_minimizer hL hp hsub hg hI ht R x
  refine ⟨γ, hγ, hγx, ?_⟩
  have hleast : IsLeast (constrainedActions L I g R t x)
      ((∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + g (γ 0)) :=
    ⟨⟨γ, hγ, hγx, rfl⟩, fun a ⟨η, hη, hηx, ha⟩ ↦ ha ▸ hmin η hη hηx⟩
  exact hleast.csInf_eq.symm

/-- `V_R(t, x)` is at most the action of any `R`-Lipschitz curve ending at `x`. -/
theorem constrainedValue_le (ht : t ∈ Ico 0 T) {η : ℝ → 𝔼} (hη : LipschitzWith R η)
    (hηx : η t = x) :
    constrainedValue L I g R t x ≤ (∫ s in (0 : ℝ)..t, L (I s) (η s) (deriv η s)) + g (η 0) := by
  obtain ⟨γ, hγ, hγx, hmin⟩ := exists_lipschitzWith_minimizer hL hp hsub hg hI ht R x
  have hleast : IsLeast (constrainedActions L I g R t x)
      ((∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + g (γ 0)) :=
    ⟨⟨γ, hγ, hγx, rfl⟩, fun a ⟨η, hη, hηx, ha⟩ ↦ ha ▸ hmin η hη hηx⟩
  rw [constrainedValue, hleast.csInf_eq]
  exact hmin η hη hηx

/-- `V_R` is non-increasing in `R`. -/
theorem constrainedValue_anti (ht : t ∈ Ico 0 T) {R R' : ℝ≥0} (hR : R ≤ R') (x : 𝔼) :
    constrainedValue L I g R' t x ≤ constrainedValue L I g R t x := by
  obtain ⟨γ, hγ, hγx, hval⟩ := exists_constrainedValue_eq hL hp hsub hg hI ht R x
  rw [← hval]
  exact constrainedValue_le hL hp hsub hg hI ht (hγ.weaken hR) hγx

/-- `V ≤ V_R`: Lipschitz curves are admissible in (1.4). -/
theorem variationalSolution_le_constrainedValue (ht : t ∈ Ico 0 T) (R : ℝ≥0) (x : 𝔼) :
    variationalSolution L I g t x ≤ (constrainedValue L I g R t x : EReal) := by
  obtain ⟨γ, hγ, hγx, hval⟩ := exists_constrainedValue_eq hL hp hsub hg hI ht R x
  rw [← hval]
  exact variationalSolution_le hγ.lipschitzOnWith.absolutelyContinuousOnInterval hγx
    (intervalIntegrable_action_of_lipschitzWith hL hI ht hγ)

/-- **`V_R(t, ·)` is Lipschitz on balls, with a constant independent of `R` and of
`t ∈ [0, T)`.** -/
theorem exists_constrainedValue_le_add_mul
    (hLx : ∀ i v, Differentiable ℝ (fun y ↦ L i y v)) (hL3 : SatisfiesL3 L)
    (hL4 : SatisfiesL4 L) (hgL : LocallyLipschitz g) (hg0 : ∀ x, 0 ≤ g x) (K : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ R : ℝ≥0, ∀ t ∈ Ico 0 T, ∀ x y : 𝔼, ‖x‖ ≤ K → ‖y‖ ≤ K →
      constrainedValue L I g R t y ≤ constrainedValue L I g R t x + Λ * ‖y - x‖ := by
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  obtain ⟨CΘ, -, Θ, hΘ, -, hLb⟩ := hL3 J hJ
  obtain ⟨C₀, hC₀, hup⟩ := exists_abs_integral_const_le hL hI K
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : 𝔼) K).exists_bound_of_continuousOn
    hgL.continuous.continuousOn
  set M : ℝ := |G| + C₀ * |T| + 1 with hM
  obtain ⟨K', hK'⟩ := exists_bound_of_action_le hL3 hI hg0 K M
  set H₀ : ℝ := 2 * |K| with hH₀
  obtain ⟨α, hα, β, hβ, hαβ⟩ := hL4 J hJ (|K'| + H₀ + 1) (by positivity)
  obtain ⟨Kg, hKg⟩ := hgL.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : 𝔼) (|K'| + H₀))
  have hM0 : 0 ≤ M + α / β * |T| := by positivity
  refine ⟨β * Real.exp (β * H₀) * (M + α / β * |T|) + Kg, by positivity,
    fun R t ht x y hx hy ↦ ?_⟩
  obtain ⟨γ, hγ, hγx, hval⟩ := exists_constrainedValue_eq hL hp hsub hg hI ht R x
  have hγac : AbsolutelyContinuousOnInterval γ 0 t :=
    hγ.lipschitzOnWith.absolutelyContinuousOnInterval
  have hint := intervalIntegrable_action_of_lipschitzWith hL hI ht hγ
  have htT : t ≤ |T| := ht.2.le.trans (le_abs_self T)
  -- the minimal action is bounded: compare with the constant curve
  have hAM : (∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + g (γ 0) ≤ M := by
    have h1 := constrainedValue_le (g := g) hL hp hsub hg hI ht
      ((LipschitzWith.const x).weaken (bot_le : (0 : ℝ≥0) ≤ R)) rfl
    simp only [deriv_const'] at h1
    have h2 := hup t ht x hx
    have h3 : g x ≤ |G| := by
      have := hG x (by simpa using hx)
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self G))
    have h4 : C₀ * t ≤ C₀ * |T| := mul_le_mul_of_nonneg_left htT hC₀
    rw [hval]
    linarith [le_abs_self (∫ s in (0 : ℝ)..t, L (I s) x 0)]
  obtain ⟨-, hsup⟩ := hK' t ht γ hγac hint (by rw [hγx]; exact hx) hAM
  have hsup' : ∀ r ∈ Icc 0 t, ‖γ r‖ ≤ |K'| := fun r hr ↦ (hsup r hr).trans (le_abs_self K')
  have hh : ‖y - x‖ ≤ H₀ := by
    have := norm_sub_le y x
    linarith [le_abs_self K]
  obtain ⟨-, hshift⟩ := integral_shift_le (CΘ := CΘ) hL hLx hI hIJ
    (fun i hi x v ↦ by linarith [hLb i hi x v, hΘ _ (norm_nonneg v)]) hβ
    (fun i hi y hy v ↦ hαβ i hi y hy v) ht hγac hint hsup' hh
  have hηlip : LipschitzWith R (fun s ↦ γ s + (y - x)) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_add_right]
      exact hγ.dist_le_mul a b
  have hV := constrainedValue_le (g := g) hL hp hsub hg hI ht hηlip
    (show γ t + (y - x) = y by rw [hγx]; abel)
  simp only [deriv_add_const'] at hV
  have hg1 : g (γ 0 + (y - x)) ≤ g (γ 0) + Kg * ‖y - x‖ := by
    have h0 : ‖γ 0‖ ≤ |K'| := hsup' 0 ⟨le_rfl, ht.1⟩
    have h1 := hKg.dist_le_mul (γ 0 + (y - x)) (by
      rw [mem_closedBall_zero_iff]
      linarith [norm_add_le (γ 0) (y - x)]) (γ 0) (by
      rw [mem_closedBall_zero_iff]
      linarith [abs_nonneg K])
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at h1
    linarith [le_abs_self (g (γ 0 + (y - x)) - g (γ 0))]
  have hLint : (∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + α / β * t ≤
      M + α / β * |T| := by
    have h1 : α / β * t ≤ α / β * |T| := mul_le_mul_of_nonneg_left htT (by positivity)
    linarith [hg0 (γ 0)]
  have h7 := mul_le_mul_of_nonneg_left hLint
    (show 0 ≤ ‖y - x‖ * (β * Real.exp (β * H₀)) by positivity)
  rw [← hval]
  nlinarith

end Existence

end CalvezLam.Internal
