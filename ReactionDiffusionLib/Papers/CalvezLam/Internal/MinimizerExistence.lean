/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Truncation
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.VelocityBound
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Existence of minimising curves for the variational solution (1.4)

Calvez–Lam (arXiv:1809.05317v1), Section 2 (p. 7): "any minimizing curve `γ` in (1.4)", and
Lemma 6, Steps #1–#2 (pp. 8–9): minimising curves ending in `B(0, K)` are bounded in `W^{1,∞}`
uniformly.

* `exists_lipschitzWith_eq_on_Icc`: a Lipschitz curve whose velocity is bounded by `R₀` a.e. on
  `(0, t)` agrees on `[0, t]` with a globally `R₀`-Lipschitz curve;
* `exists_constrainedValue_eq_of_le`: `V_R = V_{R₀}` on `[0, T) × B̄(0, K)` for `R ≥ R₀(K)`;
* `exists_variationalSolution_eq_constrainedValue`: `V = V_{R₀}` there;
* `exists_lipschitz_minimizer`: for `|x| ≤ K` the infimum (1.4) is attained by an
  `R₀`-Lipschitz curve, which also minimises among `(R₀ + 1)`-Lipschitz curves.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

/-- A Lipschitz curve with `|γ̇| ≤ R₀` a.e. on `(0, t)` agrees on `[0, t]` with a globally
`R₀`-Lipschitz curve having the same derivative on `(0, t)`. -/
theorem exists_lipschitzWith_eq_on_Icc {γ : ℝ → 𝔼} {R : ℝ≥0} {R₀ t : ℝ} (hγ : LipschitzWith R γ)
    (ht : 0 ≤ t) (hR₀ : 0 ≤ R₀) (hae : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖deriv γ s‖ ≤ R₀) :
    ∃ η : ℝ → 𝔼, LipschitzWith R₀.toNNReal η ∧ (∀ s ∈ Icc 0 t, η s = γ s) ∧
      ∀ s ∈ Ioo 0 t, deriv η s = deriv γ s := by
  have key : ∀ a ∈ Icc 0 t, ∀ b ∈ Icc 0 t, a ≤ b → dist (γ a) (γ b) ≤ R₀ * (b - a) :=
    fun a ha b hb hab ↦ by
      have hac : AbsolutelyContinuousOnInterval γ a b :=
        hγ.lipschitzOnWith.absolutelyContinuousOnInterval
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := a) (b := b)
        (C := R₀) (f := deriv γ) (by
          filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae] with x hx hmem
          rw [uIoc_of_le hab] at hmem
          exact hx ⟨ha.1.trans_lt hmem.1, hmem.2.trans hb.2⟩)
      rw [hac.integral_deriv_eq_sub_of_finiteDimensional, abs_of_nonneg (sub_nonneg.mpr hab)]
        at h1
      rwa [dist_comm, dist_eq_norm]
  have hc : ∀ s : ℝ, max 0 (min s t) ∈ Icc 0 t := fun s ↦
    ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩
  have hcl : ∀ a b : ℝ, |max 0 (min a t) - max 0 (min b t)| ≤ |a - b| := fun a b ↦ by
    have h1 := ((LipschitzWith.id.min_const t).const_max 0).dist_le_mul a b
    simpa [Real.dist_eq] using h1
  refine ⟨fun s ↦ γ (max 0 (min s t)), LipschitzWith.of_dist_le_mul fun a b ↦ ?_,
    fun s hs ↦ by
      change γ (max 0 (min s t)) = γ s
      rw [min_eq_left hs.2, max_eq_right hs.1], fun s hs ↦ ?_⟩
  · rw [Real.coe_toNNReal _ hR₀, Real.dist_eq]
    have h3 := mul_le_mul_of_nonneg_left (hcl a b) hR₀
    rcases le_total (max 0 (min a t)) (max 0 (min b t)) with h | h
    · have h4 := key _ (hc a) _ (hc b) h
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at h3
      exact h4.trans h3
    · have h4 := key _ (hc b) _ (hc a) h
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at h3
      rw [dist_comm]
      exact h4.trans h3
  · refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    rw [min_eq_left hr.2.le, max_eq_right hr.1.le]

variable {L : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {g : 𝔼 → ℝ} {T : ℝ}

section Existence

variable (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2)) {p : ℝ → 𝔼 → 𝔼 → 𝔼}
  (hp : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ p z.1 z.2.1 z.2.2))
  (hsub : ∀ i y v v', L i y v + ⟪p i y v, v' - v⟫_ℝ ≤ L i y v')
  (hLx : ∀ i v, Differentiable ℝ (fun y ↦ L i y v)) (hL3 : SatisfiesL3 L)
  (hL4 : SatisfiesL4 L) (hgL : LocallyLipschitz g) (hg0 : ∀ x, 0 ≤ g x)
  (hI : BoundedVariationOn I (Ioo 0 T))

include hL hp hsub hLx hL3 hL4 hgL hg0 hI

/-- `V_R = V_{R₀}` on `[0, T) × B̄(0, K)` for `R ≥ R₀`, and `V_R` is attained by an
`R₀`-Lipschitz curve. -/
theorem exists_constrainedValue_eq_of_le (K : ℝ) :
    ∃ R₀ : ℝ≥0, ∀ R : ℝ≥0, R₀ ≤ R → ∀ t ∈ Ico 0 T, ∀ x : 𝔼, ‖x‖ ≤ K →
      constrainedValue L I g R t x = constrainedValue L I g R₀ t x ∧
      ∃ η : ℝ → 𝔼, LipschitzWith R₀ η ∧ η t = x ∧
        (∫ s in (0 : ℝ)..t, L (I s) (η s) (deriv η s)) + g (η 0) =
          constrainedValue L I g R t x := by
  have hg := hgL.continuous
  obtain ⟨R₀, hR₀, hbound⟩ := exists_norm_deriv_le_of_minimizer hL hp hsub hLx hL3 hL4 hgL hg0
    hI K
  refine ⟨R₀.toNNReal, fun R hR t ht x hx ↦ ?_⟩
  obtain ⟨γ, hγ, hγx, hval⟩ := exists_constrainedValue_eq hL hp hsub hg hI ht R x
  have hae := hbound R t ht γ hγ (hγx ▸ hx) (hγx ▸ hval)
  obtain ⟨η, hη, hηeq, hηd⟩ := exists_lipschitzWith_eq_on_Icc hγ ht.1 hR₀ hae
  have hηt : η t = x := (hηeq t ⟨ht.1, le_rfl⟩).trans hγx
  have hA : (∫ s in (0 : ℝ)..t, L (I s) (η s) (deriv η s)) + g (η 0) =
      constrainedValue L I g R t x := by
    rw [← hval, hηeq 0 ⟨le_rfl, ht.1⟩]
    congr 1
    refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
    rw [uIoo_of_le ht.1] at hs
    simp only [hηeq s ⟨hs.1.le, hs.2.le⟩, hηd s hs]
  refine ⟨le_antisymm (constrainedValue_anti hL hp hsub hg hI ht hR x) ?_, η, hη, hηt, hA⟩
  rw [← hA]
  exact constrainedValue_le hL hp hsub hg hI ht hη hηt

/-- **`V = V_{R₀}` on `[0, T) × B̄(0, K)`.** -/
theorem exists_variationalSolution_eq_constrainedValue (K : ℝ) :
    ∃ R₀ : ℝ≥0, ∀ t ∈ Ico 0 T, ∀ x : 𝔼, ‖x‖ ≤ K →
      variationalSolution L I g t x = (constrainedValue L I g R₀ t x : EReal) := by
  have hg := hgL.continuous
  obtain ⟨R₀, hR₀⟩ := exists_constrainedValue_eq_of_le hL hp hsub hLx hL3 hL4 hgL hg0 hI K
  obtain ⟨Λ, hΛ, hlip⟩ := exists_constrainedValue_le_add_mul hL hp hsub hg hI hLx hL3 hL4 hgL
    hg0 (|K| + 1)
  refine ⟨R₀, fun t ht x hx ↦ le_antisymm
    (variationalSolution_le_constrainedValue hL hp hsub hg hI ht R₀ x)
    (le_iInf₂ fun γ hγ ↦ ?_)⟩
  rw [EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ε' : ℝ := min 1 (ε / (1 + Λ)) with hε'
  have hε'pos : 0 < ε' := lt_min one_pos (by positivity)
  obtain ⟨n, η, hη, hη0, hηt, hηA⟩ := exists_lipschitzWith_approx hL hLx hL4 hI ht hγ.1 hγ.2.2
    hε'pos
  rw [hγ.2.1] at hηt
  set R' : ℝ≥0 := max (n : ℝ≥0) R₀ with hR'
  have h1 := (hR₀ R' (le_max_right _ _) t ht x hx).1
  have h2 := constrainedValue_anti (g := g) hL hp hsub hg hI ht (le_max_left (n : ℝ≥0) R₀) x
  have h3 := constrainedValue_le (g := g) hL hp hsub hg hI ht hη rfl
  have hηK : ‖η t‖ ≤ |K| + 1 := by
    have h4 : ‖η t‖ ≤ ‖x‖ + ‖η t - x‖ := by simpa using norm_add_le x (η t - x)
    linarith [min_le_left 1 (ε / (1 + Λ)), le_abs_self K]
  have h5 := hlip (n : ℝ≥0) t ht (η t) x hηK (hx.trans (by linarith [le_abs_self K]))
  rw [norm_sub_rev] at h5
  have h6 : (1 + Λ) * ε' ≤ ε := by
    have h7 : ε' ≤ ε / (1 + Λ) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h7
    linarith
  have h8 : Λ * ‖η t - x‖ ≤ Λ * ε' := mul_le_mul_of_nonneg_left hηt hΛ
  rw [hη0] at h3
  linarith

/-- **Existence of minimising curves.** For `|x| ≤ K` and `t ∈ [0, T)` the infimum (1.4) is
attained by an `R₀`-Lipschitz curve, `R₀` depending only on `K`; this curve also minimises the
action among the `(R₀ + 1)`-Lipschitz curves ending at `x`. -/
theorem exists_lipschitz_minimizer (K : ℝ) :
    ∃ R₀ : ℝ≥0, ∀ t ∈ Ico 0 T, ∀ x : 𝔼, ‖x‖ ≤ K → ∃ γ : ℝ → 𝔼, LipschitzWith R₀ γ ∧ γ t = x ∧
      variationalSolution L I g t x =
        (((∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + g (γ 0) : ℝ) : EReal) ∧
      ∀ η : ℝ → 𝔼, LipschitzWith (R₀ + 1) η → η t = x →
        (∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + g (γ 0) ≤
          (∫ s in (0 : ℝ)..t, L (I s) (η s) (deriv η s)) + g (η 0) := by
  have hg := hgL.continuous
  obtain ⟨R₀, hR₀⟩ := exists_constrainedValue_eq_of_le hL hp hsub hLx hL3 hL4 hgL hg0 hI K
  obtain ⟨R₁, hR₁⟩ := exists_variationalSolution_eq_constrainedValue hL hp hsub hLx hL3 hL4 hgL
    hg0 hI K
  refine ⟨R₀, fun t ht x hx ↦ ?_⟩
  obtain ⟨h1, γ, hγ, hγx, hval⟩ := hR₀ (R₀ + 1) (le_add_of_nonneg_right zero_le_one) t ht x hx
  have h2 := (hR₀ (max R₁ R₀) (le_max_right _ _) t ht x hx).1
  have h3 := constrainedValue_anti (g := g) hL hp hsub hg hI ht (le_max_left R₁ R₀) x
  have h4 := variationalSolution_le_constrainedValue (g := g) hL hp hsub hg hI ht R₀ x
  have h5 := hR₁ t ht x hx
  refine ⟨γ, hγ, hγx, ?_, fun η hη hηx ↦ ?_⟩
  · rw [hval, h1]
    refine le_antisymm h4 ?_
    rw [h5, EReal.coe_le_coe_iff]
    linarith
  · rw [hval]
    exact constrainedValue_le hL hp hsub hg hI ht hη hηx

end Existence

end CalvezLam.Internal
