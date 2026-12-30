/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.MinimizerExistence
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.VelocityBV

/-!
# Calvez–Lam, Lemma 6

Calvez–Lam (arXiv:1809.05317v1), Lemma 6 (p. 7): "For each `K`, there exists a constant `C_K`
such that, uniformly for `(t, x) ∈ (0, T) × B(0, K)`, any minimizing curve `γ^{t,x} ∈ AC(0, t)`
associated with (1.4) satisfies `[γ̇^{t,x}]_BV(0,t) ≤ C_K (t + [I]_BV(0,t))`" (2.1), with the
bound `‖γ^{t,x}‖_{L^∞(0,t)} + ‖γ̇^{t,x}‖_{L^∞(0,t)} ≤ C_K` of Steps #1–#2 of its proof.

Form proved here (`lemma9`; the name follows the numbering of the journal version of the
paper): for every `(t, x) ∈ (0, T) × B̄(0, K)` there is a minimising curve of (1.4) with these
bounds; (2.1) holds for a representative `w` of `γ̇` and the pointwise variation. The existence
of the minimising curve is part of the statement. The paper's bound for every minimising curve
is not needed for Theorems 1 and 9, which use one optimal trajectory at each point.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {H : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {g : 𝔼 → ℝ} {T : ℝ}

/-- **Calvez–Lam, Lemma 6**, with the existence of the minimising curve. -/
theorem lemma9 (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2))
    (hH1 : SatisfiesH1 H) (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hgL : LocallyLipschitz g) (hg0 : ∀ x, 0 ≤ g x) (hI : BoundedVariationOn I (Ioo 0 T))
    (K : ℝ) :
    ∃ (R₀ : ℝ≥0) (C : ℝ) (C₁ C₂ : ℝ≥0) (C₃ : ℝ), ∀ t ∈ Ioo 0 T, ∀ x : 𝔼, ‖x‖ ≤ K →
      ∃ (γ w : ℝ → 𝔼), LipschitzWith R₀ γ ∧ γ t = x ∧
        variationalSolution (lagrangian H) I g t x =
          (((∫ s in (0 : ℝ)..t, lagrangian H (I s) (γ s) (deriv γ s)) + g (γ 0) : ℝ) : EReal) ∧
        (∀ s ∈ Icc 0 t, ‖γ s‖ ≤ C) ∧
        (∀ᵐ s ∂volume.restrict (Ioc 0 t), deriv γ s = w s) ∧
        (∀ s ∈ Ioo 0 t, ‖w s‖ ≤ C₃) ∧
        eVariationOn w (Ioo 0 t) ≤ C₁ * eVariationOn I (Ioo 0 t) + C₂ * ENNReal.ofReal t := by
  have hL := continuous_lagrangian hH hH1
  have hp := continuous_momentum hH hH1
  have hq := continuous_gradX hH hH1
  obtain ⟨R₀, hR₀⟩ := exists_lipschitz_minimizer hL hp
    (fun i y v v' ↦ lagrangian_add_inner_momentum_le hH hH1 i y v v')
    (fun i v ↦ differentiable_lagrangian_x hH hH1 i v) hL3 hL4 hgL hg0 hI K
  obtain ⟨J, -, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  obtain ⟨C₁, C₂, C₃, hBV⟩ := exists_velocity_representative hH hH1 J (|K| + R₀ * |T|) |T| R₀
  refine ⟨R₀, |K| + R₀ * |T|, C₁, C₂, C₃, fun t ht x hx ↦ ?_⟩
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  have htT : t ≤ |T| := ht.2.le.trans (le_abs_self T)
  obtain ⟨γ, hγ, hγx, hval, hmin⟩ := hR₀ t ht' x hx
  have hγK : ∀ s ∈ Icc 0 t, ‖γ s‖ ≤ |K| + R₀ * |T| := fun s hs ↦ by
    have h1 := norm_le_of_lipschitzWith_of_eq hγ hγx hs
    have h2 : (R₀ : ℝ) * t ≤ R₀ * |T| := mul_le_mul_of_nonneg_left htT R₀.coe_nonneg
    linarith [le_abs_self K]
  obtain ⟨c, hEL⟩ := exists_eq_const_add_integral_of_minimizer hL hq hp
    (fun i y v a b ↦ hasDerivAt_lagrangian_line hH hH1 i y v a b) hI ht
    (show R₀ < R₀ + 1 from lt_add_one R₀) hγ (fun η hη hη0 hηt ↦ by
      have h1 := hmin η hη (hηt.trans hγx)
      rw [hη0] at h1
      linarith)
  obtain ⟨w, hw, hwb, hvar⟩ := hBV I T hI hIJ t ht htT γ hγ hγK c hEL
  exact ⟨γ, w, hγ, hγx, hval, hγK, hw, hwb, hvar⟩

end CalvezLam.Internal
