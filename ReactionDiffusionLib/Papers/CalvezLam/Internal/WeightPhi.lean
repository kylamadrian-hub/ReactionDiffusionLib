/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# The weights `φ₁`, `φ₂` of the proof of Theorem 1

Calvez–Lam (arXiv:1809.05317v1), (3.3) (p. 10): "the positive weight `φ₁` is given by
`φ₁(t, s) = ∫₀¹ ∂L/∂I ((1 − θ) I₁(s) + θ I₂(s), γ₂ᵗ(s), γ̇₂ᵗ(s)) dθ`", and (3.6)
(p. 11): "By Assumption
(L2) and the uniform boundedness of `(Iⱼ(s), γⱼᵗ(s), γ̇ⱼᵗ(s))` [...] there exists `λ > 0` such
that `min φⱼ(t, s) ≥ λ`".

* `weight L i₁ i₂ y v = ∫₀¹ ∂_I L(i₂ + θ (i₁ − i₂), y, v) dθ`;
* `sub_eq_weight_mul`: `L(i₁, y, v) − L(i₂, y, v) = weight · (i₁ − i₂)`;
* `exists_weight_bounds`: on a compact box, `weight ≥ λ > 0` and `weight` is Lipschitz.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology Metric
open scoped NNReal

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {L : ℝ → 𝔼 → 𝔼 → ℝ}

/-- `∂L/∂I` as a function of `(I, x, v)`. -/
@[expose] noncomputable def derivI (L : ℝ → 𝔼 → 𝔼 → ℝ) (z : ℝ × 𝔼 × 𝔼) : ℝ :=
  deriv (fun J ↦ L J z.2.1 z.2.2) z.1

/-- The weight (3.3): the mean value of `∂L/∂I` between `i₂` and `i₁`. -/
@[expose] noncomputable def weight (L : ℝ → 𝔼 → 𝔼 → ℝ) (i₁ i₂ : ℝ) (y v : 𝔼) : ℝ :=
  ∫ θ in (0 : ℝ)..1, derivI L (i₂ + θ * (i₁ - i₂), y, v)

variable (hL : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))

include hL

theorem hasDerivAt_derivI (i : ℝ) (y v : 𝔼) :
    HasDerivAt (fun J ↦ L J y v) (derivI L (i, y, v)) i := by
  have h1 : DifferentiableAt ℝ (fun J ↦ L J y v) i :=
    (hL.comp (by fun_prop : ContDiff ℝ 2 (fun J : ℝ ↦ (J, y, v)))).differentiable (by norm_num) i
  exact h1.hasDerivAt

theorem derivI_eq (z : ℝ × 𝔼 × 𝔼) :
    derivI L z =
      fderiv ℝ (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2) z ((1 : ℝ), (0 : 𝔼), (0 : 𝔼)) := by
  obtain ⟨i, y, v⟩ := z
  have h1 : HasFDerivAt (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2)
      (fderiv ℝ (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2) (i, y, v)) (i, y, v) :=
    (hL.differentiable (by norm_num) _).hasFDerivAt
  have h2 : HasDerivAt (fun J : ℝ ↦ (J, y, v)) ((1 : ℝ), (0 : 𝔼), (0 : 𝔼)) i :=
    (hasDerivAt_id i).prodMk ((hasDerivAt_const i y).prodMk (hasDerivAt_const i v))
  have h3 := h1.comp_hasDerivAt i h2
  exact (hasDerivAt_derivI hL i y v).unique h3

theorem contDiff_derivI : ContDiff ℝ 1 (derivI L) := by
  have h1 : derivI L = fun z ↦
      fderiv ℝ (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2) z ((1 : ℝ), (0 : 𝔼), (0 : 𝔼)) :=
    funext (derivI_eq hL)
  rw [h1]
  exact (hL.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- `L(i₁, y, v) − L(i₂, y, v) = φ · (i₁ − i₂)`. -/
theorem sub_eq_weight_mul (i₁ i₂ : ℝ) (y v : 𝔼) :
    L i₁ y v - L i₂ y v = weight L i₁ i₂ y v * (i₁ - i₂) := by
  have hc : Continuous fun θ : ℝ ↦ derivI L (i₂ + θ * (i₁ - i₂), y, v) :=
    (contDiff_derivI hL).continuous.comp (by fun_prop)
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun θ : ℝ ↦ L (i₂ + θ * (i₁ - i₂)) y v)
      (derivI L (i₂ + θ * (i₁ - i₂), y, v) * (i₁ - i₂)) θ := fun θ _ ↦ by
    have h2 : HasDerivAt (fun θ : ℝ ↦ i₂ + θ * (i₁ - i₂)) (i₁ - i₂) θ := by
      simpa using ((hasDerivAt_id θ).mul_const (i₁ - i₂)).const_add i₂
    exact (hasDerivAt_derivI hL _ y v).comp θ h2
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hc.mul continuous_const).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const] at h3
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at h3
  rw [weight, h3]

/-- On a compact box, the weight is bounded below by some `λ > 0` (under (L2)) and is
Lipschitz. -/
theorem exists_weight_bounds (hL2 : SatisfiesL2 L) {J K R : ℝ} (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hR : 0 ≤ R) :
    ∃ lam > (0 : ℝ), ∃ C : ℝ≥0,
      (∀ i₁ ∈ Icc (-J) J, ∀ i₂ ∈ Icc (-J) J, ∀ y v : 𝔼, ‖y‖ ≤ K → ‖v‖ ≤ R →
        lam ≤ weight L i₁ i₂ y v) ∧
      LipschitzOnWith C (fun z : ℝ × ℝ × 𝔼 × 𝔼 ↦ weight L z.1 z.2.1 z.2.2.1 z.2.2.2)
        (Icc (-J) J ×ˢ (Icc (-J) J ×ˢ (closedBall (0 : 𝔼) K ×ˢ closedBall (0 : 𝔼) R))) := by
  have hcomp : IsCompact (Icc (-J) J ×ˢ (closedBall (0 : 𝔼) K ×ˢ closedBall (0 : 𝔼) R)) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hne : (Icc (-J) J ×ˢ (closedBall (0 : 𝔼) K ×ˢ closedBall (0 : 𝔼) R)).Nonempty :=
    ⟨(0, 0, 0), ⟨by linarith, hJ⟩, by simpa using hK, by simpa using hR⟩
  have hcont := (contDiff_derivI hL).continuous
  obtain ⟨z₀, hz₀, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  obtain ⟨LD, hLD⟩ := ((contDiff_derivI hL).locallyLipschitz.locallyLipschitzOn
    ).exists_lipschitzOnWith_of_compact hcomp
  have hseg : ∀ i₁ ∈ Icc (-J) J, ∀ i₂ ∈ Icc (-J) J, ∀ θ ∈ Icc (0 : ℝ) 1,
      i₂ + θ * (i₁ - i₂) ∈ Icc (-J) J := fun i₁ h₁ i₂ h₂ θ hθ ↦ by
    constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2, hθ.1, hθ.2]
  have hci : ∀ (i₁ i₂ : ℝ) (y v : 𝔼),
      Continuous fun θ : ℝ ↦ derivI L (i₂ + θ * (i₁ - i₂), y, v) := fun i₁ i₂ y v ↦
    hcont.comp (by fun_prop)
  refine ⟨derivI L z₀, by simpa [derivI] using hL2 z₀.1 z₀.2.1 z₀.2.2, LD,
    fun i₁ h₁ i₂ h₂ y v hy hv ↦ ?_, LipschitzOnWith.of_dist_le_mul fun z hz z' hz' ↦ ?_⟩
  · have h1 := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one
      (f := fun _ ↦ derivI L z₀) (g := fun θ ↦ derivI L (i₂ + θ * (i₁ - i₂), y, v))
      (intervalIntegrable_const (μ := volume)) ((hci i₁ i₂ y v).intervalIntegrable 0 1) fun θ hθ ↦
        hmin ⟨hseg i₁ h₁ i₂ h₂ θ hθ, by simpa using hy, by simpa using hv⟩
    simpa [weight] using h1
  · obtain ⟨i₁, i₂, y, v⟩ := z
    obtain ⟨j₁, j₂, y', v'⟩ := z'
    obtain ⟨h₁, h₂, hy, hv⟩ := hz
    obtain ⟨k₁, k₂, hy', hv'⟩ := hz'
    simp only at h₁ h₂ hy hv k₁ k₂ hy' hv'
    change dist (weight L i₁ i₂ y v) (weight L j₁ j₂ y' v') ≤ LD * dist (i₁, i₂, y, v)
      (j₁, j₂, y', v')
    rw [Real.dist_eq, weight, weight, ← intervalIntegral.integral_sub
      ((hci i₁ i₂ y v).intervalIntegrable 0 1) ((hci j₁ j₂ y' v').intervalIntegrable 0 1)]
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := LD * dist (i₁, i₂, y, v) (j₁, j₂, y', v'))
      (f := fun θ ↦ derivI L (i₂ + θ * (i₁ - i₂), y, v) - derivI L (j₂ + θ * (j₁ - j₂), y', v'))
      (fun θ hθ ↦ by
        rw [uIoc_of_le zero_le_one] at hθ
        have hθ' : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
        have h4 := hLD.dist_le_mul (i₂ + θ * (i₁ - i₂), y, v) ⟨hseg i₁ h₁ i₂ h₂ θ hθ', hy, hv⟩
          (j₂ + θ * (j₁ - j₂), y', v') ⟨hseg j₁ k₁ j₂ k₂ θ hθ', hy', hv'⟩
        rw [Real.dist_eq] at h4
        refine h4.trans (mul_le_mul_of_nonneg_left ?_ LD.coe_nonneg)
        simp only [Prod.dist_eq, Real.dist_eq]
        refine max_le ?_ ((le_max_right _ _).trans (le_max_right _ _))
        have h5 : i₂ + θ * (i₁ - i₂) - (j₂ + θ * (j₁ - j₂)) =
            (1 - θ) * (i₂ - j₂) + θ * (i₁ - j₁) := by ring
        have h6 := abs_add_le ((1 - θ) * (i₂ - j₂)) (θ * (i₁ - j₁))
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_pos hθ.1] at h6
        have h7 : |i₂ - j₂| ≤ max |i₁ - j₁| (max |i₂ - j₂| (max (dist y y') (dist v v'))) :=
          (le_max_left _ _).trans (le_max_right _ _)
        have h8 : |i₁ - j₁| ≤ max |i₁ - j₁| (max |i₂ - j₂| (max (dist y y') (dist v v'))) :=
          le_max_left _ _
        rw [h5]
        nlinarith [hθ.1, hθ.2])
    simpa using h3

end CalvezLam.Internal
