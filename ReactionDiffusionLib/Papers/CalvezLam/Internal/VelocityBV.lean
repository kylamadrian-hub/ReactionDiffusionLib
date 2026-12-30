/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.BVCalculus
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.EulerLagrange
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.LagrangianVariation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Lemma 6, Step #3: the velocity of a minimising curve has bounded variation

Calvez–Lam (arXiv:1809.05317v1), Lemma 6, Step #3 (p. 9): "`p(s) = dᵥL(I(s), γ(s), γ̇(s))` is
Lipschitz continuous [...]. By the Fenchel-Legendre duality, we have
`γ̇(s) = dₚH(I(s), γ(s), p(s))`. Therefore, `γ̇` is `BV`", with
"`[γ̇]_BV(0,t) ≤ [dₚH]_Lip ([p]_BV(0,t) + [γ]_BV(0,t) + [I]_BV(0,t))`", whence (2.1).

Here: for a Lipschitz curve `γ` satisfying the Euler–Lagrange equation in integral form,
`w(s) = ∇ₚH(I(s), γ(s), p̃(s))` with `p̃(s) = c + ∫₀ˢ ∇ₓL` equals `γ̇` almost everywhere on `(0, t)`
and has pointwise variation at most `C₁ [I]_BV(0,t) + C₂ t` (`exists_velocity_representative`).
The chain rule for functions of bounded variation is replaced by the Lipschitz bound for the
pointwise variation of a composition.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped NNReal ENNReal RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {H : ℝ → 𝔼 → 𝔼 → ℝ}

/-- `dₚH(I, x, p)` as a function of `(I, x, p)`: the restriction of the total derivative. -/
@[expose] noncomputable def fderivP (H : ℝ → 𝔼 → 𝔼 → ℝ) (z : ℝ × 𝔼 × 𝔼) : 𝔼 →L[ℝ] ℝ :=
  (fderiv ℝ (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2) z).comp
    ((0 : 𝔼 →L[ℝ] ℝ).prod ((0 : 𝔼 →L[ℝ] 𝔼).prod (ContinuousLinearMap.id ℝ 𝔼)))

theorem contDiff_fderivP (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) :
    ContDiff ℝ 1 (fderivP H) :=
  (hH.fderiv_right (m := 1) (by norm_num)).clm_comp contDiff_const

theorem fderiv_fiber_eq_fderivP (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2))
    (i : ℝ) (y p : 𝔼) : fderiv ℝ (H i y) p = fderivP H (i, y, p) := by
  have h1 : HasFDerivAt (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)
      (fderiv ℝ (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2) (i, y, p)) (i, y, p) :=
    (hH.differentiable (by norm_num) _).hasFDerivAt
  have h2 : HasFDerivAt (fun w : 𝔼 ↦ (i, y, w))
      ((0 : 𝔼 →L[ℝ] ℝ).prod ((0 : 𝔼 →L[ℝ] 𝔼).prod (ContinuousLinearMap.id ℝ 𝔼))) p :=
    (hasFDerivAt_const i p).prodMk ((hasFDerivAt_const y p).prodMk (hasFDerivAt_id p))
  have h3 := h1.comp p h2
  have h4 : HasFDerivAt (H i y) (fderivP H (i, y, p)) p := h3
  exact h4.fderiv

/-- **Lemma 6, Step #3.** A representative of the velocity with bounded variation. -/
theorem exists_velocity_representative
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (J K T₀ : ℝ) (R₀ : ℝ≥0) :
    ∃ (C₁ C₂ : ℝ≥0) (C₃ : ℝ), ∀ (I : ℝ → ℝ) (T : ℝ), BoundedVariationOn I (Ioo 0 T) →
      (∀ s ∈ Ioo 0 T, I s ∈ Ioo (-J) J) → ∀ t ∈ Ioo 0 T, t ≤ T₀ → ∀ γ : ℝ → 𝔼,
      LipschitzWith R₀ γ → (∀ s ∈ Icc 0 t, ‖γ s‖ ≤ K) → ∀ c : 𝔼,
      (∀ᵐ s ∂volume.restrict (Ioc 0 t), momentum H (I s) (γ s) (deriv γ s) =
        c + ∫ r in (0 : ℝ)..s, gradX H (I r) (γ r) (deriv γ r)) →
      ∃ w : ℝ → 𝔼, (∀ᵐ s ∂volume.restrict (Ioc 0 t), deriv γ s = w s) ∧
        (∀ s ∈ Ioo 0 t, ‖w s‖ ≤ C₃) ∧
        eVariationOn w (Ioo 0 t) ≤ C₁ * eVariationOn I (Ioo 0 t) + C₂ * ENNReal.ofReal t := by
  obtain ⟨Cq, hCq⟩ := exists_norm_le_of_continuous (continuous_gradX hH hH1) J K R₀
  obtain ⟨Cp, hCp⟩ := exists_norm_le_of_continuous (continuous_momentum hH hH1) J K R₀
  set P : ℝ := |Cp| + 2 * |Cq| * |T₀| with hP
  have hcomp : IsCompact (Icc (-J) J ×ˢ (closedBall (0 : 𝔼) K ×ˢ closedBall (0 : 𝔼) P)) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨LF, hLF⟩ := ((contDiff_fderivP hH).locallyLipschitz.locallyLipschitzOn
    ).exists_lipschitzOnWith_of_compact hcomp
  obtain ⟨C₃, hC₃⟩ := hcomp.exists_bound_of_continuousOn
    (contDiff_fderivP hH).continuous.continuousOn
  refine ⟨LF, LF * (R₀ + |Cq|.toNNReal), C₃, fun I T hI hIJ t ht htT₀ γ hγ hγK c hEL ↦ ?_⟩
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  have hsI : ∀ s ∈ Ioc 0 t, I s ∈ Ioo (-J) J := fun s hs ↦ hIJ s ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hd : ∀ s, ‖deriv γ s‖ ≤ R₀ := fun s ↦ norm_deriv_le_of_lipschitz hγ
  -- the primitive `p̃`
  set q' : ℝ → 𝔼 := (Ioc 0 t).indicator (fun r ↦ gradX H (I r) (γ r) (deriv γ r)) with hq'
  have hq'm : AEStronglyMeasurable q' volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
      (aestronglyMeasurable_comp_curve (continuous_gradX hH hH1) hI ht' hγ.continuous
        (measurable_deriv γ))
  have hq'b : ∀ s, ‖q' s‖ ≤ |Cq| := fun s ↦ by
    by_cases hs : s ∈ Ioc 0 t
    · rw [hq', indicator_of_mem hs]
      exact (hCq (I s) (hsI s hs) _ _ (hγK s ⟨hs.1.le, hs.2⟩) (hd s)).trans (le_abs_self Cq)
    · rw [hq', indicator_of_notMem hs, norm_zero]
      exact abs_nonneg Cq
  set pt : ℝ → 𝔼 := fun s ↦ c + ∫ r in (0 : ℝ)..s, q' r with hpt
  have hptlip : LipschitzWith |Cq|.toNNReal pt := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simp only [hpt, dist_add_left]
    exact (lipschitzWith_integral hq'm hq'b).dist_le_mul a b
  have hpteq : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      pt s = momentum H (I s) (γ s) (deriv γ s) := by
    filter_upwards [hEL, ae_restrict_mem measurableSet_Ioc] with s hs hmem
    rw [hs]
    simp only [hpt]
    congr 1
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ by
      rw [uIoc_of_le hmem.1.le] at hr
      exact indicator_of_mem (show r ∈ Ioc 0 t from ⟨hr.1, hr.2.trans hmem.2⟩) _)
  -- bound on `c` and on `p̃`
  have hIntb : ∀ s ∈ Icc 0 t, ‖∫ r in (0 : ℝ)..s, q' r‖ ≤ |Cq| * |T₀| := fun s hs ↦
    (norm_integral_le_mul_abs hq'b s).trans (mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonneg hs.1]; exact hs.2.trans (htT₀.trans (le_abs_self T₀)))
      (abs_nonneg Cq))
  have hc : ‖c‖ ≤ |Cp| + |Cq| * |T₀| := by
    have hne : (ae (volume.restrict (Ioc (0 : ℝ) t))).NeBot := by
      rw [ae_neBot]
      intro h0
      have h := congrArg (fun μ : Measure ℝ ↦ μ (Ioc 0 t)) h0
      simp only [Measure.restrict_apply_self, Real.volume_Ioc, sub_zero, FunLike.coe_zero,
        Pi.zero_apply, ENNReal.ofReal_eq_zero] at h
      linarith [ht.1]
    obtain ⟨s, hs, hmem⟩ := (hpteq.and (ae_restrict_mem measurableSet_Ioc)).exists
    have h1 := hCp (I s) (hsI s hmem) _ _ (hγK s ⟨hmem.1.le, hmem.2⟩) (hd s)
    have h2 := hIntb s ⟨hmem.1.le, hmem.2⟩
    have h3 : c = pt s - ∫ r in (0 : ℝ)..s, q' r := by simp only [hpt, add_sub_cancel_right]
    rw [h3, hs]
    exact (norm_sub_le _ _).trans (add_le_add (h1.trans (le_abs_self Cp)) h2)
  have hptb : ∀ s ∈ Icc 0 t, ‖pt s‖ ≤ P := fun s hs ↦ by
    have := norm_add_le c (∫ r in (0 : ℝ)..s, q' r)
    simp only [hpt, hP]
    linarith [hIntb s hs]
  -- the representative
  set g : ℝ → ℝ × 𝔼 × 𝔼 := fun s ↦ (I s, γ s, pt s) with hg
  have hmaps : MapsTo g (Ioo 0 t)
      (Icc (-J) J ×ˢ (closedBall (0 : 𝔼) K ×ˢ closedBall (0 : 𝔼) P)) := fun s hs ↦
    ⟨⟨(hsI s ⟨hs.1, hs.2.le⟩).1.le, (hsI s ⟨hs.1, hs.2.le⟩).2.le⟩,
      by simpa using hγK s ⟨hs.1.le, hs.2.le⟩, by simpa using hptb s ⟨hs.1.le, hs.2.le⟩⟩
  refine ⟨fun s ↦ (toDual ℝ 𝔼).symm (fderivP H (g s)), ?_, fun s hs ↦ ?_, ?_⟩
  · filter_upwards [hpteq] with s hs
    have h1 := gradient_momentum hH hH1 (I s) (γ s) (deriv γ s)
    rw [gradient, fderiv_fiber_eq_fderivP hH, ← hs] at h1
    exact h1.symm
  · rw [LinearIsometryEquiv.norm_map]
    exact hC₃ _ (hmaps hs)
  · have h1 := ((toDual ℝ 𝔼).symm.isometry.lipschitzWith.lipschitzOnWith (s := univ)
      ).comp_eVariationOn_le (g := fderivP H ∘ g) (s := Ioo 0 t) (mapsTo_univ _ _)
    have h2 := hLF.comp_eVariationOn_le hmaps
    have h3 := eVariationOn_prodMk_le I (fun s ↦ (γ s, pt s)) (Ioo 0 t)
    have h4 := eVariationOn_prodMk_le γ pt (Ioo 0 t)
    have h5 := eVariationOn_Ioo_le_of_lipschitzOnWith (hγ.lipschitzOnWith (s := Ioo 0 t))
    have h6 := eVariationOn_Ioo_le_of_lipschitzOnWith (hptlip.lipschitzOnWith (s := Ioo 0 t))
    rw [sub_zero] at h5 h6
    have h7 : eVariationOn g (Ioo 0 t) ≤ eVariationOn I (Ioo 0 t) +
        ((R₀ : ℝ≥0∞) * ENNReal.ofReal t + (|Cq|.toNNReal : ℝ≥0∞) * ENNReal.ofReal t) :=
      h3.trans (add_le_add le_rfl (h4.trans (add_le_add h5 h6)))
    rw [ENNReal.coe_one, one_mul] at h1
    have h8 : (LF : ℝ≥0∞) * eVariationOn g (Ioo 0 t) ≤ LF * (eVariationOn I (Ioo 0 t) +
        ((R₀ : ℝ≥0∞) * ENNReal.ofReal t + (|Cq|.toNNReal : ℝ≥0∞) * ENNReal.ofReal t)) := by
      gcongr
    refine h1.trans (h2.trans (h8.trans (le_of_eq ?_)))
    push_cast
    ring

end CalvezLam.Internal
