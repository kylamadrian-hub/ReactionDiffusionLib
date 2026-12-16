/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The Tau Ceti contributors
(TauCeti/Analysis/PDE/Regularity/KrylovSafonov/Sobolev.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.ClassicalLMP
public import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.StrongApprox
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The local maximum principle for strong subsolutions with lower-order terms

Gilbarg–Trudinger, Theorem 9.20, for `u ∈ W^{2,n}(Ω)` with a continuous representative `ū`: if
`aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c₀ u ≥ f` almost everywhere in `B = B(c, R)`, `closedBall c R ⊆ Ω`, with
the weak derivatives, `λ ‖ξ‖² ≤ ξᵀ a ξ`, `|ηᵀ a ξ| ≤ Λ ‖η‖ ‖ξ‖`, `‖b‖ ≤ β`, `|c₀| ≤ γ₀` and
`Λ + β R + γ₀ R² ≤ κ λ`, then for every `p > 0`, with `C = C(n, κ, p)`,

`ū x ≤ C (R^(-n/p) ‖ū⁺‖_{Lᵖ(B)} + R ‖f⁻‖_{Lⁿ(B)} / λ)` for `x ∈ B(c, R / 2)`.

This is Tau Ceti's `TauCeti.PDE.exists_le_mul_rpow_mul_eLpNorm_posPart_add_of_wkp` (the case
`b = c₀ = 0`) with the same approximation argument, now through
`ReactionDiffusionLib.GilbargTrudinger.exists_contDiff_sub_le_and_le_lot_of_wkp`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.exists_le_mul_rpow_mul_eLpNorm_posPart_add_lot_of_wkp`
-/

public section

noncomputable section

open Filter Metric MeasureTheory Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal Gradient NNReal

namespace ReactionDiffusionLib.GilbargTrudinger

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The local maximum principle for strong subsolutions with lower-order terms**
(Gilbarg–Trudinger, Theorem 9.20). The constant is that of the classical estimate
`ReactionDiffusionLib.GilbargTrudinger.exists_le_mul_rpow_mul_eLpNorm_posPart_add_lot`. The
coefficients need not be measurable or symmetric, and `c₀` has no sign. -/
theorem exists_le_mul_rpow_mul_eLpNorm_posPart_add_lot_of_wkp
    [Fact (1 ≤ (Fintype.card ι : ℝ≥0∞))] {κ p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃lam Lam R β γ₀ : ℝ⦄ ⦃c : EuclideanSpace ℝ ι⦄ ⦃Ω : Opens (EuclideanSpace ℝ ι)⦄
        ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄
        ⦃c₀ ū f : EuclideanSpace ℝ ι → ℝ⦄
        (u : Wkp volume Ω (Fintype.card ι) 2), closedBall c R ⊆ Ω →
        UniformlyEllipticOn (ball c R) a lam Lam →
        (∀ x ∈ ball c R, ‖b x‖ ≤ β) → (∀ x ∈ ball c R, |c₀ x| ≤ γ₀) →
        Lam + β * R + γ₀ * R ^ 2 ≤ κ * lam →
        ContinuousOn ū Ω → (Wkp.value 2 u : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict Ω] ū →
        (∀ᵐ x ∂volume.restrict (ball c R),
          f x ≤ ∑ i, ∑ j, a x i j * Wkp.iteratedGradient 1 u x (EuclideanSpace.single j 1) i +
            ∑ i, b x i * Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x i + c₀ x * ū x) →
        MemLp (fun x ↦ (f x)⁻) (Fintype.card ι) (volume.restrict (ball c R)) →
        ∀ x ∈ ball c (R / 2), ū x ≤ C * (R ^ (-(Fintype.card ι : ℝ) / p) *
          (eLpNorm (fun y ↦ (ū y)⁺) (ENNReal.ofReal p) (volume.restrict (ball c R))).toReal +
          R / lam * (eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι)
            (volume.restrict (ball c R))).toReal) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by
    have h : (1 : ℝ≥0∞) ≤ Fintype.card ι := Fact.out
    exact_mod_cast h)
  obtain ⟨C, hC, H⟩ := exists_le_mul_rpow_mul_eLpNorm_posPart_add_lot (ι := ι) (κ := κ) hp
  refine ⟨C, hC, fun lam Lam R β γ₀ c Ω a b c₀ ū f u hRΩ ha hb hc₀ hLam hcont hū hsub hf x hx ↦
    ?_⟩
  set n := Fintype.card ι
  have hR : 0 < R := by linarith [pos_of_mem_ball hx]
  have hlam : 0 < lam := ha.pos
  have hxR : x ∈ ball c R := ball_subset_ball (by linarith) hx
  have hβ : 0 ≤ β := (norm_nonneg _).trans (hb x hxR)
  have hγ : 0 ≤ γ₀ := (abs_nonneg _).trans (hc₀ x hxR)
  set B := C * (R / lam) + 1 with hBdef
  have hB : 0 < B := by positivity
  -- `ū⁺` is continuous on the closed ball, so it lies in `Lᵖ(B)`.
  have hūp : MemLp (fun y ↦ (ū y)⁺) (ENNReal.ofReal p) (volume.restrict (ball c R)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      (continuous_posPart.comp_continuousOn (hcont.mono hRΩ)) (isCompact_closedBall c R)
      measurableSet_ball ball_subset_closedBall _
  -- For every `ε > 0` the classical estimate, applied to a smooth `w` with `ū - ε / B ≤ w ≤ ū`
  -- on the closed ball, bounds `ū x` up to `ε`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨w, g, hw, hwū, hwg, hg⟩ :=
    exists_contDiff_sub_le_and_le_lot_of_wkp (ENNReal.natCast_ne_top n) u
      hcont hū (isCompact_closedBall c R) hRΩ measurableSet_ball ball_subset_closedBall hβ hγ
      (fun x hx ↦ ha.abs_apply_le hx) hb hc₀ hsub (div_pos hε hB)
  have hw2 : ContDiff ℝ 2 w := contDiff_infty.1 hw 2
  have hgf : eLpNorm (fun x ↦ (f x)⁻) n (volume.restrict (ball c R)) +
      ENNReal.ofReal (ε / B) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, ENNReal.ofReal_ne_top⟩
  have hcl := H ha hb hc₀ hLam hw2.continuous.continuousOn hw2.contDiffOn hwg
    (hg.trans_lt hgf.lt_top) x hx
  -- `w⁺ ≤ ū⁺` on the ball, and the right-hand side of `w` is within `ε / B` of `f⁻` in `Lⁿ`.
  have hwp : (eLpNorm (fun y ↦ (w y)⁺) (ENNReal.ofReal p) (volume.restrict (ball c R))).toReal ≤
      (eLpNorm (fun y ↦ (ū y)⁺) (ENNReal.ofReal p) (volume.restrict (ball c R))).toReal := by
    refine ENNReal.toReal_mono hūp.eLpNorm_ne_top (eLpNorm_mono_ae
      (continuous_posPart.comp hw2.continuous).aestronglyMeasurable ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_of_nonneg (posPart_nonneg _), Real.norm_of_nonneg (posPart_nonneg _)]
    exact posPart_mono (hwū y (ball_subset_closedBall hy)).2
  have hgF : (eLpNorm (fun x ↦ (g x)⁻) n (volume.restrict (ball c R))).toReal ≤
      (eLpNorm (fun x ↦ (f x)⁻) n (volume.restrict (ball c R))).toReal + ε / B := by
    refine (ENNReal.toReal_mono hgf hg).trans_eq ?_
    rw [ENNReal.toReal_add hf.eLpNorm_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_pos hε hB).le]
  have hux : ū x ≤ w x + ε / B := by
    linarith [(hwū x (ball_subset_closedBall (ball_subset_ball (by linarith) hx))).1]
  calc ū x ≤ C * (R ^ (-(n : ℝ) / p) *
          (eLpNorm (fun y ↦ (ū y)⁺) (ENNReal.ofReal p) (volume.restrict (ball c R))).toReal +
          R / lam * ((eLpNorm (fun y ↦ (f y)⁻) n (volume.restrict (ball c R))).toReal +
            ε / B)) + ε / B := by
        refine hux.trans (add_le_add_left (hcl.trans ?_) _)
        gcongr
    _ = _ := by
        have hBε : B * (ε / B) = ε := mul_div_cancel₀ _ hB.ne'
        linear_combination hBε - ε / B * hBdef

end ReactionDiffusionLib.GilbargTrudinger
