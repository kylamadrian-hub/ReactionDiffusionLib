/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.MeasureLot
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.StrongApprox
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# The measure estimate with lower-order terms for strong supersolutions

The classical estimate
`ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.exists_mul_volume_ball_le_lot` transferred
to strong supersolutions `u ∈ W^{2,n}` by the approximation of §9.7
(`ReactionDiffusionLib.GilbargTrudinger.exists_contDiff_sub_le_and_le_lot_of_wkp`, applied to the
strong subsolution `−u`).

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.exists_mul_volume_ball_le_lot_of_wkp`
-/

public section

noncomputable section

open Metric MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal

namespace ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
/-- The operator with lower-order terms applied to `−w`. -/
theorem lotOp_neg (a : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c₀ : ℝ)
    (w : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ fun y ↦ -w y) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) +
      ∑ i, b i * fderiv ℝ (fun y ↦ -w y) x (EuclideanSpace.single i 1) + c₀ * -w x =
    -(∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) +
      ∑ i, b i * fderiv ℝ w x (EuclideanSpace.single i 1) + c₀ * w x) := by
  have h1 : fderiv ℝ (fun y ↦ -w y) = fun y ↦ -fderiv ℝ w y := funext fun y ↦ fderiv_neg
  have h2 : fderiv ℝ (fderiv ℝ fun y ↦ -w y) x = -fderiv ℝ (fderiv ℝ w) x := by
    rw [h1]; exact fderiv_neg
  rw [h2, h1]
  simp only [_root_.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

/-- **The measure estimate with lower-order terms for strong supersolutions.** Let `θ > 0`,
`0 < τ < 1`, `κ > 0`. There are `M, μ, ε₀, ε₁ > 0`, depending only on the dimension, `κ`, `θ`,
`τ`, such that: if `W ∈ W^{2,n}(Ω)` has value `−ū` with `ū ≥ 0` continuous, `closedBall c R ⊆ Ω`,
the coefficients are as in `exists_mul_volume_ball_le_lot` on `B(c, R)`, and
`aⁱʲ ∂ᵢ∂ⱼū + bⁱ ∂ᵢū + c₀ ū ≤ f` almost everywhere (written for `W = −ū`) with
`R ‖f⁺‖ₙ ≤ ε₀ λ`, then `ū ≤ 1/2` somewhere in `B(c, τ R)` implies
`μ |B(c, θ R)| ≤ |{ū < M} ∩ B(c, θ R)|`. -/
theorem exists_mul_volume_ball_le_lot_of_wkp [Fact (1 ≤ (Fintype.card ι : ℝ≥0∞))]
    {κ θ τ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hτ₀ : 0 < τ) (hτ : τ < 1) :
    ∃ M μ ε₀ ε₁ : ℝ, 0 < M ∧ 0 < μ ∧ 0 < ε₀ ∧ 0 < ε₁ ∧
      ∀ ⦃lam Lam Λ' R β γ₀ : ℝ⦄ ⦃c : EuclideanSpace ℝ ι⦄
        ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄
        ⦃c₀ ū f : EuclideanSpace ℝ ι → ℝ⦄ ⦃Ω : Opens (EuclideanSpace ℝ ι)⦄
        (W : Wkp volume Ω (Fintype.card ι : ℝ≥0∞) 2),
        0 < R → closedBall c R ⊆ Ω →
        UniformlyEllipticOn (ball c R) a lam Lam → Lam ≤ κ * lam →
        (∀ x ∈ ball c R, (a x).IsSymm) → (∀ x ∈ ball c R, ∀ i j, |a x i j| ≤ Λ') →
        (∀ x ∈ ball c R, ‖b x‖ ≤ β) → (∀ x ∈ ball c R, |c₀ x| ≤ γ₀) →
        β * R ≤ ε₁ * lam → γ₀ * R ^ 2 ≤ ε₁ * lam →
        ContinuousOn ū Ω →
        (Wkp.value 2 W : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict Ω] (fun x ↦ -ū x) →
        (∀ x ∈ closedBall c R, 0 ≤ ū x) →
        (∀ᵐ x ∂volume.restrict (ball c R), -f x ≤
          ∑ i, ∑ j, a x i j * Wkp.iteratedGradient 1 W x (EuclideanSpace.single j 1) i +
            ∑ i, b x i * Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W) x i + c₀ x * -ū x) →
        ENNReal.ofReal R * eLpNorm (fun x ↦ (f x)⁺) (Fintype.card ι)
          (volume.restrict (ball c R)) ≤ ENNReal.ofReal (ε₀ * lam) →
        (∃ x ∈ ball c (τ * R), ū x ≤ 1 / 2) →
        ENNReal.ofReal μ * volume (ball c (θ * R)) ≤
          volume ({x | ū x < M} ∩ ball c (θ * R)) := by
  obtain ⟨M, μ, ε₀, ε₁, hM, hμ, hε₀, hε₁, H⟩ :=
    exists_mul_volume_ball_le_lot (ι := ι) hκ hθ hτ₀ hτ
  refine ⟨M, μ, ε₀ / 2, ε₁, hM, hμ, by positivity, hε₁, ?_⟩
  intro lam Lam Λ' R β γ₀ c a b c₀ ū f Ω W hR hKΩ ha hLam hsymm haΛ hb hc₀ hbR hcR hcont hW
    hnonneg hsub hf hx
  have hlam := ha.pos
  have hβ : 0 ≤ β := (norm_nonneg _).trans (hb c (mem_ball_self hR))
  have hγ : 0 ≤ γ₀ := (abs_nonneg _).trans (hc₀ c (mem_ball_self hR))
  set η : ℝ := min (1 / 2) (ε₀ * lam / (2 * R))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hfneg : (fun x ↦ ((fun y ↦ -f y) x)⁻) = fun x ↦ (f x)⁺ := by
    funext x; simp [negPart_neg]
  obtain ⟨w, g, hw, hwū, hg, hgn⟩ := exists_contDiff_sub_le_and_le_lot_of_wkp
    (ENNReal.natCast_ne_top _) W (hcont.neg) hW (isCompact_closedBall c R) hKΩ
    measurableSet_ball ball_subset_closedBall hβ hγ haΛ hb hc₀
    (f := fun y ↦ -f y) hsub hη
  rw [hfneg] at hgn
  set U : EuclideanSpace ℝ ι → ℝ := fun y ↦ -w y
  have hUc : ContinuousOn U (closedBall c R) := hw.continuous.neg.continuousOn
  have hU2 : ContDiffOn ℝ 2 U (ball c R) := (hw.neg.of_le (by norm_cast)).contDiffOn
  have hUū : ∀ y ∈ closedBall c R, ū y ≤ U y ∧ U y ≤ ū y + η := by
    intro y hy
    obtain ⟨h1, h2⟩ := hwū y hy
    simp only [Pi.neg_apply] at h1 h2
    exact ⟨by simp only [U]; linarith, by simp only [U]; linarith⟩
  have hU0 : ∀ y ∈ closedBall c R, 0 ≤ U y := fun y hy ↦ (hnonneg y hy).trans (hUū y hy).1
  have hsuper : ∀ y ∈ ball c R, ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ U) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b y i * fderiv ℝ U y (EuclideanSpace.single i 1) + c₀ y * U y ≤ -g y := by
    intro y hy
    rw [lotOp_neg]
    exact neg_le_neg (hg y hy)
  have hgpos : eLpNorm (fun x ↦ (-g x)⁺) (Fintype.card ι) (volume.restrict (ball c R)) ≤
      eLpNorm (fun x ↦ (f x)⁺) (Fintype.card ι) (volume.restrict (ball c R)) +
        ENNReal.ofReal η := by
    have : (fun x ↦ (-g x)⁺) = fun x ↦ (g x)⁻ := by
      funext x; rw [posPart_neg]
    rw [this]; exact hgn
  have hf' : ENNReal.ofReal R * eLpNorm (fun x ↦ (-g x)⁺) (Fintype.card ι)
      (volume.restrict (ball c R)) ≤ ENNReal.ofReal (ε₀ * lam) := by
    calc ENNReal.ofReal R * eLpNorm (fun x ↦ (-g x)⁺) (Fintype.card ι)
          (volume.restrict (ball c R))
        ≤ ENNReal.ofReal R * (eLpNorm (fun x ↦ (f x)⁺) (Fintype.card ι)
          (volume.restrict (ball c R)) + ENNReal.ofReal η) := by gcongr
      _ = ENNReal.ofReal R * eLpNorm (fun x ↦ (f x)⁺) (Fintype.card ι)
          (volume.restrict (ball c R)) + ENNReal.ofReal (R * η) := by
          rw [mul_add, ENNReal.ofReal_mul hR.le]
      _ ≤ ENNReal.ofReal (ε₀ / 2 * lam) + ENNReal.ofReal (ε₀ / 2 * lam) := by
          refine add_le_add hf (ENNReal.ofReal_le_ofReal ?_)
          calc R * η ≤ R * (ε₀ * lam / (2 * R)) := by gcongr; exact min_le_right _ _
            _ = ε₀ / 2 * lam := by field_simp
      _ = ENNReal.ofReal (ε₀ * lam) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  obtain ⟨x, hxτ, hx1⟩ := hx
  have hxB : x ∈ closedBall c R :=
    ball_subset_closedBall (ball_subset_ball (by nlinarith) hxτ)
  have hUx : U x ≤ 1 := by
    have := (hUū x hxB).2
    have hη2 : η ≤ 1 / 2 := min_le_left _ _
    linarith
  refine (H hR ha hLam hsymm hb hc₀ hbR hcR hUc hU2 hU0 hsuper hf' ⟨x, hxτ, hUx⟩).trans
    (measure_mono fun y hy ↦ ⟨?_, hy.2⟩)
  have hyB : y ∈ closedBall c R :=
    ball_subset_closedBall (ball_subset_ball (mul_le_of_le_one_left hR.le hθ1) hy.2)
  exact lt_of_le_of_lt (hUū y hyB).1 hy.1

end ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

end
