/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongLMP
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ClassicalW21
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The local maximum principle with an arbitrary exponent, measurable coefficients (internal)

`strong_lmp_cyl` gives the local maximum principle for strong subsolutions with bounded, only
measurable coefficients, with the norm `‖u⁺‖_{L^q}` for `q = (n + 1)/(j + 1)`. For a fixed
radius `R` this file passes to any exponent `p > 0`: choose `j` with `q ≤ p`, restrict `Q` to a
bounded open set `Q'` containing the closed cylinder, and use Hölder's inequality on `Q'`.
The constant depends on `R` (it is used for finitely many radii in the covering argument for
Lam–Lou, Corollary 1.2.8).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.lmp_meas`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  1.2.7 and Corollary 1.2.8.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open MeasureTheory Set Filter Metric ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- Restriction of a strong subsolution to a subset. -/
theorem IsParabolicStrongSubsolution.mono {q : ℝ} {Q Q' : Set (𝔼 × ℝ)} (hQQ : Q' ⊆ Q)
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b : 𝔼 × ℝ → 𝔼} {c f u : 𝔼 × ℝ → ℝ}
    (h : LamLou.IsParabolicStrongSubsolution q Q a b c f u) :
    LamLou.IsParabolicStrongSubsolution q Q' a b c f u := by
  obtain ⟨ut, ux, uxx, hW, hineq⟩ := h
  exact ⟨ut, ux, uxx, isW21pSobolev_mono hQQ hW, ae_restrict_of_ae_restrict_of_subset hQQ hineq⟩

/-- **Local maximum principle, any `p > 0`, fixed radius, measurable coefficients.** -/
theorem lmp_meas (hn : 0 < n) {lam Λ R p r' : ℝ} (hlam : 0 < lam) (hR : 0 < R) (hp : 0 < p)
    (hr0 : 0 < r') (hr1 : r' < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t₁ : ℝ) (x₀ : 𝔼) (Q : Set (𝔼 × ℝ))
      (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b : 𝔼 × ℝ → 𝔼) (c f u : 𝔼 × ℝ → ℝ),
      IsOpen Q → closedBall x₀ R ×ˢ Icc t₁ (t₁ + R ^ 2) ⊆ Q →
      (∀ X ∈ Q, ∀ ξ : 𝔼, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a X i k * ξ i * ξ k) →
      (∀ X ∈ Q, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      (∀ i k, AEStronglyMeasurable (fun X => a X i k) (volume.restrict Q)) →
      (∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict Q)) →
      AEStronglyMeasurable c (volume.restrict Q) →
      LamLou.IsParabolicStrongSubsolution ((n : ℝ) + 1) Q a b c f u →
      ∀ᵐ X ∂(volume.restrict
          (ball x₀ (r' * R) ×ˢ Ioc (t₁ + R ^ 2 - (r' * R) ^ 2) (t₁ + R ^ 2))),
        ENNReal.ofReal (u X) ≤ ENNReal.ofReal C *
          (eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p) (volume.restrict Q) +
            eLpNorm f (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q)) := by
  set j : ℕ := ⌈((n : ℝ) + 1) / p⌉₊ with hj
  set q : ℝ := ((n : ℝ) + 1) / (j + 1) with hq
  have hq0 : 0 < q := by positivity
  have hqp : q ≤ p := by
    have h1 : ((n : ℝ) + 1) / p ≤ j := Nat.le_ceil _
    rw [hq, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hp] at h1
    nlinarith
  obtain ⟨C₁, hC₁, hcyl⟩ := strong_lmp_cyl (Λ := Λ) hn hlam hR j hr0 hr1
  set e : ℝ := 1 / q - 1 / p with he
  have he0 : 0 ≤ e := by rw [he, sub_nonneg]; exact one_div_le_one_div_of_le hq0 hqp
  set M : ℝ≥0∞ := volume (ball (0 : 𝔼) (R + 1) ×ˢ Ioo (0 : ℝ) (R ^ 2 + 2)) with hM
  have hMt : M ≠ ⊤ := by
    rw [hM, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_ball_lt_top.ne (by simp)
  set K : ℝ := M.toReal ^ e with hK
  have hK0 : 0 ≤ K := by positivity
  set A : ℝ := R ^ (-((n : ℝ) + 2) / q) with hA
  set B : ℝ := R ^ ((n : ℝ) / (n + 1)) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨C₁ * (A * K + B + 1), by positivity, ?_⟩
  intro t₁ x₀ Q a b c f u hQ hCyl hell hbd ham hbm hcm hsub
  set Q' : Set (𝔼 × ℝ) := Q ∩ (ball x₀ (R + 1) ×ˢ Ioo (t₁ - 1) (t₁ + R ^ 2 + 1)) with hQ'
  have hQ'Q : Q' ⊆ Q := inter_subset_left
  have hQ'o : IsOpen Q' := hQ.inter (isOpen_ball.prod isOpen_Ioo)
  have hCyl' : closedBall x₀ R ×ˢ Icc t₁ (t₁ + R ^ 2) ⊆ Q' := by
    refine subset_inter hCyl (prod_mono (closedBall_subset_ball (by linarith)) ?_)
    intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hr : volume.restrict Q' ≤ volume.restrict Q := Measure.restrict_mono hQ'Q le_rfl
  have h := hcyl R t₁ x₀ Q' a b c f u hR le_rfl hQ'o hCyl' (fun X hX => hell X (hQ'Q hX))
    (fun X hX => hbd X (hQ'Q hX)) (fun i k => (ham i k).mono_measure hr)
    (fun i => (hbm i).mono_measure hr) (hcm.mono_measure hr) (IsParabolicStrongSubsolution.mono
      hQ'Q hsub)
  -- volume of `Q'`
  have hvol : volume Q' ≤ M := by
    refine (measure_mono inter_subset_right).trans (le_of_eq ?_)
    rw [hM, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, Real.volume_Ioo,
      Real.volume_Ioo, Measure.addHaar_ball_center, Measure.addHaar_ball_center]
    congr 2; ring_nf
  -- Hölder
  have humeas : AEStronglyMeasurable (fun X => max (u X) 0) (volume.restrict Q') := by
    obtain ⟨_, _, _, hW, _⟩ := hsub
    exact ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      (isW21pSobolev_re hW).1.aestronglyMeasurable).mono_measure hr
  have hHold : eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal q) (volume.restrict Q') ≤
      eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p) (volume.restrict Q) *
        ENNReal.ofReal K := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hqp)
      humeas).trans ?_
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hp.le]
    refine mul_le_mul' (eLpNorm_mono_measure _ hr) ?_
    calc volume Q' ^ (1 / q - 1 / p) ≤ M ^ e := ENNReal.rpow_le_rpow hvol he0
      _ = ENNReal.ofReal K := by
        rw [hK, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg he0,
          ENNReal.ofReal_toReal hMt]
  have hF : eLpNorm f (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q') ≤
      eLpNorm f (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q) := eLpNorm_mono_measure _ hr
  filter_upwards [h] with X hX
  refine hX.trans ?_
  set Up := eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p) (volume.restrict Q)
  set Ff := eLpNorm f (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q)
  rw [ENNReal.ofReal_mul hC₁.le, mul_assoc]
  refine mul_le_mul_right ?_ _
  have hAK : ENNReal.ofReal (A * K) ≤ ENNReal.ofReal (A * K + B + 1) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hBB : ENNReal.ofReal B ≤ ENNReal.ofReal (A * K + B + 1) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  calc ENNReal.ofReal A * eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal q)
          (volume.restrict Q') + ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal ((n : ℝ) + 1))
          (volume.restrict Q')
      ≤ ENNReal.ofReal A * (Up * ENNReal.ofReal K) + ENNReal.ofReal B * Ff :=
        add_le_add (mul_le_mul_right hHold _) (mul_le_mul_right hF _)
    _ = ENNReal.ofReal (A * K) * Up + ENNReal.ofReal B * Ff := by
        rw [ENNReal.ofReal_mul hA0]; ring
    _ ≤ ENNReal.ofReal (A * K + B + 1) * Up + ENNReal.ofReal (A * K + B + 1) * Ff :=
        add_le_add (mul_le_mul_left hAK _) (mul_le_mul_left hBB _)
    _ = ENNReal.ofReal (A * K + B + 1) * (Up + Ff) := by ring

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
