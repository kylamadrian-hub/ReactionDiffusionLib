/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.Local
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Local maximum principle near a boundary point (internal)

Lam–Lou, Corollary 1.2.8, near `x₀ ∈ ∂Ω` (`boundary_local`): Neumann chart, even reflection,
`lmp_meas` for the reflected strong subsolution on cylinders of a fixed radius with rational
tops, then back to `x` (norms by `eLpNorm_comp_fold_le`; the exceptional set is the image of a
null set under the `C²` chart, hence null).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.boundary_local`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open MeasureTheory Set Filter TopologicalSpace Metric TauCeti.PDE
open ReactionDiffusionLib.ParabolicEmbedding ReactionDiffusionLib.ParabolicEmbedding.Bounded
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The Neumann condition from the two classical boundary inequalities. -/
theorem neumann_of_sub_super {Ω : Set 𝔼} {T : ℝ} {u : 𝕏 → ℝ}
    (h1 : LamLou.IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T)
      (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u)
    (h2 : LamLou.IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T)
      (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u) :
    ContinuousOn u (closure Ω ×ˢ Icc 0 T) ∧ ∃ Du : 𝕏 → 𝔼 →L[ℝ] ℝ,
      ContinuousOn Du (closure Ω ×ˢ Icc 0 T) ∧
      (∀ X ∈ Ω ×ˢ Icc 0 T, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) ∧
      ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, Du X (inwardUnitNormal Ω X.1) = 0 := by
  obtain ⟨huc, Du, hDc, hDu, hB1⟩ := h1
  obtain ⟨-, Du', hDc', hDu', hB2⟩ := h2
  have heq : EqOn Du Du' (closure Ω ×ˢ Icc 0 T) := by
    refine EqOn.of_subset_closure (s := Ω ×ˢ Icc 0 T) (fun X hX => (hDu X hX).unique (hDu' X hX))
      hDc hDc' (prod_mono subset_closure subset_rfl) ?_
    rw [closure_prod_eq, closure_Icc]
  refine ⟨huc, Du, hDc, hDu, fun X hX => ?_⟩
  have a := hB1 X hX
  have b := hB2 X hX
  have hX' : X ∈ closure Ω ×ˢ Icc 0 T :=
    ⟨frontier_subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩
  rw [← heq hX'] at b
  simp only [map_neg, zero_mul, add_zero] at a b
  linarith

/-- **Local maximum principle near a boundary point.** -/
theorem boundary_local (hn : 0 < n) {Ω : Set 𝔼} (hΩ : IsSmoothConnectedDomain Ω) {x₀ : 𝔼}
    (hx₀ : x₀ ∈ frontier Ω) {T p t₀ : ℝ} (hp : 0 < p) (ht₀ : t₀ ∈ Ioo 0 T) (Λ : ℝ) :
    ∃ W : Set 𝔼, IsOpen W ∧ x₀ ∈ W ∧ ∃ C : ℝ, 0 < C ∧ ∀ (b : 𝕏 → 𝔼) (c f u : 𝕏 → ℝ),
      ContinuousOn b (closure Ω ×ˢ Icc 0 T) → ContinuousOn c (closure Ω ×ˢ Icc 0 T) →
      (∀ X ∈ Ω ×ˢ Ioc 0 T, ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      LamLou.IsParabolicStrongSubsolution ((n : ℝ) + 1) (Ω ×ˢ Ioc 0 T) (fun _ => 1)
        (fun X => -b X) (fun X => -c X) f u →
      LamLou.IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T)
        (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u →
      LamLou.IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T)
        (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u →
      ∀ᵐ X ∂(volume.restrict ((W ∩ Ω) ×ˢ Ioo t₀ T)),
        ENNReal.ofReal (u X) ≤ ENNReal.ofReal C * rhs128 n Ω T p f u := by
  have hΩo : IsOpen Ω := hΩ.isSmoothBoundedDomain.isOpen
  obtain ⟨ρ, F, hF⟩ := exists_isNeumannChart hn hΩ hx₀
  set ρ₁ : ℝ := ρ / 2 with hρ₁def
  have hρ₁ : ρ₁ < ρ := half_lt_self hF.pos
  have hρ₁0 : 0 < ρ₁ := half_pos hF.pos
  obtain ⟨K, cdet, hK0, hc, hbdK⟩ := exists_chart_bounds hn hF hρ₁
  set lam : ℝ := 1 / ((n : ℝ) ^ 2 * K ^ 2 + 1) with hlam
  have hlam0 : 0 < lam := by positivity
  set L : ℝ := n * K ^ 2 + n ^ 2 * ((n ^ 3 * K ^ 3 + |Λ|) * K) + |Λ| with hL
  set R : ℝ := min (ρ₁ / 2) (Real.sqrt t₀ / 2) with hR
  have hR0 : 0 < R := lt_min (by positivity) (by have := Real.sqrt_pos.2 ht₀.1; positivity)
  have hRρ : R < ρ₁ := (min_le_left _ _).trans_lt (by linarith)
  have hRt : R ^ 2 < t₀ := by
    have h1 : R ≤ Real.sqrt t₀ / 2 := min_le_right _ _
    have h2 : R ^ 2 ≤ (Real.sqrt t₀ / 2) ^ 2 := pow_le_pow_left₀ hR0.le h1 2
    have h3 : (Real.sqrt t₀ / 2) ^ 2 = t₀ / 4 := by
      rw [div_pow, Real.sq_sqrt ht₀.1.le]; ring
    linarith [ht₀.1]
  obtain ⟨C₀, hC₀, hlmp⟩ := lmp_meas (n := n) hn (lam := lam) (Λ := L) hlam0 hR0 hp
    (r' := 1 / 2) (by norm_num) (by norm_num)
  set Kp : ℝ≥0∞ := 2 ^ (1 / p) * (ENNReal.ofReal cdet)⁻¹ ^ (1 / ENNReal.ofReal p).toReal
    with hKp
  set Kf : ℝ≥0∞ := 2 ^ (1 / ((n : ℝ) + 1)) *
    (ENNReal.ofReal cdet)⁻¹ ^ (1 / ENNReal.ofReal ((n : ℝ) + 1)).toReal with hKf
  have hinvt : (ENNReal.ofReal cdet)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne'
  have hKpt : Kp ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    ENNReal.ofNat_ne_top) (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hinvt)
  have hKft : Kf ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    ENNReal.ofNat_ne_top) (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hinvt)
  refine ⟨F '' ball 0 (1 / 2 * R), hF.isOpen_image _ (by nlinarith),
    ⟨0, mem_ball_self (by positivity), hF.zero⟩, C₀ * (Kp.toReal + Kf.toReal + 1),
    by positivity, fun b c f u hbc hcc hbd hsub h1 h2 => ?_⟩
  obtain ⟨huc, Du, hDc, hDu, hneu⟩ := neumann_of_sub_super h1 h2
  have hss := rf_strongSub hn hΩo hF hρ₁ hsub huc hDc hDu hneu
  obtain ⟨hell, hbds, ham, hbm, hcm⟩ := rf_coeff hn hF hρ₁ hK0
    (fun z hz => ⟨(hbdK z hz).1, (hbdK z hz).2.1, (hbdK z hz).2.2.1, (hbdK z hz).2.2.2.2⟩)
    hbc hcc hbd
  set Q : Set 𝕏 := ball (0 : 𝔼) ρ₁ ×ˢ Ioo 0 T with hQ
  have hQo : IsOpen Q := isOpen_ball.prod isOpen_Ioo
  set B : ℝ≥0∞ := ENNReal.ofReal C₀ *
    (eLpNorm (fun Z => max (rfU hn F u Z) 0) (ENNReal.ofReal p) (volume.restrict Q) +
      eLpNorm (cf hn F f) (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q)) with hB
  -- the estimate in the chart
  have hmain : ∀ᵐ Z ∂(volume.restrict (ball (0 : 𝔼) (1 / 2 * R) ×ˢ Ioo t₀ T)),
      ENNReal.ofReal (rfU hn F u Z) ≤ B := by
    refine ae_of_rat_tops measurableSet_ball (r := (1 / 2 * R) ^ 2) (by positivity)
      fun τ hτ => ?_
    have hCyl : closedBall (0 : 𝔼) R ×ˢ Icc ((τ : ℝ) - R ^ 2) ((τ : ℝ) - R ^ 2 + R ^ 2) ⊆ Q := by
      intro X hX
      refine ⟨closedBall_subset_ball hRρ hX.1, ?_, ?_⟩
      · linarith [hX.2.1, hτ.1]
      · linarith [hX.2.2, hτ.2]
    have h := hlmp ((τ : ℝ) - R ^ 2) 0 Q (cA hn F) (cB hn F b) (cC hn F c) (cf hn F f)
      (rfU hn F u) hQo hCyl hell hbds ham hbm hcm hss
    rwa [sub_add_cancel] at h
  -- the norms
  obtain ⟨ut, ux, uxx, hW, -⟩ := hsub
  have humeas : AEStronglyMeasurable (fun X => max (u X) 0) (volume.restrict (Ω ×ˢ Ioc 0 T)) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable
      (MemLp.aestronglyMeasurable (isW21pSobolev_re hW).1)
  have hnU : eLpNorm (fun Z => max (rfU hn F u Z) 0) (ENNReal.ofReal p) (volume.restrict Q) ≤
      Kp * eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ Ioc 0 T)) := by
    have := eLpNorm_comp_fold_le hn hF hρ₁ hc (fun z hz => (hbdK z hz).2.2.2.1) hp humeas
    rw [hKp, mul_assoc]; exact this
  have hnF : eLpNorm (cf hn F f) (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q) ≤
      Kf * eLpNorm f (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict (Ω ×ˢ Ioc 0 T)) := by
    by_cases hfm : AEStronglyMeasurable f (volume.restrict (Ω ×ˢ Ioc 0 T))
    · have := eLpNorm_comp_fold_le hn hF hρ₁ hc (fun z hz => (hbdK z hz).2.2.2.1)
        (by positivity : (0 : ℝ) < (n : ℝ) + 1) hfm
      rw [hKf, mul_assoc]; exact this
    · have hKf0 : Kf ≠ 0 := mul_ne_zero
        (ENNReal.rpow_pos (by norm_num) ENNReal.ofNat_ne_top).ne'
        (ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofReal_ne_top) hinvt).ne'
      rw [eLpNorm_of_not_aestronglyMeasurable hfm, ENNReal.mul_top hKf0]
      exact le_top
  have hBle : B ≤ ENNReal.ofReal (C₀ * (Kp.toReal + Kf.toReal + 1)) * rhs128 n Ω T p f u := by
    rw [hB, ENNReal.ofReal_mul hC₀.le, mul_assoc]
    refine mul_le_mul_right ?_ _
    have h0p : 0 ≤ Kp.toReal := ENNReal.toReal_nonneg
    have h0f : 0 ≤ Kf.toReal := ENNReal.toReal_nonneg
    have hp' : Kp ≤ ENNReal.ofReal (Kp.toReal + Kf.toReal + 1) :=
      (ENNReal.le_ofReal_iff_toReal_le hKpt (by linarith)).2 (by linarith)
    have hf' : Kf ≤ ENNReal.ofReal (Kp.toReal + Kf.toReal + 1) :=
      (ENNReal.le_ofReal_iff_toReal_le hKft (by linarith)).2 (by linarith)
    calc _ ≤ Kp * eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p)
            (volume.restrict (Ω ×ˢ Ioc 0 T)) +
          Kf * eLpNorm f (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict (Ω ×ˢ Ioc 0 T)) :=
          add_le_add hnU hnF
      _ ≤ _ := by
          rw [rhs128, mul_add]
          exact add_le_add (mul_le_mul_left hp' _) (mul_le_mul_left hf' _)
  -- back to `x`
  set Sp : Set 𝕏 := (ball (0 : 𝔼) (1 / 2 * R) ∩ {z | 0 < z ⟨0, hn⟩}) ×ˢ Ioo t₀ T with hSp
  set S : Set 𝕏 := Sp ∩ {Z | ¬ ENNReal.ofReal (rfU hn F u Z) ≤ B} with hS
  have hc0 : Continuous fun x : 𝔼 => x ⟨0, hn⟩ :=
    (EuclideanSpace.proj (⟨0, hn⟩ : Fin n) : 𝔼 →L[ℝ] ℝ).continuous
  have hSpm : MeasurableSet Sp :=
    (measurableSet_ball.inter (measurableSet_lt measurable_const hc0.measurable)).prod
      measurableSet_Ioo
  have hS0 : volume S = 0 := by
    have h := ae_restrict_of_ae_restrict_of_subset
      (prod_mono inter_subset_left subset_rfl : Sp ⊆ ball (0 : 𝔼) (1 / 2 * R) ×ˢ Ioo t₀ T) hmain
    rw [ae_restrict_iff' hSpm, ae_iff] at h
    refine measure_mono_null (fun Z hZ => ?_) h
    simp only [mem_ofPred_eq, Classical.not_imp]
    exact ⟨hZ.1, hZ.2⟩
  have hRρ' : 1 / 2 * R < ρ := by nlinarith
  have hFd : ∀ z ∈ ball (0 : 𝔼) ρ, DifferentiableAt ℝ F z := fun z hz =>
    (hF.contDiffOn.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have himg : volume (spaceMap F '' S) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun Z hZ => ?_) hS0
    exact (hasFDerivAt_spaceMap (hFd _ (ball_subset_ball hRρ'.le hZ.1.1.1))).differentiableAt
      |>.differentiableWithinAt
  have hAm : MeasurableSet ((F '' ball 0 (1 / 2 * R) ∩ Ω) ×ˢ Ioo t₀ T) :=
    ((hF.isOpen_image _ hRρ'.le).inter hΩo).measurableSet.prod measurableSet_Ioo
  rw [ae_restrict_iff' hAm, ae_iff]
  refine measure_mono_null (fun X hX => ?_) himg
  simp only [mem_ofPred_eq, Classical.not_imp] at hX
  obtain ⟨⟨⟨⟨z, hz, hzX⟩, hXΩ⟩, ht⟩, hbad⟩ := hX
  have hzρ : z ∈ ball (0 : 𝔼) ρ := ball_subset_ball hRρ'.le hz
  have hz0 : 0 < z ⟨0, hn⟩ := by
    rcases lt_trichotomy (z ⟨0, hn⟩) 0 with h | h | h
    · exact absurd (hzX ▸ hXΩ) (hF.not_mem_of_neg z hzρ h)
    · exact absurd (hzX ▸ hXΩ) (fun hm => (hΩo.frontier_eq ▸ hF.frontier_of_zero z hzρ h).2 hm)
    · exact h
  refine ⟨(z, X.2), ⟨⟨⟨hz, hz0⟩, ht⟩, fun hle => hbad ?_⟩, ?_⟩
  · have : rfU hn F u (z, X.2) = u X := by
      simp only [rfU, pbU, fold_of_nonneg hn hz0.le, hzX]
    rw [← this]; exact hle.trans hBle
  · simp [spaceMap, hzX]

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
