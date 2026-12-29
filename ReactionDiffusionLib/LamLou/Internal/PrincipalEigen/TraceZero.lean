/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.IsW1pZeroOn
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.TraceSegment
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# `W̊^1_q` functions continuous up to the boundary vanish on the boundary

Lam–Lou, p. 15 (strong solutions satisfy the boundary condition "in the classical sense", by
Sobolev imbedding): the sealed oblique `W^{2,p}` solver gives the boundary condition in the
form `B u − g ∈ W̊^1_q(Ω)` (`EllipticOblique.IsW1pZeroOn`). This file shows that a function
`h ∈ W̊^1_q(Ω)`, `q > N`, which is continuous at a boundary point `x₀` (within `Ω`) where `Ω` has an
interior ball `B_R(x₀ + Rν)` and an exterior ball `B_R(x₀ − Rν)`, has `h(x₀) = 0`.

Proof: for the approximants `φₖ ∈ C_c^∞(Ω)`, `φₖ` vanishes at the points `y − 6ρν`,
`y ∈ S = B_ρ(x₀ + ρν)`, which lie in the exterior ball; the segment estimate
(`lintegral_enorm_le_of_vanish`) gives `∫_S |φₖ| ≤ 6ρ Σᵢ ∫_{B_{9ρ}(x₀)} |∂ᵢφₖ|`. In the limit,
`∫_S |h| ≤ 6ρ Σᵢ ∫_{B_{9ρ}(x₀) ∩ Ω} |Dᵢh|`; Hölder's inequality and continuity of `h` at `x₀`
give `|h(x₀)| ≲ ρ^{1 − N/q} → 0`.

## Main statements

* `eLpNorm_one_le_of_isW1pZeroOn`
* `eq_zero_of_isW1pZeroOn_of_balls`
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

open ReactionDiffusionLib.EllipticOblique

variable {n : ℕ}

/-- On a set of finite measure `T ⊆ Ω`, the `L¹(T)` norm is bounded by the `L^q(Ω)` norm times
`|T|^{1 − 1/q}`. -/
theorem eLpNorm_one_restrict_le {Ω T : Set (EuclideanSpace ℝ (Fin n))} (hTΩ : T ⊆ Ω)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    eLpNorm f 1 (volume.restrict T) ≤
      eLpNorm f q (volume.restrict Ω) * volume T ^ (1 - 1 / q.toReal) := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict T) hq
    (hf.mono_measure (Measure.restrict_mono hTΩ le_rfl))
  rw [Measure.restrict_apply_univ] at h1
  simp only [ENNReal.toReal_one, div_one] at h1
  exact h1.trans (mul_le_mul_left (eLpNorm_mono_measure _ (Measure.restrict_mono hTΩ le_rfl)) _)

/-- **Limit form of the segment estimate.** Let `h ∈ W̊^1_q(Ω)` with derivatives `Dh` and
approximants as in `IsW1pZeroOn`. If the points `y − Lν`, `y ∈ S ⊆ Ω`, are outside `Ω`, and the
segments `y + (s − L)ν`, `0 < s ≤ L`, stay in `B` (finite measure), then
`‖h‖_{L¹(S)} ≤ L Σᵢ ‖Dᵢh‖_{L¹(B ∩ Ω)}`. -/
theorem eLpNorm_one_le_of_isW1pZeroOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) {q : ℝ≥0∞} (hq : 1 ≤ q) {h : EuclideanSpace ℝ (Fin n) → ℂ}
    {Dh : Fin n → EuclideanSpace ℝ (Fin n) → ℂ} {φ : ℕ → EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : MemLp h q (volume.restrict Ω)) (hDh : ∀ i, MemLp (Dh i) q (volume.restrict Ω))
    (hφ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k) ∧ HasCompactSupport (φ k) ∧ tsupport (φ k) ⊆ Ω)
    (h0 : Tendsto (fun k => eLpNorm (φ k - h) q (volume.restrict Ω)) atTop (𝓝 0))
    (h1 : ∀ i, Tendsto (fun k => eLpNorm (fun x =>
      fderiv ℝ (φ k) x (EuclideanSpace.single i 1) - Dh i x) q (volume.restrict Ω)) atTop (𝓝 0))
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    {S B : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) (hB : MeasurableSet B)
    (hSΩ : S ⊆ Ω) (hSfin : volume S ≠ ∞) (hBfin : volume B ≠ ∞)
    (hout : ∀ y ∈ S, y + (-L) • ν ∉ Ω) (hSB : ∀ y ∈ S, ∀ s ∈ Ioc 0 L, y + (s - L) • ν ∈ B) :
    eLpNorm h 1 (volume.restrict S) ≤
      ENNReal.ofReal L * ∑ i, eLpNorm (Dh i) 1 (volume.restrict (B ∩ Ω)) := by
  set θ : ℝ := 1 - 1 / q.toReal with hθ
  have hθ0 : 0 ≤ θ := by
    rw [hθ, sub_nonneg]
    rcases eq_or_ne q ∞ with rfl | hqt
    · simp
    · have h2 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqt hq
      simpa using one_div_le_one_div_of_le zero_lt_one h2
  have hBΩfin : volume (B ∩ Ω) ≠ ∞ := (measure_mono inter_subset_left).trans_lt hBfin.lt_top |>.ne
  have hpowS : volume S ^ θ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hθ0 hSfin
  have hpowB : volume (B ∩ Ω) ^ θ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hθ0 hBΩfin
  have hφc : ∀ k, Continuous (φ k) := fun k => (hφ k).1.continuous
  have hφ1 : ∀ k, ContDiff ℝ 1 (φ k) := fun k => (hφ k).1.of_le (by exact_mod_cast le_top)
  have hdc : ∀ k i, Continuous fun x => fderiv ℝ (φ k) x (EuclideanSpace.single i (1 : ℝ)) :=
    fun k i => ((hφ1 k).continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- the bound for each approximant
  have hk : ∀ k, eLpNorm h 1 (volume.restrict S) ≤
      ENNReal.ofReal L * ∑ i, (eLpNorm (Dh i) 1 (volume.restrict (B ∩ Ω)) +
        eLpNorm (fun x => fderiv ℝ (φ k) x (EuclideanSpace.single i 1) - Dh i x) q
          (volume.restrict Ω) * volume (B ∩ Ω) ^ θ) +
      eLpNorm (φ k - h) q (volume.restrict Ω) * volume S ^ θ := by
    intro k
    have e1 : eLpNorm h 1 (volume.restrict S) ≤ eLpNorm (φ k) 1 (volume.restrict S) +
        eLpNorm (φ k - h) 1 (volume.restrict S) := by
      have := eLpNorm_sub_le (μ := volume.restrict S) (f := φ k) (g := φ k - h) le_rfl
      rwa [sub_sub_cancel] at this
    have e2 : eLpNorm (φ k - h) 1 (volume.restrict S) ≤
        eLpNorm (φ k - h) q (volume.restrict Ω) * volume S ^ θ :=
      eLpNorm_one_restrict_le hSΩ hq
        ((hφc k).aestronglyMeasurable.sub hh.aestronglyMeasurable)
    have e3 : eLpNorm (φ k) 1 (volume.restrict S) ≤ ENNReal.ofReal L *
        ∑ i, ∫⁻ z in B, ‖fderiv ℝ (φ k) z (EuclideanSpace.single i 1)‖ₑ := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hφc k).aestronglyMeasurable]
      refine lintegral_enorm_le_of_vanish (hφ1 k) hν hL hS hB (fun y hy => ?_) hSB
      exact image_eq_zero_of_notMem_tsupport fun hmem => hout y hy ((hφ k).2.2 hmem)
    have e4 : ∀ i, ∫⁻ z in B, ‖fderiv ℝ (φ k) z (EuclideanSpace.single i 1)‖ₑ ≤
        eLpNorm (Dh i) 1 (volume.restrict (B ∩ Ω)) +
          eLpNorm (fun x => fderiv ℝ (φ k) x (EuclideanSpace.single i 1) - Dh i x) q
            (volume.restrict Ω) * volume (B ∩ Ω) ^ θ := by
      intro i
      have hzero : ∀ z ∉ Ω, ‖fderiv ℝ (φ k) z (EuclideanSpace.single i 1)‖ₑ = 0 := fun z hz => by
        rw [fderiv_of_notMem_tsupport ℝ fun hmem => hz ((hφ k).2.2 hmem)]; simp
      have hBΩ : ∫⁻ z in B, ‖fderiv ℝ (φ k) z (EuclideanSpace.single i 1)‖ₑ =
          ∫⁻ z in B ∩ Ω, ‖fderiv ℝ (φ k) z (EuclideanSpace.single i 1)‖ₑ := by
        rw [← lintegral_inter_add_sdiff _ B hΩ]
        have : ∫⁻ z in B \ Ω, ‖fderiv ℝ (φ k) z (EuclideanSpace.single i 1)‖ₑ = 0 := by
          rw [← lintegral_zero (μ := volume.restrict (B \ Ω))]
          exact setLIntegral_congr_fun (hB.diff hΩ) fun z hz => hzero z hz.2
        rw [this, add_zero]
      rw [hBΩ, ← eLpNorm_one_eq_lintegral_eNorm (hdc k i).aestronglyMeasurable]
      have hsplit : (fun z => fderiv ℝ (φ k) z (EuclideanSpace.single i 1)) =
          Dh i + fun x => fderiv ℝ (φ k) x (EuclideanSpace.single i 1) - Dh i x := by
        funext x; simp
      rw [hsplit]
      refine (eLpNorm_add_le le_rfl).trans (add_le_add le_rfl ?_)
      exact eLpNorm_one_restrict_le inter_subset_right hq
        ((hdc k i).aestronglyMeasurable.sub (hDh i).aestronglyMeasurable)
    calc eLpNorm h 1 (volume.restrict S)
        ≤ eLpNorm (φ k) 1 (volume.restrict S) + eLpNorm (φ k - h) 1 (volume.restrict S) := e1
      _ ≤ _ := by
        refine add_le_add (e3.trans ?_) e2
        gcongr with i
        exact e4 i
  -- pass to the limit
  have hlim : Tendsto (fun k => ENNReal.ofReal L * ∑ i, (eLpNorm (Dh i) 1
      (volume.restrict (B ∩ Ω)) + eLpNorm (fun x => fderiv ℝ (φ k) x
        (EuclideanSpace.single i 1) - Dh i x) q (volume.restrict Ω) * volume (B ∩ Ω) ^ θ) +
      eLpNorm (φ k - h) q (volume.restrict Ω) * volume S ^ θ) atTop
      (𝓝 (ENNReal.ofReal L * ∑ i, eLpNorm (Dh i) 1 (volume.restrict (B ∩ Ω)))) := by
    have hsum : Tendsto (fun k => ∑ i, (eLpNorm (Dh i) 1 (volume.restrict (B ∩ Ω)) +
        eLpNorm (fun x => fderiv ℝ (φ k) x (EuclideanSpace.single i 1) - Dh i x) q
          (volume.restrict Ω) * volume (B ∩ Ω) ^ θ)) atTop
        (𝓝 (∑ i, eLpNorm (Dh i) 1 (volume.restrict (B ∩ Ω)))) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
        (tendsto_const_nhds (x := eLpNorm (Dh i) 1 (volume.restrict (B ∩ Ω)))).add
          (ENNReal.Tendsto.mul_const (h1 i) (Or.inr hpowB))
      simpa using this
    have h2 := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal L) hsum
      (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.mul_const h0 (Or.inr hpowS))
    simpa using h2
  exact ge_of_tendsto' hlim hk

/-- **Boundary trace of `W̊^1_q`, `q > N`.** Let `Ω` be open, `h ∈ W̊^1_q(Ω)` with
`N < q < ∞`, and `x₀` a point with an interior ball `B_R(x₀ + Rν) ⊆ Ω` and an exterior ball
`B_R(x₀ − Rν)` disjoint from `Ω` (`‖ν‖ = 1`). If `h` is continuous at `x₀` within `Ω`, then
`h(x₀) = 0`. -/
theorem eq_zero_of_isW1pZeroOn_of_balls {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {q : ℝ≥0∞} (hqN : (n : ℝ≥0∞) < q) (hqt : q ≠ ∞) {h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hW : IsW1pZeroOn q Ω h) {x₀ : EuclideanSpace ℝ (Fin n)} (hcont : ContinuousWithinAt h Ω x₀)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R)
    (hin : ball (x₀ + R • ν) R ⊆ Ω) (hout : ∀ x ∈ ball (x₀ - R • ν) R, x ∉ Ω) :
    h x₀ = 0 := by
  obtain ⟨hh, Dh, φ, hDh, hφ, h0, h1⟩ := hW
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso
      have : ν = 0 := Subsingleton.elim _ _
      rw [this, norm_zero] at hν
      exact zero_ne_one hν
    · exact hn
  have hq1 : 1 ≤ q := le_trans (by exact_mod_cast hn) hqN.le
  set Q := q.toReal with hQ
  have hQn : (n : ℝ) < Q := by
    have := (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top n) hqt).mpr hqN
    simpa [hQ] using this
  have hQpos : 0 < Q := lt_of_le_of_lt (Nat.cast_nonneg n) hQn
  set θ : ℝ := 1 - 1 / Q with hθ
  have hθ0 : 0 ≤ θ := by
    rw [hθ, sub_nonneg, div_le_one hQpos]
    linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  set γ : ℝ := 1 + n * θ - n with hγ
  have hγpos : 0 < γ := by
    have : γ = 1 - n / Q := by rw [hγ, hθ]; ring
    rw [this, sub_pos, div_lt_one hQpos]; exact hQn
  by_contra hne
  set a := ‖h x₀‖ with ha
  have hapos : 0 < a := norm_pos_iff.mpr hne
  obtain ⟨δ, hδ, hcδ⟩ := Metric.continuousWithinAt_iff.mp hcont (a / 2) (by positivity)
  -- volumes
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hvol : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      volume (ball x r) = ENNReal.ofReal (r ^ n) * V := fun x r hr => by
    rw [Measure.addHaar_ball_of_pos volume x hr, hfin]
  set D := ∑ i, eLpNorm (Dh i) q (volume.restrict Ω) with hD
  have hDt : D ≠ ∞ := by
    rw [hD]; exact (ENNReal.sum_lt_top.mpr fun i _ => (hDh i).eLpNorm_lt_top).ne
  set Vr := V.toReal with hVr
  have hVrpos : 0 < Vr := ENNReal.toReal_pos hV0 hVt
  set C : ℝ := 6 * D.toReal * Vr ^ θ * 9 ^ (n * θ) with hC
  -- the estimate at every small scale `ρ`
  have key : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 8 → 2 * ρ < δ → a / 2 * Vr ≤ C * ρ ^ γ := by
    intro ρ hρ hρR hρδ
    set S := ball (x₀ + ρ • ν) ρ with hS
    set B := ball x₀ (9 * ρ) with hB
    have hSΩ : S ⊆ Ω := fun y hy => hin (by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      calc ‖y - (x₀ + R • ν)‖ = ‖(y - (x₀ + ρ • ν)) - (R - ρ) • ν‖ := by
            congr 1; rw [sub_smul]; abel
        _ ≤ ‖y - (x₀ + ρ • ν)‖ + ‖(R - ρ) • ν‖ := norm_sub_le _ _
        _ < ρ + (R - ρ) := by
            rw [norm_smul, hν, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
        _ = R := by ring)
    have hout' : ∀ y ∈ S, y + (-(6 * ρ)) • ν ∉ Ω := fun y hy => hout _ (by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      calc ‖y + (-(6 * ρ)) • ν - (x₀ - R • ν)‖ =
            ‖(y - (x₀ + ρ • ν)) + (R - 5 * ρ) • ν‖ := by
            congr 1; simp only [sub_smul, neg_smul]; module
        _ ≤ ‖y - (x₀ + ρ • ν)‖ + ‖(R - 5 * ρ) • ν‖ := norm_add_le _ _
        _ < ρ + (R - 5 * ρ) := by
            rw [norm_smul, hν, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
        _ ≤ R := by linarith)
    have hSB : ∀ y ∈ S, ∀ s ∈ Ioc 0 (6 * ρ), y + (s - 6 * ρ) • ν ∈ B := fun y hy s hs => by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have hs' : |s - 6 * ρ| ≤ 6 * ρ := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      calc ‖y + (s - 6 * ρ) • ν - x₀‖ = ‖(y - (x₀ + ρ • ν)) + (ρ + (s - 6 * ρ)) • ν‖ := by
            congr 1; rw [add_smul]; abel
        _ ≤ ‖y - (x₀ + ρ • ν)‖ + ‖(ρ + (s - 6 * ρ)) • ν‖ := norm_add_le _ _
        _ < ρ + (ρ + 6 * ρ) := by
            rw [norm_smul, hν, mul_one, Real.norm_eq_abs]
            have := abs_add_le ρ (s - 6 * ρ)
            rw [abs_of_pos hρ] at this
            linarith
        _ ≤ 9 * ρ := by linarith
    have hupper := eLpNorm_one_le_of_isW1pZeroOn hΩ.measurableSet hq1 hh hDh hφ h0 h1
      hν.le (by positivity : (0 : ℝ) ≤ 6 * ρ) measurableSet_ball measurableSet_ball hSΩ
      measure_ball_lt_top.ne measure_ball_lt_top.ne hout' hSB
    -- Hölder on `B ∩ Ω`
    have hDi : ∀ i, eLpNorm (Dh i) 1 (volume.restrict (B ∩ Ω)) ≤
        eLpNorm (Dh i) q (volume.restrict Ω) * volume B ^ θ := fun i =>
      (eLpNorm_one_restrict_le inter_subset_right hq1 (hDh i).aestronglyMeasurable).trans
        (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (measure_mono inter_subset_left) hθ0))
    have hup2 : eLpNorm h 1 (volume.restrict S) ≤
        ENNReal.ofReal (6 * ρ) * (D * volume B ^ θ) := by
      refine hupper.trans (mul_le_mul' le_rfl ?_)
      rw [hD, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hDi i
    -- lower bound by continuity
    have hlow : ENNReal.ofReal (a / 2) * volume S ≤ eLpNorm h 1 (volume.restrict S) := by
      rw [eLpNorm_one_eq_lintegral_eNorm
        (hh.aestronglyMeasurable.mono_measure (Measure.restrict_mono hSΩ le_rfl)),
        ← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hyx : dist y x₀ < δ := by
        rw [mem_ball, dist_eq_norm] at hy
        rw [dist_eq_norm]
        calc ‖y - x₀‖ = ‖(y - (x₀ + ρ • ν)) + ρ • ν‖ := by congr 1; abel
          _ ≤ ‖y - (x₀ + ρ • ν)‖ + ‖ρ • ν‖ := norm_add_le _ _
          _ < ρ + ρ := by rw [norm_smul, hν, mul_one, Real.norm_of_nonneg hρ.le]; linarith
          _ < δ := by linarith
      have h2 := hcδ (hSΩ hy) hyx
      rw [dist_eq_norm] at h2
      have h3 := norm_sub_norm_le (h x₀) (h x₀ - h y)
      rw [sub_sub_cancel, norm_sub_rev] at h3
      linarith
    have hineq := hlow.trans hup2
    rw [hvol _ _ hρ, hvol _ _ (by positivity : (0 : ℝ) < 9 * ρ)] at hineq
    -- to real numbers
    have hR' := (ENNReal.toReal_le_toReal (by finiteness) (by
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hDt ?_)
      exact ENNReal.rpow_ne_top_of_nonneg hθ0 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt))).mpr
      hineq
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ← hVr] at hR'
    -- `((9ρ)^n Vr)^θ = 9^{nθ} ρ^{nθ} Vr^θ`
    have hpow : ((9 * ρ) ^ n * Vr) ^ θ = 9 ^ (n * θ) * ρ ^ (n * θ) * Vr ^ θ := by
      rw [Real.mul_rpow (by positivity) hVrpos.le, mul_pow,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ρ, ← Real.rpow_mul hρ.le]
    rw [hpow] at hR'
    have hρn : ρ ^ (n : ℝ) = ρ ^ n := Real.rpow_natCast ρ n
    have hsplit : ρ * ρ ^ (n * θ) = ρ ^ γ * ρ ^ n := by
      rw [← hρn, ← Real.rpow_add hρ, ← Real.rpow_one_add' hρ.le (by positivity)]
      congr 1; rw [hγ]; ring
    have hρnpos : 0 < ρ ^ n := pow_pos hρ n
    have : a / 2 * Vr * ρ ^ n ≤ C * ρ ^ γ * ρ ^ n := by
      calc a / 2 * Vr * ρ ^ n = a / 2 * (ρ ^ n * Vr) := by ring
        _ ≤ 6 * ρ * (D.toReal * (9 ^ (n * θ) * ρ ^ (n * θ) * Vr ^ θ)) := hR'
        _ = 6 * D.toReal * Vr ^ θ * 9 ^ (n * θ) * (ρ * ρ ^ (n * θ)) := by ring
        _ = C * ρ ^ γ * ρ ^ n := by rw [hsplit, hC]; ring
    exact le_of_mul_le_mul_right this hρnpos
  -- choose `ρ` small
  have hlim : Tendsto (fun ρ : ℝ => C * ρ ^ γ) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ρ : ℝ => ρ ^ γ) 0 :=
      Real.continuousAt_rpow_const 0 γ (Or.inr hγpos.le)
    have := (hc.tendsto.const_mul C).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Real.zero_rpow hγpos.ne'] using this
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ ≤ R / 8 ∧ 2 * ρ < δ ∧ C * ρ ^ γ < a / 2 * Vr := by
    have hsmall : (0 : ℝ) < a / 2 * Vr := mul_pos (half_pos hapos) hVrpos
    refine (eventually_mem_nhdsWithin (s := Ioi 0) (a := (0 : ℝ))).and
      (((eventually_le_nhds (by positivity : (0 : ℝ) < R / 8)).and
      (eventually_lt_nhds (by positivity : (0 : ℝ) < δ / 2))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))
      |>.and (hlim.eventually (gt_mem_nhds hsmall))) |>.mono ?_
    rintro ρ ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨h1, h2, by linarith, h4⟩
  obtain ⟨ρ, hρ, hρR, hρδ, hsmall⟩ := hev.exists
  exact absurd (key ρ hρ hρR hρδ) (not_le.mpr hsmall)

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
