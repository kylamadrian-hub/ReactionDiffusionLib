/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.TraceCylSeg
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# `W̊^{0,1}_q` functions continuous up to the lateral boundary vanish there (internal)

The sealed oblique parabolic theory gives the boundary condition in the form
`B u − g ∈ W̊^{0,1}_q` of the cylinder (`ParabolicOblique.IsW01pZero`: limits of smooth functions
with compact support in the cylinder, with their spatial derivatives). This file shows, in
space-first coordinates, that such a function `h` with `q > N + 1`, continuous at a lateral
boundary point `(x₀, t₀)` (within the cylinder) where `Ω` has an interior and an exterior ball,
vanishes there (`eq_zero_of_cyl_of_balls`). This is the parabolic analogue of
`PrincipalEigen.eq_zero_of_isW1pZeroOn_of_balls` (Lam–Lou, p. 15: strong solutions satisfy the
boundary condition in the classical sense).

Proof: for `S = B_ρ(x₀ + ρν)`, `I = (t₀ − ρ, t₀ + ρ)`, `B = B_{9ρ}(x₀)`, the segment estimate gives
`∫_{S × I} |h| ≤ 6ρ Σᵢ ∫_{(B × I) ∩ U} |Dᵢh|`; Hölder's inequality and continuity of `h` give
`|h(x₀, t₀)| ≲ ρ^{1 − (N+1)/q} → 0`.

## Main statements

* `eq_zero_of_cyl_of_balls`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

variable {n : ℕ}

/-- Volume of `ball × interval`. -/
theorem volume_ball_prod_Ioo (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (t ρ : ℝ) :
    volume (ball x r ×ˢ Ioo (t - ρ) (t + ρ)) = ENNReal.ofReal (r ^ n *
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * (2 * ρ)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_ball_of_pos volume x hr, hfin,
    Real.volume_Ioo, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  congr 1; ring_nf

/-- The arithmetic of the final step: from
`(a/2) (ρ^N V (2ρ)) ≤ 6ρ D ((9ρ)^N V (2ρ))^θ` deduce `a V ≤ C ρ^γ` with `γ = 1 + (N+1)θ − (N+1)`
and `C = 6 D (9^N 2 V)^θ`. -/
theorem cyl_arith {a V D θ ρ : ℝ} (hV : 0 < V) (hρ : 0 < ρ) (hθ : 0 ≤ θ)
    (h : a / 2 * (ρ ^ n * V * (2 * ρ)) ≤ 6 * ρ * (D * ((9 * ρ) ^ n * V * (2 * ρ)) ^ θ)) :
    a * V ≤ 6 * D * (9 ^ n * 2 * V) ^ θ * ρ ^ (1 + (n + 1) * θ - (n + 1)) := by
  have hK : 0 < (9 : ℝ) ^ n * 2 * V := by positivity
  have e1 : (9 * ρ) ^ n * V * (2 * ρ) = (9 ^ n * 2 * V) * ρ ^ ((n : ℝ) + 1) := by
    rw [Real.rpow_add hρ, Real.rpow_one, Real.rpow_natCast]; ring
  have e2 : ((9 ^ n * 2 * V) * ρ ^ ((n : ℝ) + 1)) ^ θ =
      (9 ^ n * 2 * V) ^ θ * ρ ^ (((n : ℝ) + 1) * θ) := by
    rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hρ.le]
  have e3 : ρ * ρ ^ (((n : ℝ) + 1) * θ) =
      ρ ^ (1 + (n + 1) * θ - (n + 1)) * ρ ^ ((n : ℝ) + 1) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_one_add' hρ.le (by positivity)]
    congr 1; ring
  have e4 : ρ ^ n * V * (2 * ρ) = 2 * V * ρ ^ ((n : ℝ) + 1) := by
    rw [Real.rpow_add hρ, Real.rpow_one, Real.rpow_natCast]; ring
  rw [e1, e2, e4] at h
  have hpos : 0 < ρ ^ ((n : ℝ) + 1) := by positivity
  have : a * V * ρ ^ ((n : ℝ) + 1) ≤
      6 * D * (9 ^ n * 2 * V) ^ θ * ρ ^ (1 + (n + 1) * θ - (n + 1)) * ρ ^ ((n : ℝ) + 1) := by
    calc a * V * ρ ^ ((n : ℝ) + 1) = a / 2 * (2 * V * ρ ^ ((n : ℝ) + 1)) := by ring
      _ ≤ 6 * ρ * (D * ((9 ^ n * 2 * V) ^ θ * ρ ^ (((n : ℝ) + 1) * θ))) := h
      _ = 6 * D * (9 ^ n * 2 * V) ^ θ * (ρ * ρ ^ (((n : ℝ) + 1) * θ)) := by ring
      _ = _ := by rw [e3]; ring
  exact le_of_mul_le_mul_right this hpos

/-- **Lateral trace of `W̊^{0,1}_q`, `q > N + 1`.** Let `U = Ω × I₀` (`Ω`, `I₀` open) and
`h ∈ W̊^{0,1}_q(U)`, `N + 1 < q < ∞`, given by `C¹` approximants `φ k` supported in `U` with
`φ k → h`, `∂ᵢ φ k → Dh i` in `L^q(U)`. Let `x₀` have an interior ball `B_R(x₀ + Rν) ⊆ Ω` and an
exterior ball `B_R(x₀ − Rν)` disjoint from `Ω` (`‖ν‖ = 1`), and `t₀ ∈ I₀`. If `h` is continuous at
`(x₀, t₀)` within `U`, then `h(x₀, t₀) = 0`. -/
theorem eq_zero_of_cyl_of_balls {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {I₀ : Set ℝ} (hI₀ : IsOpen I₀) {q : ℝ≥0∞} (hqN : (n : ℝ≥0∞) + 1 < q) (hqt : q ≠ ∞)
    {h : EuclideanSpace ℝ (Fin n) × ℝ → ℂ} {Dh : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (hh : MemLp h q (volume.restrict (Ω ×ˢ I₀)))
    (hDh : ∀ i, MemLp (Dh i) q (volume.restrict (Ω ×ˢ I₀)))
    (hφ : ∀ k, ContDiff ℝ 1 (φ k) ∧ tsupport (φ k) ⊆ Ω ×ˢ I₀)
    (h0 : Tendsto (fun k => eLpNorm (φ k - h) q (volume.restrict (Ω ×ˢ I₀))) atTop (𝓝 0))
    (h1 : ∀ i, Tendsto (fun k => eLpNorm (fun X =>
      fderiv ℝ (φ k) X (EuclideanSpace.single i 1, 0) - Dh i X) q
        (volume.restrict (Ω ×ˢ I₀))) atTop (𝓝 0))
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (ht₀ : t₀ ∈ I₀)
    (hcont : ContinuousWithinAt h (Ω ×ˢ I₀) (x₀, t₀))
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R)
    (hin : ball (x₀ + R • ν) R ⊆ Ω) (hout : ∀ x ∈ ball (x₀ - R • ν) R, x ∉ Ω) :
    h (x₀, t₀) = 0 := by
  have hq1 : 1 ≤ q := le_trans (by simp) hqN.le
  set Q := q.toReal with hQ
  have hQn : (n : ℝ) + 1 < Q := by
    have := (ENNReal.toReal_lt_toReal (by simp) hqt).mpr hqN
    have e : ((n : ℝ≥0∞) + 1).toReal = n + 1 := by
      rw [ENNReal.toReal_add (by simp) (by simp)]; simp
    rwa [e] at this
  have hQpos : 0 < Q := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set θ : ℝ := 1 - 1 / Q with hθ
  have hθ0 : 0 ≤ θ := by
    rw [hθ, sub_nonneg, div_le_one hQpos]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set γ : ℝ := 1 + (n + 1) * θ - (n + 1) with hγ
  have hγpos : 0 < γ := by
    have : γ = 1 - (n + 1) / Q := by rw [hγ, hθ]; field_simp; ring
    rw [this, sub_pos, div_lt_one hQpos]; exact hQn
  by_contra hne
  set a := ‖h (x₀, t₀)‖ with ha
  have hapos : 0 < a := norm_pos_iff.mpr hne
  obtain ⟨δ, hδ, hcδ⟩ := Metric.continuousWithinAt_iff.mp hcont (a / 2) (by positivity)
  obtain ⟨ε, hε, hεI⟩ := Metric.isOpen_iff.mp hI₀ t₀ ht₀
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  set D := ∑ i, eLpNorm (Dh i) q (volume.restrict (Ω ×ˢ I₀)) with hD
  have hDt : D ≠ ∞ := by
    rw [hD]; exact (ENNReal.sum_lt_top.mpr fun i _ => (hDh i).eLpNorm_lt_top).ne
  set Vr := V.toReal with hVr
  have hVrpos : 0 < Vr := ENNReal.toReal_pos hV0 hVt
  set C : ℝ := 6 * D.toReal * (9 ^ n * 2 * Vr) ^ θ with hC
  have key : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 8 → 2 * ρ < δ → ρ < ε → a * Vr ≤ C * ρ ^ γ := by
    intro ρ hρ hρR hρδ hρε
    set S := ball (x₀ + ρ • ν) ρ with hS
    set B := ball x₀ (9 * ρ) with hB
    set I := Ioo (t₀ - ρ) (t₀ + ρ) with hI
    have hII₀ : I ⊆ I₀ := fun t ht => hεI (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    have hSΩ : S ⊆ Ω := fun y hy => hin (by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      calc ‖y - (x₀ + R • ν)‖ = ‖(y - (x₀ + ρ • ν)) - (R - ρ) • ν‖ := by
            congr 1; rw [sub_smul]; abel
        _ ≤ ‖y - (x₀ + ρ • ν)‖ + ‖(R - ρ) • ν‖ := norm_sub_le _ _
        _ < ρ + (R - ρ) := by
            rw [norm_smul, hν, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
        _ = R := by ring)
    have hout' : ∀ y ∈ S, ∀ t ∈ I, (y + (-(6 * ρ)) • ν, t) ∉ Ω ×ˢ I₀ := fun y hy t _ hm =>
      hout _ (by
        rw [mem_ball, dist_eq_norm] at hy ⊢
        calc ‖y + (-(6 * ρ)) • ν - (x₀ - R • ν)‖ =
              ‖(y - (x₀ + ρ • ν)) + (R - 5 * ρ) • ν‖ := by
              congr 1; simp only [sub_smul, neg_smul]; module
          _ ≤ ‖y - (x₀ + ρ • ν)‖ + ‖(R - 5 * ρ) • ν‖ := norm_add_le _ _
          _ < ρ + (R - 5 * ρ) := by
              rw [norm_smul, hν, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
          _ ≤ R := by linarith) hm.1
    have hSB : ∀ y ∈ S, ∀ s ∈ Ioc 0 (6 * ρ), y + (s - 6 * ρ) • ν ∈ B := fun y hy s hs => by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      calc ‖y + (s - 6 * ρ) • ν - x₀‖ = ‖(y - (x₀ + ρ • ν)) + (ρ + (s - 6 * ρ)) • ν‖ := by
            congr 1; rw [add_smul]; abel
        _ ≤ ‖y - (x₀ + ρ • ν)‖ + ‖(ρ + (s - 6 * ρ)) • ν‖ := norm_add_le _ _
        _ < ρ + (ρ + 6 * ρ) := by
            rw [norm_smul, hν, mul_one, Real.norm_eq_abs]
            have := abs_add_le ρ (s - 6 * ρ)
            have hs' : |s - 6 * ρ| ≤ 6 * ρ := by
              rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
            rw [abs_of_pos hρ] at this
            linarith
        _ ≤ 9 * ρ := by linarith
    have hvS := volume_ball_prod_Ioo (x₀ + ρ • ν) hρ t₀ ρ
    have hvB := volume_ball_prod_Ioo x₀ (by positivity : (0 : ℝ) < 9 * ρ) t₀ ρ
    have hupper := eLpNorm_one_le_of_cyl (hΩ.measurableSet.prod hI₀.measurableSet) hq1 hh hDh
      hφ h0 h1 hν.le (by positivity : (0 : ℝ) ≤ 6 * ρ) measurableSet_ball measurableSet_ball
      measurableSet_Ioo (prod_mono hSΩ hII₀) (by rw [hvS]; exact ENNReal.ofReal_ne_top)
      (by rw [hvB]; exact ENNReal.ofReal_ne_top) hout' hSB
    have hDi : ∀ i, eLpNorm (Dh i) 1 (volume.restrict ((B ×ˢ I) ∩ (Ω ×ˢ I₀))) ≤
        eLpNorm (Dh i) q (volume.restrict (Ω ×ˢ I₀)) * volume (B ×ˢ I) ^ θ := fun i =>
      (eLpNorm_one_restrict_le' inter_subset_right hq1 (hDh i).aestronglyMeasurable).trans
        (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (measure_mono inter_subset_left) hθ0))
    have hup2 : eLpNorm h 1 (volume.restrict (S ×ˢ I)) ≤
        ENNReal.ofReal (6 * ρ) * (D * volume (B ×ˢ I) ^ θ) := by
      refine hupper.trans (mul_le_mul' le_rfl ?_)
      rw [hD, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hDi i
    have hSI : S ×ˢ I ⊆ Ω ×ˢ I₀ := prod_mono hSΩ hII₀
    have hlow : ENNReal.ofReal (a / 2) * volume (S ×ˢ I) ≤
        eLpNorm h 1 (volume.restrict (S ×ˢ I)) := by
      rw [eLpNorm_one_eq_lintegral_eNorm
        (hh.aestronglyMeasurable.mono_measure (Measure.restrict_mono hSI le_rfl)),
        ← setLIntegral_const]
      refine setLIntegral_mono' (measurableSet_ball.prod measurableSet_Ioo) fun X hX => ?_
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hXx : dist X (x₀, t₀) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        constructor
        · have hy := hX.1
          rw [mem_ball, dist_eq_norm] at hy
          rw [dist_eq_norm]
          calc ‖X.1 - x₀‖ = ‖(X.1 - (x₀ + ρ • ν)) + ρ • ν‖ := by congr 1; abel
            _ ≤ ‖X.1 - (x₀ + ρ • ν)‖ + ‖ρ • ν‖ := norm_add_le _ _
            _ < ρ + ρ := by
                rw [norm_smul, hν, mul_one, Real.norm_of_nonneg hρ.le]; linarith
            _ < δ := by linarith
        · rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hX.2.1, hX.2.2]
      have h2 := hcδ (hSI hX) hXx
      rw [dist_eq_norm] at h2
      have h3 := norm_sub_norm_le (h (x₀, t₀)) (h (x₀, t₀) - h X)
      rw [sub_sub_cancel, norm_sub_rev] at h3
      linarith
    have hineq := hlow.trans hup2
    rw [hvS, hvB, ← hVr] at hineq
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0,
      ← ENNReal.ofReal_toReal hDt, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hineq
    have := cyl_arith (n := n) hVrpos hρ hθ0 hineq
    rw [hC]; linarith
  have hlim : Tendsto (fun ρ : ℝ => C * ρ ^ γ) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ρ : ℝ => ρ ^ γ) 0 :=
      Real.continuousAt_rpow_const 0 γ (Or.inr hγpos.le)
    have := (hc.tendsto.const_mul C).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Real.zero_rpow hγpos.ne'] using this
  have hsmall : (0 : ℝ) < a * Vr := mul_pos hapos hVrpos
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      0 < ρ ∧ ρ ≤ R / 8 ∧ ρ < δ / 2 ∧ ρ < ε ∧ C * ρ ^ γ < a * Vr := by
    refine (eventually_mem_nhdsWithin (s := Ioi 0) (a := (0 : ℝ))).and
      ((((eventually_le_nhds (by positivity : (0 : ℝ) < R / 8)).and
      (eventually_lt_nhds (by positivity : (0 : ℝ) < δ / 2))).and
      (eventually_lt_nhds hε)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
      |>.and (hlim.eventually (gt_mem_nhds hsmall))) |>.mono ?_
    rintro ρ ⟨h1, ⟨⟨h2, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨ρ, hρ, hρR, hρδ, hρε, hlt⟩ := hev.exists
  exact absurd (key ρ hρ hρR (by linarith) hρε) (not_le.mpr hlt)

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end

end
