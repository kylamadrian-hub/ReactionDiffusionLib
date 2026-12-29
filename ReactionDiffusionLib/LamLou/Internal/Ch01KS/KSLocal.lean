/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSHarnack

/-!
# The local forward Harnack inequality (internal)

Towards Lam–Lou, Theorem 1.2.5: for a nonnegative strong solution `u` of
`u_t − aⁱʲ D_{ij} u − bⁱ D_i u − c u = 0` (bounded measurable coefficients) in
`B_{(10√n + 1)ρ}(x) × (s − (h₀ + 1)ρ², T₁)`, one has `u(x, s) ≤ H u(y, t)` whenever
`|y − x| ≤ ρ`, `(9/2) h₀ ρ² ≤ t − s ≤ 11 h₀ ρ²` and `t < T₁`, with `H` independent of `ρ ≤ 1`.

Proof: `v = e^{Λ t} u` is a supersolution of `L₀ v ≥ 0` (`ExpTransform`); the weak Harnack
bound `ks_weak` bounds `∫ v^q` below `(x, s)` by `v(y, t)^q`, and the local maximum principle
`lmp_pointwise` bounds `u(x, s)` by this integral.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.local_harnack`

## References

* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 7, Theorem 3.5.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal Topology

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The domain `B_{(10√n + 1)ρ}(x) × (s − (h₀ + 1)ρ², T₁)` of the local Harnack inequality. -/
@[expose] def harnackDom (x : 𝔼) (ρ s h₀ T₁ : ℝ) : Set (𝔼 × ℝ) :=
  ball x (ρ * (10 * √(n : ℝ) + 1)) ×ˢ Ioo (s - ρ ^ 2 * (h₀ + 1)) T₁

/-- The spatial origin `x − ρ c₀` of the rescaled coordinates. -/
@[expose] def hX0 (x : 𝔼) (ρ : ℝ) : 𝔼 := x - ρ • eCenter (0 : ℤ) (0 : Fin n → ℤ)

/-- The time origin `s − ρ² h₀ / 2` of the rescaled coordinates. -/
@[expose] def hT0 (s ρ h₀ : ℝ) : ℝ := s - ρ ^ 2 * (h₀ / 2)

theorem harnack_geometry (hn : 0 < n) {ρ h₀ s t T₁ : ℝ} {x y : 𝔼} (hρ : 0 < ρ)
    (hh₀1 : 1 ≤ h₀) (htT : t < T₁) (hy : dist y x ≤ ρ) (hts1 : 9 / 2 * h₀ * ρ ^ 2 ≤ t - s)
    (hts2 : t - s ≤ 11 * h₀ * ρ ^ 2) :
    ball (hX0 x ρ) (ρ * (9 * √(n : ℝ) + 1)) ×ˢ Ioo (hT0 s ρ h₀ - ρ ^ 2) T₁ ⊆
        harnackDom x ρ s h₀ T₁ ∧
      ball x (ρ / 2) ×ˢ Ioo (s - ρ ^ 2 / 8) (s + ρ ^ 2 / 8) ⊆ harnackDom x ρ s h₀ T₁ ∧
      (fun z => pscale (hX0 x ρ) (hT0 s ρ h₀) ρ (toE z)) ⁻¹'
          (ball x (ρ / 2) ×ˢ Ioo (s - ρ ^ 2 / 8) (s + ρ ^ 2 / 8)) ⊆
        dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀ ∧
      (y, t) ∈ harnackDom x ρ s h₀ T₁ ∧
      pscale (hX0 x ρ) (hT0 s ρ h₀) ρ (ρ⁻¹ • (y - hX0 x ρ), (t - hT0 s ρ h₀) / ρ ^ 2) =
        (y, t) ∧
      dist (ρ⁻¹ • (y - hX0 x ρ)) (eCenter (0 : ℤ) (0 : Fin n → ℤ)) ≤ 2 * √(n : ℝ) ∧
      5 * h₀ ≤ (t - hT0 s ρ h₀) / ρ ^ 2 ∧ (t - hT0 s ρ h₀) / ρ ^ 2 ≤ 12 * h₀ ∧
      hT0 s ρ h₀ + ρ ^ 2 * ((t - hT0 s ρ h₀) / ρ ^ 2) < T₁ := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hsn1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hρ2 : 0 < ρ ^ 2 := by positivity
  set c₀ : 𝔼 := eCenter (0 : ℤ) (0 : Fin n → ℤ) with hc₀
  have hc₀n : ‖c₀‖ < √(n : ℝ) := norm_toLp_lt_of_mem_cube hn (centre_mem_dyadicCube 0 0)
  have hx0 : hX0 x ρ = x - ρ • c₀ := rfl
  have ht0 : hT0 s ρ h₀ = s - ρ ^ 2 * (h₀ / 2) := rfl
  have htt : (t - hT0 s ρ h₀) / ρ ^ 2 = (t - s) / ρ ^ 2 + h₀ / 2 := by
    rw [ht0]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Set.prod_mono (ball_subset_ball' ?_) (Ioo_subset_Ioo_left ?_)
    · rw [hx0, dist_self_sub_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      have := mul_lt_mul_of_pos_left hc₀n hρ
      linarith
    · rw [ht0]; nlinarith
  · refine Set.prod_mono (ball_subset_ball (by nlinarith)) (Ioo_subset_Ioo ?_ ?_)
    · nlinarith
    · nlinarith
  · intro z hz
    obtain ⟨hz1, hz2⟩ := hz
    simp only [pscale, toE, mem_ball, mem_Ioo] at hz1 hz2
    have e : hX0 x ρ + ρ • WithLp.toLp 2 z.1 - x = ρ • (WithLp.toLp 2 z.1 - c₀) := by
      rw [hx0, smul_sub]; abel
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos hρ] at hz1
    have hd : dist (WithLp.toLp 2 z.1) c₀ < (2 : ℝ) ^ (0 : ℤ) / 2 := by
      rw [zpow_zero, dist_eq_norm]; nlinarith
    rw [ht0] at hz2
    refine ⟨ball_subset_eCube 0 0 hd, ?_, ?_⟩
    · by_contra hneg; push Not at hneg
      have : ρ ^ 2 * z.2 < 0 := mul_neg_of_pos_of_neg hρ2 hneg
      nlinarith
    · by_contra hge; push Not at hge
      have : ρ ^ 2 * h₀ ≤ ρ ^ 2 * z.2 := mul_le_mul_of_nonneg_left hge hρ2.le
      nlinarith
  · refine ⟨mem_ball.mpr (lt_of_le_of_lt hy ?_), ?_, htT⟩
    · nlinarith
    · change s - ρ ^ 2 * (h₀ + 1) < t
      nlinarith
  · simp only [pscale, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    ext
    · simp
    · simp only; field_simp; ring
  · have e : ρ⁻¹ • (y - hX0 x ρ) - c₀ = ρ⁻¹ • (y - x) := by
      rw [hx0, smul_sub, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
      abel
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ),
      ← dist_eq_norm]
    have : ρ⁻¹ * dist y x ≤ 1 := by
      rw [inv_mul_le_iff₀ hρ]; linarith
    linarith
  · rw [htt]
    have : 9 / 2 * h₀ ≤ (t - s) / ρ ^ 2 := by rw [le_div_iff₀ hρ2]; linarith
    linarith
  · rw [htt]
    have : (t - s) / ρ ^ 2 ≤ 11 * h₀ := by rw [div_le_iff₀ hρ2]; linarith
    linarith
  · rw [mul_div_cancel₀ _ hρ2.ne']; linarith

/-- **The local forward Harnack inequality.** -/
theorem local_harnack (hn : 0 < n) {lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    ∃ h₀ H : ℝ, 1 ≤ h₀ ∧ 1 ≤ H ∧ ∀ (ρ : ℝ) (x y : 𝔼) (s t T₁ : ℝ)
      (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b : 𝔼 × ℝ → 𝔼) (c u : 𝔼 × ℝ → ℝ),
      0 < ρ → ρ ≤ 1 → t < T₁ →
      (∀ X ∈ harnackDom x ρ s h₀ T₁, ∀ ξ : 𝔼,
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a X i k * ξ i * ξ k) →
      (∀ X ∈ harnackDom x ρ s h₀ T₁, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      (∀ i k, AEStronglyMeasurable (fun X => a X i k)
        (volume.restrict (harnackDom x ρ s h₀ T₁))) →
      (∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (harnackDom x ρ s h₀ T₁))) →
      AEStronglyMeasurable c (volume.restrict (harnackDom x ρ s h₀ T₁)) →
      LamLou.IsParabolicStrongSolution ((n : ℝ) + 1) (harnackDom x ρ s h₀ T₁) a b c
        (fun _ => 0) u →
      ContinuousOn u (harnackDom x ρ s h₀ T₁) → (∀ X ∈ harnackDom x ρ s h₀ T₁, 0 ≤ u X) →
      dist y x ≤ ρ → 9 / 2 * h₀ * ρ ^ 2 ≤ t - s → t - s ≤ 11 * h₀ * ρ ^ 2 →
      u (x, s) ≤ H * u (y, t) := by
  obtain ⟨h₀, C₂, j, hh₀1, hC₂, hweak⟩ := ks_weak hn hlam hΛ
  obtain ⟨C₁, hC₁, hpt⟩ := lmp_pointwise (Λ := Λ) hn hlam j
  set q : ℝ := ((n : ℝ) + 1) / (j + 1) with hqdef
  have hq0 : 0 < q := by positivity
  set K : ℝ := C₁ * (4 : ℝ) ^ (((n : ℝ) + 2) / q) * C₂ ^ (1 / q) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨h₀, max 1 (K * Real.exp (Λ * (12 * h₀ + 1))), hh₀1, le_max_left _ _, ?_⟩
  intro ρ x y s t T₁ a b c u hρ hρ1 htT hell hbd ham hbm hcm hsol hcont hpos hy hts1 hts2
  obtain ⟨hdomU, hOLU, hOLD, hyU, hpt0, hyc, ht5, ht12, hT⟩ :=
    harnack_geometry hn hρ hh₀1 htT hy hts1 hts2
  set U := harnackDom x ρ s h₀ T₁ with hUdef
  set τ' : ℝ := s - ρ ^ 2 * (h₀ + 1) with hτ'
  have hUo : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hρ21 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
  have hUsub : U ⊆ univ ×ˢ Icc τ' T₁ := fun X hX => ⟨trivial, hX.2.1.le, hX.2.2.le⟩
  -- the supersolution `v = e^{Λ t} u`
  have hvK : KSSuper lam Λ U (fun X => Real.exp (-(-Λ) * X.2) * u X) := by
    obtain ⟨vt, vx, vxx, hW, heq⟩ :=
      ReactionDiffusionLib.LamLou.Internal.Ch01KS.IsParabolicStrongSolution.exp_mul hUsub (-Λ)
        hsol
    refine ⟨hUo, (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
      hcont, fun X hX => mul_nonneg (Real.exp_pos _).le (hpos X hX), a, b, vt, vx, vxx, hell,
      fun X hX => ⟨(hbd X hX).1, (hbd X hX).2.1⟩, ham, hbm, hW, ?_⟩
    filter_upwards [heq, ae_restrict_mem hUo.measurableSet] with X hX hXU
    have hc : 0 ≤ c X - -Λ := by
      have := (hbd X hXU).2.2; rw [abs_le] at this; linarith
    have := mul_nonneg hc (mul_nonneg (Real.exp_pos (-(-Λ) * X.2)).le (hpos X hXU))
    simp only [mul_zero] at hX
    linarith
  set Ex : ℝ := Real.exp (-Λ * τ') with hEx
  have hEx0 : 0 < Ex := Real.exp_pos _
  set OL : Set (𝔼 × ℝ) := ball x (ρ / 2) ×ˢ Ioo (s - ρ ^ 2 / 8) (s + ρ ^ 2 / 8) with hOL
  have hOLo : IsOpen OL := isOpen_ball.prod isOpen_Ioo
  -- the bound for each `κ > v(y, t)`
  have hclaim : ∀ κ : ℝ, Real.exp (-(-Λ) * t) * u (y, t) < κ → u (x, s) ≤ K * Ex * κ := by
    intro κ hκ
    have hκ0 : 0 < κ := lt_of_le_of_lt (mul_nonneg (Real.exp_pos _).le (hpos _ hyU)) hκ
    have hI := hweak (hX0 x ρ) (hT0 s ρ h₀) ρ U _ (ρ⁻¹ • (y - hX0 x ρ))
      ((t - hT0 s ρ h₀) / ρ ^ 2) T₁ κ OL hvK hρ hρ1 hdomU hT hyc ht5 ht12 hκ0
      (by rw [hpt0]; exact hκ) hOLo.measurableSet hOLD
    have hint : ∫⁻ X in OL, ENNReal.ofReal (max (u X) 0 ^ q) ≤
        ENNReal.ofReal (Ex ^ q * (κ ^ q * ρ ^ (n + 2) * C₂)) := by
      calc ∫⁻ X in OL, ENNReal.ofReal (max (u X) 0 ^ q)
          ≤ ∫⁻ X in OL, ENNReal.ofReal (Ex ^ q) *
              ENNReal.ofReal ((Real.exp (-(-Λ) * X.2) * u X) ^ q) := by
            refine setLIntegral_mono' hOLo.measurableSet fun X hX => ?_
            have hXU := hOLU hX
            have hu0 := hpos X hXU
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Real.mul_rpow hEx0.le (by positivity)]
            refine Real.rpow_le_rpow (le_max_right _ _) ?_ hq0.le
            rw [max_eq_left hu0]
            have h1 : u X = Real.exp (-Λ * X.2) * (Real.exp (-(-Λ) * X.2) * u X) := by
              rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
            have h2 : Real.exp (-Λ * X.2) ≤ Ex := by
              rw [hEx]; refine Real.exp_le_exp.mpr ?_
              have := hXU.2.1; nlinarith
            calc u X = Real.exp (-Λ * X.2) * (Real.exp (-(-Λ) * X.2) * u X) := h1
              _ ≤ Ex * (Real.exp (-(-Λ) * X.2) * u X) :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ENNReal.ofReal (Ex ^ q) *
              ∫⁻ X in OL, ENNReal.ofReal ((Real.exp (-(-Λ) * X.2) * u X) ^ q) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Ex ^ q) * ENNReal.ofReal (κ ^ q * ρ ^ (n + 2) * C₂) := by gcongr
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
    have hp := hpt ρ x s U a b c u _ hρ hρ1 hUo hOLU hell hbd ham hbm hcm hsol hcont
      (by positivity) hint
    rw [harnack_algebra hq0 hρ hC₂.le hEx0.le hκ0.le n] at hp
    exact hp
  -- conclusion
  set V : ℝ := Real.exp (-(-Λ) * t) * u (y, t) with hV
  have hKE : 0 < K * Ex := mul_pos hK0 hEx0
  have hmain : u (x, s) ≤ K * Ex * V := by
    by_contra hlt
    push Not at hlt
    have h1 : V < u (x, s) / (K * Ex) := by
      rw [lt_div_iff₀ hKE]; linarith
    have h2 := hclaim ((u (x, s) / (K * Ex) + V) / 2) (by linarith)
    have h3 : K * Ex * (u (x, s) / (K * Ex)) = u (x, s) := by field_simp
    nlinarith
  have hexp : Ex * Real.exp (-(-Λ) * t) ≤ Real.exp (Λ * (12 * h₀ + 1)) := by
    rw [hEx, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : t - τ' ≤ 12 * h₀ + 1 := by rw [hτ']; nlinarith
    nlinarith
  have hut := hpos _ hyU
  calc u (x, s) ≤ K * Ex * V := hmain
    _ = K * (Ex * Real.exp (-(-Λ) * t)) * u (y, t) := by rw [hV]; ring
    _ ≤ K * Real.exp (Λ * (12 * h₀ + 1)) * u (y, t) := by gcongr
    _ ≤ max 1 (K * Real.exp (Λ * (12 * h₀ + 1))) * u (y, t) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hut

end ReactionDiffusionLib.LamLou.Internal.Ch01KS
