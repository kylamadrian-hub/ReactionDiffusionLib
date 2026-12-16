/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Thm4_3_1Core

/-!
# Theorem 4.3.1 for the mollified Hessian

Krylov, GSM 96, proof of Theorem 4.3.1, p. 106: "By combining this with (2) and observing that
`u = v + w` [...] we get `I ≤ N ν^{d+2} ⨍ |f|² + N ν^{-2} ⨍ |u_xx|²`", here for
`ρ *_x u_xx = v_xx + W'` (`CoreData.decomp`), with Theorem 4.2.6 applied to `v` in
`Q_{νr/2}`, `ν/2 ≥ 2`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal

variable {d : ℕ}

theorem avgH_congr {ρ : ℝ} {F G : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (h : ∀ i j z, ‖F i j z‖ = ‖G i j z‖) : avgH ρ F = avgH ρ G := by
  simp only [avgH, hessNorm, h]

/-- **The estimate for `ρ *_x u_xx`.** -/
theorem core_delta {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ ν r : ℝ, 4 ≤ ν →
      0 < r → ∀ (u : ℝ × (Fin d → ℝ) → ℂ) (ρ : (Fin d → ℝ) → ℝ) (φ : ℕ → ℝ × (Fin d → ℝ) → ℂ),
      CoreData a (ν * r) u ρ φ →
      oscQ r (fun i j => xconv ρ (dXXcF u i j)) ≤
        C * ν ^ (d + 2) * avgN (ν * r) (heatF a u) +
          C * (ν ^ 2)⁻¹ * avgH (ν * r) (fun i j => xconv ρ (dXXcF u i j)) := by
  obtain ⟨N₁, hN₁⟩ := krylov_thm_4_2_6_cylQ d hκ
  obtain ⟨N₂, hN₂⟩ := lintegral_limX_hess_le (d := d) hκ.1
  set N1 := max N₁ 0
  set n2e : ℝ := (N₂ : ℝ) ^ 2 * Real.exp 2
  have hN1 : 0 ≤ N1 := le_max_right _ _
  have hn2e : 0 ≤ n2e := by positivity
  set k : ℝ := 2 ^ (d + 6)
  refine ⟨k * N1 * (1 + n2e) + 2 * n2e, by positivity, fun a ha ν r hν hr u ρ φ h => ?_⟩
  set R := ν * r
  have hR : 0 < R := h.hR
  set F' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i j => xconv ρ (dXXcF u i j)
  set V := dXXcF (CoreData.v R u ρ φ)
  set W' := CoreData.W R ρ φ
  have hF'c : ∀ i j, Continuous (F' i j) := fun i j => continuous_xconv h.hρ (h.hu.hess i j)
  have hVc : ∀ i j, Continuous (V i j) := fun i j => continuous_dXXc h.contDiff_v i j
  have hL := fun ρ' => HessL2.of_continuous hF'c ρ'
  have hLV := fun ρ' => HessL2.of_continuous hVc ρ'
  have hLW := fun ρ' => HessL2.of_continuous (fun i j => h.continuous_W i j) ρ'
  have hdec : ∀ i j z, F' i j z = V i j z + W' i j z := fun i j z => h.decomp i j z
  -- (1)
  have h1 : oscQ r F' ≤ 2 * oscQ r V + 2 * avgH r W' := by
    have := oscQ_le_two_mul (hL r) (hLV r)
    rwa [avgH_congr (F := fun i j z => F' i j z - V i j z) (G := W') fun i j z => by
      rw [hdec, add_sub_cancel_left]] at this
  -- (2) Theorem 4.2.6 in `Q_{R/2}`
  have h2 : oscQ r V ≤ N1 * (4 * (ν ^ 2)⁻¹) * avgH (R / 2) V := by
    have hcal : ∀ᵐ z ∂(volume.restrict (cylQ d (ν / 2 * r))),
        modelOp a (dXXcF (CoreData.v R u ρ φ)) z + dTcF (CoreData.v R u ρ φ) z = 0 := by
      rw [show ν / 2 * r = R / 2 by simp only [R]; ring]
      exact ae_restrict_of_forall_mem (measurableSet_cylQ _) (h.caloric ha.2.1)
    have := hN₁ a ha (ν / 2) r (by linarith) hr _ h.contDiff_v hcal
    rw [show ν / 2 * r = R / 2 by simp only [R]; ring] at this
    have e : (ν / 2) ^ (-2 : ℤ) = 4 * (ν ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]; field_simp; norm_num
    rw [e] at this
    refine this.trans ?_
    have h0 := avgH_nonneg (R / 2) V
    have hq : 0 ≤ 4 * (ν ^ 2)⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hq) h0
  -- (3)
  have h3 : avgH (R / 2) V ≤ 2 ^ (d + 2) * avgH R V := by
    have := avgH_le_mul (r := R / 2) (ν := 2) (by positivity) one_le_two
      (F := V) (by rw [show 2 * (R / 2) = R by ring]; exact hLV R)
    rwa [show 2 * (R / 2) = R by ring] at this
  -- (4)
  have h4 : avgH R V ≤ 2 * avgH R F' + 2 * avgH R W' := by
    have := avgH_le_two (hLV R) (hL R)
    rwa [avgH_congr (F := fun i j z => V i j z - F' i j z) (G := W') fun i j z => by
      rw [hdec, show V i j z - (V i j z + W' i j z) = -W' i j z by ring, norm_neg]] at this
  -- (5), (6)
  have h5 : avgH r W' ≤ ν ^ (d + 2) * avgH R W' :=
    avgH_le_mul hr (by linarith) (hLW R)
  have h6 : avgH R W' ≤ n2e * avgN R (heatF a u) := by
    have hI := h.integral_W_le (hN₂ a ha _ (by positivity) _ φ h.app ρ h.hρ h.hρ0 h.hρ1)
    simp only [avgH, avgN, setAverage_eq, smul_eq_mul]
    calc (volume.real (cylQ d R))⁻¹ * ∫ z in cylQ d R, hessNorm W' z ^ 2
        ≤ (volume.real (cylQ d R))⁻¹ * (n2e * ∫ z in cylQ d R, ‖heatF a u z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hI (inv_nonneg.2 measureReal_nonneg)
      _ = _ := by ring
  -- combination
  set A := avgN R (heatF a u)
  set X := avgH R F'
  set Y := avgH R W'
  set p : ℝ := ν ^ (d + 2)
  set q : ℝ := (ν ^ 2)⁻¹
  have hA : 0 ≤ A := avgN_nonneg _ _
  have hX : 0 ≤ X := avgH_nonneg _ _
  have hY : 0 ≤ Y := avgH_nonneg _ _
  have hq0 : 0 ≤ q := by positivity
  have hp1 : 1 ≤ p := one_le_pow₀ (by linarith)
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hqp : q ≤ p := hq1.trans hp1
  have hk : k = 2 ^ (d + 2) * 16 := by
    simp only [k]; rw [show d + 6 = (d + 2) + 4 by ring, pow_add]; norm_num
  have hV' : avgH (R / 2) V ≤ 2 ^ (d + 2) * (2 * X + 2 * Y) :=
    h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have hosc : oscQ r F' ≤ k * N1 * q * X + k * N1 * q * Y + 2 * (p * Y) := by
    calc oscQ r F' ≤ 2 * (N1 * (4 * q) * (2 ^ (d + 2) * (2 * X + 2 * Y))) + 2 * (p * Y) := by
          refine h1.trans (add_le_add ?_ ?_)
          · exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hV'
              (by positivity))) zero_le_two
          · exact mul_le_mul_of_nonneg_left h5 zero_le_two
      _ = _ := by rw [hk]; ring
  have hYA : Y ≤ n2e * A := h6
  calc oscQ r F' ≤ k * N1 * q * X + k * N1 * q * Y + 2 * (p * Y) := hosc
    _ ≤ k * N1 * q * X + k * N1 * p * (n2e * A) + 2 * (p * (n2e * A)) := by
        gcongr
    _ ≤ (k * N1 * (1 + n2e) + 2 * n2e) * p * A + (k * N1 * (1 + n2e) + 2 * n2e) * q * X := by
        have hkN : 0 ≤ k * N1 := by positivity
        have hp0 : 0 ≤ p := by linarith
        nlinarith [mul_nonneg (mul_nonneg hkN hp0) hA,
          mul_nonneg (mul_nonneg (mul_nonneg hkN hn2e) hq0) hX,
          mul_nonneg (mul_nonneg hn2e hq0) hX]

end ReactionDiffusionLib.Krylov

end
