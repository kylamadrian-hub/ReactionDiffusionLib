/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Sharp

/-!
# Krylov, Theorem 4.3.7 (p. 107) for `u ∈ C_0^∞`, `p > 2`: `‖u_xx‖_p ≤ N ‖Lu + u_t‖_p`

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, proof
of Theorem 4.3.7 (p. 108): "By the Hardy–Littlewood theorem (Theorem 3.3.2) and the fact that
`p/2 > 1`, `‖𝕄^{1/2}(f²)‖_{𝓛_p} = ‖𝕄(f²)‖^{1/2}_{𝓛_{p/2}} ≤ N‖f²‖^{1/2}_{𝓛_{p/2}} = N‖f‖_{𝓛_p}`.
A similar estimate of the second term on the right in (5) and the Fefferman–Stein theorem (see
Theorems 3.2.10 and 3.3.1) allow us to conclude that `‖u_xx‖_{𝓛_p} ≤ N ν^{(d+2)/2}‖f‖_{𝓛_p}
+ N_1 ν^{-1}‖u_xx‖_{𝓛_p}`. [...] By taking `ν` such that `N_1 ν^{-1} < 1/2`, we finish proving
(4) in what concerns `u_xx`."
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `‖F²‖_{p/2} = ‖F‖_p²` for `[0, ∞]`-valued `F`. -/
theorem eLpNorm_sq_ennreal {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ≥0∞}
    (hF : AEMeasurable F μ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) :
    eLpNorm (fun x => F x ^ 2) (p / 2) μ = eLpNorm F p μ ^ 2 := by
  have hp20 : p / 2 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hp0]
  have hp2t : p / 2 ≠ ∞ := ENNReal.div_ne_top hpt two_ne_zero
  rw [eLpNorm_eq_lintegral_rpow_of_measurable (hF.pow_const 2) hp20 hp2t,
    eLpNorm_eq_lintegral_rpow_of_measurable hF hp0 hpt]
  have ht : (p / 2).toReal = p.toReal / 2 := by rw [ENNReal.toReal_div]; simp
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [ht]
  have hi : ∀ x, (F x ^ 2) ^ (p.toReal / 2) = F x ^ p.toReal := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 1; push_cast; ring
  simp_rw [hi]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  push_cast
  field_simp

/-- `‖|f|²‖_{p/2} = ‖f‖_p²`. -/
theorem eLpNorm_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {E : Type*}
    [NormedAddCommGroup E] {f : X → E} (hf : AEStronglyMeasurable f μ) (p : ℝ≥0∞) :
    eLpNorm (fun x => ‖f x‖ ^ 2) (p / 2) μ = eLpNorm f p μ ^ 2 := by
  have h := eLpNorm_norm_rpow (p := p / 2) f hf (q := 2) two_pos
  have h2 : p / 2 * ENNReal.ofReal 2 = p := by
    rw [ENNReal.ofReal_ofNat, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  simp only [Real.rpow_two, h2] at h
  rw [h, ENNReal.rpow_two]

theorem memLp_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {E : Type*}
    [NormedAddCommGroup E] {f : X → E} {p : ℝ≥0∞} (hf : MemLp f p μ) :
    MemLp (fun x => ‖f x‖ ^ 2) (p / 2) μ := by
  have := hf.norm_rpow_div 2
  simpa [Real.rpow_two] using this

theorem memLp_hessNorm_of {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {F : Fin d → Fin d → X → ℂ} (hF : ∀ i j, MemLp (F i j) p μ) :
    MemLp (hessNorm F) p μ :=
  (eLpNorm_hessNorm_le hp1 fun i j => (hF i j).aestronglyMeasurable).trans_lt
    (ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ => hF i j)

theorem memLp_modelOp_of {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {p : ℝ≥0∞} (hp1 : 1 ≤ p) {F : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hF : ∀ i j, MemLp (F i j) p volume) : MemLp (fun z => modelOp a F z) p volume := by
  refine MemLp.of_le ((memLp_hessNorm_of hp1 hF).const_mul (κ⁻¹ * d ^ 2))
    (aestronglyMeasurable_modelOp_vol ha fun i j => (hF i j).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _) :
    (0 : ℝ) ≤ κ⁻¹ * d ^ 2 * hessNorm F z)]
  exact norm_modelOp_le ha hκ F z

theorem _root_.ReactionDiffusionLib.Krylov.IsTestC.memLp_heatF
    {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {u : ℝ × (Fin d → ℝ) → ℂ} (hu : IsTestC u) {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    MemLp (heatF a u) p volume :=
  (memLp_modelOp_of hκ ha hp1 fun i j => (hu.hess i j).memLp p volume).add
    ((hu.ddir dirT).memLp p volume)

/-- `Y ≤ c₁ X + c₂ Y`, `c₂ ≤ 1/2`, `Y < ∞` imply `Y ≤ 2 c₁ X`. -/
theorem le_two_mul_of_le_add_half {X Y c₁ c₂ : ℝ≥0∞} (hY : Y ≠ ∞) (hc₂ : c₂ ≤ 2⁻¹)
    (h : Y ≤ c₁ * X + c₂ * Y) : Y ≤ 2 * c₁ * X := by
  have h1 : Y / 2 + Y / 2 ≤ c₁ * X + Y / 2 := by
    rw [ENNReal.add_halves]
    refine h.trans (add_le_add le_rfl ?_)
    rw [ENNReal.div_eq_inv_mul]
    exact mul_le_mul' hc₂ le_rfl
  have h2 := ENNReal.le_of_add_le_add_right (ENNReal.div_ne_top hY two_ne_zero) h1
  calc Y = 2 * (Y / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * (c₁ * X) := by gcongr
    _ = 2 * c₁ * X := by ring

/-- `(a X² + b Y²)^{1/2} ≤ √a X + √b Y`. -/
theorem le_of_sq_le_add {Z X Y : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Z ^ 2 ≤ ENNReal.ofReal a * X ^ 2 + ENNReal.ofReal b * Y ^ 2) :
    Z ≤ ENNReal.ofReal (Real.sqrt a) * X + ENNReal.ofReal (Real.sqrt b) * Y := by
  have hs : ∀ c : ℝ, 0 ≤ c → ∀ W : ℝ≥0∞,
      (ENNReal.ofReal c * W ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt c) * W := by
    intro c hc W
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), pow_two_rpow_half,
      ENNReal.ofReal_rpow_of_nonneg hc (by norm_num), Real.sqrt_eq_rpow]
  calc Z = (Z ^ 2) ^ (1 / 2 : ℝ) := (pow_two_rpow_half Z).symm
    _ ≤ (ENNReal.ofReal a * X ^ 2 + ENNReal.ofReal b * Y ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ ≤ (ENNReal.ofReal a * X ^ 2) ^ (1 / 2 : ℝ) + (ENNReal.ofReal b * Y ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
    _ = _ := by rw [hs a ha, hs b hb]

/-- **Theorem 4.3.7, `u_xx` part, for `u ∈ C_0^∞` and `p > 2`**: there is `N = N(d, κ, p)` with
`‖u_xx‖_{L_p} ≤ N ‖Lu + u_t‖_{L_p}`. -/
theorem hess_lp_le_test {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 2 < p) (hpt : p ≠ ∞) :
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ u : ℝ × (Fin d → ℝ) → ℂ, IsTestC u →
        eLpNorm (hessNorm (dXXcF u)) p volume ≤ N * eLpNorm (heatF a u) p volume := by
  obtain ⟨C, hC0, hC⟩ := osc_parabolicCylinder_le (d := d) hκ
  have hp1 : 1 < p := ENNReal.one_lt_two.trans hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp2 : 1 < p / 2 := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul]
    exact hp
  have hp2t : p / 2 ≠ ∞ := ENNReal.div_ne_top hpt two_ne_zero
  obtain ⟨NH, hNH⟩ := thm_3_3_2_normed (E := ℝ) d hp2 hp2t
  obtain ⟨NF, hNF⟩ := (thm_3_3_1_complex d).2 p hp1 hpt
  set K : ℝ := (NF : ℝ) * Real.sqrt (C * NH)
  have hK : 0 ≤ K := by positivity
  set ν : ℝ := max 4 (2 * d ^ 2 * K)
  have hν4 : 4 ≤ ν := le_max_left _ _
  have hν0 : 0 < ν := by linarith
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = C * ν ^ (d + 2) := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = C * (ν ^ 2)⁻¹ := ⟨_, rfl⟩
  have hA : 0 ≤ A := hAd ▸ by positivity
  have hB : 0 ≤ B := hBd ▸ by positivity
  obtain ⟨α2, hα2d⟩ : ∃ α2 : ℝ, α2 = (NF : ℝ) ^ 2 * A * NH := ⟨_, rfl⟩
  obtain ⟨β2, hβ2d⟩ : ∃ β2 : ℝ, β2 = (NF : ℝ) ^ 2 * B * NH := ⟨_, rfl⟩
  have hα2 : 0 ≤ α2 := hα2d ▸ by positivity
  have hβ2 : 0 ≤ β2 := hβ2d ▸ by positivity
  have eα : ENNReal.ofReal α2 = (NF : ℝ≥0∞) ^ 2 * ENNReal.ofReal A * NH := by
    rw [hα2d, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (NNReal.coe_nonneg NF), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal]
  have eβ : ENNReal.ofReal β2 = (NF : ℝ≥0∞) ^ 2 * ENNReal.ofReal B * NH := by
    rw [hβ2d, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (NNReal.coe_nonneg NF), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal]
  have hβ : (d : ℝ) ^ 2 * Real.sqrt β2 ≤ 1 / 2 := by
    have e : β2 = (K / ν) ^ 2 := by
      rw [hβ2d, hBd]
      simp only [K, div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ C * (NH : ℝ))]
      field_simp
    rw [e, Real.sqrt_sq (by positivity), ← mul_div_assoc, div_le_iff₀ hν0]
    nlinarith [le_max_right 4 (2 * (d : ℝ) ^ 2 * K)]
  refine ⟨(2 * d ^ 2 * Real.sqrt α2).toNNReal, fun a ha u hu => ?_⟩
  set f := heatF a u
  set F := dXXcF u
  have hFL : ∀ q i j, MemLp (F i j) q volume := fun q i j => (hu.hess i j).memLp q volume
  have hfp : MemLp f p volume := hu.memLp_heatF hκ.1 ha hp1.le
  have hosc : ∀ r : ℝ, 0 < r → ∀ c : ℝ × (Fin d → ℝ),
      ⨍ w in parabolicCylinderL2 r c, hessNorm (fun i j w => F i j w -
          ⨍ v in parabolicCylinderL2 r c, F i j v) w ^ 2 ≤
        A * (⨍ w in parabolicCylinderL2 (ν * r) c, ‖f w‖ ^ 2) +
          B * ⨍ w in parabolicCylinderL2 (ν * r) c, hessNorm F w ^ 2 := fun r hr c => by
    rw [hAd, hBd]; exact hC a ha ν r hν4 hr u hu c
  have hsharp := cylSharpV_sq_le (hFL 2) (hu.memLp_heatF hκ.1 ha one_le_two) hA hB
    (by linarith) hosc
  set X := eLpNorm f p volume
  set Y := eLpNorm (hessNorm F) p volume
  have hHp : MemLp (hessNorm F) p volume := memLp_hessNorm_of hp1.le (hFL p)
  have hM1 : eLpNorm (cylMaximalV (fun w => ‖f w‖ ^ 2)) (p / 2) volume ≤ NH * X ^ 2 := by
    refine (hNH _ (memLp_norm_sq hfp)).2.trans ?_
    rw [eLpNorm_norm_sq hfp.aestronglyMeasurable]
  have hM2 : eLpNorm (cylMaximalV (fun w => hessNorm F w ^ 2)) (p / 2) volume ≤ NH * Y ^ 2 := by
    have e : (fun w => hessNorm F w ^ 2) = fun w => ‖hessNorm F w‖ ^ 2 := by
      funext w; rw [Real.norm_of_nonneg (show 0 ≤ hessNorm F w from Real.sqrt_nonneg _)]
    rw [e]
    refine (hNH _ (memLp_norm_sq hHp)).2.trans ?_
    rw [eLpNorm_norm_sq hHp.aestronglyMeasurable]
  have hcomp : ∀ i j, eLpNorm (F i j) p volume ≤
      ENNReal.ofReal (Real.sqrt α2) * X + ENNReal.ofReal (Real.sqrt β2) * Y := by
    intro i j
    have h1 := hNF (F i j) (hFL p i j)
    have h2 : eLpNorm (cylSharpV (F i j)) p volume ^ 2 ≤
        ENNReal.ofReal A * (NH * X ^ 2) + ENNReal.ofReal B * (NH * Y ^ 2) := by
      rw [← eLpNorm_sq_ennreal (measurable_cylSharpV _).aemeasurable hp0 hpt]
      calc _ ≤ eLpNorm (fun z => ENNReal.ofReal A * cylMaximalV (fun w => ‖f w‖ ^ 2) z +
            ENNReal.ofReal B * cylMaximalV (fun w => hessNorm F w ^ 2) z) (p / 2) volume :=
            eLpNorm_mono_eNorm ((measurable_cylSharpV _).pow_const 2).aestronglyMeasurable
              fun z => by simpa only [eNorm_eq_self] using hsharp i j z
        _ ≤ eLpNorm (fun z => ENNReal.ofReal A * cylMaximalV (fun w => ‖f w‖ ^ 2) z)
              (p / 2) volume +
            eLpNorm (fun z => ENNReal.ofReal B * cylMaximalV (fun w => hessNorm F w ^ 2) z)
              (p / 2) volume := eLpNorm_add_le hp2.le
        _ = ENNReal.ofReal A * eLpNorm (cylMaximalV (fun w => ‖f w‖ ^ 2)) (p / 2) volume +
            ENNReal.ofReal B * eLpNorm (cylMaximalV (fun w => hessNorm F w ^ 2)) (p / 2)
              volume := by
            rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp2),
              eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp2)]
        _ ≤ _ := by gcongr
    refine le_of_sq_le_add hα2 hβ2 ?_
    calc eLpNorm (F i j) p volume ^ 2 ≤ ((NF : ℝ≥0∞) * eLpNorm (cylSharpV (F i j)) p volume) ^ 2 :=
          by gcongr
      _ = (NF : ℝ≥0∞) ^ 2 * eLpNorm (cylSharpV (F i j)) p volume ^ 2 := mul_pow _ _ _
      _ ≤ (NF : ℝ≥0∞) ^ 2 * (ENNReal.ofReal A * (NH * X ^ 2) + ENNReal.ofReal B * (NH * Y ^ 2)) :=
          by gcongr
      _ = _ := by rw [eα, eβ]; ring
  have hY : Y ≤ (d : ℝ≥0∞) ^ 2 * ENNReal.ofReal (Real.sqrt α2) * X +
      ENNReal.ofReal ((d : ℝ) ^ 2 * Real.sqrt β2) * Y := by
    refine (eLpNorm_hessNorm_le hp1.le fun i j => (hFL p i j).aestronglyMeasurable).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcomp i j).trans
      (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg d),
      ENNReal.ofReal_natCast]
    ring
  have hfin := le_two_mul_of_le_add_half hHp.eLpNorm_ne_top
    ((ENNReal.ofReal_le_ofReal hβ).trans (le_of_eq (by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]))) hY
  refine hfin.trans (le_of_eq ?_)
  rw [ENNReal.ofNNReal_toNNReal, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg d),
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  ring

end ReactionDiffusionLib.Krylov.Ch04b

end
