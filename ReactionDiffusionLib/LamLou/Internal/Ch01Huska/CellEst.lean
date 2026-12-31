/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.LocalWMP
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSHarnack

/-!
# The interior weak Harnack bound on one cell (internal)

For a nonnegative strong supersolution `v` (`−v` a strong subsolution, `|c| ≤ Λ`) on a set `D`
containing the closed cylinder `B̄(x₀, ρ(9√n + 1)) × [τ − ρ², τ + 13 h₀ ρ²]`, the weak
Harnack bound `Ch01KS.ks_weak` for `u = e^{Λ t} v` gives, for every top point
`P = (x₀ + ρ y, τ + ρ² s)` (`|y − c₀| ≤ 2√n`, `5h₀ ≤ s ≤ 12h₀`) and every measurable `B` inside
the cell `(x₀ + ρ [0, 1)ⁿ) × (τ + ρ² [0, h₀))`:
`∫_B v^{q₀} ≤ C ρ^{n+2} v(P)^{q₀}` (`cell_est`), `q₀ = (n + 1)/(j + 1)`. With
`x^q ≤ M^q + M^{q − q₀} x^{q₀}` this gives `∫_B v^q ≤ M^q (h₀ + C) ρ^{n+2}` for `0 < q ≤ q₀`
and `M ≥ v(P)` (`cell_est_q`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.ksSuper_exp`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.cell_est`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.cell_est_q`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `u = e^{Λ t} v` is a `KSSuper` on an open `U` with compact closure in `D`, bounded in time. -/
theorem ksSuper_exp {lam Λ t₁ t₂ : ℝ} {D U : Set (𝔼 × ℝ)}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b : 𝔼 × ℝ → 𝔼} {c v : 𝔼 × ℝ → ℝ}
    (hco : CoeffBdOn D lam Λ a b c) (hvc : ContinuousOn v D) (hv0 : ∀ X ∈ D, 0 ≤ v X)
    (hsub : ∀ Q' : Set (𝔼 × ℝ), IsOpen Q' → IsCompact (closure Q') → closure Q' ⊆ D →
      LamLou.IsParabolicStrongSubsolution ((n : ℝ) + 1) Q' a b c (fun _ => 0) (fun X => -v X))
    (hUo : IsOpen U) (hUc : IsCompact (closure U)) (hUD : closure U ⊆ D)
    (hUT : U ⊆ univ ×ˢ Icc t₁ t₂) :
    KSSuper lam Λ U (fun X => Real.exp (Λ * X.2) * v X) := by
  have hUD' : U ⊆ D := subset_closure.trans hUD
  obtain ⟨wt, wx, wxx, hW, hineq⟩ :=
    Ch01KS.IsParabolicStrongSubsolution.exp_mul hUT (-Λ) (hsub U hUo hUc hUD)
  have hWu := isW21pSobolev_const_mul (-1) hW
  have hueq : (fun X => ((-1 * (Real.exp (-(-Λ) * X.2) * -v X) : ℝ) : ℂ)) =
      fun X => ((Real.exp (Λ * X.2) * v X : ℝ) : ℂ) := by
    funext X; simp only [neg_neg]; push_cast; ring
  rw [hueq] at hWu
  have hco' := hco.mono hUD'
  refine ⟨hUo, ((by fun_prop : Continuous fun X : 𝔼 × ℝ => Real.exp (Λ * X.2)).continuousOn).mul
    (hvc.mono hUD'), fun X hX => mul_nonneg (Real.exp_pos _).le (hv0 X (hUD' hX)), a, b, _, _, _,
    hco'.hell, fun X hX => ⟨(hco'.hbd X hX).1, (hco'.hbd X hX).2.1⟩, hco'.ham, hco'.hbm, hWu, ?_⟩
  filter_upwards [hineq, ae_restrict_mem hUo.measurableSet] with X hX hXU
  have hcX := (hco'.hbd X hXU).2.2
  have hcΛ : 0 ≤ c X - -Λ := by rw [abs_le] at hcX; linarith
  have huX : 0 ≤ Real.exp (Λ * X.2) * v X := mul_nonneg (Real.exp_pos _).le (hv0 X (hUD' hXU))
  have h1 : wt X - ∑ i, ∑ j, a X i j * wxx i j X - ∑ i, b X i * wx i X ≤
      (c X - -Λ) * (Real.exp (-(-Λ) * X.2) * -v X) := by
    simp only [mul_zero] at hX; linarith
  have h2 : (c X - -Λ) * (Real.exp (-(-Λ) * X.2) * -v X) =
      -((c X - -Λ) * (Real.exp (Λ * X.2) * v X)) := by
    simp only [neg_neg]; ring
  have h3 : -1 * wt X - ∑ i, ∑ l, a X i l * (-1 * wxx i l X) - ∑ i, b X i * (-1 * wx i X) =
      -(wt X - ∑ i, ∑ j, a X i j * wxx i j X - ∑ i, b X i * wx i X) := by
    simp only [neg_mul, one_mul, mul_neg, Finset.sum_neg_distrib]; ring
  rw [h3]
  have := mul_nonneg hcΛ huX
  linarith

/-- **The weak Harnack bound on one cell.** -/
theorem cell_est (hn : 0 < n) {lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    ∃ h₀ C q₀ : ℝ, 1 ≤ h₀ ∧ 0 < C ∧ 0 < q₀ ∧
      ∀ (D : Set (𝔼 × ℝ)) (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b : 𝔼 × ℝ → 𝔼)
        (c v : 𝔼 × ℝ → ℝ) (x₀ : 𝔼) (τ ρ : ℝ) (y_top : 𝔼) (t_top : ℝ) (B : Set (𝔼 × ℝ)),
      CoeffBdOn D lam Λ a b c → ContinuousOn v D → (∀ X ∈ D, 0 ≤ v X) →
      (∀ Q' : Set (𝔼 × ℝ), IsOpen Q' → IsCompact (closure Q') → closure Q' ⊆ D →
        LamLou.IsParabolicStrongSubsolution ((n : ℝ) + 1) Q' a b c (fun _ => 0)
          (fun X => -v X)) →
      0 < ρ → ρ ≤ 1 →
      closedBall x₀ (ρ * (9 * √(n : ℝ) + 1)) ×ˢ Icc (τ - ρ ^ 2) (τ + ρ ^ 2 * (13 * h₀)) ⊆ D →
      dist y_top (eCenter (0 : ℤ) (0 : Fin n → ℤ)) ≤ 2 * √(n : ℝ) → 5 * h₀ ≤ t_top →
      t_top ≤ 12 * h₀ → MeasurableSet B →
      (fun z => pscale x₀ τ ρ (toE z)) ⁻¹' B ⊆
        dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀ →
      ∫⁻ X in B, ENNReal.ofReal (v X ^ q₀) ≤
        ENNReal.ofReal (C * ρ ^ (n + 2) * v (pscale x₀ τ ρ (y_top, t_top)) ^ q₀) := by
  obtain ⟨h₀, C₂, j, hh₀1, hC₂, hweak⟩ := ks_weak hn hlam hΛ
  set q₀ : ℝ := ((n : ℝ) + 1) / (j + 1) with hq₀
  have hq0 : 0 < q₀ := by positivity
  refine ⟨h₀, C₂ * Real.exp (q₀ * Λ * (12 * h₀)), q₀, hh₀1, by positivity, hq0, ?_⟩
  intro D a b c v x₀ τ ρ y_top t_top B hco hvc hv0 hsub hρ hρ1 hcyl hyc ht5 ht12 hB hBD
  set T₁ : ℝ := τ + ρ ^ 2 * (13 * h₀) with hT₁
  have hρ2 : 0 < ρ ^ 2 := by positivity
  set U : Set (𝔼 × ℝ) := ball x₀ (ρ * (9 * √(n : ℝ) + 1)) ×ˢ Ioo (τ - ρ ^ 2) T₁ with hU
  have hUo : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hτT : τ - ρ ^ 2 < T₁ := by
    have : 0 ≤ ρ ^ 2 * (13 * h₀) := by positivity
    linarith
  have hUcl : closure U = closedBall x₀ (ρ * (9 * √(n : ℝ) + 1)) ×ˢ Icc (τ - ρ ^ 2) T₁ := by
    rw [hU, closure_prod_eq, closure_ball _ (by positivity), closure_Ioo hτT.ne]
  have hUc : IsCompact (closure U) := by
    rw [hUcl]; exact (isCompact_closedBall _ _).prod isCompact_Icc
  have hUD : closure U ⊆ D := by rw [hUcl]; exact hcyl
  have hUT : U ⊆ univ ×ˢ Icc (τ - ρ ^ 2) T₁ := fun X hX => ⟨trivial, hX.2.1.le, hX.2.2.le⟩
  have hK := ksSuper_exp hco hvc hv0 hsub hUo hUc hUD hUT (lam := lam)
  have hT : τ + ρ ^ 2 * t_top < T₁ := by
    have : ρ ^ 2 * t_top < ρ ^ 2 * (13 * h₀) := mul_lt_mul_of_pos_left (by linarith) hρ2
    linarith
  set P := pscale x₀ τ ρ (y_top, t_top) with hP
  have hPt : P.2 = τ + ρ ^ 2 * t_top := rfl
  have hPU : P ∈ D := by
    refine hUD (subset_closure ⟨?_, ?_, hT⟩)
    · rw [hP, pscale, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hρ.le]
      refine mul_lt_mul_of_pos_left ?_ hρ
      have h1 : ‖y_top‖ ≤ dist y_top (eCenter (0 : ℤ) (0 : Fin n → ℤ)) +
          ‖eCenter (0 : ℤ) (0 : Fin n → ℤ)‖ := by
        rw [dist_eq_norm]; exact norm_le_norm_sub_add _ _
      have h2 : ‖eCenter (0 : ℤ) (0 : Fin n → ℤ)‖ ≤ √(n : ℝ) := by
        have hsq : ‖eCenter (0 : ℤ) (0 : Fin n → ℤ)‖ ^ 2 ≤ √(n : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg n)]
          calc ∑ i, ‖eCenter (0 : ℤ) (0 : Fin n → ℤ) i‖ ^ 2 = ∑ _i : Fin n, (1 / 2 : ℝ) ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [eCenter]
            _ ≤ n := by simp; nlinarith
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 hsq
      have h3 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
      linarith
    · have h0 : 0 ≤ t_top := by linarith
      have : 0 ≤ ρ ^ 2 * t_top := by positivity
      change τ - ρ ^ 2 < τ + ρ ^ 2 * t_top
      linarith
  -- the bound for each `κ > u(P)`
  set Eτ : ℝ := Real.exp (-(Λ * τ)) with hEτ
  have hclaim : ∀ κ : ℝ, Real.exp (Λ * P.2) * v P < κ →
      ∫⁻ X in B, ENNReal.ofReal (v X ^ q₀) ≤
        ENNReal.ofReal (Eτ ^ q₀ * (κ ^ q₀ * ρ ^ (n + 2) * C₂)) := by
    intro κ hκ
    have hκ0 : 0 < κ := lt_of_le_of_lt (mul_nonneg (Real.exp_pos _).le (hv0 P hPU)) hκ
    have hI := hweak x₀ τ ρ U _ y_top t_top T₁ κ B hK hρ hρ1 subset_rfl hT hyc ht5 ht12 hκ0
      hκ hB hBD
    calc ∫⁻ X in B, ENNReal.ofReal (v X ^ q₀)
        ≤ ∫⁻ X in B, ENNReal.ofReal (Eτ ^ q₀) *
            ENNReal.ofReal ((Real.exp (Λ * X.2) * v X) ^ q₀) := by
          refine setLIntegral_mono' hB fun X hX => ?_
          -- `X` lies in the cell
          set z := (pscaleHomeomorph x₀ τ hρ).symm X with hz
          have hzX : pscale x₀ τ ρ (toE z) = X := by
            have := (pscaleHomeomorph x₀ τ hρ).apply_symm_apply X
            rwa [pscaleHomeomorph_apply] at this
          have hzB : z ∈ (fun z => pscale x₀ τ ρ (toE z)) ⁻¹' B := by
            change pscale x₀ τ ρ (toE z) ∈ B; rw [hzX]; exact hX
          obtain ⟨hz1, hz2⟩ := hBD hzB
          have hXt : τ ≤ X.2 := by
            rw [← hzX]; simp only [pscale, toE]
            have : 0 ≤ ρ ^ 2 * z.2 := mul_nonneg hρ2.le hz2.1
            linarith
          have hXU : X ∈ U := by
            rw [← hzX]
            refine ⟨?_, ?_, ?_⟩
            · simp only [pscale, toE, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg hρ.le]
              refine mul_lt_mul_of_pos_left ?_ hρ
              have := norm_toLp_lt_of_mem_cube hn hz1
              have h3 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
              linarith
            · simp only [pscale, toE]
              have : 0 ≤ ρ ^ 2 * z.2 := mul_nonneg hρ2.le hz2.1
              linarith
            · simp only [pscale, toE]
              have : ρ ^ 2 * z.2 < ρ ^ 2 * (13 * h₀) :=
                mul_lt_mul_of_pos_left (by linarith [hz2.2]) hρ2
              linarith
          have hv0X := hv0 X (hUD (subset_closure hXU))
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          refine Real.rpow_le_rpow hv0X ?_ hq0.le
          have h1 : v X = Real.exp (-(Λ * X.2)) * (Real.exp (Λ * X.2) * v X) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          have h2 : Real.exp (-(Λ * X.2)) ≤ Eτ := by
            rw [hEτ, Real.exp_le_exp]
            have := mul_le_mul_of_nonneg_left hXt hΛ
            linarith
          calc v X = Real.exp (-(Λ * X.2)) * (Real.exp (Λ * X.2) * v X) := h1
            _ ≤ Eτ * (Real.exp (Λ * X.2) * v X) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ENNReal.ofReal (Eτ ^ q₀) *
            ∫⁻ X in B, ENNReal.ofReal ((Real.exp (Λ * X.2) * v X) ^ q₀) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Eτ ^ q₀) * ENNReal.ofReal (κ ^ q₀ * ρ ^ (n + 2) * C₂) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
  -- let `κ ↓ u(P)`
  set u₀ := Real.exp (Λ * P.2) * v P with hu₀
  have hu₀0 : 0 ≤ u₀ := mul_nonneg (Real.exp_pos _).le (hv0 P hPU)
  have hcont : Continuous fun κ : ℝ => ENNReal.ofReal (Eτ ^ q₀ * (κ ^ q₀ * ρ ^ (n + 2) * C₂)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul
      (((Real.continuous_rpow_const hq0.le).mul continuous_const).mul continuous_const))
  have hlim : ∫⁻ X in B, ENNReal.ofReal (v X ^ q₀) ≤
      ENNReal.ofReal (Eτ ^ q₀ * (u₀ ^ q₀ * ρ ^ (n + 2) * C₂)) :=
    ge_of_tendsto ((hcont.tendsto u₀).mono_left (nhdsWithin_le_nhds (s := Ioi u₀)))
      (eventually_nhdsWithin_of_forall fun κ hκ => hclaim κ hκ)
  refine hlim.trans (ENNReal.ofReal_le_ofReal ?_)
  -- `e^{−Λτ} u(P) = e^{Λ ρ² t_top} v(P) ≤ e^{12 Λ h₀} v(P)`
  have hvP := hv0 P hPU
  have hEu : Eτ * u₀ = Real.exp (Λ * (ρ ^ 2 * t_top)) * v P := by
    rw [hEτ, hu₀, hPt, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hEb : Real.exp (Λ * (ρ ^ 2 * t_top)) ≤ Real.exp (Λ * (12 * h₀)) := by
    rw [Real.exp_le_exp]
    have h1 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
    have h0 : 0 ≤ t_top := by linarith
    have : ρ ^ 2 * t_top ≤ 12 * h₀ := by nlinarith
    exact mul_le_mul_of_nonneg_left this hΛ
  have hpow : (Eτ * u₀) ^ q₀ ≤ Real.exp (q₀ * Λ * (12 * h₀)) * v P ^ q₀ := by
    rw [hEu, Real.mul_rpow (by positivity) hvP]
    gcongr
    rw [← Real.exp_mul]
    rw [Real.exp_le_exp]
    have := (Real.exp_le_exp.mp hEb)
    nlinarith
  calc Eτ ^ q₀ * (u₀ ^ q₀ * ρ ^ (n + 2) * C₂) = (Eτ * u₀) ^ q₀ * ρ ^ (n + 2) * C₂ := by
        rw [Real.mul_rpow (by positivity) hu₀0]; ring
    _ ≤ Real.exp (q₀ * Λ * (12 * h₀)) * v P ^ q₀ * ρ ^ (n + 2) * C₂ := by gcongr
    _ = C₂ * Real.exp (q₀ * Λ * (12 * h₀)) * ρ ^ (n + 2) * v P ^ q₀ := by ring

/-- `x^q ≤ M^q + M^{q − q₀} x^{q₀}` for `x ≥ 0`, `M > 0`, `0 < q ≤ q₀`. -/
theorem rpow_le_add_rpow {x M q q₀ : ℝ} (hx : 0 ≤ x) (hM : 0 < M) (hq : 0 < q) (hqq : q ≤ q₀) :
    x ^ q ≤ M ^ q + M ^ (q - q₀) * x ^ q₀ := by
  rcases le_or_gt x M with h | h
  · have h1 : x ^ q ≤ M ^ q := Real.rpow_le_rpow hx h hq.le
    have h2 : 0 ≤ M ^ (q - q₀) * x ^ q₀ := by positivity
    linarith
  · have hxM : 1 ≤ x / M := by rw [le_div_iff₀ hM]; linarith
    have h1 : (x / M) ^ q ≤ (x / M) ^ q₀ := Real.rpow_le_rpow_of_exponent_le hxM hqq
    have hx0 : 0 < x := hM.trans h
    have e1 : x ^ q = M ^ q * (x / M) ^ q := by
      rw [Real.div_rpow hx hM.le]; field_simp
    have e2 : M ^ q * (x / M) ^ q₀ = M ^ (q - q₀) * x ^ q₀ := by
      rw [Real.div_rpow hx hM.le, Real.rpow_sub hM]; field_simp
    have h2 : 0 ≤ M ^ q := by positivity
    calc x ^ q = M ^ q * (x / M) ^ q := e1
      _ ≤ M ^ q * (x / M) ^ q₀ := mul_le_mul_of_nonneg_left h1 h2
      _ = M ^ (q - q₀) * x ^ q₀ := e2
      _ ≤ M ^ q + M ^ (q - q₀) * x ^ q₀ := by linarith [Real.rpow_nonneg hM.le q]

/-- **The cell bound with a smaller exponent**: for `0 < q ≤ q₀` and `M ≥ v(P)`, `M > 0`,
`∫_B v^q ≤ M^q (h₀ + C) ρ^{n+2}`. -/
theorem cell_est_q (hn : 0 < n) {lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    ∃ h₀ C q₀ : ℝ, 1 ≤ h₀ ∧ 0 < C ∧ 0 < q₀ ∧
      ∀ (D : Set (𝔼 × ℝ)) (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b : 𝔼 × ℝ → 𝔼)
        (c v : 𝔼 × ℝ → ℝ) (x₀ : 𝔼) (τ ρ : ℝ) (y_top : 𝔼) (t_top : ℝ) (B : Set (𝔼 × ℝ))
        (q M : ℝ),
      CoeffBdOn D lam Λ a b c → ContinuousOn v D → (∀ X ∈ D, 0 ≤ v X) →
      (∀ Q' : Set (𝔼 × ℝ), IsOpen Q' → IsCompact (closure Q') → closure Q' ⊆ D →
        LamLou.IsParabolicStrongSubsolution ((n : ℝ) + 1) Q' a b c (fun _ => 0)
          (fun X => -v X)) →
      0 < ρ → ρ ≤ 1 →
      closedBall x₀ (ρ * (9 * √(n : ℝ) + 1)) ×ˢ Icc (τ - ρ ^ 2) (τ + ρ ^ 2 * (13 * h₀)) ⊆ D →
      dist y_top (eCenter (0 : ℤ) (0 : Fin n → ℤ)) ≤ 2 * √(n : ℝ) → 5 * h₀ ≤ t_top →
      t_top ≤ 12 * h₀ → MeasurableSet B →
      (fun z => pscale x₀ τ ρ (toE z)) ⁻¹' B ⊆
        dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀ →
      0 < q → q ≤ q₀ → 0 < M → 0 ≤ v (pscale x₀ τ ρ (y_top, t_top)) →
      v (pscale x₀ τ ρ (y_top, t_top)) ≤ M → B ⊆ D →
      ∫⁻ X in B, ENNReal.ofReal (v X ^ q) ≤ ENNReal.ofReal (M ^ q * (h₀ + C) * ρ ^ (n + 2)) := by
  obtain ⟨h₀, C, q₀, hh₀, hC, hq₀, hcell⟩ := cell_est hn hlam hΛ
  refine ⟨h₀, C, q₀, hh₀, hC, hq₀, ?_⟩
  intro D a b c v x₀ τ ρ y_top t_top B q M hco hvc hv0 hsub hρ hρ1 hcyl hyc ht5 ht12 hB hBD hq
    hqq hM hvP0 hPM hBD'
  have hI := hcell D a b c v x₀ τ ρ y_top t_top B hco hvc hv0 hsub hρ hρ1 hcyl hyc ht5 ht12 hB
    hBD
  set vP := v (pscale x₀ τ ρ (y_top, t_top)) with hvP
  -- `|B| ≤ h₀ ρ^{n+2}`
  have hvol : volume B ≤ ENNReal.ofReal (h₀ * ρ ^ (n + 2)) := by
    have h := lintegral_pscale x₀ τ hρ (fun _ => 1) hB
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      at h
    rw [h]
    calc ENNReal.ofReal (ρ ^ (n + 2)) * volume ((fun z => pscale x₀ τ ρ (toE z)) ⁻¹' B)
        ≤ ENNReal.ofReal (ρ ^ (n + 2)) *
            volume (dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico (0 : ℝ) h₀) := by
          gcongr
      _ = ENNReal.ofReal (h₀ * ρ ^ (n + 2)) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero]
          have hcube : (volume : Measure (Fin n → ℝ)) (dyadicCube (0 : ℤ) (0 : Fin n → ℤ)) = 1 := by
            rw [dyadicCube_eq_pi, volume_pi_pi]; simp
          rw [hcube, one_mul, ← ENNReal.ofReal_mul (by positivity)]
          ring_nf
  calc ∫⁻ X in B, ENNReal.ofReal (v X ^ q)
      ≤ ∫⁻ X in B, (ENNReal.ofReal (M ^ q) +
          ENNReal.ofReal (M ^ (q - q₀)) * ENNReal.ofReal (v X ^ q₀)) := by
        refine setLIntegral_mono' hB fun X hX => ?_
        have hX0 := hv0 X (hBD' hX)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hX0 _))]
        exact ENNReal.ofReal_le_ofReal (rpow_le_add_rpow hX0 hM hq hqq)
    _ = ENNReal.ofReal (M ^ q) * volume B +
          ENNReal.ofReal (M ^ (q - q₀)) * ∫⁻ X in B, ENNReal.ofReal (v X ^ q₀) := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply
          MeasurableSet.univ, univ_inter, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (M ^ q) * ENNReal.ofReal (h₀ * ρ ^ (n + 2)) +
          ENNReal.ofReal (M ^ (q - q₀)) * ENNReal.ofReal (C * ρ ^ (n + 2) * vP ^ q₀) := by
        gcongr
    _ ≤ ENNReal.ofReal (M ^ q) * ENNReal.ofReal (h₀ * ρ ^ (n + 2)) +
          ENNReal.ofReal (M ^ (q - q₀)) * ENNReal.ofReal (C * ρ ^ (n + 2) * M ^ q₀) := by
        gcongr
    _ = ENNReal.ofReal (M ^ q * (h₀ + C) * ρ ^ (n + 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have e : M ^ (q - q₀) * M ^ q₀ = M ^ q := by
          rw [← Real.rpow_add hM]; ring_nf
        calc M ^ q * (h₀ * ρ ^ (n + 2)) + M ^ (q - q₀) * (C * ρ ^ (n + 2) * M ^ q₀)
            = M ^ q * (h₀ * ρ ^ (n + 2)) + (M ^ (q - q₀) * M ^ q₀) * C * ρ ^ (n + 2) := by ring
          _ = M ^ q * (h₀ + C) * ρ ^ (n + 2) := by rw [e]; ring

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
