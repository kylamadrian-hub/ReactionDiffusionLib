/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.CLLW.SlowShiftAlgebra
public import ReactionDiffusionLib.Competition.Internal.CLLW.SlowShiftCutoff
public import ReactionDiffusionLib.Competition.Internal.CLLW.SlowShiftKink
public import ReactionDiffusionLib.Competition.Internal.CLLW.UpperFunctionExistence
import ReactionDiffusionLib.Competition.Internal.CLLW.StrictMono
import ReactionDiffusionLib.Competition.Internal.CLLW.TailDichotomy
import ReactionDiffusionLib.Competition.Internal.Wave.WholeLineLimit
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The upper function of the slow-tail proposition

Note "`c_LLW < 2`", proof of Proposition 3.9, Steps 2 and 3. Given a monotone wave `(U, V)` of
speed `c` and constants satisfying the conditions of Step 1 and of the choice of `ε₀` in Step 2
(bundled in `SlowShiftData`), the pair
`B̃₁ = min{u⋆, U ∘ y₂ + ρχ}` on `(−∞, ξ_c]`, `B̃₁ = T = U(y₂(ξ_c))e^{−λ(ξ − ξ_c)}` on
`[ξ_c, ∞)`, and `B̃₂ = min{1 − v⋆, W ∘ y₂ + ρq₂χ}` (`W = 1 − V`) is an upper function for the
speed `c − ε` in the sense of `IsLVKinkUpperFunction`.

## Main definitions

* `ReactionDiffusionLib.Competition.Internal.SlowShiftData`
* `ReactionDiffusionLib.Competition.Internal.SlowShiftData.Ub`,
  `ReactionDiffusionLib.Competition.Internal.SlowShiftData.Wb`

## Main statements

* `ReactionDiffusionLib.Competition.Internal.SlowShiftData.isLVKinkUpperFunction`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal

open Set Filter Topology Real Wave

/-- The data of Steps 1 and 2 of the proof of Proposition 3.9: a monotone wave `(U, V)` of speed
`c`, and constants `ε, ρ, R₀, ξ_c, K₁, τ, q₂, λ, λ', σ̄, p₀, γ, M', C_Q, C_F, C_χ, m₀, m₁, L, S`
(with `S = C_σε`) satisfying the conditions used in Step 3. -/
structure SlowShiftData (d r a b c : ℝ) (U V : ℝ → ℝ) where
  /-- The speed decrement. -/
  ε : ℝ
  /-- The size `ρ = K₂ε` of the correction near `−∞`. -/
  ρ : ℝ
  /-- The left cut-off point. -/
  R₀ : ℝ
  /-- The junction point with the exponential tail. -/
  ξc : ℝ
  /-- The growth rate of the stretching rate. -/
  K₁ : ℝ
  /-- The final compression rate `τ = 2ε/c`. -/
  τ : ℝ
  /-- The second component of the stability vector `q = (1, q₂)`. -/
  q₂ : ℝ
  /-- The decay rate of the tail. -/
  lam : ℝ
  /-- A bound for `|U'|/U` beyond `ξ_c`. -/
  lam' : ℝ
  /-- The bound `σ̄` for the stretching rate. -/
  σbar : ℝ
  /-- `p₀ = −P_c(λ)`. -/
  p₀ : ℝ
  /-- The stability margin. -/
  γ : ℝ
  /-- A bound for `|U'|, |V'|`. -/
  M' : ℝ
  /-- A bound for the quadratic remainders. -/
  CQ : ℝ
  /-- A bound for the reactions along the wave. -/
  CF : ℝ
  /-- A bound for the derivatives of the cut-off. -/
  Cχ : ℝ
  /-- A lower bound for `|U'|, |V'|` on the compact interval. -/
  m₀ : ℝ
  /-- The margin in the middle part of Step 3 (f). -/
  m₁ : ℝ
  /-- The right end of the compact interval `I`. -/
  L : ℝ
  /-- The bound `C_σε` for the stretching rate. -/
  S : ℝ
  hd : 0 < d
  hr : 0 < r
  ha₀ : 0 < a
  ha₁ : a < 1
  hb₀ : 0 < b
  hw : IsLVTravelingWave d r a b c U V
  hUa : Antitone U
  hVm : Monotone V
  hUb : ∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ lvUStar a b
  hVb : ∀ ξ, lvVStar a b ≤ V ξ ∧ V ξ ≤ 1
  hε : 0 < ε
  hεc : ε < c
  hρ₀ : 0 < ρ
  hρ₁ : ρ ≤ 1
  hξc : -R₀ + 1 ≤ ξc
  hq₂ : 0 < q₂
  hgrad : ∀ y ≤ -R₀ + 1, lvCoopGradF₁ a (U y) (1 - V y) 1 q₂ ≤ -γ ∧
    (b ≠ 1 → lvCoopGradF₂ r b (U y) (1 - V y) 1 q₂ ≤ -γ)
  hγ : 0 < γ
  hbone : b = 1 → q₂ = 1 ∧ ∀ y ≤ -R₀ + 1, 0 ≤ U y - (1 - V y) ∧
    ε * deriv V y ≤ r * ρ * (U y - (1 - V y))
  hM' : ∀ y, |deriv U y| ≤ M' ∧ |deriv V y| ≤ M'
  hCQ : a * q₂ - 1 ≤ CQ ∧ r * q₂ * (q₂ - b) ≤ CQ
  hCQ₀ : 0 ≤ CQ
  hA : ε * M' - ρ * γ + ρ ^ 2 * CQ ≤ 0
  hCF : ∀ y, |lvF₁ a (U y) (1 - V y)| ≤ CF ∧ |lvF₂ r b (U y) (1 - V y)| ≤ CF
  hCχ : ∀ x, |deriv smoothTransition x| ≤ Cχ ∧ |deriv (deriv smoothTransition) x| ≤ Cχ
  hm₀ : 0 < m₀
  hm₀I : ∀ y ∈ Icc (-R₀ - 1) L, m₀ ≤ -deriv U y ∧ m₀ ≤ deriv V y
  hL : ξc + 2 + (ξc + R₀ + 3) ≤ L
  hK₀ : 0 ≤ K₁
  hK₁ : 2 + 2 * c + (3 * CF + (1 + d + c) * Cχ * max 1 q₂ + CQ) / m₀ ≤ min 1 d * K₁
  hpk : slowShiftPeak R₀ ξc K₁ (ε + ρ) ≤ S
  hτS : τ ≤ S
  hSσ : S ≤ σbar
  hσbar : σbar ≤ 1
  hτ₀ : 0 ≤ τ
  hτ : τ ≤ 1 / 2
  hcτ : c * τ = 2 * ε
  hlam' : 0 < lam'
  hγ₀ : 0 < lam - lam' * (1 + σbar)
  hτexp : exp (-(lam - lam' * (1 + σbar)) * 2) ≤ (1 - τ) ^ 2
  htail : ∀ y ≥ ξc, -deriv U y ≤ lam' * U y ∧ a * (1 - V y) ≤ p₀ / 2
  hp₀ : lvCharPoly a c lam = -p₀
  hεlam : ε * lam ≤ p₀ / 2
  hm₁ : m₁ ≤ r * b * V ξc * (1 - exp (-(lam - lam' * (1 + σbar)))) * U L
  hmid : M' * (2 * ε + 2 * c * S + d * (S + τ)) + 3 * S * CF ≤ m₁

namespace SlowShiftData

variable {d r a b c : ℝ} {U V : ℝ → ℝ} (D : SlowShiftData d r a b c U V)

/-- The stretching rate `σ₂`. -/
noncomputable def σ : ℝ → ℝ := slowShiftRate D.R₀ D.ξc D.K₁ (D.ε + D.ρ) D.τ

/-- The right derivative of `σ₂`. -/
noncomputable def σR : ℝ → ℝ := slowShiftRateDeriv D.R₀ D.ξc D.K₁ (D.ε + D.ρ) D.τ

/-- The reparametrisation `y₂`. -/
noncomputable def y : ℝ → ℝ := slowShiftReparam D.R₀ D.ξc D.K₁ (D.ε + D.ρ) D.τ

/-- The cut-off `χ`. -/
noncomputable def χ : ℝ → ℝ := slowShiftCutoff D.R₀

/-- The exponential tail `T(ξ) = U(y₂(ξ_c))e^{−λ(ξ − ξ_c)}`. -/
noncomputable def T (ξ : ℝ) : ℝ := U (D.y D.ξc) * exp (-D.lam * (ξ - D.ξc))

/-- The first component of the upper function. -/
noncomputable def Ub (ξ : ℝ) : ℝ :=
  if ξ ≤ D.ξc then min (lvUStar a b) (U (D.y ξ) + D.ρ * D.χ ξ) else D.T ξ

/-- The second component of the upper function. -/
noncomputable def Wb (ξ : ℝ) : ℝ :=
  min (1 - lvVStar a b) (1 - V (D.y ξ) + D.ρ * D.q₂ * D.χ ξ)

/-! ### Basic facts -/

include D

private theorem hR : -D.R₀ - 1 < D.ξc + 1 := by linarith [D.hξc]

private theorem he : 0 ≤ D.ε + D.ρ := by linarith [D.hε, D.hρ₀]

private theorem hasDerivAt_U (z : ℝ) : HasDerivAt U (deriv U z) z :=
  ((D.hw.1.differentiable (by norm_num)) z).hasDerivAt

private theorem hasDerivAt_dU (z : ℝ) : HasDerivAt (deriv U) (deriv (deriv U) z) z :=
  ((((show ContDiff ℝ (1 + 1) U from D.hw.1).deriv').differentiable one_ne_zero) z).hasDerivAt

private theorem hasDerivAt_V (z : ℝ) : HasDerivAt V (deriv V z) z :=
  ((D.hw.2.1.differentiable (by norm_num)) z).hasDerivAt

private theorem hasDerivAt_dV (z : ℝ) : HasDerivAt (deriv V) (deriv (deriv V) z) z :=
  ((((show ContDiff ℝ (1 + 1) V from D.hw.2.1).deriv').differentiable one_ne_zero) z).hasDerivAt

private theorem strict (z : ℝ) : deriv U z < 0 ∧ 0 < deriv V z :=
  lvWave_deriv_strict_of_monotone D.hd D.hr D.ha₀ D.ha₁ D.hb₀ D.hw D.hUa D.hVm D.hUb D.hVb z

private theorem U_pos (z : ℝ) : 0 < U z := lvWave_U_pos D.ha₀ D.ha₁ D.hw D.hUb z

private theorem strictAnti_U : StrictAnti U :=
  strictAnti_of_deriv_neg fun z ↦ (D.strict z).1

private theorem strictMono_V : StrictMono V :=
  strictMono_of_deriv_pos fun z ↦ (D.strict z).2

private theorem V_lt_one (z : ℝ) : V z < 1 :=
  (D.strictMono_V (lt_add_one z)).trans_le (D.hVb (z + 1)).2

private theorem U_lt (z : ℝ) : U z < lvUStar a b :=
  (D.strictAnti_U (sub_one_lt z)).trans_le (D.hUb (z - 1)).2

private theorem σ_bounds (ξ : ℝ) :
    -D.τ ≤ D.σ ξ ∧ D.σ ξ ≤ D.S ∧ (ξ ≤ D.ξc + 1 → 0 ≤ D.σ ξ) := by
  obtain ⟨h1, h2, h3⟩ := slowShiftRate_bounds (K₁ := D.K₁) D.hR D.he D.hK₀ D.hτ₀ ξ
  exact ⟨h1, h2.trans D.hpk, h3⟩

private theorem peak_nonneg : 0 ≤ slowShiftPeak D.R₀ D.ξc D.K₁ (D.ε + D.ρ) :=
  ((D.σ_bounds D.ξc).2.2 (by linarith)).trans
    (slowShiftRate_bounds (K₁ := D.K₁) D.hR D.he D.hK₀ D.hτ₀ D.ξc).2.1

private theorem hasDerivAt_y (z : ℝ) : HasDerivAt D.y (1 + D.σ z) z :=
  hasDerivAt_slowShiftReparam D.hR z

private theorem hasDerivWithinAt_σ (x : ℝ) : HasDerivWithinAt D.σ (D.σR x) (Ici x) x :=
  hasDerivWithinAt_slowShiftRate D.hR x

private theorem strictMono_y : StrictMono D.y :=
  strictMono_slowShiftReparam D.hR D.he D.hK₀ D.hτ₀ D.hτ

private theorem y_of_le {ξ : ℝ} (h : ξ ≤ -D.R₀ - 1) : D.y ξ = ξ := slowShiftReparam_of_le h

private theorem ξc_le_y {ξ : ℝ} (h : D.ξc ≤ ξ) : D.ξc ≤ D.y ξ :=
  (le_slowShiftReparam D.hR D.he D.hK₀ D.hτ₀ (by linarith : D.ξc ≤ D.ξc + 1)).trans
    (D.strictMono_y.monotone h)

private theorem y_le {ξ : ℝ} (h₁ : -D.R₀ - 1 ≤ ξ) :
    D.y ξ ≤ ξ + (ξ + D.R₀ + 1) := by
  have h := slowShiftReparam_le D.hR D.he D.hK₀ D.hτ₀ (K₁ := D.K₁) h₁
  have hp : slowShiftPeak D.R₀ D.ξc D.K₁ (D.ε + D.ρ) ≤ 1 := D.hpk.trans (D.hSσ.trans D.hσbar)
  have : (ξ + D.R₀ + 1) * slowShiftPeak D.R₀ D.ξc D.K₁ (D.ε + D.ρ) ≤ ξ + D.R₀ + 1 :=
    mul_le_of_le_one_right (by linarith) hp
  exact h.trans (by linarith)

private theorem y_mem {ξ : ℝ} (h₁ : -D.R₀ - 1 ≤ ξ) (h₂ : ξ ≤ D.ξc + 2) :
    D.y ξ ∈ Icc (-D.R₀ - 1) D.L := by
  refine ⟨?_, (D.y_le h₁).trans (by linarith [D.hL])⟩
  have := D.strictMono_y.monotone h₁
  rwa [D.y_of_le le_rfl] at this

private theorem y_le_of_χ {ξ : ℝ} (h : ξ < -D.R₀) : D.y ξ ≤ -D.R₀ + 1 := by
  rcases le_or_gt ξ (-D.R₀ - 1) with h' | h'
  · rw [D.y_of_le h']; linarith
  · exact (D.y_le h'.le).trans (by linarith)

private theorem χ_bounds (ξ : ℝ) : 0 ≤ D.χ ξ ∧ D.χ ξ ≤ 1 :=
  ⟨slowShiftCutoff_nonneg _ _, slowShiftCutoff_le_one _ _⟩

private theorem lt_of_χ_ne {ξ : ℝ} (h : D.χ ξ ≠ 0) : ξ < -D.R₀ := by
  by_contra h'
  exact h (slowShiftCutoff_eq_zero (not_lt.1 h'))

private theorem Cχ_bound (ξ : ℝ) :
    |slowShiftCutoffDeriv D.R₀ ξ| ≤ D.Cχ ∧ |slowShiftCutoffDeriv2 D.R₀ ξ| ≤ D.Cχ := by
  obtain ⟨h1, h2⟩ := D.hCχ (-D.R₀ - ξ)
  exact ⟨by simpa [slowShiftCutoffDeriv] using h1, h2⟩

/-- The term `k(d_iχ'' + c'χ')` is at most `ρ(1 + d + c)C_χ max{1, q₂}`. -/
private theorem cutoff_term_le {k di : ℝ} (hk₀ : 0 ≤ k) (hk : k ≤ D.ρ * max 1 D.q₂)
    (hdi₀ : 0 ≤ di) (hdi : di ≤ 1 + d) (ξ : ℝ) :
    k * (di * slowShiftCutoffDeriv2 D.R₀ ξ + (c - D.ε) * slowShiftCutoffDeriv D.R₀ ξ) ≤
      D.ρ * ((1 + d + c) * D.Cχ * max 1 D.q₂) := by
  obtain ⟨h1, h2⟩ := D.Cχ_bound ξ
  have hc' : 0 ≤ c - D.ε := by linarith [D.hεc]
  have hC : 0 ≤ D.Cχ := (abs_nonneg _).trans h1
  have hB : |di * slowShiftCutoffDeriv2 D.R₀ ξ + (c - D.ε) * slowShiftCutoffDeriv D.R₀ ξ| ≤
      (1 + d + c) * D.Cχ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hdi₀, abs_of_nonneg hc']
    have e1 : di * |slowShiftCutoffDeriv2 D.R₀ ξ| ≤ (1 + d) * D.Cχ :=
      mul_le_mul hdi h2 (abs_nonneg _) (by linarith [D.hd])
    have e2 : (c - D.ε) * |slowShiftCutoffDeriv D.R₀ ξ| ≤ c * D.Cχ :=
      mul_le_mul (by linarith [D.hε]) h1 (abs_nonneg _) (by linarith [D.hεc, D.hε])
    linarith
  have hm : 0 ≤ max 1 D.q₂ := le_max_of_le_left zero_le_one
  calc k * (di * slowShiftCutoffDeriv2 D.R₀ ξ + (c - D.ε) * slowShiftCutoffDeriv D.R₀ ξ)
      ≤ k * ((1 + d + c) * D.Cχ) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hB) hk₀
    _ ≤ (D.ρ * max 1 D.q₂) * ((1 + d + c) * D.Cχ) :=
        mul_le_mul_of_nonneg_right hk (by nlinarith [D.hd, D.hεc, D.hε])
    _ = D.ρ * ((1 + d + c) * D.Cχ * max 1 D.q₂) := by ring

/-! ### The tail and the components -/

private theorem lam_pos : 0 < D.lam := by
  have : 0 ≤ D.σbar := D.hτ₀.trans (D.hτS.trans D.hSσ)
  nlinarith [D.hγ₀, D.hlam']

private theorem χ_of_ge {ξ : ℝ} (h : -D.R₀ ≤ ξ) : D.χ ξ = 0 := slowShiftCutoff_eq_zero h

private theorem χ_of_ξc {ξ : ℝ} (h : D.ξc ≤ ξ) : D.χ ξ = 0 :=
  D.χ_of_ge (by linarith [D.hξc])

private theorem χ'_of_ξc {ξ : ℝ} (h : D.ξc ≤ ξ) :
    slowShiftCutoffDeriv D.R₀ ξ = 0 ∧ slowShiftCutoffDeriv2 D.R₀ ξ = 0 :=
  slowShiftCutoffDeriv_eq_zero (Or.inr (by linarith [D.hξc]))

private theorem T_le {ξ : ℝ} (hξ : D.ξc ≤ ξ) :
    D.T ξ ≤ exp (-(D.lam - D.lam' * (1 + D.σbar)) * (ξ - D.ξc)) * U (D.y ξ) :=
  slowShift_tail_le (U' := deriv U) (σ₂ := D.σ) D.hlam'.le (fun ξ _ ↦ D.hasDerivAt_y ξ)
    (fun ξ _ ↦ ⟨by linarith [(D.σ_bounds ξ).1, D.hτ],
      by linarith [(D.σ_bounds ξ).2.1, D.hSσ]⟩)
    (fun ξ _ ↦ D.hasDerivAt_U _) (fun ξ _ ↦ D.U_pos _)
    (fun ξ h ↦ (D.htail _ (D.ξc_le_y h)).1) hξ

private theorem T_pos (ξ : ℝ) : 0 < D.T ξ := mul_pos (D.U_pos _) (exp_pos _)

private theorem T_ξc : D.T D.ξc = U (D.y D.ξc) := by simp [T]

private theorem T_anti : Antitone D.T := fun x x' h ↦ by
  unfold T
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [D.lam_pos]))
    (D.U_pos _).le

private theorem hasDerivAt_T (x : ℝ) : HasDerivAt D.T (-D.lam * D.T x) x :=
  hasDerivAt_slowShiftTail _ _ _ x

private theorem T_le_U {ξ : ℝ} (h : D.ξc ≤ ξ) : D.T ξ ≤ U (D.y ξ) := by
  have h1 := D.T_le h
  have h2 : exp (-(D.lam - D.lam' * (1 + D.σbar)) * (ξ - D.ξc)) ≤ 1 :=
    exp_le_one_iff.2 (by nlinarith [D.hγ₀])
  nlinarith [D.U_pos (D.y ξ)]

private theorem Ub_of_le {ξ : ℝ} (h : ξ ≤ D.ξc) :
    D.Ub ξ = min (lvUStar a b) (U (D.y ξ) + D.ρ * D.χ ξ) := by simp [Ub, h]

private theorem Ub_of_ge {ξ : ℝ} (h : D.ξc ≤ ξ) : D.Ub ξ = D.T ξ := by
  rcases eq_or_lt_of_le h with h' | h'
  · subst h'
    rw [D.Ub_of_le le_rfl, D.χ_of_ξc le_rfl, mul_zero, add_zero, D.T_ξc]
    exact min_eq_right (D.U_lt _).le
  · simp [Ub, not_le.2 h']

private theorem Ub_le_us (ξ : ℝ) : D.Ub ξ ≤ lvUStar a b := by
  rcases le_or_gt ξ D.ξc with h | h
  · rw [D.Ub_of_le h]; exact min_le_left _ _
  · rw [D.Ub_of_ge h.le]
    exact (D.T_anti h.le).trans (D.T_ξc ▸ (D.U_lt _).le)

private theorem Ub_le_g₁ {ξ : ℝ} (h : ξ ≤ D.ξc) : D.Ub ξ ≤ U (D.y ξ) + D.ρ * D.χ ξ := by
  rw [D.Ub_of_le h]; exact min_le_right _ _

private theorem g₁_pos (ξ : ℝ) : 0 < U (D.y ξ) + D.ρ * D.χ ξ :=
  add_pos_of_pos_of_nonneg (D.U_pos _) (mul_nonneg D.hρ₀.le (D.χ_bounds ξ).1)

private theorem us_pos : 0 < lvUStar a b := (lvStar_bounds D.ha₀ D.ha₁ D.hb₀).1

private theorem Ub_pos (ξ : ℝ) : 0 < D.Ub ξ := by
  rcases le_or_gt ξ D.ξc with h | h
  · rw [D.Ub_of_le h]; exact lt_min D.us_pos (D.g₁_pos ξ)
  · rw [D.Ub_of_ge h.le]; exact D.T_pos ξ

private theorem ws_pos : 0 < 1 - lvVStar a b := by
  linarith [(lvStar_bounds D.ha₀ D.ha₁ D.hb₀).2.2.2.1]

private theorem Wb_le_g₂ (ξ : ℝ) : D.Wb ξ ≤ 1 - V (D.y ξ) + D.ρ * D.q₂ * D.χ ξ :=
  min_le_right _ _

private theorem Wb_pos (ξ : ℝ) : 0 < D.Wb ξ := by
  refine lt_min D.ws_pos ?_
  have := D.V_lt_one (D.y ξ)
  have : 0 ≤ D.ρ * D.q₂ * D.χ ξ :=
    mul_nonneg (mul_nonneg D.hρ₀.le D.hq₂.le) (D.χ_bounds ξ).1
  linarith

private theorem continuous_y : Continuous D.y :=
  continuous_iff_continuousAt.2 fun x ↦ (D.hasDerivAt_y x).continuousAt

private theorem continuous_g₁ : Continuous fun ξ ↦ U (D.y ξ) + D.ρ * D.χ ξ :=
  (D.hw.1.continuous.comp D.continuous_y).add
    (continuous_const.mul (continuous_slowShiftCutoff _))

private theorem continuous_Ub : Continuous D.Ub := by
  have hT : Continuous D.T := continuous_iff_continuousAt.2 fun x ↦ (D.hasDerivAt_T x).continuousAt
  refine Continuous.if_le (f := fun ξ ↦ ξ) (g := fun _ ↦ D.ξc)
    (continuous_const.min D.continuous_g₁) hT continuous_id continuous_const ?_
  intro x hx
  have h := D.Ub_of_ge hx.ge
  rwa [D.Ub_of_le hx.le] at h

private theorem continuous_Wb : Continuous D.Wb :=
  continuous_const.min (((continuous_const.sub (D.hw.2.1.continuous.comp D.continuous_y))).add
    (continuous_const.mul (continuous_slowShiftCutoff _)))

private theorem antitone_g₁ : Antitone fun ξ ↦ U (D.y ξ) + D.ρ * D.χ ξ := fun _ _ h ↦
  add_le_add (D.hUa (D.strictMono_y.monotone h))
    (mul_le_mul_of_nonneg_left (slowShiftCutoff_antitone _ h) D.hρ₀.le)

private theorem antitone_Ub : Antitone D.Ub := by
  intro x x' h
  rcases le_or_gt x' D.ξc with h' | h'
  · rw [D.Ub_of_le h', D.Ub_of_le (h.trans h')]
    exact min_le_min_left _ (D.antitone_g₁ h)
  rcases le_or_gt x D.ξc with h'' | h''
  · have e1 : D.Ub D.ξc ≤ D.Ub x := by
      rw [D.Ub_of_le h'', D.Ub_of_le le_rfl]
      exact min_le_min_left _ (D.antitone_g₁ h'')
    rw [D.Ub_of_ge h'.le]
    rw [D.Ub_of_ge le_rfl] at e1
    exact (D.T_anti h'.le).trans e1
  · rw [D.Ub_of_ge h'.le, D.Ub_of_ge h''.le]; exact D.T_anti h

private theorem antitone_Wb : Antitone D.Wb := fun _ _ h ↦
  min_le_min_left _ (add_le_add (by linarith [D.hVm (D.strictMono_y.monotone h)])
    (mul_le_mul_of_nonneg_left (slowShiftCutoff_antitone _ h)
      (mul_nonneg D.hρ₀.le D.hq₂.le)))

private theorem tendsto_Wb : Tendsto D.Wb atTop (𝓝 0) := by
  have hy : Tendsto D.y atTop atTop := tendsto_slowShiftReparam D.hR D.he D.hK₀ D.hτ₀ D.hτ
  have hW : Tendsto (fun ξ ↦ 1 - V (D.y ξ)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (D.hw.2.2.2.2.2.2.2.comp hy)
    rwa [sub_self] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW
    (Eventually.of_forall fun ξ ↦ (D.Wb_pos ξ).le) ?_
  filter_upwards [eventually_ge_atTop (-D.R₀)] with ξ hξ
  have := D.Wb_le_g₂ ξ
  rwa [D.χ_of_ge hξ, mul_zero, add_zero] at this

/-! ### Capped values -/

private theorem capped₁ {W : ℝ} (hW : W ≤ 1 - lvVStar a b) :
    lvUStar a b * (1 - a - lvUStar a b + a * W) ≤ 0 := by
  have h0 : 1 - a - lvUStar a b + a * (1 - lvVStar a b) = 0 := by
    by_cases hb : 1 ≤ b
    · simp [lvUStar, lvVStar, hb]
    · have := lvUStar_add_mul_lvVStar_of_lt_one D.ha₁ D.hb₀ (not_le.1 hb)
      linarith
  have : a * W ≤ a * (1 - lvVStar a b) := mul_le_mul_of_nonneg_left hW D.ha₀.le
  exact mul_nonpos_of_nonneg_of_nonpos D.us_pos.le (by linarith)

private theorem capped₂ {B : ℝ} (hB : B ≤ lvUStar a b) :
    r * (1 - (1 - lvVStar a b)) * (b * B - (1 - lvVStar a b)) ≤ 0 := by
  by_cases hb : 1 ≤ b
  · simp [lvVStar, hb]
  · have := lvVStar_add_mul_lvUStar_of_lt_one D.ha₁ D.hb₀ (not_le.1 hb)
    have hv := (lvUStar_pos_lvVStar_pos_of_lt_one D.ha₀ D.ha₁ (not_le.1 hb)).2
    have : b * B ≤ b * lvUStar a b := mul_le_mul_of_nonneg_left hB D.hb₀.le
    exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith [D.hr]) (by linarith)

/-! ### The quadratic remainders -/

private theorem id₁ (U₀ W₀ h : ℝ) :
    (U₀ + h) * (1 - a - (U₀ + h) + a * (W₀ + h * D.q₂)) =
      lvF₁ a U₀ W₀ + h * lvCoopGradF₁ a U₀ W₀ 1 D.q₂ + h ^ 2 * (a * D.q₂ - 1) := by
  unfold lvF₁ lvCoopGradF₁; ring

private theorem id₂ (U₀ W₀ h : ℝ) :
    r * (1 - (W₀ + h * D.q₂)) * (b * (U₀ + h) - (W₀ + h * D.q₂)) =
      lvF₂ r b U₀ W₀ + h * lvCoopGradF₂ r b U₀ W₀ 1 D.q₂ +
        h ^ 2 * (r * D.q₂ * (D.q₂ - b)) := by
  unfold lvF₂ lvCoopGradF₂; ring

/-- The remainder `ρχ∇F_i(w(y))·q + (ρχ)²Q_i` is at most `ρC_Q` on `(−∞, ξ_c]`. -/
private theorem rem_le {x G g : ℝ} (hx : x < -D.R₀ → g ≤ -D.γ) (hQ : G ≤ D.CQ) :
    D.ρ * D.χ x * g + (D.ρ * D.χ x) ^ 2 * G ≤ D.ρ * D.CQ := by
  obtain ⟨hχ0, hχ1⟩ := D.χ_bounds x
  have hh0 : 0 ≤ D.ρ * D.χ x := mul_nonneg D.hρ₀.le hχ0
  have hh1 : D.ρ * D.χ x ≤ D.ρ := mul_le_of_le_one_right D.hρ₀.le hχ1
  have t1 : D.ρ * D.χ x * g ≤ 0 := by
    by_cases h : D.χ x = 0
    · simp [h]
    · exact mul_nonpos_of_nonneg_of_nonpos hh0 ((hx (D.lt_of_χ_ne h)).trans
        (by linarith [D.hγ]))
  have t2 : (D.ρ * D.χ x) ^ 2 ≤ D.ρ := by nlinarith [D.hρ₁]
  have t3 : (D.ρ * D.χ x) ^ 2 * G ≤ (D.ρ * D.χ x) ^ 2 * D.CQ :=
    mul_le_mul_of_nonneg_left hQ (sq_nonneg _)
  have t4 : (D.ρ * D.χ x) ^ 2 * D.CQ ≤ D.ρ * D.CQ := mul_le_mul_of_nonneg_right t2 D.hCQ₀
  linarith

/-! ### The first component -/

private theorem N₁_lt {x : ℝ} (hx : x < D.ξc) :
    |deriv U (D.y x)| * ((1 + D.σ x) * (D.ε + c * D.σ x) - 1 * D.σR x) -
      D.σ x * (2 + D.σ x) * lvF₁ a (U (D.y x)) (1 - V (D.y x)) +
      D.ρ * (1 * slowShiftCutoffDeriv2 D.R₀ x + (c - D.ε) * slowShiftCutoffDeriv D.R₀ x) +
      ((U (D.y x) + D.ρ * D.χ x) * (1 - a - (U (D.y x) + D.ρ * D.χ x) + a * D.Wb x) -
        lvF₁ a (U (D.y x)) (1 - V (D.y x))) ≤ 0 := by
  set Y := D.y x with hY
  set h := D.ρ * D.χ x with hh
  set G := (U Y + h) * (1 - a - (U Y + h) + a * D.Wb x)
  set F := lvF₁ a (U Y) (1 - V Y)
  set gr := lvCoopGradF₁ a (U Y) (1 - V Y) 1 D.q₂
  have hE : G - F ≤ h * gr + h ^ 2 * (a * D.q₂ - 1) := by
    have hW : D.Wb x ≤ 1 - V Y + h * D.q₂ := by
      have := D.Wb_le_g₂ x
      rw [hh]; linarith
    have hg : 0 ≤ U Y + h := (D.g₁_pos x).le
    have e1 := D.id₁ (U Y) (1 - V Y) h
    have e2 : a * (U Y + h) * D.Wb x ≤ a * (U Y + h) * (1 - V Y + h * D.q₂) :=
      mul_le_mul_of_nonneg_left hW (mul_nonneg D.ha₀.le hg)
    have e3 : G = (U Y + h) * (1 - a - (U Y + h)) + a * (U Y + h) * D.Wb x := by ring
    have e4 : (U Y + h) * (1 - a - (U Y + h) + a * (1 - V Y + h * D.q₂)) =
        (U Y + h) * (1 - a - (U Y + h)) + a * (U Y + h) * (1 - V Y + h * D.q₂) := by ring
    linarith
  rcases lt_or_ge x (-D.R₀ - 1) with ha | hb
  · have hσ : D.σ x = 0 := slowShiftRate_of_le ha.le
    have hσR : D.σR x = 0 := slowShiftRateDeriv_of_lt ha
    have hχ : D.χ x = 1 := slowShiftCutoff_eq_one ha.le
    obtain ⟨hχ1, hχ2⟩ := slowShiftCutoffDeriv_eq_zero (R₀ := D.R₀) (Or.inl ha)
    have hYx : Y = x := D.y_of_le ha.le
    have hgr : gr ≤ -D.γ := (D.hgrad Y (by rw [hYx]; linarith)).1
    have hh' : h = D.ρ := by rw [hh, hχ, mul_one]
    rw [hσ, hσR, hχ1, hχ2]
    rw [hh'] at hE
    have t1 : |deriv U Y| * D.ε ≤ D.M' * D.ε :=
      mul_le_mul_of_nonneg_right (D.hM' Y).1 D.hε.le
    have t2 : D.ρ * gr ≤ D.ρ * (-D.γ) := mul_le_mul_of_nonneg_left hgr D.hρ₀.le
    have t3 : D.ρ ^ 2 * (a * D.q₂ - 1) ≤ D.ρ ^ 2 * D.CQ :=
      mul_le_mul_of_nonneg_left D.hCQ.1 (sq_nonneg _)
    linarith [D.hA]
  · have hYI := D.y_mem hb (by linarith : x ≤ D.ξc + 2)
    have hS := D.σ_bounds x
    have hEq : G - F ≤ D.ρ * D.CQ := by
      refine hE.trans (D.rem_le (fun h' ↦ (D.hgrad Y ?_).1) D.hCQ.1)
      exact D.y_le_of_χ h'
    have hc : 0 ≤ c := by linarith [D.hε, D.hεc]
    refine slowShift_compact_nonpos (m₀ := D.m₀) (μ := min 1 d) (K₁ := D.K₁) (CF := D.CF)
      (CX := (1 + d + c) * D.Cχ * max 1 D.q₂) (CQ := D.CQ) ?_ D.hm₀ (hS.2.2 (by linarith))
      (hS.2.1.trans (D.hSσ.trans D.hσbar)) D.hε.le D.hρ₀.le hc (min_le_left _ _)
      (slowShiftRateDeriv_of_mem₁ hb (by linarith)) D.hK₀ D.hK₁ (D.hCF Y).1
      (D.cutoff_term_le D.hρ₀.le (le_mul_of_one_le_right D.hρ₀.le (le_max_left _ _))
        zero_le_one (by linarith [D.hd]) x) hEq ?_ D.hCQ₀
    · rw [abs_of_neg (D.strict Y).1]; exact (D.hm₀I Y hYI).1
    · have := (abs_nonneg _).trans (D.Cχ_bound x).1
      have : 0 ≤ max 1 D.q₂ := le_max_of_le_left zero_le_one
      have : 0 ≤ 1 + d + c := by linarith [D.hd]
      positivity

private theorem kink_Ub (x : ℝ) :
    IsKinkSuperAt 1 (c - D.ε) D.Ub (D.Ub x * (1 - a - D.Ub x + a * D.Wb x)) x := by
  rcases lt_trichotomy x D.ξc with hx | hx | hx
  · have he : (fun ξ ↦ min (lvUStar a b) (U (D.y ξ) + D.ρ * D.χ ξ)) =ᶠ[𝓝 x] D.Ub := by
      filter_upwards [Iio_mem_nhds hx] with ξ hξ
      exact (D.Ub_of_le hξ.le).symm
    refine IsKinkSuperAt.congr_of_eventuallyEq ?_ he
    rw [D.Ub_of_le hx.le]
    refine isKinkSuperAt_slowShift_min (w1 := deriv U) (w2 := deriv (deriv U))
      (Fw := fun z ↦ lvF₁ a (U z) (1 - V z)) (σ := D.σ) (σR := D.σR)
      (χ1 := slowShiftCutoffDeriv D.R₀) (χ2 := slowShiftCutoffDeriv2 D.R₀)
      D.hasDerivAt_U D.hasDerivAt_dU (fun z ↦ ?_) D.hasDerivAt_y (D.hasDerivWithinAt_σ x)
      (hasDerivAt_slowShiftCutoff D.R₀) (hasDerivAt_slowShiftCutoffDeriv D.R₀)
      (D.strict _).1 (by linarith [(D.σ_bounds x).1, D.hτ]) D.hρ₀.le
      (slowShiftCutoffDeriv_nonpos _ _) (fun h ↦ ?_) (fun h ↦ ?_)
    · rw [one_mul]; exact (lvWave_coop_ode D.hw z).1
    · rw [min_eq_right h.le]; exact D.N₁_lt hx
    · rw [min_eq_left h.le]; exact D.capped₁ (min_le_left _ _)
  · have hx' : D.ξc ≤ x := hx.ge
    have hx'' : x ≤ D.ξc := hx.le
    have hlt : U (D.y x) + D.ρ * D.χ x < lvUStar a b := by
      rw [D.χ_of_ξc hx', mul_zero, add_zero]; exact D.U_lt _
    have hg₁ : HasDerivAt (fun ξ ↦ U (D.y ξ) + D.ρ * D.χ ξ)
        (deriv U (D.y x) * (1 + D.σ x) + D.ρ * slowShiftCutoffDeriv D.R₀ x) x :=
      ((D.hasDerivAt_U _).comp x (D.hasDerivAt_y x)).add
        ((hasDerivAt_slowShiftCutoff D.R₀ x).const_mul D.ρ)
    have hL : HasDerivWithinAt D.Ub (deriv U (D.y x) * (1 + D.σ x)) (Iic x) x := by
      have h0 := (D.χ'_of_ξc hx').1
      rw [h0, mul_zero, add_zero] at hg₁
      refine hg₁.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (D.continuous_g₁.continuousAt.eventually
          (gt_mem_nhds hlt)), self_mem_nhdsWithin] with ξ hξ hξx
        rw [D.Ub_of_le (hξx.trans hx'')]; exact min_eq_right hξ.le
      · rw [D.Ub_of_le hx'']; exact min_eq_right hlt.le
    have hRt : HasDerivWithinAt D.Ub (-D.lam * D.T x) (Ici x) x := by
      refine (D.hasDerivAt_T x).hasDerivWithinAt.congr_of_eventuallyEq ?_ (D.Ub_of_ge hx')
      filter_upwards [self_mem_nhdsWithin] with ξ hξ using D.Ub_of_ge (hx'.trans hξ)
    refine Or.inr ⟨_, _, hL, hRt, ?_⟩
    have hneg := (D.strict (D.y x)).1
    have hk := slowShift_kink (Uc := U (D.y x)) (dUc := deriv U (D.y x)) (lam := D.lam)
      (σc := D.σ x) (σbar := D.σbar) (D.U_pos _) D.hlam'.le
      (by rw [abs_of_neg hneg]; exact (D.htail _ (D.ξc_le_y hx')).1)
      ((D.σ_bounds x).2.2 (by linarith)) ((D.σ_bounds x).2.1.trans D.hSσ) D.hγ₀
    rw [abs_of_neg hneg] at hk
    rw [hx, D.T_ξc]
    rw [hx] at hk
    linarith
  · have he : D.T =ᶠ[𝓝 x] D.Ub := by
      filter_upwards [Ioi_mem_nhds hx] with ξ hξ using (D.Ub_of_ge hξ.le).symm
    refine IsKinkSuperAt.congr_of_eventuallyEq ?_ he
    rw [D.Ub_of_ge hx.le]
    refine isKinkSuperAt_of_hasDerivAt (φ1 := fun ξ ↦ -D.lam * D.T ξ)
      (Eventually.of_forall D.hasDerivAt_T) ((D.hasDerivAt_T x).const_mul (-D.lam)) ?_
    have hW : a * D.Wb x ≤ D.p₀ / 2 := by
      have h1 := D.Wb_le_g₂ x
      rw [D.χ_of_ξc hx.le, mul_zero, add_zero] at h1
      have h2 := (D.htail _ (D.ξc_le_y hx.le)).2
      nlinarith [D.ha₀]
    have hp := D.hp₀
    unfold lvCharPoly at hp
    have hT := D.T_pos x
    have key : D.lam ^ 2 - (c - D.ε) * D.lam + (1 - a) - D.T x + a * D.Wb x ≤ 0 := by
      nlinarith [D.hεlam]
    have : 1 * (-D.lam * (-D.lam * D.T x)) + (c - D.ε) * (-D.lam * D.T x) +
        D.T x * (1 - a - D.T x + a * D.Wb x) =
        D.T x * (D.lam ^ 2 - (c - D.ε) * D.lam + (1 - a) - D.T x + a * D.Wb x) := by ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos hT.le key

/-! ### The second component -/

/-- `N₂` on `(−∞, ξ_c]`, where `B̃₁ ≤ U ∘ y₂ + ρχ`. -/
private theorem N₂_le {x : ℝ} (hx : x ≤ D.ξc)
    (hlt : 1 - V (D.y x) + D.ρ * D.q₂ * D.χ x < 1 - lvVStar a b) :
    |-deriv V (D.y x)| * ((1 + D.σ x) * (D.ε + c * D.σ x) - d * D.σR x) -
      D.σ x * (2 + D.σ x) * lvF₂ r b (U (D.y x)) (1 - V (D.y x)) +
      D.ρ * D.q₂ * (d * slowShiftCutoffDeriv2 D.R₀ x + (c - D.ε) * slowShiftCutoffDeriv D.R₀ x) +
      (r * (1 - (1 - V (D.y x) + D.ρ * D.q₂ * D.χ x)) *
        (b * D.Ub x - (1 - V (D.y x) + D.ρ * D.q₂ * D.χ x)) -
        lvF₂ r b (U (D.y x)) (1 - V (D.y x))) ≤ 0 := by
  set Y := D.y x with hY
  have hg₂ : 1 - V Y + D.ρ * D.q₂ * D.χ x = (1 - V Y) + D.ρ * D.χ x * D.q₂ := by ring
  rw [hg₂] at hlt ⊢
  set h := D.ρ * D.χ x with hh
  set F := lvF₂ r b (U Y) (1 - V Y)
  have hE : r * (1 - (1 - V Y + h * D.q₂)) * (b * D.Ub x - (1 - V Y + h * D.q₂)) - F ≤
      h * lvCoopGradF₂ r b (U Y) (1 - V Y) 1 D.q₂ + h ^ 2 * (r * D.q₂ * (D.q₂ - b)) := by
    have e1 := D.id₂ (U Y) (1 - V Y) h
    have hws : 1 - lvVStar a b ≤ 1 := by linarith [(D.hVb 0).1, (D.hVb 0).2, D.ws_pos,
      (lvStar_bounds D.ha₀ D.ha₁ D.hb₀).2.2.1]
    have h1 : 0 ≤ r * (1 - (1 - V Y + h * D.q₂)) * b :=
      mul_nonneg (mul_nonneg D.hr.le (by linarith)) D.hb₀.le
    have h2 := mul_le_mul_of_nonneg_left (D.Ub_le_g₁ hx) h1
    have e2 : r * (1 - (1 - V Y + h * D.q₂)) * (b * D.Ub x - (1 - V Y + h * D.q₂)) =
        r * (1 - (1 - V Y + h * D.q₂)) * b * D.Ub x -
          r * (1 - (1 - V Y + h * D.q₂)) * (1 - V Y + h * D.q₂) := by ring
    have e3 : r * (1 - (1 - V Y + h * D.q₂)) * (b * (U Y + h) - (1 - V Y + h * D.q₂)) =
        r * (1 - (1 - V Y + h * D.q₂)) * b * (U Y + D.ρ * D.χ x) -
          r * (1 - (1 - V Y + h * D.q₂)) * (1 - V Y + h * D.q₂) := by ring
    linarith
  have hAbs : |-deriv V Y| = deriv V Y := by rw [abs_neg, abs_of_pos (D.strict Y).2]
  -- the case `b = 1`: the remainder is `−rh(U − W)`
  have hb1 : ∀ hb : b = 1, h * lvCoopGradF₂ r b (U Y) (1 - V Y) 1 D.q₂ +
      h ^ 2 * (r * D.q₂ * (D.q₂ - b)) = -(r * h * (U Y - (1 - V Y))) := fun hb ↦ by
    rw [(D.hbone hb).1, hb]; unfold lvCoopGradF₂; ring
  rcases lt_or_ge x (-D.R₀ - 1) with ha | hb
  · have hσ : D.σ x = 0 := slowShiftRate_of_le ha.le
    have hσR : D.σR x = 0 := slowShiftRateDeriv_of_lt ha
    have hχ : D.χ x = 1 := slowShiftCutoff_eq_one ha.le
    obtain ⟨hχ1, hχ2⟩ := slowShiftCutoffDeriv_eq_zero (R₀ := D.R₀) (Or.inl ha)
    have hYx : Y = x := D.y_of_le ha.le
    have hY1 : Y ≤ -D.R₀ + 1 := by rw [hYx]; linarith
    have hh' : h = D.ρ := by rw [hh, hχ, mul_one]
    rw [hσ, hσR, hχ1, hχ2]
    by_cases hbe : b = 1
    · rw [hb1 hbe] at hE
      rw [hh'] at hE ⊢
      have := ((D.hbone hbe).2 Y hY1).2
      rw [hAbs]
      have : D.ε * deriv V Y = deriv V Y * D.ε := mul_comm _ _
      linarith
    · rw [hh'] at hE ⊢
      have hgr := (D.hgrad Y hY1).2 hbe
      have t1 : |-deriv V Y| * D.ε ≤ D.M' * D.ε :=
        mul_le_mul_of_nonneg_right (by rw [abs_neg]; exact (D.hM' Y).2) D.hε.le
      have t2 : D.ρ * lvCoopGradF₂ r b (U Y) (1 - V Y) 1 D.q₂ ≤ D.ρ * (-D.γ) :=
        mul_le_mul_of_nonneg_left hgr D.hρ₀.le
      have t3 : D.ρ ^ 2 * (r * D.q₂ * (D.q₂ - b)) ≤ D.ρ ^ 2 * D.CQ :=
        mul_le_mul_of_nonneg_left D.hCQ.2 (sq_nonneg _)
      linarith [D.hA]
  · have hYI := D.y_mem hb (by linarith : x ≤ D.ξc + 2)
    have hS := D.σ_bounds x
    have hEq : r * (1 - (1 - V Y + h * D.q₂)) * (b * D.Ub x - (1 - V Y + h * D.q₂)) - F ≤
        D.ρ * D.CQ := by
      refine hE.trans ?_
      by_cases hbe : b = 1
      · rw [hb1 hbe]
        have : 0 ≤ r * h * (U Y - (1 - V Y)) := by
          by_cases h0 : D.χ x = 0
          · simp [hh, h0]
          · exact mul_nonneg (mul_nonneg D.hr.le (mul_nonneg D.hρ₀.le (D.χ_bounds x).1))
              ((D.hbone hbe).2 Y (D.y_le_of_χ (D.lt_of_χ_ne h0))).1
        nlinarith [D.hρ₀, D.hCQ₀]
      · exact D.rem_le (fun h' ↦ (D.hgrad Y (D.y_le_of_χ h')).2 hbe) D.hCQ.2
    have hc : 0 ≤ c := by linarith [D.hε, D.hεc]
    refine slowShift_compact_nonpos (m₀ := D.m₀) (μ := min 1 d) (K₁ := D.K₁) (CF := D.CF)
      (CX := (1 + d + c) * D.Cχ * max 1 D.q₂) (CQ := D.CQ) ?_ D.hm₀ (hS.2.2 (by linarith))
      (hS.2.1.trans (D.hSσ.trans D.hσbar)) D.hε.le D.hρ₀.le hc (min_le_right _ _)
      (slowShiftRateDeriv_of_mem₁ hb (by linarith)) D.hK₀ D.hK₁ (D.hCF Y).2
      (D.cutoff_term_le (mul_nonneg D.hρ₀.le D.hq₂.le)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) D.hρ₀.le)
        D.hd.le (by linarith) x) hEq ?_ D.hCQ₀
    · rw [hAbs]; exact (D.hm₀I Y hYI).2
    · have := (abs_nonneg _).trans (D.Cχ_bound x).1
      have : 0 ≤ max 1 D.q₂ := le_max_of_le_left zero_le_one
      have : 0 ≤ 1 + d + c := by linarith [D.hd]
      positivity

/-- `N₂` on `(ξ_c, ∞)`, where `B̃₁ = T` and `χ = 0`. -/
private theorem N₂_gt {x : ℝ} (hx : D.ξc < x) :
    |-deriv V (D.y x)| * ((1 + D.σ x) * (D.ε + c * D.σ x) - d * D.σR x) -
      D.σ x * (2 + D.σ x) * lvF₂ r b (U (D.y x)) (1 - V (D.y x)) +
      D.ρ * D.q₂ * (d * slowShiftCutoffDeriv2 D.R₀ x + (c - D.ε) * slowShiftCutoffDeriv D.R₀ x) +
      (r * (1 - (1 - V (D.y x) + D.ρ * D.q₂ * D.χ x)) *
        (b * D.Ub x - (1 - V (D.y x) + D.ρ * D.q₂ * D.χ x)) -
        lvF₂ r b (U (D.y x)) (1 - V (D.y x))) ≤ 0 := by
  set Y := D.y x with hY
  obtain ⟨hχ1, hχ2⟩ := D.χ'_of_ξc hx.le
  rw [D.χ_of_ξc hx.le, D.Ub_of_ge hx.le, hχ1, hχ2]
  have hGF : r * (1 - (1 - V Y + D.ρ * D.q₂ * 0)) * (b * D.T x - (1 - V Y + D.ρ * D.q₂ * 0)) -
      lvF₂ r b (U Y) (1 - V Y) = -(r * b * V Y * (U Y - D.T x)) := by unfold lvF₂; ring
  rw [hGF]
  have hAbs : |-deriv V Y| = deriv V Y := by rw [abs_neg, abs_of_pos (D.strict Y).2]
  have hYc : D.ξc ≤ Y := D.ξc_le_y hx.le
  have hV0 : 0 ≤ V Y := (lvStar_bounds D.ha₀ D.ha₁ D.hb₀).2.2.1.trans (D.hVb Y).1
  have hTU := D.T_le_U hx.le
  have hrb : 0 ≤ r * b := mul_nonneg D.hr.le D.hb₀.le
  have hc : 0 ≤ c := by linarith [D.hε, D.hεc]
  have hS := D.σ_bounds x
  rcases lt_or_ge x (D.ξc + 1) with h1 | h1
  · -- compact part, with the nonpositive tail term
    have hEq : -(r * b * V Y * (U Y - D.T x)) ≤ D.ρ * D.CQ := by
      have : 0 ≤ r * b * V Y * (U Y - D.T x) :=
        mul_nonneg (mul_nonneg hrb hV0) (by linarith)
      nlinarith [D.hρ₀, D.hCQ₀]
    have hb : -D.R₀ - 1 ≤ x := by linarith [D.hξc]
    have hYI := D.y_mem hb (by linarith : x ≤ D.ξc + 2)
    have := slowShift_compact_nonpos (m₀ := D.m₀) (μ := min 1 d) (K₁ := D.K₁) (CF := D.CF)
      (CX := 0) (CQ := D.CQ) (X := 0) (A := |-deriv V Y|) (d₀ := d) (SR := D.σR x)
      (by rw [hAbs]; exact (D.hm₀I Y hYI).2) D.hm₀ (hS.2.2 (by linarith))
      (hS.2.1.trans (D.hSσ.trans D.hσbar)) D.hε.le D.hρ₀.le hc (min_le_right _ _)
      (slowShiftRateDeriv_of_mem₁ hb h1) D.hK₀ ?_ (D.hCF Y).2 (by simp) hEq le_rfl D.hCQ₀
    · linarith
    · refine le_trans ?_ D.hK₁
      have : 0 ≤ (1 + d + c) * D.Cχ * max 1 D.q₂ := by
        have := (abs_nonneg _).trans (D.Cχ_bound x).1
        have : 0 ≤ max 1 D.q₂ := le_max_of_le_left zero_le_one
        have : 0 ≤ 1 + d + c := by linarith [D.hd]
        positivity
      have := div_le_div_of_nonneg_right (c := D.m₀)
        (by linarith : 3 * D.CF + 0 + D.CQ ≤ 3 * D.CF + (1 + d + c) * D.Cχ * max 1 D.q₂ + D.CQ)
        D.hm₀.le
      linarith
  rcases lt_or_ge x (D.ξc + 2) with h2 | h2
  · -- the middle part
    have hpk0 := D.peak_nonneg
    have hσR : D.σR x = -D.τ - slowShiftPeak D.R₀ D.ξc D.K₁ (D.ε + D.ρ) :=
      slowShiftRateDeriv_of_mem₂ D.hR h1 h2
    have hE : -(r * b * V Y * (U Y - D.T x)) ≤ -D.m₁ := by
      have hγ₀ := D.hγ₀
      set γ₀ := D.lam - D.lam' * (1 + D.σbar)
      have e1 : exp (-γ₀ * (x - D.ξc)) ≤ exp (-γ₀) :=
        exp_le_exp.2 (by nlinarith)
      have e2 : D.T x ≤ exp (-γ₀) * U Y :=
        (D.T_le hx.le).trans (mul_le_mul_of_nonneg_right e1 (D.U_pos Y).le)
      have hYL : Y ≤ D.L := (D.y_mem (by linarith [D.hξc]) h2.le).2
      have e3 : (1 - exp (-γ₀)) * U D.L ≤ U Y - D.T x := by
        have : U D.L ≤ U Y := D.hUa hYL
        have : 0 ≤ 1 - exp (-γ₀) := by
          have : exp (-γ₀) ≤ 1 := exp_le_one_iff.2 (by linarith)
          linarith
        nlinarith
      have e4 : V D.ξc ≤ V Y := D.hVm hYc
      have hVc : 0 ≤ V D.ξc :=
        (lvStar_bounds D.ha₀ D.ha₁ D.hb₀).2.2.1.trans (D.hVb _).1
      have hUL : 0 ≤ (1 - exp (-γ₀)) * U D.L := by
        have : exp (-γ₀) ≤ 1 := exp_le_one_iff.2 (by linarith)
        exact mul_nonneg (by linarith) (D.U_pos _).le
      have e5 : V D.ξc * ((1 - exp (-γ₀)) * U D.L) ≤ V Y * (U Y - D.T x) :=
        mul_le_mul e4 e3 hUL hV0
      have e6 := mul_le_mul_of_nonneg_left e5 hrb
      have := D.hm₁
      have : r * b * V D.ξc * (1 - exp (-γ₀)) * U D.L =
          r * b * (V D.ξc * ((1 - exp (-γ₀)) * U D.L)) := by ring
      nlinarith
    have := slowShift_middle_nonpos (A := |-deriv V Y|) (M' := D.M') (S := D.S)
      (SR := D.σR x) (σv := D.σ x) (F := lvF₂ r b (U Y) (1 - V Y)) (abs_nonneg _)
      (by rw [abs_neg]; exact (D.hM' Y).2)
      (abs_le.2 ⟨by linarith [hS.1, D.hτS], hS.2.1⟩) (D.hSσ.trans D.hσbar)
      (by rw [hσR, abs_le]; constructor <;> linarith [D.hpk, D.hτ₀])
      D.hε.le hc D.hd.le (D.hCF Y).2 hE D.hmid
    linarith
  · -- the far part
    have hσ : D.σ x = -D.τ := slowShiftRate_of_ge D.hR h2
    have hσR : D.σR x = 0 := slowShiftRateDeriv_of_ge D.hR h2
    rw [hσ, hσR]
    have hT : D.T x ≤ (1 - D.τ) ^ 2 * U Y := by
      have hγ₀ := D.hγ₀
      set γ₀ := D.lam - D.lam' * (1 + D.σbar)
      have e1 : exp (-γ₀ * (x - D.ξc)) ≤ exp (-γ₀ * 2) := exp_le_exp.2 (by nlinarith)
      have e2 := D.T_le hx.le
      have e3 := mul_le_mul_of_nonneg_right (e1.trans D.hτexp) (D.U_pos Y).le
      linarith
    have hW0 : 0 ≤ 1 - V Y := by linarith [(D.hVb Y).2]
    have hW1 : 1 - V Y ≤ 1 := by linarith
    have := slowShift_far_N₂_nonpos (A := |-deriv V Y|) D.hr.le D.hb₀.le D.hε.le D.hcτ D.hτ₀
      (by linarith [D.hτ]) (abs_nonneg _) hW0 hW1 hT
    have e : r * b * V Y * (U Y - D.T x) = r * b * (1 - (1 - V Y)) * (U Y - D.T x) := by ring
    rw [e]
    linarith

private theorem kink_Wb (x : ℝ) :
    IsKinkSuperAt d (c - D.ε) D.Wb (r * (1 - D.Wb x) * (b * D.Ub x - D.Wb x)) x := by
  refine isKinkSuperAt_slowShift_min (w := fun z ↦ 1 - V z) (w1 := fun z ↦ -deriv V z)
    (w2 := fun z ↦ -deriv (deriv V) z) (Fw := fun z ↦ lvF₂ r b (U z) (1 - V z))
    (k := D.ρ * D.q₂) (M := 1 - lvVStar a b) (y := D.y) (σ := D.σ) (σR := D.σR)
    (χ := D.χ) (χ1 := slowShiftCutoffDeriv D.R₀) (χ2 := slowShiftCutoffDeriv2 D.R₀)
    (fun z ↦ (D.hasDerivAt_V z).const_sub 1) (fun z ↦ (D.hasDerivAt_dV z).neg) (fun z ↦ ?_)
    D.hasDerivAt_y (D.hasDerivWithinAt_σ x) (hasDerivAt_slowShiftCutoff D.R₀)
    (hasDerivAt_slowShiftCutoffDeriv D.R₀) (by simpa using (D.strict _).2)
    (by linarith [(D.σ_bounds x).1, D.hτ]) (mul_nonneg D.hρ₀.le D.hq₂.le)
    (slowShiftCutoffDeriv_nonpos _ _) (fun h ↦ ?_) (fun h ↦ ?_)
  · have := D.hw.2.2.2.1 z
    unfold lvF₂
    linear_combination -this
  · have hWb : D.Wb x = 1 - V (D.y x) + D.ρ * D.q₂ * D.χ x := min_eq_right h.le
    rw [hWb]
    rcases le_or_gt x D.ξc with hx | hx
    · exact D.N₂_le hx h
    · exact D.N₂_gt hx
  · have hWb : D.Wb x = 1 - lvVStar a b := min_eq_left h.le
    rw [hWb]
    exact D.capped₂ (D.Ub_le_us x)

/-- **Note, Proposition 3.9, Step 3.** The pair `(B̃₁, B̃₂)` is an upper function for the speed
`c − ε` with concave kinks. -/
theorem isLVKinkUpperFunction : IsLVKinkUpperFunction d r a b (c - D.ε) D.Ub D.Wb :=
  ⟨D.continuous_Ub, D.continuous_Wb, D.antitone_Ub, D.antitone_Wb,
    fun x ↦ ⟨D.Ub_pos x, D.Ub_le_us x⟩, fun x ↦ ⟨D.Wb_pos x, min_le_left _ _⟩, D.kink_Ub,
    D.kink_Wb, D.tendsto_Wb⟩

end SlowShiftData

end ReactionDiffusionLib.Competition.Internal

end
