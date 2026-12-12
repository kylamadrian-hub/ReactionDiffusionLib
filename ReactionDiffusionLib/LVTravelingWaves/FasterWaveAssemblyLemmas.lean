/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.FasterWaveSuperBLtOneConsts
public import ReactionDiffusionLib.LVTravelingWaves.LVWaveSpeedTailBounds
public import ReactionDiffusionLib.Foundations.LinearODETools.MonotoneWaveLimits

/-!
# Faster waves: from the super- and subsolutions to a wave

* `exists_char_roots`: the roots `ρ⁻ < 0 < ρ⁺` of `Dρ² + cρ − σ`;
* `lowerU_bounds`: bounds of the subsolution `η max(φ, 0)`;
* `lvF₁_add_mul_monotone`, `lvF₂_add_mul_monotone`: the monotonicity of `σ_iΦ_i + F_i` on the box
  `[0, 2] × [0, 1]`;
* `eq_lvStar_of_reaction_eq_zero`: the left limit is `(u⋆_β, 1 − v⋆_β)`;
* `isLVTravelingWave_of_coop`: a cooperative wave with the right limits is an `IsLVTravelingWave`;
* `hasMonotoneLVWave_of_kinkSuper`: monotone iteration between the sub- and supersolution, and the
  identification of the limits at `±∞` as equilibria, give a wave from a supersolution.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

/-- The roots `ρ⁻ < 0 < ρ⁺` of `Dρ² + cρ − σ`. -/
theorem exists_char_roots {D σ : ℝ} (hD : 0 < D) (hσ : 0 < σ) (c : ℝ) :
    ∃ ρm ρp : ℝ, ρm < 0 ∧ 0 < ρp ∧ D * ρm ^ 2 + c * ρm - σ = 0 ∧
      D * ρp ^ 2 + c * ρp - σ = 0 := by
  set s := Real.sqrt (c ^ 2 + 4 * D * σ) with hs
  have hs2 : s ^ 2 = c ^ 2 + 4 * D * σ := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsc : |c| < s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have h1 := neg_abs_le c
  have h2 := le_abs_self c
  refine ⟨(-c - s) / (2 * D), (-c + s) / (2 * D), div_neg_of_neg_of_pos (by linarith)
    (by positivity), div_pos (by linarith) (by positivity), ?_, ?_⟩
  · field_simp; linear_combination hs2
  · field_simp; linear_combination hs2

/-- `φ = e^{−λξ}(1 − M e^{−εξ})`. -/
private theorem phiLow_eq (lam ε M ξ : ℝ) :
    lowerProfile lam ε M ξ = Real.exp (-(lam * ξ)) * (1 - M * Real.exp (-(ε * ξ))) := by
  unfold lowerProfile
  rw [mul_sub, mul_one, mul_left_comm, ← Real.exp_add]; ring_nf

/-- `M e^{−εξ} ≤ e^{log M' − εξ}` bound: for `ξ ≥ log(kM)/ε`, `M e^{−εξ} ≤ 1/k`. -/
private theorem M_exp_le {ε M k ξ : ℝ} (hε : 0 < ε) (hM : 0 < M) (hk : 0 < k)
    (hξ : Real.log (k * M) / ε ≤ ξ) : M * Real.exp (-(ε * ξ)) ≤ 1 / k := by
  have hl : Real.log (k * M) ≤ ε * ξ := by
    have := (div_le_iff₀ hε).1 hξ; linarith [mul_comm ξ ε]
  have h1 : k * M * Real.exp (-(ε * ξ)) ≤ 1 := by
    calc k * M * Real.exp (-(ε * ξ)) = Real.exp (Real.log (k * M) - ε * ξ) := by
          rw [Real.exp_sub, Real.exp_log (by positivity), div_eq_mul_inv, ← Real.exp_neg]
      _ ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  rw [le_div_iff₀ hk]; linarith

/-- **Bounds of the lower solution** `η max(φ, 0)`. -/
theorem lowerU_bounds {η lam ε M : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hε : 0 < ε) (hM : 1 ≤ M) :
    (∀ x, 0 ≤ lowerU η lam ε M x) ∧ (∀ x, lowerU η lam ε M x ≤ η * min 1 (Real.exp (-(lam * x)))) ∧
      ∀ x, Real.log (2 * M) / ε ≤ x → η / 2 * Real.exp (-(lam * x)) ≤ lowerU η lam ε M x := by
  have hM0 : 0 < M := by linarith
  have hxi : 0 ≤ lowerProfileZero ε M := div_nonneg (Real.log_nonneg hM) hε.le
  have hright : ∀ x, lowerProfileZero ε M ≤ x → 0 ≤ lowerProfile lam ε M x ∧
      lowerProfile lam ε M x ≤ Real.exp (-(lam * x)) := fun x hx => by
    have h1 := M_exp_le (ξ := x) hε hM0 one_pos (by rw [one_mul]; exact hx)
    rw [phiLow_eq]
    have he := Real.exp_pos (-(lam * x))
    have := mul_nonneg hM0.le (Real.exp_pos (-(ε * x))).le
    constructor
    · exact mul_nonneg he.le (by linarith)
    · nlinarith
  refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · rcases lt_or_ge x (lowerProfileZero ε M) with h | h
    · rw [lowerU, glue_of_lt _ _ h]
    · rw [lowerU, glue_of_ge _ _ h]; exact mul_nonneg hη.le (hright x h).1
  · rcases lt_or_ge x (lowerProfileZero ε M) with h | h
    · rw [lowerU, glue_of_lt _ _ h]
      exact mul_nonneg hη.le (le_min zero_le_one (Real.exp_pos _).le)
    · rw [lowerU, glue_of_ge _ _ h]
      refine mul_le_mul_of_nonneg_left (le_min ?_ (hright x h).2) hη.le
      exact (hright x h).2.trans (expNeg_le_one hlam.le (hxi.trans h))
  · have hxi2 : lowerProfileZero ε M ≤ x := by
      refine le_trans ?_ hx
      exact div_le_div_of_nonneg_right (Real.log_le_log hM0 (by linarith)) hε.le
    rw [lowerU, glue_of_ge _ _ hxi2, phiLow_eq]
    have h1 := M_exp_le hε hM0 two_pos hx
    have he := Real.exp_pos (-(lam * x))
    have : η / 2 * Real.exp (-(lam * x)) ≤ η * (Real.exp (-(lam * x)) * (1 / 2)) := by
      linarith
    refine this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ he.le) hη.le)
    linarith

/-- `σ₁u + F₁(u, w)` is nondecreasing on `[0, 2] × [0, 1]` for `σ₁ = 5`. -/
theorem lvF₁_add_mul_monotone {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (u u' w w' : ℝ)
    (hu : 0 ≤ u) (huu : u ≤ u')
    (hu' : u' ≤ 2) (hw : 0 ≤ w) (hww : w ≤ w') (_hw' : w' ≤ 1) :
    5 * u + lvF₁ a u w ≤ 5 * u' + lvF₁ a u' w' := by
  have key : 5 * u' + lvF₁ a u' w' - (5 * u + lvF₁ a u w) =
      (u' - u) * (6 - a - u - u' + a * w) + a * u' * (w' - w) := by unfold lvF₁; ring
  have h1 : 0 ≤ (u' - u) * (6 - a - u - u' + a * w) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h2 : 0 ≤ a * u' * (w' - w) := mul_nonneg (mul_nonneg ha (by linarith)) (by linarith)
  linarith

/-- `σ₂w + F₂(u, w)` is nondecreasing on `[0, 2] × [0, 1]` for `σ₂ = r(2β + 2) + 1`. -/
theorem lvF₂_add_mul_monotone {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 ≤ β) (u u' w w' : ℝ) (_hu : 0 ≤ u)
    (huu : u ≤ u') (hu' : u' ≤ 2) (hw : 0 ≤ w) (hww : w ≤ w') (hw' : w' ≤ 1) :
    (r * (2 * β + 2) + 1) * w + lvF₂ r β u w ≤ (r * (2 * β + 2) + 1) * w' + lvF₂ r β u' w' := by
  have key : (r * (2 * β + 2) + 1) * w' + lvF₂ r β u' w' -
      ((r * (2 * β + 2) + 1) * w + lvF₂ r β u w) =
      r * (1 - w') * β * (u' - u) +
        (w' - w) * (r * (2 * β + 2) + 1 - r * (β * u + 1 - w - w')) := by unfold lvF₂; ring
  have h1 : 0 ≤ r * (1 - w') * β * (u' - u) :=
    mul_nonneg (mul_nonneg (mul_nonneg hr (by linarith)) hβ) (by linarith)
  have hβu : β * u ≤ 2 * β := by nlinarith
  have h2 : 0 ≤ r * (2 * β + 2) + 1 - r * (β * u + 1 - w - w') := by
    have : r * (β * u + 1 - w - w') ≤ r * (2 * β + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hr
    linarith
  have h3 := mul_nonneg (show 0 ≤ w' - w by linarith) h2
  linarith

theorem continuous_lvF₁ (a : ℝ) : Continuous (Function.uncurry (lvF₁ a)) := by
  unfold lvF₁ Function.uncurry; fun_prop

theorem continuous_lvF₂ (r β : ℝ) : Continuous (Function.uncurry (lvF₂ r β)) := by
  unfold lvF₂ Function.uncurry; fun_prop

/-- **The left equilibrium.** If `L₁ > 0`, `L₂ ≤ 1`, `F₁(L) = F₂^β(L) = 0`, and `L₂ < 1` when
`β < 1`, then `L = (u⋆_β, 1 − v⋆_β)`. -/
theorem eq_lvStar_of_reaction_eq_zero {a r β L₁ L₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r)
    (hL1 : 0 < L₁) (hL2 : L₂ ≤ 1) (h1 : lvF₁ a L₁ L₂ = 0) (h2 : lvF₂ r β L₁ L₂ = 0)
    (hleft : β < 1 → L₂ < 1) : L₁ = lvUStar a β ∧ 1 - L₂ = lvVStar a β := by
  unfold lvF₁ at h1
  unfold lvF₂ at h2
  have e1 : 1 - a - L₁ + a * L₂ = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hL1.ne'
    · exact h
  have e2 : (1 - L₂) * (β * L₁ - L₂) = 0 := by
    have : r * ((1 - L₂) * (β * L₁ - L₂)) = 0 := by linear_combination h2
    exact (mul_eq_zero.1 this).resolve_left hr.ne'
  unfold lvUStar lvVStar
  split_ifs with hβ1
  · -- `β ≥ 1`: `L = (1, 1)`
    have hL21 : L₂ = 1 := by
      by_contra hne
      have hlt : L₂ < 1 := lt_of_le_of_ne hL2 hne
      have hβL : β * L₁ = L₂ := by
        have := (mul_eq_zero.1 e2).resolve_left (by linarith); linarith
      have hL1lt : L₁ < 1 := by nlinarith
      have hge : L₁ ≤ L₂ := by nlinarith
      nlinarith
    rw [hL21] at e1 ⊢
    constructor <;> linarith
  · rw [not_le] at hβ1
    have hlt := hleft hβ1
    have hβL : β * L₁ = L₂ := by
      have := (mul_eq_zero.1 e2).resolve_left (by linarith); linarith
    have hab : 0 < 1 - a * β := by nlinarith
    have hL : L₁ = (1 - a) / (1 - a * β) := by
      rw [eq_div_iff hab.ne']; linarith [show a * L₂ = a * β * L₁ by rw [← hβL]; ring]
    refine ⟨hL, ?_⟩
    rw [← hβL, hL, eq_div_iff hab.ne']
    have e3 : β * ((1 - a) / (1 - a * β)) * (1 - a * β) = β * (1 - a) := by
      rw [mul_assoc, div_mul_cancel₀ _ hab.ne']
    rw [sub_mul, e3]
    ring

/-- **A cooperative wave with the right limits is an `IsLVTravelingWave`.** -/
theorem isLVTravelingWave_of_coop {d r a β c : ℝ} {U W U' U'' W' W'' : ℝ → ℝ} (hd : 0 < d)
    (hU : ∀ x, HasDerivAt U (U' x) x) (hU' : ∀ x, HasDerivAt U' (U'' x) x)
    (hW : ∀ x, HasDerivAt W (W' x) x) (hW' : ∀ x, HasDerivAt W' (W'' x) x)
    (he1 : ∀ x, 1 * U'' x + c * U' x + lvF₁ a (U x) (W x) = 0)
    (he2 : ∀ x, d * W'' x + c * W' x + lvF₂ r β (U x) (W x) = 0)
    (hUbot : Tendsto U atBot (𝓝 (lvUStar a β))) (hWbot : Tendsto W atBot (𝓝 (1 - lvVStar a β)))
    (hUtop : Tendsto U atTop (𝓝 0)) (hWtop : Tendsto W atTop (𝓝 0)) :
    IsLVTravelingWave d r a β c U (fun x => 1 - W x) := by
  have cU := continuous_of_hasDerivAt hU
  have cU' := continuous_of_hasDerivAt hU'
  have cW := continuous_of_hasDerivAt hW
  have cW' := continuous_of_hasDerivAt hW'
  have hU''e : U'' = fun x => -(c * U' x) - lvF₁ a (U x) (W x) :=
    funext fun x => by linarith [he1 x]
  have hW''e : W'' = fun x => (-(c * W' x) - lvF₂ r β (U x) (W x)) / d :=
    funext fun x => by field_simp; linarith [he2 x]
  have cU'' : Continuous U'' := by
    rw [hU''e]
    exact (continuous_const.mul cU').neg.sub ((continuous_lvF₁ a).comp (cU.prodMk cW))
  have cW'' : Continuous W'' := by
    rw [hW''e]
    exact ((continuous_const.mul cW').neg.sub
      ((continuous_lvF₂ r β).comp (cU.prodMk cW))).div_const d
  have hV : ∀ x, HasDerivAt (fun x => 1 - W x) (-W' x) x := fun x => by
    simpa using (hW x).const_sub 1
  have hV' : ∀ x, HasDerivAt (fun x => -W' x) (-W'' x) x := fun x => (hW' x).neg
  have dU : deriv U = U' := funext fun x => (hU x).deriv
  have dU' : deriv U' = U'' := funext fun x => (hU' x).deriv
  have dV : deriv (fun x => 1 - W x) = fun x => -W' x := funext fun x => (hV x).deriv
  have dV' : deriv (fun x => -W' x) = fun x => -W'' x := funext fun x => (hV' x).deriv
  refine ⟨contDiff_two_of_hasDerivAt hU hU' cU'', contDiff_two_of_hasDerivAt hV hV' cW''.neg,
    fun x => ?_, fun x => ?_, hUbot, ?_, hUtop, ?_⟩
  · rw [dU, dU']; have := he1 x; unfold lvF₁ at this; linear_combination this
  · rw [dV, dV']; have := he2 x; unfold lvF₂ at this; linear_combination -this
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hWbot
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hWtop

end ReactionDiffusionLib.LV

end
