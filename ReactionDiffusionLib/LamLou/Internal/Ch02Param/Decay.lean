/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Shift
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.TimeMul

/-!
# Exponential decay of the evolution operator for a negative zero-order term (internal)

The period-map contraction. For the periodic resolvent
`(∂_t − d₀Δ + k)⁻¹`, `k > 0`, the zero-order coefficient is `c = −k`; the weak maximum principle
`wmp_source` needs `c ≤ k'` with `k' ≥ 0` and gives only `‖Φ‖ ≤ 1`. Here:

* `isEvolSol_expMul`: `e^{μt} u` is a class solution for the coefficient `c + μ`;
* `evolHyp_addC`: the hypotheses of the maximum principle for `c + μ` with `k' = 0`, if `c ≤ −μ`;
* `abs_le_decay`: `|u(·, s)| ≤ M` ⇒ `|u(·, t')| ≤ e^{−μ(t' − s)} M`;
* `norm_periodOp_le_decay`, `norm_periodOpX_le_decay`: `‖Φ_T‖ ≤ e^{−μT}` on
  `X = closure (liftSet …)`;
* `exists_sub_eq_of_norm_lt_one`, `eq_zero_of_sub_eq_zero`: for a contraction `Φ`, the
  periodicity equation `u₀ − Φ u₀ = y` has a unique solution, with `‖u₀‖ ≤ (1 − r)⁻¹ ‖y‖`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.abs_le_decay`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.norm_periodOpX_le_decay`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.exists_sub_eq_of_norm_lt_one`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter ReactionDiffusionLib.LamLou.Internal.Ch02Evol
  ReactionDiffusionLib.LamLou.Internal.Ch01Huska
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {s t : ℝ}

theorem hasDerivAt_exp_mul (μ t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (μ * t)) (μ * Real.exp (μ * t)) t := by
  have h := ((hasDerivAt_id t).const_mul μ).exp
  simpa [mul_comm] using h

theorem contDiff_exp_mul (μ : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (μ * t)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

/-- **Time factor `e^{μt}`**: `e^{μt} u` is a class solution for the zero-order coefficient
`c + μ`. -/
theorem isEvolSol_expMul {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (μ : ℝ)
    (hu : IsEvolSol Ω a b p c p0 s t u) :
    IsEvolSol Ω a b p (fun X => c X + μ) p0 s t (fun X => Real.exp (μ * X.2) * u X) := by
  have hmc : Continuous fun X : EuclideanSpace ℝ (Fin N) × ℝ => Real.exp (μ * X.2) := by
    fun_prop
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  refine ⟨hmc.continuousOn.mul hu.cont, fun Q' h1 h2 h3 => ?_,
    ⟨fun X => Real.exp (μ * X.2) • Du X, hmc.continuousOn.smul hDc,
      fun X hX => (hDd X hX).const_mul (Real.exp (μ * X.2)), fun X hX => ?_⟩⟩
  · have hQI : Q' ⊆ univ ×ˢ Icc s t := fun X hX => by
      have := h3 (subset_closure hX)
      exact ⟨trivial, this.2.1.le, this.2.2.le⟩
    obtain ⟨vt, vx, vxx, hW, heq⟩ :=
      Ch02Eig.strongSol_timeMul hQI (contDiff_exp_mul μ) (hu.strong Q' h1 h2 h3)
    refine ⟨vt, vx, vxx, hW, ?_⟩
    filter_upwards [heq] with X hX
    rw [(hasDerivAt_exp_mul μ X.2).deriv] at hX
    linear_combination hX
  · have h := hBc X hX
    simp only [smul_apply, smul_eq_mul]
    linear_combination Real.exp (μ * X.2) * h

variable {lam Λ k : ℝ}

/-- The maximum-principle hypotheses for `c + μ` with `k' = 0`, when `c ≤ −μ`, `μ ≥ 0`. -/
theorem evolHyp_addC (H : EvolHyp Ω lam Λ k a b p c p0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hc : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), c X ≤ -μ) :
    EvolHyp Ω lam (Λ + μ) 0 a b p (fun X => c X + μ) p0 where
  hN := H.hN
  hΩ := H.hΩ
  hlam := H.hlam
  hco := by
    refine ⟨H.hco.hell, fun X hX => ?_, H.hco.ham, H.hco.hbm⟩
    obtain ⟨h1, h2, h3⟩ := H.hco.hbd X hX
    refine ⟨fun i j => (h1 i j).trans (by linarith), h2.trans (by linarith), ?_⟩
    calc |c X + μ| ≤ |c X| + |μ| := abs_add_le _ _
      _ ≤ Λ + μ := by rw [abs_of_nonneg hμ]; linarith
  hk := le_rfl
  hck X hX := by have := hc X hX; linarith
  hobl := H.hobl

/-- **Exponential decay**: for `c ≤ −μ` (`μ ≥ 0`), `|u(·, s)| ≤ M` gives
`|u(·, t')| ≤ e^{−μ(t' − s)} M` on `Ω̄ × [s, t]`. -/
theorem abs_le_decay (H : EvolHyp Ω lam Λ k a b p c p0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hc : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), c X ≤ -μ) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsEvolSol Ω a b p c p0 s t u) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ x ∈ closure Ω, |u (x, s)| ≤ M) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, |u (x, t')| ≤ Real.exp (-μ * (t' - s)) * M := by
  intro x hx t' ht'
  have hes := Real.exp_pos (μ * s)
  have h := (isEvolSol_expMul μ hu).abs_le (evolHyp_addC H hμ hc) (M := Real.exp (μ * s) * M)
    (mul_nonneg hes.le hM) (fun y hy => by
      rw [abs_mul, abs_of_pos hes]
      exact mul_le_mul_of_nonneg_left (h0 y hy) hes.le) x hx t' ht'
  rw [zero_mul, Real.exp_zero, one_mul, abs_mul, abs_of_pos (Real.exp_pos _)] at h
  have e : Real.exp (-μ * (t' - s)) = Real.exp (μ * s) * (Real.exp (μ * t'))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  rw [e, mul_comm (Real.exp (μ * s)), mul_assoc, le_inv_mul_iff₀ (Real.exp_pos _)]
  exact h

/-- **Periodic class solutions vanish** for `c ≤ −μ`, `μ > 0`: a class solution on `[s, t]`,
`s < t`, with `u(·, t) = u(·, s)` on a compact `Ω̄` is `0` on `Ω̄ × [s, t]`. -/
theorem eq_zero_of_periodic_decay (H : EvolHyp Ω lam Λ k a b p c p0) {μ : ℝ} (hμ : 0 < μ)
    (hc : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), c X ≤ -μ) (hK : IsCompact (closure Ω)) (hst : s < t)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsEvolSol Ω a b p c p0 s t u)
    (hper : ∀ x ∈ closure Ω, u (x, t) = u (x, s)) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, u (x, t') = 0 := by
  have hc0 : ContinuousOn (fun x => |u (x, s)|) (closure Ω) :=
    continuous_abs.comp_continuousOn (hu.cont.comp
      (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, le_rfl, hst.le⟩)
  -- the initial value vanishes
  have h0 : ∀ x ∈ closure Ω, |u (x, s)| ≤ 0 := by
    rcases (closure Ω).eq_empty_or_nonempty with he | hne
    · intro x hx; rw [he] at hx; exact absurd hx (Set.notMem_empty x)
    obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne hc0
    have hM : ∀ x ∈ closure Ω, |u (x, s)| ≤ |u (x₀, s)| := fun x hx => hmax hx
    have hd := abs_le_decay H hμ.le hc hu (abs_nonneg _) hM x₀ hx₀ t ⟨hst.le, le_rfl⟩
    rw [hper x₀ hx₀] at hd
    have he : Real.exp (-μ * (t - s)) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith)
    have hz : |u (x₀, s)| ≤ 0 := by nlinarith [abs_nonneg (u (x₀, s))]
    exact fun x hx => (hM x hx).trans hz
  intro x hx t' ht'
  have h := abs_le_decay H hμ.le hc hu le_rfl h0 x hx t' ht'
  rw [mul_zero] at h
  exact abs_nonpos_iff.1 h

variable {hN : 0 < N} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
  {q T : ℝ} [CompactSpace (closure Ω)]

/-- `‖Φ_T u₀‖ ≤ e^{−μT} ‖u₀‖` on the liftable initial values, for `c ≤ −μ`. -/
theorem norm_liftOp_le_decay
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hc : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), c X ≤ -μ) (u₀ : liftSet Ω β γ q T) :
    ‖liftOp S u₀‖ ≤ Real.exp (-μ * T) * ‖u₀‖ := by
  obtain ⟨_, _, _, _, _, U, -, -, -, -, -, -, hsol, h0, -, -⟩ := S.lift_solution u₀.2
  refine (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).2
    fun x => ?_
  rw [liftOp_apply S u₀ hsol (fun x => h0 x) x, Real.norm_eq_abs]
  have h := abs_le_decay S.evol hμ hc hsol (norm_nonneg u₀) (fun y hy => by
    have := h0 ⟨y, hy⟩
    simp only at this
    rw [this]
    exact (Real.norm_eq_abs _).symm.le.trans
      (ContinuousMap.norm_coe_le_norm (u₀ : C(closure Ω, ℝ)) _)) x.1 x.2 T
    ⟨S.hT.le, le_rfl⟩
  simpa using h

/-- `‖Φ_T y‖ ≤ e^{−μT} ‖y‖` on `X = closure (liftSet …)`, for `c ≤ −μ`. -/
theorem norm_periodOp_le_decay
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hc : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), c X ≤ -μ) (y : absSpace (liftSet Ω β γ q T)) :
    ‖periodOp S y‖ ≤ Real.exp (-μ * T) * ‖y‖ :=
  norm_absExt_le (norm_liftOp_le_decay S hμ hc) y

/-- **The period map on `X` is a contraction**: `‖Φ_T‖ ≤ e^{−μT}` for `c ≤ −μ`. -/
theorem norm_periodOpX_le_decay
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0)
    (S₂ : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q (2 * T) lam Λ k a b p c p0)
    (hβper : ∀ i (s : ℝ) (y : Fin N → ℝ), β i (s + T, y) = β i (s, y))
    (hγper : ∀ (s : ℝ) (y : Fin N → ℝ), γ (s + T, y) = γ (s, y)) {μ : ℝ} (hμ : 0 ≤ μ)
    (hc : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), c X ≤ -μ) :
    ‖periodOpX S S₂ hβper hγper‖ ≤ Real.exp (-μ * T) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun y =>
    norm_periodOp_le_decay S hμ hc y

/-- **Periodicity equation for a contraction**: `u₀ − Φ u₀ = y` is solvable, with
`‖u₀‖ ≤ (1 − r)⁻¹ ‖y‖`. -/
theorem exists_sub_eq_of_norm_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Φ : E →L[ℝ] E} {r : ℝ} (hΦ : ‖Φ‖ ≤ r) (hr : r < 1) (y : E) :
    ∃ u₀ : E, u₀ - Φ u₀ = y ∧ ‖u₀‖ ≤ (1 - r)⁻¹ * ‖y‖ := by
  set U := Units.oneSub Φ (hΦ.trans_lt hr)
  set u₀ := (↑U⁻¹ : E →L[ℝ] E) y
  have h1 : u₀ - Φ u₀ = y := by
    have h : ((U : E →L[ℝ] E) * ↑U⁻¹) y = y := by rw [Units.mul_inv]; rfl
    rw [Units.val_oneSub, mul_apply_eq_comp, sub_apply,
      one_apply_eq_self] at h
    exact h
  refine ⟨u₀, h1, ?_⟩
  have h2 : ‖u₀‖ ≤ ‖y‖ + r * ‖u₀‖ := by
    calc ‖u₀‖ = ‖y + Φ u₀‖ := by rw [← h1, sub_add_cancel]
      _ ≤ ‖y‖ + ‖Φ u₀‖ := norm_add_le _ _
      _ ≤ ‖y‖ + r * ‖u₀‖ := by
        gcongr
        exact (Φ.le_opNorm u₀).trans (mul_le_mul_of_nonneg_right hΦ (norm_nonneg _))
  rw [inv_mul_eq_div, le_div_iff₀' (by linarith : (0 : ℝ) < 1 - r)]
  linarith

/-- **Uniqueness for a contraction**: `u₀ = Φ u₀` forces `u₀ = 0`. -/
theorem eq_zero_of_sub_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E →L[ℝ] E} {r : ℝ} (hΦ : ‖Φ‖ ≤ r) (hr : r < 1) {u₀ : E} (h : u₀ - Φ u₀ = 0) :
    u₀ = 0 := by
  have h1 : u₀ = Φ u₀ := sub_eq_zero.1 h
  have h2 : ‖u₀‖ ≤ r * ‖u₀‖ := by
    calc ‖u₀‖ = ‖Φ u₀‖ := by rw [← h1]
      _ ≤ ‖Φ‖ * ‖u₀‖ := Φ.le_opNorm u₀
      _ ≤ r * ‖u₀‖ := mul_le_mul_of_nonneg_right hΦ (norm_nonneg _)
  have h3 : ‖u₀‖ = 0 := by
    have := norm_nonneg u₀
    nlinarith
  exact norm_eq_zero.1 h3

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
