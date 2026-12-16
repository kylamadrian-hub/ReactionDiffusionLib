/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.Weighted
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# The `sup |u|` bound for the oblique derivative problem when `c ≤ 0` and `γ > 0`

Gilbarg–Trudinger, §6.7, proof of Theorem 6.31 (pp. 128–129). Let `L` be strictly elliptic with
`‖b‖ ≤ B` and `c ≤ 0` in a bounded open set `Ω ⊆ B_R(0)`, and let `N u = γ u + β · Du` with
`γ ≥ γ₀ > 0`, `‖β‖ ≤ B_β` and `β` pointing out of `Ω`. Then
`sup_Ω |u| ≤ C (sup_Ω |L u| + sup_{∂Ω} |N u|)` with `C` depending only on
`λ, B, B_β, γ₀, R`.

GT's weight is `w = c₁ - c₂ e^{μ x₁}`. We take `w = C₁ - e^{α x₁}` with `α = B / λ + 1` and `C₁`
large; then `L w ≤ -α λ e^{-α R}` in `Ω` and `γ w + β · Dw ≥ γ₀` on `∂Ω`, and the weighted
maximum principle `ReactionDiffusionLib.ObliqueProblem.abs_le_mul_max_of_weight` applies.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.exists_abs_le_of_gamma_pos`: the estimate, with `β`
  outward in the sense that `z - t β(z) ∈ Ω` for small `t > 0`.
* `ReactionDiffusionLib.ObliqueProblem.exists_abs_le_of_gamma_pos_of_isC2AlphaDomain`: the same
  on a `C^{2,α}` domain with `β · ν > 0`, `ν` the outward unit normal.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Filter Topology Metric TauCeti.PDE
open scoped InnerProductSpace NNReal

variable {n : ℕ}

/-- **Gilbarg–Trudinger, proof of Theorem 6.31 (p. 129): the bound on `sup |u|`.** Given
`λ > 0`, `B, B_β ≥ 0`, `γ₀ > 0` and `R`, there is `C > 0` such that the following holds. Let
`Ω ⊆ ℝⁿ` (`n ≥ 1`) be open with `‖x‖ ≤ R` on `Ω`; let `λ |ξ|² ≤ aⁱʲ ξᵢ ξⱼ`, `‖b‖ ≤ B` and `c ≤ 0`
in `Ω`; let `γ ≥ γ₀` and `‖β‖ ≤ B_β` on `∂Ω`, with `z - t β(z) ∈ Ω` for all small `t > 0` at every
`z ∈ ∂Ω`. If `u ∈ C(Ω̄) ∩ C²(Ω)` has gradient extension `Du ∈ C(Ω̄)`, `|L u| ≤ F` in `Ω` and
`|γ u + Du · β| ≤ Φ` on `∂Ω`, then `|u| ≤ C (F + Φ)` on `Ω̄`. -/
theorem exists_abs_le_of_gamma_pos (hn : 0 < n) {lam B Bβ γ₀ R : ℝ} (hlam : 0 < lam)
    (hB : 0 ≤ B) (hBβ : 0 ≤ Bβ) (hγ₀ : 0 < γ₀) :
    ∃ C > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
      {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
      {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
      {c γ u : EuclideanSpace ℝ (Fin n) → ℝ}
      {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {F Φ : ℝ},
      IsOpen Ω → (∀ x ∈ Ω, ‖x‖ ≤ R) →
      (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ x ∈ Ω, ‖b x‖ ≤ B) → (∀ x ∈ Ω, c x ≤ 0) →
      (∀ z ∈ frontier Ω, ‖β z‖ ≤ Bβ) → (∀ z ∈ frontier Ω, γ₀ ≤ γ z) →
      (∀ z ∈ frontier Ω, ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, z - t • β z ∈ Ω) →
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      ContinuousOn Du (closure Ω) → EqOn Du (fderiv ℝ u) Ω →
      0 ≤ F → 0 ≤ Φ →
      (∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ F) →
      (∀ z ∈ frontier Ω, |γ z * u z + Du z (β z)| ≤ Φ) →
      ∀ x ∈ closure Ω, |u x| ≤ C * (F + Φ) := by
  set α : ℝ := B / lam + 1 with hα
  have hαpos : 0 < α := by positivity
  set E0 : ℝ := Real.exp (α * R) with hE0
  set C₁ : ℝ := E0 * (1 + α * Bβ / γ₀) + 1 with hC₁
  set m : ℝ := α * lam * Real.exp (-(α * R)) with hm
  have hmpos : 0 < m := by positivity
  have hE0pos : 0 < E0 := Real.exp_pos _
  have hC₁E0 : E0 + 1 ≤ C₁ := by
    have : 0 ≤ E0 * (α * Bβ / γ₀) := by positivity
    rw [hC₁]; nlinarith
  refine ⟨C₁ * (1 / m + 1 / γ₀), by positivity, ?_⟩
  intro Ω a b β c γ u Du F Φ hΩ hR hell hb hc hβ hγ hdir hu hu2 hDu hDuEq hF0 hΦ0 hF hΦ
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1 with he
  have hen : ‖e‖ = 1 := by simp [he]
  set Ex : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Real.exp (α * ⟪e, y⟫_ℝ) with hEx
  set w : EuclideanSpace ℝ (Fin n) → ℝ := (fun _ ↦ C₁) + (-1 : ℝ) • Ex with hw
  have hwapp : ∀ y, w y = C₁ - Ex y := fun y ↦ by simp [hw]; ring
  have hExd : ContDiff ℝ 2 Ex := (TauCeti.contDiff_exp_inner α e).of_le (by simp)
  have hwd : ContDiff ℝ 2 w :=
    contDiff_const.add (hExd.const_smul (-1 : ℝ) : ContDiff ℝ 2 fun y ↦ (-1 : ℝ) • Ex y)
  -- bounds on `⟪e, x⟫` and on the exponential over `Ω̄`
  have hRcl : ∀ x ∈ closure Ω, ‖x‖ ≤ R := fun x hx ↦ by
    have hsub : closure Ω ⊆ closedBall 0 R :=
      closure_minimal (fun y hy ↦ by simpa using hR y hy) isClosed_closedBall
    simpa using hsub hx
  have hinner : ∀ x ∈ closure Ω, |⟪e, x⟫_ℝ| ≤ R := fun x hx ↦
    (abs_real_inner_le_norm e x).trans (by rw [hen, one_mul]; exact hRcl x hx)
  have hExup : ∀ x ∈ closure Ω, Ex x ≤ E0 := fun x hx ↦ by
    simp only [hEx, hE0]
    exact Real.exp_le_exp.2 (by nlinarith [(abs_le.1 (hinner x hx)).2])
  have hExlow : ∀ x ∈ closure Ω, Real.exp (-(α * R)) ≤ Ex x := fun x hx ↦ by
    simp only [hEx]
    exact Real.exp_le_exp.2 (by nlinarith [(abs_le.1 (hinner x hx)).1])
  have hwpos : ∀ x ∈ closure Ω, 0 < w x := fun x hx ↦ by
    rw [hwapp]; linarith [hExup x hx]
  have hwle : ∀ x ∈ closure Ω, w x ≤ C₁ := fun x hx ↦ by
    rw [hwapp]; linarith [(Real.exp_pos (α * ⟪e, x⟫_ℝ) : 0 < Ex x)]
  -- `L w ≤ -m`
  have hLw : ∀ x ∈ Ω, nonDivergenceOp a b c w x ≤ -m := by
    intro x hx
    have hA : ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ :=
      fun ξ ↦ by rw [toQuadraticForm'_eq_sum]; exact hell x hx ξ
    have hbar := mul_exp_le_sum_mul_fderiv_fderiv_add_fderiv_exp_inner hlam hA hen (hb x hx) x
    have hsplit := nonDivergenceOp_add_smul (a := a) (b := b) (c := c) (x := x)
      (contDiff_const (c := C₁)).contDiffAt hExd.contDiffAt (-1)
    rw [hw, hsplit, nonDivergenceOp_const, nonDivergenceOp_apply]
    have hcx := hc x hx
    have hxcl := subset_closure hx
    have hlow := hExlow x hxcl
    have hup := hExup x hxcl
    simp only [hEx, hα] at hbar hlow hup ⊢
    set X := Real.exp ((B / lam + 1) * ⟪e, x⟫_ℝ)
    have hcw : c x * C₁ - c x * X ≤ 0 := by nlinarith
    have hm' : m ≤ (B / lam + 1) * lam * X := by
      rw [hm, hα]
      exact mul_le_mul_of_nonneg_left hlow (by positivity)
    linarith
  -- `γ w + Dw · β ≥ γ₀`
  have hNw : ∀ z ∈ frontier Ω, γ₀ ≤ γ z * w z + fderiv ℝ w z (β z) := by
    intro z hz
    have hzcl : z ∈ closure Ω := frontier_subset_closure hz
    have hDw : fderiv ℝ w z (β z) = -(Ex z * (α * ⟪e, β z⟫_ℝ)) := by
      have hExz : DifferentiableAt ℝ Ex z := hExd.differentiable (by norm_num) z
      rw [hw, fderiv_add (differentiableAt_const _) (hExz.const_smul _),
        fderiv_const_smul hExz]
      simp [hEx, TauCeti.fderiv_exp_inner_apply]
    rw [hDw, hwapp]
    have hβe : ⟪e, β z⟫_ℝ ≤ Bβ :=
      (real_inner_le_norm e (β z)).trans (by rw [hen, one_mul]; exact hβ z hz)
    have hExpos : 0 < Ex z := Real.exp_pos _
    have hup := hExup z hzcl
    have hγz := hγ z hz
    have h1 : γ₀ * (C₁ - Ex z) ≤ γ z * (C₁ - Ex z) :=
      mul_le_mul_of_nonneg_right hγz (by linarith)
    have h2 : Ex z * (α * ⟪e, β z⟫_ℝ) ≤ E0 * (α * Bβ) := by
      have : α * ⟪e, β z⟫_ℝ ≤ α * Bβ := mul_le_mul_of_nonneg_left hβe hαpos.le
      calc Ex z * (α * ⟪e, β z⟫_ℝ) ≤ Ex z * (α * Bβ) :=
            mul_le_mul_of_nonneg_left this hExpos.le
        _ ≤ E0 * (α * Bβ) := mul_le_mul_of_nonneg_right hup (by positivity)
    have h3 : γ₀ * (C₁ - E0) = E0 * (α * Bβ) + γ₀ := by
      rw [hC₁]; field_simp; ring
    nlinarith
  have hell0 : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j :=
    fun x hx ξ ↦ le_trans (by positivity) (hell x hx ξ)
  have hΩb : Bornology.IsBounded Ω :=
    (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R)).subset
      fun y hy ↦ by simpa using hR y hy
  intro x hx
  have hmain := abs_le_mul_max_of_weight hΩ hΩb hell0 hdir hwd hwpos hmpos hγ₀ hLw hNw hu hu2
    hDu hDuEq hF0 hF hΦ x hx
  have hmax : max (F / m) (Φ / γ₀) ≤ F / m + Φ / γ₀ :=
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  have hK0 : 0 ≤ max (F / m) (Φ / γ₀) := le_max_of_le_left (by positivity)
  calc |u x| ≤ w x * max (F / m) (Φ / γ₀) := hmain
    _ ≤ C₁ * (F / m + Φ / γ₀) :=
        mul_le_mul (hwle x hx) hmax hK0 (by linarith [hC₁E0])
    _ ≤ C₁ * (1 / m + 1 / γ₀) * (F + Φ) := by
        have h1 : F / m ≤ (1 / m + 1 / γ₀) * F := by
          rw [add_mul, div_eq_mul_one_div F m, mul_comm F]
          exact le_add_of_nonneg_right (by positivity)
        have h2 : Φ / γ₀ ≤ (1 / m + 1 / γ₀) * Φ := by
          rw [add_mul, div_eq_mul_one_div Φ γ₀, mul_comm Φ]
          exact le_add_of_nonneg_left (by positivity)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [hC₁E0])

/-- **Gilbarg–Trudinger, proof of Theorem 6.31 (p. 129), on a `C^{2,α}` domain.** As
`ReactionDiffusionLib.ObliqueProblem.exists_abs_le_of_gamma_pos`, with the outward pointing of
`β` given by `β · ν > 0` on `∂Ω`, `ν = -inwardUnitNormal Ω` the outward unit normal. -/
theorem exists_abs_le_of_gamma_pos_of_isC2AlphaDomain (hn : 0 < n) {α : ℝ≥0}
    {lam B Bβ γ₀ R : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B) (hBβ : 0 ≤ Bβ) (hγ₀ : 0 < γ₀) :
    ∃ C > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
      {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
      {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
      {c γ u : EuclideanSpace ℝ (Fin n) → ℝ}
      {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {F Φ : ℝ},
      IsC2AlphaDomain hn Ω α → (∀ x ∈ Ω, ‖x‖ ≤ R) →
      (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ x ∈ Ω, ‖b x‖ ≤ B) → (∀ x ∈ Ω, c x ≤ 0) →
      (∀ z ∈ frontier Ω, ‖β z‖ ≤ Bβ) → (∀ z ∈ frontier Ω, γ₀ ≤ γ z) →
      (∀ z ∈ frontier Ω, 0 < ⟪β z, -inwardUnitNormal Ω z⟫_ℝ) →
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      ContinuousOn Du (closure Ω) → EqOn Du (fderiv ℝ u) Ω →
      0 ≤ F → 0 ≤ Φ →
      (∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ F) →
      (∀ z ∈ frontier Ω, |γ z * u z + Du z (β z)| ≤ Φ) →
      ∀ x ∈ closure Ω, |u x| ≤ C * (F + Φ) := by
  obtain ⟨C, hC, hmain⟩ := exists_abs_le_of_gamma_pos hn hlam hB hBβ hγ₀ (R := R)
  refine ⟨C, hC, ?_⟩
  intro Ω a b β c γ u Du F Φ hΩ hR hell hb hc hβ hγ hobl hu hu2 hDu hDuEq hF0 hΦ0 hF hΦ
  refine hmain hΩ.isOpen hR hell hb hc hβ hγ (fun z hz ↦ ?_) hu hu2 hDu hDuEq hF0 hΦ0 hF hΦ
  obtain ⟨ε, hε, h⟩ := exists_add_smul_mem_of_isC2AlphaDomain hΩ hz
    (w := -β z) (by simpa [inner_neg_left, inner_neg_right] using hobl z hz)
  exact ⟨ε, hε, fun t ht ↦ by simpa [sub_eq_add_neg, smul_neg] using h t ht⟩

end ReactionDiffusionLib.ObliqueProblem
