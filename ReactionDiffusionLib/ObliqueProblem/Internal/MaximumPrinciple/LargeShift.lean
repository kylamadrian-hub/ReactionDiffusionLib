/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.SecondDerivative
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.Weighted
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# The `sup |u|` bound for the oblique derivative problem with a large shift

Let `ρ ∈ C²` with `Dρ · β ≥ κ > 0` on `∂Ω` (`β` pointing out of `Ω`). With the weight
`w = e^{θ ρ}`, `θ = (G + 1) / κ` where `γ ≥ -G` on `∂Ω`, one has `γ w + β · Dw ≥ w` on `∂Ω`, and
`(L - μ) w ≤ -w` in `Ω` once `μ ≥ μ₀`, where `μ₀` depends only on bounds for `a, b, c` and the
first two derivatives of `ρ`. The weighted maximum principle
`ReactionDiffusionLib.ObliqueProblem.abs_le_mul_max_of_weight` then gives
`sup |u| ≤ C (sup |(L - μ) u| + sup_{∂Ω} |N u|)` for all `μ ≥ μ₀`, with no sign condition on `c`
or `γ`. This is the argument of Gilbarg–Trudinger, proof of Theorem 6.31 (p. 129), with a weight
adapted to a large shift; it is not a statement of GT.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.exists_abs_le_of_large_shift`: `β` outward in the sense
  that `z - t β(z) ∈ Ω` for small `t > 0`.
* `ReactionDiffusionLib.ObliqueProblem.exists_abs_le_of_large_shift_of_isC2AlphaDomain`: the same
  on a `C^{2,α}` domain with `β · ν > 0`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Filter Topology Metric TauCeti.PDE
open scoped InnerProductSpace NNReal

variable {n : ℕ}

/-- **The `sup |u|` bound for a large shift.** Given bounds `Λ, B, C₀, G ≥ 0, κ > 0, K₀, K₁, K₂`,
there are `μ₀` and `C > 0` such that the following holds for every `μ ≥ μ₀`. Let `Ω` be open and
bounded, `a` positive semidefinite with `|aⁱʲ| ≤ Λ`, `‖b‖ ≤ B` and `c ≤ C₀` in `Ω`, `γ ≥ -G` on
`∂Ω`, and `z - t β(z) ∈ Ω` for small `t > 0` at every `z ∈ ∂Ω`. Let `ρ ∈ C²` with `|ρ| ≤ K₀` on
`Ω̄`, `‖Dρ‖ ≤ K₁`, `‖D²ρ‖ ≤ K₂` in `Ω` and `Dρ · β ≥ κ` on `∂Ω`. If `u ∈ C(Ω̄) ∩ C²(Ω)` has
gradient extension `Du ∈ C(Ω̄)`, `|(L - μ) u| ≤ F` in `Ω` and `|γ u + Du · β| ≤ Φ` on `∂Ω`, then
`|u| ≤ C (F + Φ)` on `Ω̄`. -/
theorem exists_abs_le_of_large_shift {Λ B C₀ G κ K₀ K₁ K₂ : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) :
    ∃ μ₀ C : ℝ, 0 < C ∧ ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
      {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
      {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
      {c γ ρ u : EuclideanSpace ℝ (Fin n) → ℝ}
      {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {F Φ μ : ℝ},
      μ₀ ≤ μ → IsOpen Ω → Bornology.IsBounded Ω →
      (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ x ∈ Ω, ∀ i j, |a x i j| ≤ Λ) → (∀ x ∈ Ω, ‖b x‖ ≤ B) → (∀ x ∈ Ω, c x ≤ C₀) →
      (∀ z ∈ frontier Ω, -G ≤ γ z) →
      (∀ z ∈ frontier Ω, ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, z - t • β z ∈ Ω) →
      ContDiff ℝ 2 ρ → (∀ x ∈ closure Ω, |ρ x| ≤ K₀) →
      (∀ x ∈ Ω, ‖fderiv ℝ ρ x‖ ≤ K₁ ∧ ‖fderiv ℝ (fderiv ℝ ρ) x‖ ≤ K₂) →
      (∀ z ∈ frontier Ω, κ ≤ fderiv ℝ ρ z (β z)) →
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      ContinuousOn Du (closure Ω) → EqOn Du (fderiv ℝ u) Ω →
      0 ≤ F → 0 ≤ Φ →
      (∀ x ∈ Ω, |nonDivergenceOp a b (fun y ↦ c y - μ) u x| ≤ F) →
      (∀ z ∈ frontier Ω, |γ z * u z + Du z (β z)| ≤ Φ) →
      ∀ x ∈ closure Ω, |u x| ≤ C * (F + Φ) := by
  set θ : ℝ := (G + 1) / κ with hθ
  have hθpos : 0 < θ := by positivity
  set T : ℝ := (n : ℝ) ^ 2 * (Λ * (θ * K₂ + θ ^ 2 * K₁ ^ 2)) with hT
  set e₀ : ℝ := Real.exp (-(θ * K₀)) with he₀
  have he₀pos : 0 < e₀ := Real.exp_pos _
  refine ⟨C₀ + T + θ * K₁ * B + 1, Real.exp (θ * K₀) * Real.exp (θ * K₀), by positivity, ?_⟩
  intro Ω a b β c γ ρ u Du F Φ μ hμ hΩ hΩb hell ha hb hc hγ hdir hρ hρ0 hρ12 hρβ hu hu2 hDu
    hDuEq hF0 hΦ0 hF hΦ
  set ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ θ * ρ y with hℓ
  set w : EuclideanSpace ℝ (Fin n) → ℝ := Real.exp ∘ ℓ with hw
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have hℓ2 : ContDiff ℝ 2 ℓ := contDiff_const.mul hρ
  have hw2 : ContDiff ℝ 2 w := Real.contDiff_exp.comp hℓ2
  have hDℓ : fderiv ℝ ℓ = fun y ↦ θ • fderiv ℝ ρ y :=
    funext fun y ↦ fderiv_const_mul (hρd y) θ
  have hρ1d : Differentiable ℝ (fderiv ℝ ρ) :=
    (hρ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD2ℓ : ∀ y, fderiv ℝ (fderiv ℝ ℓ) y = θ • fderiv ℝ (fderiv ℝ ρ) y := fun y ↦ by
    rw [hDℓ]; exact fderiv_const_smul (hρ1d y) θ
  have hD1 : ∀ y v, fderiv ℝ w y v = Real.exp (ℓ y) * (θ * fderiv ℝ ρ y v) := fun y v ↦ by
    change fderiv ℝ (fun y ↦ Real.exp (ℓ y)) y v = _
    rw [fderiv_exp (hℓ2.differentiable (by norm_num) y), hDℓ]
    simp
  have hD2 : ∀ y v k, fderiv ℝ (fderiv ℝ w) y v k = Real.exp (ℓ y) *
      (θ * fderiv ℝ ρ y v * (θ * fderiv ℝ ρ y k) + θ * fderiv ℝ (fderiv ℝ ρ) y v k) := by
    intro y v k
    rw [hw, TauCeti.fderiv_fderiv_scalar_comp_apply Real.contDiff_exp.contDiffAt
      hℓ2.contDiffAt v k, hD2ℓ, hDℓ]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Real.deriv_exp, smul_eq_mul,
      smul_apply]
    ring
  have hℓlow : ∀ x ∈ closure Ω, -(θ * K₀) ≤ ℓ x := fun x hx ↦ by
    have := (abs_le.1 (hρ0 x hx)).1
    simp only [hℓ]; nlinarith
  have hℓup : ∀ x ∈ closure Ω, ℓ x ≤ θ * K₀ := fun x hx ↦ by
    have := (abs_le.1 (hρ0 x hx)).2
    simp only [hℓ]; nlinarith
  have hwx : ∀ x, w x = Real.exp (ℓ x) := fun _ ↦ rfl
  have hwpos : ∀ x ∈ closure Ω, 0 < w x := fun x _ ↦ Real.exp_pos _
  have hwlow : ∀ x ∈ closure Ω, e₀ ≤ w x := fun x hx ↦ Real.exp_le_exp.2 (hℓlow x hx)
  have hwup : ∀ x ∈ closure Ω, w x ≤ Real.exp (θ * K₀) := fun x hx ↦
    Real.exp_le_exp.2 (hℓup x hx)
  -- `(L - μ) w ≤ -e₀`
  have hLw : ∀ x ∈ Ω, nonDivergenceOp a b (fun y ↦ c y - μ) w x ≤ -e₀ := by
    intro x hx
    obtain ⟨hK₁, hK₂⟩ := hρ12 x hx
    set E := Real.exp (ℓ x) with hE
    have hEpos : 0 < E := Real.exp_pos _
    have hElow : e₀ ≤ E := hwlow x (subset_closure hx)
    have hq : ∀ i : Fin n, |fderiv ℝ ρ x (EuclideanSpace.single i 1)| ≤ K₁ := fun i ↦ by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ ρ x).le_opNorm _).trans ?_
      simpa using hK₁
    have hP : ∀ i j : Fin n, |fderiv ℝ (fderiv ℝ ρ) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)| ≤ K₂ := fun i j ↦ by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ (fderiv ℝ ρ) x).le_opNorm₂ _ _).trans ?_
      simpa using hK₂
    have hterm : ∀ i j : Fin n, a x i j * (θ * fderiv ℝ ρ x (EuclideanSpace.single i 1) *
        (θ * fderiv ℝ ρ x (EuclideanSpace.single j 1)) + θ * fderiv ℝ (fderiv ℝ ρ) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤
        Λ * (θ * K₂ + θ ^ 2 * K₁ ^ 2) := fun i j ↦ by
      set qi := fderiv ℝ ρ x (EuclideanSpace.single i 1)
      set qj := fderiv ℝ ρ x (EuclideanSpace.single j 1)
      set P := fderiv ℝ (fderiv ℝ ρ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      have hY : |θ * qi * (θ * qj) + θ * P| ≤ θ * K₂ + θ ^ 2 * K₁ ^ 2 := by
        have h1 : |θ * qi * (θ * qj)| ≤ θ ^ 2 * K₁ ^ 2 := by
          rw [show θ * qi * (θ * qj) = θ ^ 2 * (qi * qj) by ring, abs_mul, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < θ ^ 2), sq K₁]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hq i) (hq j) (abs_nonneg _)
            ((abs_nonneg _).trans (hq i))) (by positivity)
        have h2 : |θ * P| ≤ θ * K₂ := by
          rw [abs_mul, abs_of_pos hθpos]; gcongr; exact hP i j
        calc _ ≤ |θ * qi * (θ * qj)| + |θ * P| := abs_add_le _ _
          _ ≤ _ := by linarith
      have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (ha x hx i j)
      calc _ ≤ |a x i j * (θ * qi * (θ * qj) + θ * P)| := le_abs_self _
        _ = |a x i j| * |θ * qi * (θ * qj) + θ * P| := abs_mul _ _
        _ ≤ Λ * (θ * K₂ + θ ^ 2 * K₁ ^ 2) :=
          mul_le_mul (ha x hx i j) hY (abs_nonneg _) hΛ
    have hS : ∑ i, ∑ j, a x i j * (θ * fderiv ℝ ρ x (EuclideanSpace.single i 1) *
        (θ * fderiv ℝ ρ x (EuclideanSpace.single j 1)) + θ * fderiv ℝ (fderiv ℝ ρ) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤ T := by
      calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, Λ * (θ * K₂ + θ ^ 2 * K₁ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = T := by simp [hT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hbq : fderiv ℝ ρ x (b x) ≤ K₁ * B := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ ρ x).le_opNorm _).trans
        (mul_le_mul hK₁ (hb x hx) (norm_nonneg _) ((norm_nonneg _).trans hK₁))
    rw [nonDivergenceOp_apply]
    simp only [hD2, hD1, hwx]
    have hsum : ∑ i, ∑ j, a x i j * (E * (θ * fderiv ℝ ρ x (EuclideanSpace.single i 1) *
        (θ * fderiv ℝ ρ x (EuclideanSpace.single j 1)) + θ * fderiv ℝ (fderiv ℝ ρ) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
        E * ∑ i, ∑ j, a x i j * (θ * fderiv ℝ ρ x (EuclideanSpace.single i 1) *
        (θ * fderiv ℝ ρ x (EuclideanSpace.single j 1)) + θ * fderiv ℝ (fderiv ℝ ρ) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    have hcx := hc x hx
    have hθbq : θ * fderiv ℝ ρ x (b x) ≤ θ * (K₁ * B) := mul_le_mul_of_nonneg_left hbq hθpos.le
    have hbr : ∑ i, ∑ j, a x i j * (θ * fderiv ℝ ρ x (EuclideanSpace.single i 1) *
        (θ * fderiv ℝ ρ x (EuclideanSpace.single j 1)) + θ * fderiv ℝ (fderiv ℝ ρ) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        θ * fderiv ℝ ρ x (b x) + (c x - μ) ≤ -1 := by linarith
    nlinarith
  -- `γ w + Dw · β ≥ e₀`
  have hNw : ∀ z ∈ frontier Ω, e₀ ≤ γ z * w z + fderiv ℝ w z (β z) := by
    intro z hz
    rw [hD1, hwx]
    have hθκ : θ * κ = G + 1 := by rw [hθ]; field_simp
    have h1 : θ * κ ≤ θ * fderiv ℝ ρ z (β z) := mul_le_mul_of_nonneg_left (hρβ z hz) hθpos.le
    have h2 := hγ z hz
    have h3 := hwlow z (frontier_subset_closure hz)
    rw [hwx] at h3
    have hEpos := Real.exp_pos (ℓ z)
    nlinarith
  intro x hx
  have hmain := abs_le_mul_max_of_weight hΩ hΩb hell hdir hw2 hwpos he₀pos he₀pos hLw hNw hu hu2
    hDu hDuEq hF0 hF hΦ x hx
  have hinv : 1 / e₀ = Real.exp (θ * K₀) := by rw [he₀, Real.exp_neg, one_div, inv_inv]
  have hmax : max (F / e₀) (Φ / e₀) ≤ (F + Φ) * Real.exp (θ * K₀) := by
    rw [← hinv, mul_one_div]
    exact max_le (div_le_div_of_nonneg_right (by linarith) he₀pos.le)
      (div_le_div_of_nonneg_right (by linarith) he₀pos.le)
  calc |u x| ≤ w x * max (F / e₀) (Φ / e₀) := hmain
    _ ≤ Real.exp (θ * K₀) * ((F + Φ) * Real.exp (θ * K₀)) :=
        mul_le_mul (hwup x hx) hmax (le_max_of_le_left (by positivity)) (Real.exp_pos _).le
    _ = Real.exp (θ * K₀) * Real.exp (θ * K₀) * (F + Φ) := by ring

/-- **The `sup |u|` bound for a large shift on a `C^{2,α}` domain.** As
`ReactionDiffusionLib.ObliqueProblem.exists_abs_le_of_large_shift`, with the outward pointing of
`β` given by `β · ν > 0` on `∂Ω`, `ν = -inwardUnitNormal Ω` the outward unit normal. -/
theorem exists_abs_le_of_large_shift_of_isC2AlphaDomain (hn : 0 < n) {α : ℝ≥0}
    {Λ B C₀ G κ K₀ K₁ K₂ : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) :
    ∃ μ₀ C : ℝ, 0 < C ∧ ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
      {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
      {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
      {c γ ρ u : EuclideanSpace ℝ (Fin n) → ℝ}
      {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {F Φ μ : ℝ},
      μ₀ ≤ μ → IsC2AlphaDomain hn Ω α →
      (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ x ∈ Ω, ∀ i j, |a x i j| ≤ Λ) → (∀ x ∈ Ω, ‖b x‖ ≤ B) → (∀ x ∈ Ω, c x ≤ C₀) →
      (∀ z ∈ frontier Ω, -G ≤ γ z) →
      (∀ z ∈ frontier Ω, 0 < ⟪β z, -inwardUnitNormal Ω z⟫_ℝ) →
      ContDiff ℝ 2 ρ → (∀ x ∈ closure Ω, |ρ x| ≤ K₀) →
      (∀ x ∈ Ω, ‖fderiv ℝ ρ x‖ ≤ K₁ ∧ ‖fderiv ℝ (fderiv ℝ ρ) x‖ ≤ K₂) →
      (∀ z ∈ frontier Ω, κ ≤ fderiv ℝ ρ z (β z)) →
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      ContinuousOn Du (closure Ω) → EqOn Du (fderiv ℝ u) Ω →
      0 ≤ F → 0 ≤ Φ →
      (∀ x ∈ Ω, |nonDivergenceOp a b (fun y ↦ c y - μ) u x| ≤ F) →
      (∀ z ∈ frontier Ω, |γ z * u z + Du z (β z)| ≤ Φ) →
      ∀ x ∈ closure Ω, |u x| ≤ C * (F + Φ) := by
  obtain ⟨μ₀, C, hC, hmain⟩ := exists_abs_le_of_large_shift (n := n) (Λ := Λ) (B := B)
    (C₀ := C₀) (K₀ := K₀) (K₁ := K₁) (K₂ := K₂) hG hκ
  refine ⟨μ₀, C, hC, ?_⟩
  intro Ω a b β c γ ρ u Du F Φ μ hμ hΩ hell ha hb hc hγ hobl hρ hρ0 hρ12 hρβ hu hu2 hDu hDuEq
    hF0 hΦ0 hF hΦ
  refine hmain hμ hΩ.isOpen hΩ.isBounded hell ha hb hc hγ (fun z hz ↦ ?_) hρ hρ0 hρ12 hρβ hu
    hu2 hDu hDuEq hF0 hΦ0 hF hΦ
  obtain ⟨ε, hε, h⟩ := exists_add_smul_mem_of_isC2AlphaDomain hΩ hz
    (w := -β z) (by simpa [inner_neg_left, inner_neg_right] using hobl z hz)
  exact ⟨ε, hε, fun t ht ↦ by simpa [sub_eq_add_neg, smul_neg] using h t ht⟩

end ReactionDiffusionLib.ObliqueProblem
