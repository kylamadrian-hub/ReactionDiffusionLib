/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.ObliqueWeight

/-!
# The `sup |u|` bound and uniqueness for a large shift, either sign of `β · ν`

On a `C^{2,α}` domain, for `μ ≥ μ₀` every `u ∈ C(Ω̄) ∩ C²(Ω)` with a continuous gradient
extension satisfies `sup |u| ≤ C (sup |(L - μ) u| + sup_{∂Ω} |γ u + β · Du|)`, provided
`|β · ν| ≥ κ` on `∂Ω` (either sign); `μ₀` and `C` depend only on `Ω`, `κ` and a common bound `M`
for the coefficients. At each boundary point `β` and `γ` are multiplied by the sign of `β · ν`,
which turns `|β · ν| ≥ κ` into `β · ν ≥ κ` and leaves `|γ u + β · Du|` unchanged; the bound is
then `ReactionDiffusionLib.ObliqueProblem.exists_abs_le_of_large_shift_on_isC2AlphaDomain`.
Uniqueness for `μ ≥ μ₀` follows by applying the bound to the difference of two solutions.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.LargeShift.exists_abs_le_of_abs_inner`.
* `ReactionDiffusionLib.ObliqueProblem.LargeShift.exists_eqOn_of_abs_inner`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.LargeShift

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace

variable {n : ℕ}

/-- A bound `|g| ≤ M` on `Ω` extends to `Ω̄` for `g` continuous on `Ω̄`. -/
theorem abs_le_of_continuousOn_closure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hg : ContinuousOn g (closure Ω))
    (hM : ∀ x ∈ Ω, |g x| ≤ M) : ∀ z ∈ closure Ω, |g z| ≤ M := by
  intro z hz
  have h1 : g '' closure Ω ⊆ closure (g '' Ω) := hg.image_closure
  have h2 : closure (g '' Ω) ⊆ Icc (-M) M :=
    closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact abs_le.1 (hM x hx)) isClosed_Icc
  exact abs_le.2 (h2 (h1 ⟨z, hz, rfl⟩))

/-- **The `sup |u|` bound for a large shift, `|β · ν| ≥ κ`.** On a `C^{2,α}` domain, given
`M ≥ 0` and `κ > 0` there are `μ₀` and `C > 0` such that for `μ ≥ μ₀`: if `a` is positive
semidefinite, `|aⁱʲ|, ‖b‖, c ≤ M` in `Ω`, `|γ| ≤ M` and `|β · ν| ≥ κ` on `∂Ω`, and
`u ∈ C(Ω̄) ∩ C²(Ω)` has gradient extension `Du ∈ C(Ω̄)` with `|(L - μ) u| ≤ F` in `Ω` and
`|γ u + Du · β| ≤ Φ` on `∂Ω`, then `|u| ≤ C (F + Φ)` on `Ω̄`. -/
theorem exists_abs_le_of_abs_inner {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) {M κ : ℝ} (hM : 0 ≤ M) (hκ : 0 < κ) :
    ∃ μ₀ C : ℝ, 0 < C ∧ ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
      {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
      {c γ u : EuclideanSpace ℝ (Fin n) → ℝ}
      {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {F Φ μ : ℝ},
      μ₀ ≤ μ →
      (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ x ∈ Ω, ∀ i j, |a x i j| ≤ M) → (∀ x ∈ Ω, ‖b x‖ ≤ M) → (∀ x ∈ Ω, c x ≤ M) →
      (∀ z ∈ frontier Ω, |γ z| ≤ M) →
      (∀ z ∈ frontier Ω, κ ≤ |⟪β z, -inwardUnitNormal Ω z⟫_ℝ|) →
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      ContinuousOn Du (closure Ω) → EqOn Du (fderiv ℝ u) Ω →
      0 ≤ F → 0 ≤ Φ →
      (∀ x ∈ Ω, |nonDivergenceOp a b (fun y ↦ c y - μ) u x| ≤ F) →
      (∀ z ∈ frontier Ω, |γ z * u z + Du z (β z)| ≤ Φ) →
      ∀ x ∈ closure Ω, |u x| ≤ C * (F + Φ) := by
  obtain ⟨μ₀, C, hC, hmain⟩ := exists_abs_le_of_large_shift_on_isC2AlphaDomain hΩ
    (Λ := M) (B := M) (C₀ := M) hM hκ
  refine ⟨μ₀, C, hC, ?_⟩
  intro a b β c γ u Du F Φ μ hμ hell ha hb hc hγ hβ hu hu2 hDu hDuEq hF0 hΦ0 hF hΦ
  let s : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ if 0 ≤ ⟪β z, -inwardUnitNormal Ω z⟫_ℝ then 1 else -1
  have hs : ∀ z, |s z| = 1 := fun z ↦ by dsimp only [s]; split_ifs <;> simp
  refine hmain (β := fun z ↦ s z • β z) (γ := fun z ↦ s z * γ z) hμ hell ha hb hc
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) hu hu2 hDu hDuEq hF0 hΦ0 hF (fun z hz ↦ ?_)
  · have h := hγ z hz
    have : |s z * γ z| ≤ M := by rw [abs_mul, hs, one_mul]; exact h
    exact (abs_le.1 this).1
  · rw [real_inner_smul_left]
    have h := hβ z hz
    dsimp only [s]
    split_ifs with h0
    · rw [abs_of_nonneg h0] at h; linarith
    · rw [abs_of_neg (not_le.1 h0)] at h; linarith
  · rw [map_smul, smul_eq_mul, mul_assoc, ← mul_add, abs_mul, hs, one_mul]
    exact hΦ z hz

/-- **Uniqueness for a large shift, `|β · ν| ≥ κ`.** With `μ₀` from
`ReactionDiffusionLib.ObliqueProblem.LargeShift.exists_abs_le_of_abs_inner`, for `μ ≥ μ₀` two
solutions in `C(Ω̄) ∩ C²(Ω)` (with continuous gradient extensions) of `(L - μ) u = f` in `Ω`,
`γ u + β · Du = φ` on `∂Ω` agree on `Ω̄`. -/
theorem exists_eqOn_of_abs_inner {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) {M κ : ℝ} (hM : 0 ≤ M) (hκ : 0 < κ) :
    ∃ μ₀ : ℝ, ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
      {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
      {c γ f φ u v : EuclideanSpace ℝ (Fin n) → ℝ}
      {Du Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {μ : ℝ},
      μ₀ ≤ μ →
      (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ x ∈ Ω, ∀ i j, |a x i j| ≤ M) → (∀ x ∈ Ω, ‖b x‖ ≤ M) → (∀ x ∈ Ω, c x ≤ M) →
      (∀ z ∈ frontier Ω, |γ z| ≤ M) →
      (∀ z ∈ frontier Ω, κ ≤ |⟪β z, -inwardUnitNormal Ω z⟫_ℝ|) →
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      ContinuousOn Du (closure Ω) → EqOn Du (fderiv ℝ u) Ω →
      ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
      ContinuousOn Dv (closure Ω) → EqOn Dv (fderiv ℝ v) Ω →
      (∀ x ∈ Ω, nonDivergenceOp a b (fun y ↦ c y - μ) u x = f x) →
      (∀ z ∈ frontier Ω, Du z (β z) + γ z * u z = φ z) →
      (∀ x ∈ Ω, nonDivergenceOp a b (fun y ↦ c y - μ) v x = f x) →
      (∀ z ∈ frontier Ω, Dv z (β z) + γ z * v z = φ z) →
      EqOn v u (closure Ω) := by
  obtain ⟨μ₀, C, -, hmain⟩ := exists_abs_le_of_abs_inner hΩ hM hκ
  refine ⟨μ₀, ?_⟩
  intro a b β c γ f φ u v Du Dv μ hμ hell ha hb hc hγ hβ hu hu2 hDu hDuEq hv hv2 hDv hDvEq
    hLu hNu hLv hNv x hx
  have hΩo := hΩ.isOpen
  have hw := hmain (u := v - u) (Du := Dv - Du) (F := 0) (Φ := 0) hμ hell ha hb hc hγ hβ
    (hv.sub hu) (hv2.sub hu2) (hDv.sub hDu) ?_ le_rfl le_rfl ?_ ?_ x hx
  · rw [add_zero, mul_zero, Pi.sub_apply] at hw
    exact sub_eq_zero.1 (abs_nonpos_iff.1 hw)
  · intro y hy
    have hdu := (hu2.differentiableOn (by norm_num)).differentiableAt (hΩo.mem_nhds hy)
    have hdv := (hv2.differentiableOn (by norm_num)).differentiableAt (hΩo.mem_nhds hy)
    rw [Pi.sub_apply, hDuEq hy, hDvEq hy, fderiv_sub hdv hdu]
  · intro y hy
    rw [nonDivergenceOp_sub a b _ (hv2.contDiffAt (hΩo.mem_nhds hy))
      (hu2.contDiffAt (hΩo.mem_nhds hy)), hLu y hy, hLv y hy, sub_self, abs_zero]
  · intro z hz
    have h1 := hNu z hz
    have h2 := hNv z hz
    simp only [Pi.sub_apply, sub_apply]
    rw [show γ z * (v z - u z) + (Dv z (β z) - Du z (β z)) =
      (Dv z (β z) + γ z * v z) - (Du z (β z) + γ z * u z) by ring, h1, h2, sub_self, abs_zero]

end ReactionDiffusionLib.ObliqueProblem.LargeShift
