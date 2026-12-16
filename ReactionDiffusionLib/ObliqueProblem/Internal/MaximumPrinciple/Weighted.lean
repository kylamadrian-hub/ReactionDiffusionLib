/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.BoundaryDerivative
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# The weighted maximum principle for the oblique derivative problem

Gilbarg–Trudinger, §6.7, proof of Theorem 6.31 (p. 129): to bound `sup |u|` one substitutes
`v = u / w` for a positive weight `w` with `L w ≤ -m < 0` in `Ω` and `γ w + β · Dw ≥ g > 0` on
`∂Ω`. If `sup v > 0` is attained at an interior point, the equation bounds it by `sup |Lu| / m`;
if it is attained at a boundary point, the boundary condition bounds it by `sup |Nu| / g`. At a
boundary maximum, `β · Dv ≥ 0` because the segment `z - t β(z)` lies in `Ω`.

We work with `u - M w` (`M = max_{Ω̄} u / w`) instead of `u / w`; this needs neither the quotient
nor the product rule. Here
`L u = ∑ᵢⱼ aⁱʲ Dᵢⱼ u + bⁱ Dᵢ u + c u` is `TauCeti.PDE.nonDivergenceOp a b c u`, `a` is only required
to be positive semidefinite, and no sign condition is imposed on `c` or `γ`: the hypotheses on
the weight carry all the information.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.le_mul_max_of_weight`: the one-sided bound.
* `ReactionDiffusionLib.ObliqueProblem.abs_le_mul_max_of_weight`: the bound on `|u|`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Filter Topology Metric TauCeti.PDE
open scoped InnerProductSpace

variable {n : ℕ}

/-- The quadratic form of a matrix, written as a double sum. -/
theorem toQuadraticForm'_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    A.toQuadraticForm' ξ = ∑ i, ∑ j, A i j * ξ i * ξ j := by
  simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `L` is linear on functions that are `C²` at the point. -/
theorem nonDivergenceOp_add_smul {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c u w : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x) (r : ℝ) :
    nonDivergenceOp a b c (u + r • w) x =
      nonDivergenceOp a b c u x + r * nonDivergenceOp a b c w x := by
  have h := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := a x) hu hw r (b x)
  simp only [nonDivergenceOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h

/-- **Weighted maximum principle, one-sided form.** Let `Ω` be open and bounded, `a` positive
semidefinite in `Ω`, and suppose `z - t β(z) ∈ Ω` for all small `t > 0` at every `z ∈ ∂Ω` (`β`
points out of `Ω`). Let `w ∈ C²` be positive on `Ω̄` with `L w ≤ -m` in `Ω` and
`γ w + Dw · β ≥ g` on `∂Ω`, where `m, g > 0`. Let `u ∈ C(Ω̄) ∩ C²(Ω)` have gradient extension
`Du ∈ C(Ω̄)`. If `L u ≥ -F` in `Ω` and `γ u + Du · β ≤ Φ` on `∂Ω` with `F ≥ 0`, then
`u ≤ w · max (F / m) (Φ / g)` on `Ω̄`. -/
theorem le_mul_max_of_weight {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c γ w u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {m g F Φ : ℝ}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hdir : ∀ z ∈ frontier Ω, ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, z - t • β z ∈ Ω)
    (hw : ContDiff ℝ 2 w) (hwpos : ∀ x ∈ closure Ω, 0 < w x) (hm : 0 < m) (hg : 0 < g)
    (hLw : ∀ x ∈ Ω, nonDivergenceOp a b c w x ≤ -m)
    (hNw : ∀ z ∈ frontier Ω, g ≤ γ z * w z + fderiv ℝ w z (β z))
    (hu : ContinuousOn u (closure Ω)) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hDu : ContinuousOn Du (closure Ω)) (hDuEq : EqOn Du (fderiv ℝ u) Ω)
    (hF0 : 0 ≤ F)
    (hF : ∀ x ∈ Ω, -F ≤ nonDivergenceOp a b c u x)
    (hΦ : ∀ z ∈ frontier Ω, γ z * u z + Du z (β z) ≤ Φ) :
    ∀ x ∈ closure Ω, u x ≤ w x * max (F / m) (Φ / g) := by
  intro x hx
  set K : ℝ := max (F / m) (Φ / g) with hK
  have hK0 : 0 ≤ K := le_max_of_le_left (by positivity)
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hvcont : ContinuousOn (fun y ↦ u y / w y) (closure Ω) :=
    hu.div hw.continuous.continuousOn fun y hy ↦ (hwpos y hy).ne'
  obtain ⟨x₀, hx₀, hmax⟩ := hcpt.exists_isMaxOn ⟨x, hx⟩ hvcont
  set M : ℝ := u x₀ / w x₀ with hM
  have hle : ∀ y ∈ closure Ω, u y ≤ M * w y := fun y hy ↦ by
    have := hmax hy
    simp only [mem_ofPred_eq] at this
    rwa [div_le_iff₀ (hwpos y hy)] at this
  suffices hMK : M ≤ K by
    calc u x ≤ M * w x := hle x hx
      _ ≤ K * w x := mul_le_mul_of_nonneg_right hMK (hwpos x hx).le
      _ = w x * K := mul_comm _ _
  by_contra hMK
  rw [not_le] at hMK
  have hMpos : 0 < M := hK0.trans_lt hMK
  -- the comparison function `φ = u - M w`, nonpositive on `Ω̄` and zero at `x₀`
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := u + (-M) • w with hφ
  have hφle : ∀ y ∈ closure Ω, φ y ≤ 0 := fun y hy ↦ by
    simp only [hφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hle y hy]
  have hφx₀ : φ x₀ = 0 := by
    simp only [hφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM]
    field_simp [(hwpos x₀ hx₀).ne']
    ring
  have hφmax : IsMaxOn φ (closure Ω) x₀ := fun y hy ↦ by
    simp only [mem_ofPred_eq, hφx₀]; exact hφle y hy
  rcases (closure_eq_self_union_frontier Ω ▸ hx₀ : x₀ ∈ Ω ∪ frontier Ω) with hin | hbd
  · -- interior maximum
    have hud : ContDiffAt ℝ 2 u x₀ := hu2.contDiffAt (hΩ.mem_nhds hin)
    have hφd : ContDiffAt ℝ 2 φ x₀ := hud.add
      (hw.contDiffAt.const_smul (-M) : ContDiffAt ℝ 2 (fun y ↦ -M • w y) x₀)
    have hloc : IsLocalMax φ x₀ :=
      Filter.mem_of_superset (hΩ.mem_nhds hin) fun y hy ↦ hφmax (subset_closure hy)
    have hA : ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ (a x₀).toQuadraticForm' ξ := fun ξ ↦ by
      rw [toQuadraticForm'_eq_sum]; exact hell x₀ hin ξ
    have h2 := sum_mul_fderiv_fderiv_nonpos_of_isLocalMax hA hφd hloc
    have hLφ : nonDivergenceOp a b c φ x₀ ≤ 0 := by
      rw [nonDivergenceOp_apply, hloc.fderiv_eq_zero, hφx₀]
      simpa using h2
    rw [hφ, nonDivergenceOp_add_smul hud hw.contDiffAt] at hLφ
    have h1 := hF x₀ hin
    have h3 := hLw x₀ hin
    have hFm : F / m < M := (le_max_left _ _).trans_lt hMK
    rw [div_lt_iff₀ hm] at hFm
    nlinarith
  · -- boundary maximum
    obtain ⟨ε, hε, hseg⟩ := hdir x₀ hbd
    have hwc : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by norm_num)
    set Dφ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      fun y ↦ Du y + (-M) • fderiv ℝ w y with hDφ
    have hwd : Differentiable ℝ w := hw.differentiable (by norm_num)
    have hud : DifferentiableOn ℝ u Ω := hu2.differentiableOn (by norm_num)
    have hφd : DifferentiableOn ℝ φ Ω := hud.add (hwd.differentiableOn.const_smul _)
    have hφc : ContinuousOn φ (closure Ω) := hu.add (hw.continuous.continuousOn.const_smul _)
    have hDφc : ContinuousOn Dφ (closure Ω) := hDu.add (hwc.continuousOn.const_smul (-M) :
      ContinuousOn (fun y ↦ -M • fderiv ℝ w y) (closure Ω))
    have hDφEq : EqOn Dφ (fderiv ℝ φ) Ω := fun y hy ↦ by
      have hudy : DifferentiableAt ℝ u y := (hud y hy).differentiableAt (hΩ.mem_nhds hy)
      simp only [hDφ, hφ]
      rw [fderiv_add hudy ((hwd y).const_smul _), fderiv_const_smul (hwd y), hDuEq hy]
    have hneg := apply_nonpos_of_isMaxOn (w := -β x₀) hΩ hφc hφd hDφc hDφEq hx₀ hφmax hε
      fun t ht ↦ by simpa [sub_eq_add_neg, smul_neg] using hseg t ht
    simp only [hDφ, add_apply, smul_apply, map_neg,
      smul_eq_mul] at hneg
    have hux₀ : u x₀ = M * w x₀ := by
      rw [hM]; field_simp [(hwpos x₀ hx₀).ne']
    have h1 := hΦ x₀ hbd
    have h2 := hNw x₀ hbd
    rw [hux₀] at h1
    have hΦg : Φ / g < M := (le_max_right _ _).trans_lt hMK
    rw [div_lt_iff₀ hg] at hΦg
    nlinarith

/-- **Weighted maximum principle.** Under the hypotheses of
`ReactionDiffusionLib.ObliqueProblem.le_mul_max_of_weight`, if `|L u| ≤ F` in `Ω` and
`|γ u + Du · β| ≤ Φ` on `∂Ω`, then `|u| ≤ w · max (F / m) (Φ / g)` on `Ω̄`. -/
theorem abs_le_mul_max_of_weight {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c γ w u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {m g F Φ : ℝ}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hdir : ∀ z ∈ frontier Ω, ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, z - t • β z ∈ Ω)
    (hw : ContDiff ℝ 2 w) (hwpos : ∀ x ∈ closure Ω, 0 < w x) (hm : 0 < m) (hg : 0 < g)
    (hLw : ∀ x ∈ Ω, nonDivergenceOp a b c w x ≤ -m)
    (hNw : ∀ z ∈ frontier Ω, g ≤ γ z * w z + fderiv ℝ w z (β z))
    (hu : ContinuousOn u (closure Ω)) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hDu : ContinuousOn Du (closure Ω)) (hDuEq : EqOn Du (fderiv ℝ u) Ω)
    (hF0 : 0 ≤ F)
    (hF : ∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ F)
    (hΦ : ∀ z ∈ frontier Ω, |γ z * u z + Du z (β z)| ≤ Φ) :
    ∀ x ∈ closure Ω, |u x| ≤ w x * max (F / m) (Φ / g) := by
  intro x hx
  have hup := le_mul_max_of_weight hΩ hΩb hell hdir hw hwpos hm hg hLw hNw hu hu2 hDu hDuEq
    hF0 (fun y hy ↦ (abs_le.1 (hF y hy)).1) (fun z hz ↦ (abs_le.1 (hΦ z hz)).2) x hx
  have hlow := le_mul_max_of_weight (u := -u) (Du := fun y ↦ -Du y) (F := F) (Φ := Φ) hΩ hΩb
    hell hdir hw hwpos
    hm hg hLw hNw hu.neg hu2.neg hDu.neg
    (fun y hy ↦ by simp only [fderiv_neg, hDuEq hy]) hF0
    (fun y hy ↦ by
      rw [nonDivergenceOp_neg]; linarith [(abs_le.1 (hF y hy)).2])
    (fun z hz ↦ by
      simp only [Pi.neg_apply, neg_apply]
      linarith [(abs_le.1 (hΦ z hz)).1]) x hx
  simp only [Pi.neg_apply] at hlow
  exact abs_le.2 ⟨by linarith, hup⟩

end ReactionDiffusionLib.ObliqueProblem
