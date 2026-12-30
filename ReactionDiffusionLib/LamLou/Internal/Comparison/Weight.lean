/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Comparison.Basic
public import PaperLib.Analysis.EllipticPDE.RegularDomains
import PaperLib.Analysis.FreeBoundary.SmoothDomain
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.ObliqueWeight

/-!
# A boundary weight with negative oblique derivative

On a smooth bounded connected domain `Ω`, with `p` pointing outward (`pⁱnᵢ > 0`) and `p₀ ≥ 0`
on `∂Ω`, there is `h ∈ C²(ℝⁿ)` with `h ≤ 0` on `Ω̄` and `B h = pⁱDᵢh + p₀h < 0` on `∂Ω`
(`exists_boundary_weight`; `h = m - ρ` for the function `ρ` of
`ReactionDiffusionLib.ObliqueProblem.exists_contDiff_fderiv_eq_mul_inner`, whose differential on
`∂Ω` is a positive multiple of the outward normal). Perturbing the principal eigenfunction by
`±δh` makes the boundary inequalities strict in the comparison arguments of Lam–Lou, Lemmas
1.3.12–1.3.14. Also: `nonDivergenceOp` of a `C²` function is bounded on a bounded set where the
coefficients are bounded (`exists_abs_nonDivergenceOp_le`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Comparison

open MeasureTheory Metric Set Filter Topology TauCeti.PDE
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

variable {n : ℕ}

/-- A smooth bounded connected domain is a `C^{2,1}` domain (`n ≥ 1`). -/
theorem isC2AlphaDomain_of_smooth {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) (hn : 0 < n) : IsC2AlphaDomain hn Ω 1 := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hc := (isSmoothConnectedDomain_iff.mp hΩ).2
  rcases Nat.lt_or_ge n 2 with hN2 | hN2
  · obtain rfl : n = 1 := by omega
    obtain ⟨x, r, hr, rfl⟩ :=
      PrincipalEigen.exists_eq_ball_of_dim_one hΩb.isOpen hΩb.isBounded hc
    exact isC2AlphaDomain_ball hn x hr le_rfl
  · exact IsSmoothBoundedDomain.toIsC2AlphaDomain hN2 hΩb hc.nonempty le_rfl

/-- **Boundary weight.** On a smooth bounded connected domain with `pⁱnᵢ > 0` and `p₀ ≥ 0` on
`∂Ω`, some `h ∈ C²(ℝⁿ)` satisfies `h ≤ 0` on `Ω̄` and `pⁱDᵢh + p₀h < 0` on `∂Ω`. -/
theorem exists_boundary_weight {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p0 : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : ∀ x ∈ frontier Ω, 0 < ⟪p x, -inwardUnitNormal Ω x⟫)
    (hp0 : ∀ x ∈ frontier Ω, 0 ≤ p0 x) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 h ∧ (∀ x ∈ closure Ω, h x ≤ 0) ∧
      ∀ z ∈ frontier Ω, ∑ i, p z i * classD h i z + p0 z * h z < 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => 0, contDiff_const, fun _ _ => le_rfl, fun z hz => ?_⟩
    exfalso
    have hsing : ∀ x z : EuclideanSpace ℝ (Fin 0), x = z := fun x z ↦
      PiLp.ext fun i ↦ i.elim0
    obtain ⟨x₁, hx₁⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
    have hU : Ω = univ := eq_univ_of_forall fun x => hsing x₁ x ▸ hx₁
    rw [hU, frontier_univ] at hz
    exact hz
  obtain ⟨ρ, hρ, c0, hc0, hρz⟩ :=
    ObliqueProblem.exists_contDiff_fderiv_eq_mul_inner (isC2AlphaDomain_of_smooth hΩ hn)
  have hK := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded.isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hρ.continuous.continuousOn
  refine ⟨fun x => -C - ρ x, contDiff_const.sub hρ, fun x hx => ?_, fun z hz => ?_⟩
  · have := hC x hx
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le (ρ x)]
  · obtain ⟨s, hs, hsv⟩ := hρz z hz
    have hsum : ∑ i, p z i * classD (fun x => -C - ρ x) i z = -(fderiv ℝ ρ z (p z)) := by
      simp only [classD]
      rw [sum_mul_apply_single, fderiv_const_sub]
      rfl
    have hzc : z ∈ closure Ω := frontier_subset_closure hz
    have h1 : -C - ρ z ≤ 0 := by
      have := hC z hzc
      rw [Real.norm_eq_abs] at this
      linarith [neg_abs_le (ρ z)]
    have h2 : p0 z * (-C - ρ z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp0 z hz) h1
    have h3 : 0 < s * ⟪p z, -inwardUnitNormal Ω z⟫ := mul_pos (hc0.trans_le hs) (hp z hz)
    rw [hsum, hsv]
    linarith

/-- `nonDivergenceOp` of a `C²` function is bounded on a bounded set where the coefficients are
bounded. -/
theorem exists_abs_nonDivergenceOp_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ}
    (hK : ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) :
    ∃ M, ∀ x ∈ Ω, |nonDivergenceOp a b c g x| ≤ M := by
  have hcpt := hΩ.isCompact_closure
  have hf1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  obtain ⟨A, hA⟩ := hcpt.exists_bound_of_continuousOn
    (hf1.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn
    (hg.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hg.continuous.continuousOn
  refine ⟨n * n * (K * A) + K * B + K * C, fun x hx => ?_⟩
  have hxc := subset_closure hx
  obtain ⟨ha, hb, hc⟩ := hK x hx
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hc
  have hAx := hA x hxc
  have hBx := hB x hxc
  have hCx := hC x hxc
  rw [Real.norm_eq_abs] at hCx
  have hD2 : ∀ i j, |a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ K * A := fun i j => by
    rw [abs_mul]
    have h1 := (fderiv ℝ (fderiv ℝ g) x).le_opNorm₂ (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)
    simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1
    exact mul_le_mul (ha i j) (h1.trans hAx) (abs_nonneg _) hK0
  have hsum : |∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ n * n * (K * A) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)| ≤ ∑ _i : Fin n, ∑ _j : Fin n, K * A :=
          Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => hD2 i j)
      _ = n * n * (K * A) := by simp [mul_assoc]
  have hb' : |fderiv ℝ g x (b x)| ≤ K * B := by
    have := (fderiv ℝ g x).le_opNorm (b x)
    rw [Real.norm_eq_abs] at this
    calc |fderiv ℝ g x (b x)| ≤ ‖fderiv ℝ g x‖ * ‖b x‖ := this
      _ ≤ B * K := mul_le_mul hBx hb (norm_nonneg _) ((norm_nonneg _).trans hBx)
      _ = K * B := mul_comm _ _
  have hc' : |c x * g x| ≤ K * C := by
    rw [abs_mul]
    exact mul_le_mul hc hCx (abs_nonneg _) hK0
  rw [nonDivergenceOp_def]
  calc _ ≤ |∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ g x (b x)| + |c x * g x| := abs_add_le _ _
    _ ≤ _ := by linarith [abs_add_le (∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (fderiv ℝ g x (b x))]

end ReactionDiffusionLib.LamLou.Internal.Comparison

end
