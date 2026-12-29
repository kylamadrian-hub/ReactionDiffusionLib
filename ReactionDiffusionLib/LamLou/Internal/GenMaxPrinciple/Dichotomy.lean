/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.GenHopf
public import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall

/-!
# The dichotomy for nonpositive generalized subsolutions on a subdomain

Let `Ω` be a smooth bounded domain, `Ω' ⊆ Ω` a connected open subset, `L = -aⁱʲDᵢⱼ - bⁱDᵢ - c`
uniformly elliptic with bounded coefficients on `Ω`, and `B = pⁱDᵢ + p₀` oblique on `∂Ω`
(`⟪p, n⟫ > 0`, `n` the outward unit normal). If `v ≤ 0` is continuous on `Ω̄'`, satisfies
`L v ≤ 0` in `Ω'` and `B v ≤ 0` on `∂Ω' ∩ ∂Ω` in the generalized sense (Lam–Lou,
Definition 1.2.2), then either `v ≡ 0` in `Ω'`, or `v < 0` in `Ω'` and at every point of
`∂Ω' ∩ ∂Ω` away from `∂Ω' ∩ Ω` (`dichotomy_of_isSubTouchedAt`).

This is the step "by the strong maximum principle [...] the Hopf Boundary Lemma implies
`B v > 0` at `x₀`" in the proofs of Lam–Lou, Lemma 1.3.9 and Corollary 1.3.10. We also record
the pointwise passage from a generalized subsolution `u` and a generalized supersolution `w` to
the generalized subsolution `u - M w`, `M ≥ 0`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.exists_coeff_bound`
* `ReactionDiffusionLib.LamLou.Internal.isSubTouchedAt_sub_mul`
* `ReactionDiffusionLib.LamLou.Internal.exists_boundary_touch_sub_mul`
* `ReactionDiffusionLib.LamLou.Internal.dichotomy_of_isSubTouchedAt`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer, 2022,
  Definition 1.2.2, Lemma 1.3.9 and Corollary 1.3.10 with their proofs.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal

open Filter Metric Set Topology TauCeti.PDE
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- Coefficients continuous on the closure of a bounded set are bounded there. -/
theorem exists_coeff_bound {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} (ha : ContinuousOn a (closure Ω))
    (hb : ContinuousOn b (closure Ω)) (hc : ContinuousOn c (closure Ω)) :
    ∃ K : ℝ, ∀ x ∈ closure Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K := by
  have hK := hΩb.isCompact_closure
  have haij : ContinuousOn (fun x ↦ ∑ i, ∑ j, |a x i j|) (closure Ω) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      ((continuous_id.matrix_elem i j).comp_continuousOn ha).abs
  obtain ⟨Ka, hKa⟩ := hK.exists_bound_of_continuousOn haij
  obtain ⟨Kb, hKb⟩ := hK.exists_bound_of_continuousOn hb
  obtain ⟨Kc, hKc⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max Ka (max Kb Kc), fun x hx ↦ ⟨fun i j ↦ ?_, ?_, ?_⟩⟩
  · have h1 : |a x i j| ≤ ∑ i, ∑ j, |a x i j| :=
      (Finset.single_le_sum (f := fun j ↦ |a x i j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum
          (f := fun i ↦ ∑ j, |a x i j|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    have h2 := hKa x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h2
    exact h1.trans (h2.trans (le_max_left _ _))
  · exact (hKb x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have := hKc x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Entry bounds `|aᵢⱼ| ≤ K` bound the trace by `n K`. -/
theorem trace_le_of_abs_le {A : Matrix (Fin n) (Fin n) ℝ} {K : ℝ} (hA : ∀ i j, |A i j| ≤ K) :
    A.trace ≤ n * K := by
  unfold Matrix.trace Matrix.diag
  calc ∑ i, A i i ≤ ∑ _i : Fin n, K := Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hA i i)
    _ = n * K := by simp

/-- The quadratic form of a matrix in coordinates. -/
theorem toQuadraticForm'_eq_sum' (A : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    A.toQuadraticForm' ξ = ∑ i, ∑ j, A i j * ξ i * ξ j := by
  simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

variable {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {c p0 u w : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **`u - M w` is touched from below at interior points.** If `θ ≤ u` near `x₀ ∈ D` (on
`V ∩ D̄`, `V` open) with `θ(x₀) = u(x₀)`, `L θ(x₀) ≤ 0`, and `w ≤ θ'` near `x₀` with
`θ'(x₀) = w(x₀)`, `L θ'(x₀) ≥ 0`, then `θ - M θ'` touches `u - M w` from below at `x₀` with
`L (θ - M θ')(x₀) ≤ 0`, for `M ≥ 0`. -/
theorem isSubTouchedAt_sub_mul {D V V' : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ D) {M : ℝ} (hM : 0 ≤ M)
    {θ θ' : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsOpen V) (hx₀V : x₀ ∈ V)
    (hθ : ContDiffOn ℝ 2 θ V) (hθle : ∀ x ∈ V ∩ closure D, θ x ≤ u x) (hθeq : θ x₀ = u x₀)
    (hθL : -nonDivergenceOp a b c θ x₀ ≤ 0 * θ x₀) (hV' : IsOpen V') (hx₀V' : x₀ ∈ V')
    (hθ' : ContDiffOn ℝ 2 θ' V') (hθ'ge : ∀ x ∈ V' ∩ closure D, w x ≤ θ' x)
    (hθ'eq : θ' x₀ = w x₀) (hθ'L : 0 * θ' x₀ ≤ -nonDivergenceOp a b c θ' x₀) :
    IsSubTouchedAt a b c (fun x ↦ u x - M * w x) x₀ := by
  have h1 : ContDiffAt ℝ 2 θ x₀ := hθ.contDiffAt (hV.mem_nhds hx₀V)
  have h2 : ContDiffAt ℝ 2 θ' x₀ := hθ'.contDiffAt (hV'.mem_nhds hx₀V')
  refine ⟨θ - M • θ', h1.sub (h2.const_smul M), ?_, ?_, ?_⟩
  · filter_upwards [hV.mem_nhds hx₀V, hV'.mem_nhds hx₀V', hD.mem_nhds hx₀] with x hxV hxV' hxD
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have := hθle x ⟨hxV, subset_closure hxD⟩
    have := mul_le_mul_of_nonneg_left (hθ'ge x ⟨hxV', subset_closure hxD⟩) hM
    linarith
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hθeq, hθ'eq]
  · have h2' : ContDiffAt ℝ 2 (M • θ') x₀ := h2.const_smul M
    rw [nonDivergenceOp_sub a b c h1 h2', nonDivergenceOp_smul]
    rw [zero_mul] at hθL hθ'L
    nlinarith

/-- **The boundary condition for `u - M w`.** With `θ`, `θ'` as in `isSubTouchedAt_sub_mul` at a
boundary point `x₀` of `D` (`θ ≤ u`, `w ≤ θ'` on `V ∩ D̄`), `B θ(x₀) ≤ 0 ≤ B θ'(x₀)` and
`M ≥ 0`, the function `θ - M θ'` is differentiable at `x₀`, touches `u - M w` from below on `D̄`
near `x₀`, and `B(θ - M θ')(x₀) ≤ 0`. -/
theorem exists_boundary_touch_sub_mul {D V V' : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {M : ℝ} (hM : 0 ≤ M)
    {θ θ' : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsOpen V) (hx₀V : x₀ ∈ V)
    (hθ : ContDiffOn ℝ 2 θ V) (hθle : ∀ x ∈ V ∩ closure D, θ x ≤ u x) (hθeq : θ x₀ = u x₀)
    (hθB : fderiv ℝ θ x₀ (p x₀) + p0 x₀ * θ x₀ ≤ 0) (hV' : IsOpen V') (hx₀V' : x₀ ∈ V')
    (hθ' : ContDiffOn ℝ 2 θ' V') (hθ'ge : ∀ x ∈ V' ∩ closure D, w x ≤ θ' x)
    (hθ'eq : θ' x₀ = w x₀) (hθ'B : 0 ≤ fderiv ℝ θ' x₀ (p x₀) + p0 x₀ * θ' x₀) :
    ∃ ϑ : EuclideanSpace ℝ (Fin n) → ℝ, DifferentiableAt ℝ ϑ x₀ ∧
      (∀ᶠ z in 𝓝 x₀, z ∈ closure D → ϑ z ≤ u z - M * w z) ∧ ϑ x₀ = u x₀ - M * w x₀ ∧
        fderiv ℝ ϑ x₀ (p x₀) + p0 x₀ * ϑ x₀ ≤ 0 := by
  have h1 : DifferentiableAt ℝ θ x₀ :=
    (hθ.contDiffAt (hV.mem_nhds hx₀V)).differentiableAt two_ne_zero
  have h2 : DifferentiableAt ℝ θ' x₀ :=
    (hθ'.contDiffAt (hV'.mem_nhds hx₀V')).differentiableAt two_ne_zero
  refine ⟨fun x ↦ θ x - M * θ' x, h1.sub (h2.const_mul M), ?_, by simp only [hθeq, hθ'eq], ?_⟩
  · filter_upwards [hV.mem_nhds hx₀V, hV'.mem_nhds hx₀V'] with x hxV hxV' hxD
    have := hθle x ⟨hxV, hxD⟩
    have := mul_le_mul_of_nonneg_left (hθ'ge x ⟨hxV', hxD⟩) hM
    linarith
  · rw [fderiv_fun_sub h1 (h2.const_mul M), fderiv_const_mul h2]
    simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    nlinarith

/-- **The dichotomy for nonpositive generalized subsolutions.** Let `Ω` be a smooth bounded
domain, `Ω' ⊆ Ω` open and preconnected, `a` elliptic with constant `λ > 0` on `Ω` and
`|aᵢⱼ|, ‖b‖, |c| ≤ K` on `Ω`, and `⟪p, n⟫ > 0` on `∂Ω` (`n = -ν` the outward unit normal). Let
`v ≤ 0` be continuous on `Ω̄'`, touched from below by a `C²` subsolution at every point of `Ω'`,
and at every point `x₀ ∈ ∂Ω' ∩ ∂Ω` touched from below on `Ω̄'` by a function `ϑ`
differentiable at `x₀` with `B ϑ(x₀) = Dϑ(x₀) p + p₀ ϑ(x₀) ≤ 0`. Then `v ≡ 0` in `Ω'`, or
`v < 0` in `Ω' ∪ ((∂Ω' ∩ ∂Ω) ∖ closure (∂Ω' ∩ Ω))`. -/
theorem dichotomy_of_isSubTouchedAt {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) (hΩ'o : IsOpen Ω') (hΩ'c : IsPreconnected Ω')
    (hsub : Ω' ⊆ Ω) {lam K : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hK : ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K)
    (hp : ∀ x ∈ frontier Ω, 0 < ⟪p x, -inwardUnitNormal Ω x⟫)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hcont : ContinuousOn v (closure Ω'))
    (hle : ∀ x ∈ closure Ω', v x ≤ 0) (htouch : ∀ x ∈ Ω', IsSubTouchedAt a b c v x)
    (hbdry : ∀ x₀ ∈ frontier Ω' ∩ frontier Ω, ∃ ϑ : EuclideanSpace ℝ (Fin n) → ℝ,
      DifferentiableAt ℝ ϑ x₀ ∧ (∀ᶠ z in 𝓝 x₀, z ∈ closure Ω' → ϑ z ≤ v z) ∧ ϑ x₀ = v x₀ ∧
        fderiv ℝ ϑ x₀ (p x₀) + p0 x₀ * ϑ x₀ ≤ 0) :
    (∀ x ∈ Ω', v x = 0) ∨
      ∀ x ∈ Ω' ∪ ((frontier Ω' ∩ frontier Ω) \ closure (frontier Ω' ∩ Ω)), v x < 0 := by
  have ha : ∀ x ∈ Ω', ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ := fun x hx ξ ↦ by
    rw [toQuadraticForm'_eq_sum']; exact hell x (hsub hx) ξ
  have htr : ∀ x ∈ Ω', (a x).trace ≤ n * K := fun x hx ↦
    trace_le_of_abs_le (hK x (hsub hx)).1
  have hb : ∀ x ∈ Ω', ‖b x‖ ≤ K := fun x hx ↦ (hK x (hsub hx)).2.1
  have hc : ∀ x ∈ Ω', |c x| ≤ K := fun x hx ↦ (hK x (hsub hx)).2.2
  by_cases hz : ∃ x ∈ Ω', v x = 0
  · obtain ⟨x₁, hx₁, h0⟩ := hz
    exact Or.inl (eqOn_zero_of_isSubTouchedAt hΩ'o hΩ'c hlam ha htr hb hc
      (hcont.mono subset_closure) (fun x hx ↦ hle x (subset_closure hx)) htouch hx₁ h0)
  push Not at hz
  have hneg : ∀ x ∈ Ω', v x < 0 := fun x hx ↦
    lt_of_le_of_ne (hle x (subset_closure hx)) (hz x hx)
  refine Or.inr fun x hx ↦ ?_
  rcases hx with hx | ⟨⟨hxΩ', hxΩ⟩, hxΓ⟩
  · exact hneg x hx
  refine lt_of_le_of_ne (hle x hxΩ'.1) fun hx0 ↦ ?_
  -- a ball of `Ω'` tangent to `∂Ω` at `x`
  have hopen : IsOpen (closure (frontier Ω' ∩ Ω))ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hopen x hxΓ
  obtain ⟨hν1, r, hr, hball⟩ := exists_ball_subset_of_subdomain hΩ hΩ'o hsub hxΩ hxΩ'.1 hδ
    fun z hz hzΩ hzfr ↦ hδsub hz (subset_closure ⟨hzfr, hzΩ⟩)
  set y := x + r • inwardUnitNormal Ω x with hy
  have hxs : x ∈ sphere y r := by
    rw [mem_sphere, dist_eq_norm, hy, sub_add_cancel_left, norm_neg, norm_smul, hν1, mul_one,
      Real.norm_of_nonneg hr.le]
  have hcl : closedBall y r ⊆ closure Ω' := by
    rw [← closure_ball y hr.ne']
    exact closure_mono hball
  obtain ⟨ϑ, hϑd, hϑle, hϑeq, hϑB⟩ := hbdry x ⟨hxΩ', hxΩ⟩
  have hϑ0 : ϑ x = 0 := hϑeq.trans hx0
  have hpos := fderiv_apply_pos_of_isSubTouchedAt hr hxs hlam (fun z hz ↦ ha z (hball hz))
    (fun z hz ↦ htr z (hball hz)) (fun z hz ↦ hb z (hball hz)) (fun z hz ↦ hc z (hball hz))
    (hcont.mono hcl) (fun z hz ↦ hneg z (hball hz)) hx0 (fun z hz ↦ htouch z (hball hz)) hϑd hϑ0
    (hϑle.mono fun z hz hzb ↦ hz (subset_closure (hball hzb))) (p := p x) (by
      have := mul_pos hr (hp x hxΩ)
      rw [inner_neg_right] at this
      rw [hy, sub_add_cancel_left, inner_neg_right, real_inner_smul_right]
      linarith)
  rw [hϑ0, mul_zero, add_zero] at hϑB
  linarith

end ReactionDiffusionLib.LamLou.Internal

end
