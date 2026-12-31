/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Comparison.Basic
public import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.GenHopf
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSolution
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.Dichotomy
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.Lemma139
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.BoundaryDerivative

/-!
# Hopf's lemma at a boundary zero of a generalized subsolution, and positivity

* `sum_mul_pos_of_isSubTouchedAt`: let `v ≤ 0` on `Ω̄`, `v < 0` in `Ω`, be touched from below by
  `C²` subsolutions at every point of `Ω` (generalized sense, Lam–Lou, Definition 1.2.2), and let
  `v(x₀) = 0` at `x₀ ∈ ∂Ω`. Then every `C¹` function `g ≤ v` near `x₀` with `g(x₀) = 0` has
  positive derivative `qⁱDᵢg(x₀) > 0` along every outward `q`. (Hopf's lemma for generalized
  subsolutions, `ReactionDiffusionLib.LamLou.Internal.exists_pos_mul_le_neg_of_isSubTouchedAt`,
  in an interior ball tangent at `x₀`.)
* `pos_of_classical`: a nonnegative nontrivial classical solution of `L w = μ w`, `B w = 0` is
  positive on `Ω̄` (strong maximum principle and Hopf's lemma, as in the proof of Lam–Lou, Lemma
  1.3.5).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Comparison

open MeasureTheory Metric Set Filter Topology TauCeti.PDE
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ}

/-- **Hopf's lemma at a boundary zero, oblique form.** -/
theorem sum_mul_pos_of_isSubTouchedAt {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Λ β γ : ℝ} (hlam : 0 < lam)
    (ha : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (htr : ∀ x ∈ Ω, (a x).trace ≤ Λ) (hb : ∀ x ∈ Ω, ‖b x‖ ≤ β) (hc : ∀ x ∈ Ω, |c x| ≤ γ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hvc : ContinuousOn v (closure Ω))
    (hvle : ∀ x ∈ closure Ω, v x ≤ 0) (hvneg : ∀ x ∈ Ω, v x < 0)
    (htouch : ∀ x ∈ Ω, IsSubTouchedAt a b c v x) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ frontier Ω) (hv0 : v x₀ = 0) {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {Dg : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgc : ContinuousOn g (closure Ω ∩ ball x₀ r))
    (hDgc : ∀ i, ContinuousOn (Dg i) (closure Ω ∩ ball x₀ r))
    (hfd : ∀ x ∈ Ω ∩ ball x₀ r,
      HasFDerivAt g (∑ i, Dg i x • EuclideanSpace.proj (𝕜 := ℝ) i) x)
    (hgv : ∀ x ∈ closure Ω ∩ ball x₀ r, g x ≤ v x) (hg0 : g x₀ = 0)
    {q : EuclideanSpace ℝ (Fin n)} (hq : 0 < ⟪q, -inwardUnitNormal Ω x₀⟫) :
    0 < ∑ i, q i * Dg i x₀ := by
  obtain ⟨hν1, R, hR, hball⟩ := exists_ball_subset_of_isSmoothBoundedDomain hΩ hx₀
  set ν := inwardUnitNormal Ω x₀ with hνdef
  set R' := min R (r / 4) with hR'def
  have hR' : 0 < R' := lt_min hR (by linarith)
  have hR'r : R' ≤ r / 4 := min_le_right _ _
  set Ω' := Ω ∩ ball x₀ (r / 2) with hΩ'
  have hΩ'o : IsOpen Ω' := hΩ.isOpen.inter isOpen_ball
  have hcl : closure Ω' ⊆ closure Ω ∩ ball x₀ r := fun x hx => by
    refine ⟨closure_mono inter_subset_left hx, ?_⟩
    have h := closure_mono (inter_subset_right (s := Ω)) hx
    rw [closure_ball x₀ (by linarith : r / 2 ≠ 0)] at h
    exact closedBall_subset_ball (by linarith) h
  have hsub : Ω' ⊆ Ω ∩ ball x₀ r := fun x hx => ⟨hx.1, ball_subset_ball (by linarith) hx.2⟩
  have hx₀cl : x₀ ∈ closure Ω' := by
    have h := isOpen_ball.inter_closure (s := ball x₀ (r / 2)) (t := Ω)
      ⟨mem_ball_self (by linarith), frontier_subset_closure hx₀⟩
    rwa [inter_comm] at h
  set y := x₀ + R' • ν with hydef
  have hBΩ : ball y R' ⊆ Ω := fun x hx => hball (ball_add_smul_subset hν1 (min_le_left _ _) hx)
  have hball' : ball y R' ⊆ Ω' := by
    intro x hx
    refine ⟨hBΩ hx, ?_⟩
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x - x₀‖ = ‖(x - y) + R' • ν‖ := by congr 1; simp only [hydef]; abel
      _ ≤ ‖x - y‖ + ‖R' • ν‖ := norm_add_le _ _
      _ < R' + R' := by
          rw [norm_smul, hν1, mul_one, Real.norm_of_nonneg hR'.le]
          linarith
      _ ≤ r / 2 := by linarith
  have hx₀y : x₀ - y = -(R' • ν) := by simp only [hydef]; abel
  have hdist : ‖x₀ - y‖ = R' := by
    rw [hx₀y, norm_neg, norm_smul, hν1, mul_one, Real.norm_of_nonneg hR'.le]
  have hx₀s : x₀ ∈ sphere y R' := by rwa [mem_sphere, dist_eq_norm]
  have hcB : closedBall y R' ⊆ closure Ω := by
    rw [← closure_ball y hR'.ne']
    exact closure_mono hBΩ
  -- linear decay of `v` along the inward normal (Hopf)
  obtain ⟨ε, hε, δ, hδ, hgrow⟩ := exists_pos_mul_le_neg_of_isSubTouchedAt hR' hx₀s hlam
    (fun x hx => ha x (hBΩ hx)) (fun x hx => htr x (hBΩ hx)) (fun x hx => hb x (hBΩ hx))
    (fun x hx => hc x (hBΩ hx)) (hvc.mono hcB) (fun x hx => hvneg x (hBΩ hx)) hv0
    (fun x hx => htouch x (hBΩ hx))
  have hdir : ∀ t : ℝ, x₀ - t • (R'⁻¹ • (x₀ - y)) = x₀ + t • ν := fun t => by
    rw [hx₀y, smul_neg, smul_smul, inv_mul_cancel₀ hR'.ne', one_smul, smul_neg, sub_neg_eq_add]
  have hseg : ∀ t ∈ Ioo (0 : ℝ) (min δ R'), x₀ + t • ν ∈ ball y R' := fun t ht => by
    have ht2 : t < R' := lt_of_lt_of_le ht.2 (min_le_right _ _)
    rw [mem_ball, dist_eq_norm, show x₀ + t • ν - y = (t - R') • ν by
      simp only [hydef, sub_smul]; abel, norm_smul, hν1, mul_one, Real.norm_eq_abs,
      abs_of_neg (by linarith [ht.1])]
    linarith [ht.1]
  set Dg₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun x => ∑ i, Dg i x • EuclideanSpace.proj (𝕜 := ℝ) i with hDg₁
  have hDg₁c : ContinuousOn Dg₁ (closure Ω') :=
    continuousOn_finsetSum _ fun i _ => ((hDgc i).mono hcl).smul continuousOn_const
  have hnu : Dg₁ x₀ ν ≤ -ε := by
    refine ObliqueProblem.apply_le_of_sub_le_mul hΩ'o (hgc.mono hcl)
      (fun x hx => (hfd x (hsub hx)).differentiableAt.differentiableWithinAt) hDg₁c
      (fun x hx => (hfd x (hsub hx)).fderiv.symm) hx₀cl (lt_min hδ hR')
      (fun t ht => hball' (hseg t ht)) fun t ht => ?_
    have hmem := hBΩ (hseg t ht)
    have h1 := hgv _ (hcl (subset_closure (hball' (hseg t ht))))
    have h2 := hgrow t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    rw [hdir] at h2
    rw [hg0]
    linarith
  rw [sum_smul_proj_apply] at hnu
  -- the outward direction `q + τ ν`
  set τ := ⟪q, -ν⟫ / 2 with hτ
  have hτpos : 0 < τ := by positivity
  have hqτ : 0 < ⟪q + τ • ν, -ν⟫ := by
    have hqn : ⟪q, -ν⟫ = -⟪q, ν⟫ := inner_neg_right _ _
    rw [inner_add_left, real_inner_smul_left, inner_neg_right, inner_neg_right,
      real_inner_self_eq_norm_sq, hν1]
    linarith
  have key := sum_mul_nonneg_of_isMaxOn hΩ hx₀ hr hgc hDgc hfd
    (fun x hx => by rw [hg0]; exact (hgv x hx).trans (hvle x hx.1)) hqτ
  have hsplit : ∑ i, (q + τ • ν) i * Dg i x₀ =
      ∑ i, q i * Dg i x₀ + τ * ∑ i, ν i * Dg i x₀ := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  rw [hsplit] at key
  nlinarith

/-- `L(-w) - μ(-w)` for the operator with zeroth-order coefficient `c + μ`. -/
theorem nonDivergenceOp_neg_add (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c w : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp a b (fun x => c x + μ) (fun y => -w y) x =
      -nonDivergenceOp a b c w x - μ * w x := by
  have h1 : fderiv ℝ (fun y => -w y) = fun y => -fderiv ℝ w y := funext fun y => fderiv_fun_neg
  simp only [nonDivergenceOp_def, h1, fderiv_fun_neg, _root_.neg_apply, mul_neg,
    Finset.sum_neg_distrib]
  ring

/-- **Positivity of nonnegative classical eigenfunctions.** In the standing setting, a
nonnegative classical solution `w ≢ 0` of `L w = μ w`, `B w = 0` is positive on `Ω̄`. -/
theorem pos_of_classical {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {μ : ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsObliqueClassicalSolution Ω a b c p p0 μ w)
    (hw_nonneg : ∀ x ∈ closure Ω, 0 ≤ w x) (hw_ne : ∃ x ∈ closure Ω, w x ≠ 0) :
    ∀ x ∈ closure Ω, 0 < w x := by
  obtain ⟨hΩ, ha, hb, hc, ⟨lam, hlam, hell⟩, hp, -⟩ := hset
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo := hΩb.isOpen
  have hΩc := (isSmoothConnectedDomain_iff.mp hΩ).2
  obtain ⟨K, hK⟩ := exists_coeff_bound hΩb.isBounded ha hb hc
  obtain ⟨hC2, hwc, Dw, hDwc, hDweq, hL, hB⟩ := hw
  have hqf : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ := fun x hx ξ => by
    rw [toQuadraticForm'_eq_sum']
    exact hell x hx ξ
  have htr : ∀ x ∈ Ω, (a x).trace ≤ n * K := fun x hx =>
    trace_le_of_abs_le (hK x (subset_closure hx)).1
  have hbK : ∀ x ∈ Ω, ‖b x‖ ≤ K := fun x hx => (hK x (subset_closure hx)).2.1
  have hcK : ∀ x ∈ Ω, |c x + μ| ≤ K + |μ| := fun x hx =>
    (abs_add_le _ _).trans (by linarith [(hK x (subset_closure hx)).2.2])
  have htouch : ∀ x ∈ Ω, IsSubTouchedAt a b (fun x => c x + μ) (fun y => -w y) x := by
    intro x hx
    refine ⟨fun y => -w y, (hC2.contDiffAt (hΩo.mem_nhds hx)).neg,
      Eventually.of_forall fun _ => le_rfl, rfl, ?_⟩
    rw [nonDivergenceOp_neg_add, hL x hx]
    simp
  have hvc : ContinuousOn (fun y => -w y) (closure Ω) := hwc.neg
  -- interior positivity
  have hint : ∀ x ∈ Ω, 0 < w x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₁, hx₁, hwx₁⟩ := hcon
    have h0 := eqOn_zero_of_isSubTouchedAt hΩo hΩc.isPreconnected hlam hqf htr hbK hcK
      (hvc.mono subset_closure) (fun x hx => by
        simp only [neg_nonpos]
        exact hw_nonneg x (subset_closure hx)) htouch hx₁
      (by simp only [neg_eq_zero]; linarith [hw_nonneg x₁ (subset_closure hx₁)])
    have hz := eq_zero_on_closure hwc fun x hx => by simpa using h0 x hx
    obtain ⟨x₂, hx₂, hne⟩ := hw_ne
    exact hne (hz x₂ hx₂)
  intro x₀ hx₀
  by_cases hx₀Ω : x₀ ∈ Ω
  · exact hint x₀ hx₀Ω
  have hfr : x₀ ∈ frontier Ω := ⟨hx₀, by rwa [hΩo.interior_eq]⟩
  rcases (hw_nonneg x₀ hx₀).lt_or_eq with h | h
  · exact h
  exfalso
  have hfd : ∀ x ∈ Ω ∩ ball x₀ 1, HasFDerivAt (fun y => -w y)
      (∑ i, (-Dw x (EuclideanSpace.single i 1)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    intro x hx
    refine ((hC2.differentiableOn (by norm_num) x hx.1).differentiableAt
      (hΩo.mem_nhds hx.1)).hasFDerivAt.neg.congr_fderiv ?_
    rw [← hDweq hx.1, eq_sum_smul_proj (Dw x)]
    simp [Finset.sum_neg_distrib, neg_smul]
  have key := sum_mul_pos_of_isSubTouchedAt hΩb hlam hqf htr hbK hcK hvc
    (fun x hx => by simp only [neg_nonpos]; exact hw_nonneg x hx)
    (fun x hx => by simp only [neg_lt_zero]; exact hint x hx) htouch hfr
    (by simp only [neg_eq_zero]; exact h.symm) one_pos (g := fun y => -w y)
    (Dg := fun i x => -Dw x (EuclideanSpace.single i 1)) (hvc.mono inter_subset_left)
    (fun i => ((hDwc.clm_apply continuousOn_const).neg).mono inter_subset_left) hfd
    (fun _ _ => le_rfl) (by simp only [neg_eq_zero]; exact h.symm) (hp x₀ hfr)
  have hB0 := hB x₀ hfr
  rw [← h, mul_zero, add_zero, ← sum_mul_apply_single] at hB0
  simp only [mul_neg, Finset.sum_neg_distrib, neg_pos] at key
  linarith

end ReactionDiffusionLib.LamLou.Internal.Comparison

end
