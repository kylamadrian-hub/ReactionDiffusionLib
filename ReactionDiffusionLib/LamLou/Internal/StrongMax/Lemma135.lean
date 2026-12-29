/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.StrongMax.Hopf
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p

/-!
# The touching lemma for strong solutions (internal form of Lam–Lou, Lemma 1.3.5)

Lam–Lou, Lemma 1.3.5: "Let `p > N`. Suppose `w ∈ W^{2,p}(Ω)` is a nonnegative, strong solution
to `𝓛w ≥ 0` in `Ω`, `𝓑w ≥ 0` on `∂Ω`. If `inf_Ω w = 0`, then `w ≡ 0` in `Ω`."

This file assembles the two steps of the book's proof: interior strong positivity
(`eqOn_zero_or_pos_of_bookOp_nonneg`) and the Hopf lemma at a boundary zero
(`fderiv_apply_neg_of_inner_pos`). It is an internal statement with explicit hypotheses, not yet a
frozen statement:

* the regularity `w ∈ C¹(Ω̄)` given by the Sobolev embedding (`p > N`) is a hypothesis
  (`w` differentiable in `Ω` with derivative `Dw₁` continuous on `Ω̄`);
* the smoothness of `∂Ω` and the obliqueness `pⁱnᵢ > 0` enter only through an interior ball at
  every boundary point with `⟪p(x), x - y⟫ > 0` (`n = (x - y)/R` on a smooth boundary);
* `𝓑w = pⁱDᵢw + p₀w ≥ 0` holds pointwise on `∂Ω` (the sign of `p₀` is not used).

## Main statements

* `ReactionDiffusionLib.LamLou.StrongMax.eqOn_zero_of_bookOp_nonneg_of_oblique`
* `ReactionDiffusionLib.LamLou.StrongMax.eqOn_zero_or_pos_of_bookOp_nonneg_witness`,
  `ReactionDiffusionLib.LamLou.StrongMax.eqOn_zero_of_bookOp_nonneg_of_oblique_witness`:
  the hypotheses are satisfiable.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer, 2022,
  Lemma 1.3.5 and its proof.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, Lemma 3.4 and Theorem 9.22.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace ReactionDiffusionLib.LamLou.StrongMax

open ReactionDiffusionLib.GilbargTrudinger

variable {n : ℕ}

/-- A function continuous on `Ω̄` and nonnegative in `Ω` is nonnegative on `Ω̄`. -/
theorem nonneg_on_closure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hcont : ContinuousOn w (closure Ω))
    (hnn : ∀ x ∈ Ω, 0 ≤ w x) : ∀ x ∈ closure Ω, 0 ≤ w x := by
  have hC : IsClosed (closure Ω ∩ w ⁻¹' Ici 0) :=
    hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hsub : Ω ⊆ closure Ω ∩ w ⁻¹' Ici 0 := fun z hz ↦ ⟨subset_closure hz, hnn z hz⟩
  intro x hx
  exact (closure_minimal hsub hC hx).2

/-- **Internal form of Lam–Lou, Lemma 1.3.5.** Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be a bounded connected
open set, `𝓛 = -aⁱʲDᵢⱼ - bⁱDᵢ - c` uniformly elliptic with bounded coefficients, and
`w ∈ W^{2,p}(Ω)`, `p ≥ n`, nonnegative, `w ∈ C¹(Ω̄)`, with `𝓛w ≥ 0` almost everywhere in `Ω`.
Suppose every boundary point `x` has an interior ball `B_R(y) ⊆ Ω`, `|x - y| = R`, with
`⟪p(x), x - y⟫ > 0`, and `pⁱDᵢw + p₀w ≥ 0` on `∂Ω`. If `inf_Ω w = 0`, then `w ≡ 0` in `Ω`. -/
theorem eqOn_zero_of_bookOp_nonneg_of_oblique (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hΩb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c w : EuclideanSpace ℝ (Fin n) → ℝ} {Dw : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2w : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam K : ℝ} {p : ℝ≥0∞}
    (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hK : ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K)
    (hW : HasW2pWeakDerivs Ω p w Dw D2w) (hnp : (n : ℝ≥0∞) ≤ p)
    (hL : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ bookOp a b c w Dw D2w x)
    (hcont : ContinuousOn w (closure Ω)) (hnn : ∀ x ∈ Ω, 0 ≤ w x)
    (hwd : DifferentiableOn ℝ w Ω)
    {Dw₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hDw₁ : ContinuousOn Dw₁ (closure Ω)) (hDwEq : EqOn Dw₁ (fderiv ℝ w) Ω)
    {pv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsph : ∀ x ∈ frontier Ω, ∃ y : EuclideanSpace ℝ (Fin n), ∃ R : ℝ, 0 < R ∧
      ball y R ⊆ Ω ∧ ‖x - y‖ = R ∧ 0 < ⟪pv x, x - y⟫)
    (hB : ∀ x ∈ frontier Ω, 0 ≤ Dw₁ x (pv x) + p₀ x * w x)
    (hinf : sInf (w '' Ω) = 0) :
    ∀ x ∈ Ω, w x = 0 := by
  have hcl := nonneg_on_closure hcont hnn
  rcases eqOn_zero_or_pos_of_bookOp_nonneg hn hΩ hconn hlam hell hK hW hnp hL
    (hcont.mono subset_closure) hnn with h | hpos
  · exact h
  exfalso
  obtain ⟨x₀, hx₀, hmin⟩ := hΩb.isCompact_closure.exists_isMinOn hne.closure hcont
  have hw₀ : w x₀ = 0 := by
    refine le_antisymm ?_ (hcl x₀ hx₀)
    rw [← hinf]
    refine le_csInf (hne.image w) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hmin (subset_closure hz)
  have hfr : x₀ ∈ frontier Ω := by
    refine ⟨hx₀, ?_⟩
    rw [hΩ.interior_eq]
    intro h
    exact (hpos x₀ h).ne' hw₀
  obtain ⟨y, R, hR, hball, hx₀R, hpv⟩ := hsph x₀ hfr
  have hL' : ∀ᵐ x ∂(volume.restrict Ω), strongOp a b c w Dw D2w x ≤ 0 :=
    hL.mono fun x hx ↦ (nonneg_bookOp_iff _ _ _ _ _ _ x).1 hx
  have hneg := fderiv_apply_neg_of_inner_pos hn hΩ hlam hell hK hW hnp hL' hcont hcl hpos hwd
    hDw₁ hDwEq hR hball hx₀R hw₀ hpv
  have := hB x₀ hfr
  rw [hw₀, mul_zero, add_zero] at this
  linarith

/-- The constant function `1` is in `W^{2,p}` of every bounded set, with zero derivatives. -/
theorem hasW2pWeakDerivs_one {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    HasW2pWeakDerivs Ω p (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) :=
  hasW2pWeakDerivs_of_fderiv hΩ hp (differentiable_const _) (fun _ _ ↦ by simp)
    (fun _ ↦ differentiable_const _) (fun _ _ _ ↦ by simp) (fun _ _ ↦ continuous_const)
    (fun _ _ _ ↦ rfl)

/-- The identity matrix is uniformly elliptic with constant `1`. -/
theorem one_mul_norm_sq_le (ξ : EuclideanSpace ℝ (Fin n)) :
    1 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j * ξ i * ξ j := by
  rw [one_mul, EuclideanSpace.real_norm_sq_eq]
  refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [Matrix.one_apply, sq]

/-- **Non-vacuity of the interior dichotomy**: `w ≡ 1` on the unit ball, for `𝓛 = -Δ`, satisfies
the hypotheses of `eqOn_zero_or_pos_of_bookOp_nonneg`, and it is the positive alternative. -/
theorem eqOn_zero_or_pos_of_bookOp_nonneg_witness (hn : 0 < n) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < (fun _ ↦ (1 : ℝ)) x := by
  have hdich := eqOn_zero_or_pos_of_bookOp_nonneg hn (Ω := ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (a := fun _ ↦ 1) (b := fun _ ↦ 0) (c := fun _ ↦ 0) (lam := 1) (K := 1) (p := n)
    isOpen_ball (convex_ball _ _).isPreconnected one_pos
    (fun _ _ ξ ↦ one_mul_norm_sq_le ξ)
    (fun _ _ ↦ ⟨fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h], by simp,
      by simp⟩)
    (hasW2pWeakDerivs_one isBounded_ball (by exact_mod_cast hn)) le_rfl
    (Filter.Eventually.of_forall fun _ ↦ by simp [bookOp])
    continuousOn_const (fun _ _ ↦ zero_le_one)
  rcases hdich with h | h
  · exact absurd (h 0 (mem_ball_self one_pos)) one_ne_zero
  · exact h

/-- **Non-vacuity of the internal Lemma 1.3.5**: on the unit ball, with `𝓛 = -Δ`, `p(x) = x`,
`p₀ = 0`, the function `w ≡ 0` satisfies all hypotheses of
`eqOn_zero_of_bookOp_nonneg_of_oblique`. -/
theorem eqOn_zero_of_bookOp_nonneg_of_oblique_witness (hn : 0 < n) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, (fun _ ↦ (0 : ℝ)) x = 0 := by
  have hW : HasW2pWeakDerivs (ball (0 : EuclideanSpace ℝ (Fin n)) 1) n (fun _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
    have h := HasW2pWeakDerivs.const_mul
      (hasW2pWeakDerivs_one (Ω := ball (0 : EuclideanSpace ℝ (Fin n)) 1) isBounded_ball
        (p := n) (by exact_mod_cast hn)) 0
    simpa using h
  refine eqOn_zero_of_bookOp_nonneg_of_oblique hn isOpen_ball (convex_ball _ _).isPreconnected
    isBounded_ball ⟨0, mem_ball_self one_pos⟩ (a := fun _ ↦ 1) (b := fun _ ↦ 0)
    (c := fun _ ↦ 0) (lam := 1) (K := 1) one_pos (fun _ _ ξ ↦ one_mul_norm_sq_le ξ)
    (fun _ _ ↦ ⟨fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h], by simp,
      by simp⟩) hW le_rfl (Filter.Eventually.of_forall fun _ ↦ by simp [bookOp])
    continuousOn_const (fun _ _ ↦ le_rfl) (differentiableOn_const _) (Dw₁ := fun _ ↦ 0)
    continuousOn_const (fun _ _ ↦ by simp) (pv := id) (p₀ := fun _ ↦ 0) ?_ (fun _ _ ↦ by simp)
    ?_
  · intro x hx
    have hx1 : ‖x‖ = 1 := by
      have := frontier_ball_subset_sphere hx
      rwa [mem_sphere, dist_zero_right] at this
    refine ⟨0, 1, one_pos, subset_rfl, by simpa using hx1, ?_⟩
    simp [hx1]
  · have : (fun _ ↦ (0 : ℝ)) '' ball (0 : EuclideanSpace ℝ (Fin n)) 1 = {0} :=
      (nonempty_ball.2 one_pos).image_const 0
    simp [this]

end ReactionDiffusionLib.LamLou.StrongMax

end
