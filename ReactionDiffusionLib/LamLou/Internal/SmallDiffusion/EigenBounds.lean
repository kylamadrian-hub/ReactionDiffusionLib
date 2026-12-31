/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Bump
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Hopf
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.MaxPrinciple
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall

/-!
# Two-sided bounds for the eigenvalue of `−dΔφ − cφ = μφ`, `B φ = 0`

Lam–Lou, proof of Proposition 1.3.16 (p. 23), for a positive strong eigenfunction `φ` on `Ω̄`:
* (1.42) `μ ≥ −sup_Ω c`, for a general operator `L` (book: integrate the equation, or compare
  with Lemma 1.3.12); here from the touching lemma (Lemma 1.3.5, `lemma135_main`) applied to
  `max φ − φ`;
* the bound behind (1.46): `μ ≤ d (N + 4)² / r² − inf_{B_r(y)} c` whenever `B̄_r(y) ⊆ Ω`
  (book: compare with the Dirichlet eigenfunction of `B_r(x_0)`); here from the touching lemma
  applied to `t φ − W`, with the bump `W` of `SmallDiffusion.Bump` and `t = max W/φ`.

## Main statements

* `neg_le_of_isObliqueStrongSolution`
* `le_of_closedBall_subset`
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.SmallDiffusion

open ReactionDiffusionLib.GilbargTrudinger TauCeti.PDE

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- `d I` is uniformly elliptic with constant `d`. -/
theorem ell_smul_one {d : ℝ} (hd : 0 < d) : ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ x ∈ Ω,
    ∀ ξ : EuclideanSpace ℝ (Fin N), lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j,
      (fun _ : EuclideanSpace ℝ (Fin N) => d • (1 : Matrix (Fin N) (Fin N) ℝ)) x i j * ξ i * ξ j :=
  by
  refine ⟨d, hd, fun x _ ξ => le_of_eq ?_⟩
  rw [← sum_sq_eq_norm_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.one_apply, ite_mul, mul_assoc]

/-- On the boundary of a smooth domain, `n · n = 1 > 0` for `n = −inwardUnitNormal Ω`. -/
theorem inner_normal_pos (hΩ : IsSmoothConnectedDomain Ω) :
    ∀ x ∈ frontier Ω, 0 < inner ℝ (-inwardUnitNormal Ω x) (-inwardUnitNormal Ω x) := by
  intro x hx
  have h1 := (exists_ball_subset_of_isSmoothBoundedDomain hΩ.isSmoothBoundedDomain hx).1
  rw [real_inner_self_eq_norm_sq, norm_neg, h1]
  norm_num

/-- `strongOp` for `a = d I`, `b = 0`: `d Δu + c u`. -/
theorem strongOp_smul_one (d : ℝ) (c u : EuclideanSpace ℝ (Fin N) → ℝ)
    (Du : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    strongOp (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c u Du D2u x =
      d * ∑ i, D2u i i x + c x * u x := by
  simp [strongOp, Matrix.one_apply, ite_mul, Finset.mul_sum]

/-- `strongOp` of `t u − w`. -/
theorem strongOp_smul_sub (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c u w : EuclideanSpace ℝ (Fin N) → ℝ) (Du Dw : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (D2u D2w : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    strongOp a b c (fun x => t * u x - w x) (fun i x => t * Du i x - Dw i x)
        (fun i j x => t * D2u i j x - D2w i j x) x =
      t * strongOp a b c u Du D2u x - strongOp a b c w Dw D2w x := by
  have h1 : ∀ i j, a x i j * (t * D2u i j x - D2w i j x) =
      t * (a x i j * D2u i j x) - a x i j * D2w i j x := fun _ _ => by ring
  have h2 : ∀ i, b x i * (t * Du i x - Dw i x) = t * (b x i * Du i x) - b x i * Dw i x :=
    fun _ => by ring
  simp only [strongOp, h1, h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- A bounded set in `ℝᴺ`, `N ≥ 1`, is not the whole space. -/
theorem ne_univ_of_isBounded (hN : 0 < N) (hΩ : Bornology.IsBounded Ω) : Ω ≠ univ := by
  rintro rfl
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall 0
  obtain ⟨z, hz⟩ := StrongMax.sphere_nonempty_of_pos hN 0 (show 0 ≤ |R| + 1 by positivity)
  have h1 := hR (mem_univ z)
  rw [mem_closedBall] at h1
  rw [mem_sphere] at hz
  linarith [le_abs_self R]

/-- **Lower bound (1.42).** If `φ > 0` on `Ω̄` is a strong solution of `L φ = μ φ`, `B φ = 0`
with `p_0 ≥ 0` and `c ≤ C` in `Ω`, then `μ ≥ −C`. -/
theorem neg_le_of_isObliqueStrongSolution (hΩ : IsSmoothConnectedDomain Ω)
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha : ContinuousOn a (closure Ω)) (hb : ContinuousOn b (closure Ω))
    (hc : ContinuousOn c (closure Ω))
    (hell : ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hp : ∀ x ∈ frontier Ω, 0 < inner ℝ (p x) (-inwardUnitNormal Ω x))
    (hp0 : ∀ x ∈ frontier Ω, 0 ≤ p0 x) {μ : ℝ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : IsObliqueStrongSolution Ω a b c p p0 φ (fun x => μ * φ x))
    (hpos : ∀ x ∈ closure Ω, 0 < φ x) {C : ℝ} (hC : ∀ x ∈ Ω, c x ≤ C) : -C ≤ μ := by
  by_contra hlt
  push Not at hlt
  have hΩb := hΩ.isSmoothBoundedDomain
  have hΩo : IsOpen Ω := hΩb.isOpen
  have hΩbd : Bornology.IsBounded Ω := hΩb.isBounded
  have hne : Ω.Nonempty := (isSmoothConnectedDomain_iff.1 hΩ).2.nonempty
  obtain ⟨hφc, Dφ, D2φ, hW, hDc, heq, hB⟩ := hφ
  have hWq := hW ((N + 2 : ℕ) : ℝ≥0∞) (by exact_mod_cast (by omega)) (ENNReal.natCast_lt_top _)
  obtain ⟨x₀, hx₀, hmax⟩ := hΩbd.isCompact_closure.exists_isMaxOn hne.closure hφc
  set M := φ x₀ with hMdef
  have hM : 0 < M := hpos x₀ hx₀
  have hle : ∀ x ∈ closure Ω, φ x ≤ M := fun x hx => hmax hx
  set c' : EuclideanSpace ℝ (Fin N) → ℝ := fun x => c x + μ with hc'
  have hWw : HasW2pWeakDerivs Ω ((N + 2 : ℕ) : ℝ≥0∞) (fun x => M * 1 - φ x)
      (fun i x => M * 0 - Dφ i x) (fun i j x => M * 0 - D2φ i j x) := by
    have h := StrongMax.HasW2pWeakDerivs.add
      (StrongMax.HasW2pWeakDerivs.const_mul (StrongMax.hasW2pWeakDerivs_one hΩbd hWq.1) M)
      (StrongMax.HasW2pWeakDerivs.const_mul hWq (-1))
    refine PrincipalEigen.HasW2pWeakDerivs.congr_ae h (Eventually.of_forall fun x => ?_)
      (fun i => Eventually.of_forall fun x => ?_) (fun i j => Eventually.of_forall fun x => ?_)
    all_goals (beta_reduce; ring)
  have hLw : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ -strongOp a b c' (fun x => M * 1 - φ x)
      (fun i x => M * 0 - Dφ i x) (fun i j x => M * 0 - D2φ i j x) x := by
    filter_upwards [heq, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
    rw [strongOp_smul_sub, StrongMax.strongOp_change_c a b c c' φ Dφ D2φ x]
    have h1 : strongOp a b c' (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 0) x = c' x := by
      simp [strongOp]
    rw [h1]
    simp only [hc']
    nlinarith [hC x hxΩ]
  have hBw : ∀ x ∈ frontier Ω,
      0 ≤ ∑ i, p x i * (M * 0 - Dφ i x) + p0 x * (M * 1 - φ x) := by
    intro x hx
    have h1 := hB x hx
    have h2 := hp0 x hx
    have e : ∑ i, p x i * (M * 0 - Dφ i x) + p0 x * (M * 1 - φ x) =
        p0 x * M - (∑ i, p x i * Dφ i x + p0 x * φ x) := by
      simp only [mul_zero, zero_sub, mul_neg, Finset.sum_neg_distrib]
      ring
    rw [e, h1]
    nlinarith
  have hwc : ContinuousOn (fun x => M * 1 - φ x) (closure Ω) := continuousOn_const.sub hφc
  have hDwc : ∀ i, ContinuousOn (fun x => M * 0 - Dφ i x) (closure Ω) := fun i =>
    continuousOn_const.sub (hDc i)
  have hwnn : ∀ x ∈ Ω, 0 ≤ M * 1 - φ x := fun x hx => by
    linarith [hle x (subset_closure hx)]
  have hinf := PrincipalEigen.sInf_image_eq_zero hwc hwnn hx₀ (by simp [hMdef])
  have hz := lemma135_main hΩ ha hb (hc.add continuousOn_const) hell hp
    (PrincipalEigen.lt_exponent N) hWw hwc hDwc hwnn hLw hBw hinf
  have hφM : ∀ x ∈ Ω, φ x = M := fun x hx => by
    have := hz x (subset_closure hx); linarith
  have hop := PrincipalEigen.strongOp_ae_eq_of_eqOn_const (a := a) (b := b) (c := c') hΩo hΩbd
    hWq hφM
  refine PrincipalEigen.false_of_ae_restrict_of_isOpen hΩo hne (heq.and hop) fun x hxΩ h => ?_
  obtain ⟨h1, h2⟩ := h
  rw [StrongMax.strongOp_change_c a b c c' φ Dφ D2φ x, hφM x hxΩ] at h2
  simp only [hc'] at h2
  simp only at h1
  rw [hφM x hxΩ] at h1
  nlinarith [hC x hxΩ]

/-- **Upper bound behind (1.46).** For `a = d I`, `b = 0`, `p = n`: if `φ > 0` on `Ω̄` is a strong
solution of `−dΔφ − cφ = μφ`, `B φ = 0`, `B̄_r(y) ⊆ Ω` and `c ≥ m` in `B_r(y)`, then
`μ ≤ d (N + 4)² / r² − m`. -/
theorem le_of_closedBall_subset (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω) {d : ℝ}
    (hd : 0 < d) {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ContinuousOn c (closure Ω))
    {μ : ℝ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun x => -inwardUnitNormal Ω x) p0 φ (fun x => μ * φ x))
    (hpos : ∀ x ∈ closure Ω, 0 < φ x) {y : EuclideanSpace ℝ (Fin N)} {r m : ℝ} (hr : 0 < r)
    (hball : closedBall y r ⊆ Ω) (hm : ∀ x ∈ ball y r, m ≤ c x) :
    μ ≤ d * (((N : ℝ) + 4) ^ 2 / r ^ 2) - m := by
  by_contra hlt
  push Not at hlt
  set K := ((N : ℝ) + 4) ^ 2 / r ^ 2 with hK
  have hΩb := hΩ.isSmoothBoundedDomain
  have hΩo : IsOpen Ω := hΩb.isOpen
  have hΩbd : Bornology.IsBounded Ω := hΩb.isBounded
  have hne : Ω.Nonempty := (isSmoothConnectedDomain_iff.1 hΩ).2.nonempty
  obtain ⟨hφc, Dφ, D2φ, hW, hDc, heq, hB⟩ := hφ
  have hWq := hW ((N + 2 : ℕ) : ℝ≥0∞) (by exact_mod_cast (by omega)) (ENNReal.natCast_lt_top _)
  have hratio : ContinuousOn (fun x => bump r y x / φ x) (closure Ω) :=
    (continuous_bump r y).continuousOn.div hφc fun x hx => (hpos x hx).ne'
  obtain ⟨x₁, hx₁, hmax⟩ := hΩbd.isCompact_closure.exists_isMaxOn hne.closure hratio
  set t := bump r y x₁ / φ x₁ with ht
  have hle : ∀ x ∈ closure Ω, bump r y x ≤ t * φ x := fun x hx => by
    have h := hmax hx
    simp only [mem_ofPred_eq] at h
    rwa [div_le_iff₀ (hpos x hx)] at h
  set c' : EuclideanSpace ℝ (Fin N) → ℝ := fun x => c x + μ with hc'
  set A : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ :=
    fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ) with hA
  have hWv : HasW2pWeakDerivs Ω ((N + 2 : ℕ) : ℝ≥0∞) (fun x => t * φ x - bump r y x)
      (fun i x => t * Dφ i x - bumpD r y i x)
      (fun i j x => t * D2φ i j x - bumpD2 r y i j x) := by
    have h := StrongMax.HasW2pWeakDerivs.add (StrongMax.HasW2pWeakDerivs.const_mul hWq t)
      (StrongMax.HasW2pWeakDerivs.const_mul (hasW2pWeakDerivs_bump hΩbd hWq.1 r y) (-1))
    refine PrincipalEigen.HasW2pWeakDerivs.congr_ae h (Eventually.of_forall fun x => ?_)
      (fun i => Eventually.of_forall fun x => ?_) (fun i j => Eventually.of_forall fun x => ?_)
    all_goals (beta_reduce; ring)
  have hLv : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ -strongOp A 0 c' (fun x => t * φ x - bump r y x)
      (fun i x => t * Dφ i x - bumpD r y i x)
      (fun i j x => t * D2φ i j x - bumpD2 r y i j x) x := by
    filter_upwards [heq] with x hx
    rw [strongOp_smul_sub, StrongMax.strongOp_change_c A 0 c c' φ Dφ D2φ x, hA,
      strongOp_smul_one d c' (bump r y)]
    have hx' : strongOp (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c φ Dφ D2φ x =
        -(μ * φ x) := by
      have h := hx
      beta_reduce at h
      linarith
    rw [hx']
    have hΔ : d * (-K * bump r y x) ≤ d * ∑ i, bumpD2 r y i i x :=
      mul_le_mul_of_nonneg_left (neg_mul_bump_le_laplace (n := N) hr y x) hd.le
    have hWnn := bump_nonneg r y x
    simp only [hc']
    by_cases hxb : x ∈ ball y r
    · have h1 := hm x hxb
      have h2 : 0 ≤ (c x + μ - d * K) * bump r y x := mul_nonneg (by linarith) hWnn
      nlinarith
    · rw [mem_ball, dist_eq_norm, not_lt] at hxb
      have h0 := bump_eq_zero_of_le hr.le hxb
      rw [h0] at hΔ ⊢
      nlinarith
  have hBv : ∀ x ∈ frontier Ω, 0 ≤ ∑ i, (fun x => -inwardUnitNormal Ω x) x i *
      (t * Dφ i x - bumpD r y i x) + p0 x * (t * φ x - bump r y x) := by
    intro x hx
    have hxΩ : x ∉ Ω := fun h => hx.2 (by rwa [hΩo.interior_eq])
    have hxr : r < ‖x - y‖ := by
      by_contra h
      push Not at h
      exact hxΩ (hball (by rw [mem_closedBall, dist_eq_norm]; exact h))
    simp only [bumpD_eq_zero_of_lt hr.le hxr, bump_eq_zero_of_lt hr.le hxr, sub_zero]
    have e : ∑ i, (-inwardUnitNormal Ω x) i * (t * Dφ i x) + p0 x * (t * φ x) =
        t * (∑ i, (-inwardUnitNormal Ω x) i * Dφ i x + p0 x * φ x) := by
      rw [mul_add, Finset.mul_sum]
      simp only [mul_left_comm t]
    rw [e, hB x hx, mul_zero]
  have hvc : ContinuousOn (fun x => t * φ x - bump r y x) (closure Ω) :=
    (continuousOn_const.mul hφc).sub (continuous_bump r y).continuousOn
  have hDvc : ∀ i, ContinuousOn (fun x => t * Dφ i x - bumpD r y i x) (closure Ω) := fun i =>
    (continuousOn_const.mul (hDc i)).sub (continuous_bumpD r y i).continuousOn
  have hvnn : ∀ x ∈ Ω, 0 ≤ t * φ x - bump r y x := fun x hx => by
    linarith [hle x (subset_closure hx)]
  have hv₁ : t * φ x₁ - bump r y x₁ = 0 := by
    rw [ht, div_mul_cancel₀ _ (hpos x₁ hx₁).ne', sub_self]
  have hinf := PrincipalEigen.sInf_image_eq_zero hvc hvnn hx₁ hv₁
  have hz := lemma135_main hΩ continuousOn_const continuousOn_const
    (hc.add continuousOn_const) (ell_smul_one hd) (inner_normal_pos hΩ)
    (PrincipalEigen.lt_exponent N) hWv hvc hDvc hvnn hLv hBv hinf
  -- a boundary point forces `t = 0`, then the centre gives `W(y) = 0`
  obtain ⟨z, hz'⟩ : (frontier Ω).Nonempty :=
    nonempty_frontier_iff.2 ⟨hne, ne_univ_of_isBounded hN hΩbd⟩
  have hzΩ : z ∉ Ω := fun h => hz'.2 (by rwa [hΩo.interior_eq])
  have hzr : r < ‖z - y‖ := by
    by_contra h
    push Not at h
    exact hzΩ (hball (by rw [mem_closedBall, dist_eq_norm]; exact h))
  have hvz := hz z (frontier_subset_closure hz')
  simp only [bump_eq_zero_of_lt hr.le hzr, sub_zero] at hvz
  have ht0 : t = 0 := by
    rcases mul_eq_zero.1 hvz with h | h
    · exact h
    · exact absurd h (hpos z (frontier_subset_closure hz')).ne'
  have hyΩ : y ∈ Ω := hball (mem_closedBall_self hr.le)
  have hvy := hz y (subset_closure hyΩ)
  simp only [ht0, zero_mul, zero_sub, bump_self, neg_eq_zero] at hvy
  exact absurd hvy (by positivity)

end ReactionDiffusionLib.LamLou.Internal.SmallDiffusion

end
