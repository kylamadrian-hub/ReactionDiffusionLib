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
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma

/-!
# Uniqueness for the oblique derivative problem when `c ≤ 0`, `γ ≥ 0`

Gilbarg–Trudinger, §6.7, remark after Theorem 6.31 (p. 130): uniqueness holds when `c ≤ 0`,
`γ ≥ 0` and either `c ≢ 0` or `γ ≢ 0` (with `β · ν > 0`; without normalisation, `β · ν ≠ 0` and
`γ (β · ν) ≥ 0`), `Ω` connected.

Proof. Let `L u ≥ 0` in `Ω` and `N u ≤ 0` on `∂Ω`, and suppose `M = max_{Ω̄} u > 0`. If `M` is
attained in `Ω`, the strong maximum principle makes `u ≡ M`; then `c M ≥ 0` forces `c ≡ 0` and
`γ M ≤ 0` forces `γ ≡ 0` on `∂Ω`. Otherwise `M` is attained only at a boundary point `z`; at an
interior ball `B_R(y)` touching `z` the Hopf lemma gives `Du(z) · ν ≥ ε > 0`, `ν = (z - y)/R`, and
the maximality of `u(z)` along the direction `-β(z) + (s/2) ν` (`s = β(z) · ν > 0`), which enters
the ball, gives `Du(z) · β(z) ≥ (s/2) ε > 0`, so `N u(z) > 0`. The strong maximum principle and the
Hopf lemma are TauCeti's (`TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma`).

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.le_zero_of_oblique`: the one-sided principle.
* `ReactionDiffusionLib.ObliqueProblem.eqOn_zero_of_oblique`: uniqueness, with interior balls
  given as a hypothesis.
* `ReactionDiffusionLib.ObliqueProblem.eqOn_zero_of_oblique_of_isC2AlphaDomain`: uniqueness on a
  `C^{2,α}` domain in GT's sign form `β · ν ≠ 0`, `γ (β · ν) ≥ 0`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Filter Topology Metric TauCeti.PDE
open scoped InnerProductSpace NNReal

variable {n : ℕ}

/-- **One-sided maximum principle for the oblique problem with `c ≤ 0`, `γ ≥ 0`.** Let `Ω` be
open, bounded and preconnected; let `λ |ξ|² ≤ aⁱʲ ξᵢ ξⱼ` (`λ > 0`), `|aⁱʲ| ≤ Λ`, `‖b‖ ≤ B` and
`-C₀ ≤ c ≤ 0` in `Ω`, `γ ≥ 0` on `∂Ω`, and suppose `c ≢ 0` in `Ω` or `γ ≢ 0` on `∂Ω`. Assume that at
every `z ∈ ∂Ω` there is a ball `B_R(y) ⊆ Ω` with `‖z - y‖ = R` and `β(z) · (z - y) > 0`. If
`u ∈ C(Ω̄) ∩ C²(Ω)` has gradient extension `Du ∈ C(Ω̄)`, `L u ≥ 0` in `Ω` and
`γ u + Du · β ≤ 0` on `∂Ω`, then `u ≤ 0` on `Ω̄`. -/
theorem le_zero_of_oblique {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c γ u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {lam Λ B C₀ : ℝ}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hconn : IsPreconnected Ω) (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (ha : ∀ x ∈ Ω, ∀ i j, |a x i j| ≤ Λ) (hb : ∀ x ∈ Ω, ‖b x‖ ≤ B)
    (hc : ∀ x ∈ Ω, c x ≤ 0) (hcb : ∀ x ∈ Ω, -C₀ ≤ c x) (hγ : ∀ z ∈ frontier Ω, 0 ≤ γ z)
    (hball : ∀ z ∈ frontier Ω, ∃ y R, 0 < R ∧ ball y R ⊆ Ω ∧ ‖z - y‖ = R ∧
      0 < ⟪β z, z - y⟫_ℝ)
    (hnondeg : (∃ x ∈ Ω, c x ≠ 0) ∨ (∃ z ∈ frontier Ω, γ z ≠ 0))
    (hu : ContinuousOn u (closure Ω)) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hDu : ContinuousOn Du (closure Ω)) (hDuEq : EqOn Du (fderiv ℝ u) Ω)
    (hL : ∀ x ∈ Ω, 0 ≤ nonDivergenceOp a b c u x)
    (hN : ∀ z ∈ frontier Ω, γ z * u z + Du z (β z) ≤ 0) :
    ∀ x ∈ closure Ω, u x ≤ 0 := by
  intro x hx
  by_contra hpos
  rw [not_le] at hpos
  obtain ⟨p, hp, hmax⟩ := hΩb.isCompact_closure.exists_isMaxOn ⟨x, hx⟩ hu
  set M := u p with hM
  have hMpos : 0 < M := hpos.trans_le (hmax hx)
  have hcd : ∀ y ∈ Ω, ContDiffAt ℝ 2 u y := fun y hy ↦ hu2.contDiffAt (hΩ.mem_nhds hy)
  have hud : DifferentiableOn ℝ u Ω := hu2.differentiableOn (by norm_num)
  have hQ : ∀ y ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a y).toQuadraticForm' ξ :=
    fun y hy ξ ↦ by rw [toQuadraticForm'_eq_sum]; exact hell y hy ξ
  have htr : ∀ y ∈ Ω, (a y).trace ≤ ∑ _i : Fin n, Λ := fun y hy ↦
    Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (ha y hy i i)
  have hsub : ∀ y ∈ Ω, (-c) y * u y ≤ ∑ i, ∑ j, a y i j *
      fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ u y (b y) := fun y hy ↦ by
    have := hL y hy
    rw [nonDivergenceOp_apply] at this
    simp only [Pi.neg_apply, neg_mul]
    linarith
  by_cases hint : ∃ q ∈ Ω, u q = M
  · -- interior maximum: `u` is constant
    obtain ⟨q, hq, huq⟩ := hint
    have hconst := eqOn_const_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isMaxOn (c := -c)
      hΩ hq hconn hcd
      (fun y hy ↦ ⟨lam, hlam, eventually_of_mem (hΩ.mem_nhds hy) fun z hz ξ ↦ hQ z hz ξ⟩)
      (fun y hy ↦ isBoundedUnder_of_eventually_le
        (eventually_of_mem (hΩ.mem_nhds hy) fun z hz ↦ htr z hz))
      (fun y hy ↦ isBoundedUnder_of_eventually_le
        (eventually_of_mem (hΩ.mem_nhds hy) fun z hz ↦ hb z hz))
      (fun y hy ↦ by simpa using hc y hy)
      (fun y hy ↦ isBoundedUnder_of_eventually_le (a := C₀)
        (eventually_of_mem (hΩ.mem_nhds hy) fun z hz ↦ by
          simp only [Pi.neg_apply]; linarith [hcb z hz]))
      hsub (by rw [huq]; exact hMpos.le)
      (fun y hy ↦ by rw [mem_ofPred_eq, huq]; exact hmax (subset_closure hy))
    rw [huq] at hconst
    have hev : ∀ y ∈ Ω, u =ᶠ[𝓝 y] fun _ ↦ M := fun y hy ↦
      eventually_of_mem (hΩ.mem_nhds hy) fun z hz ↦ hconst hz
    have hDu0 : EqOn Du 0 (closure Ω) := by
      refine EqOn.of_subset_closure (fun y hy ↦ ?_) hDu continuousOn_const subset_closure le_rfl
      rw [hDuEq hy, (hev y hy).fderiv_eq, fderiv_const_apply]; rfl
    have huM : EqOn u (fun _ ↦ M) (closure Ω) :=
      EqOn.of_subset_closure (fun y hy ↦ hconst hy) hu continuousOn_const subset_closure le_rfl
    rcases hnondeg with ⟨y, hy, hcy⟩ | ⟨z, hz, hγz⟩
    · have hLy := hL y hy
      have hop : nonDivergenceOp a b c u y = nonDivergenceOp a b c (fun _ ↦ M) y := by
        rw [nonDivergenceOp_apply, nonDivergenceOp_apply, (hev y hy).fderiv_eq,
          ((hev y hy).fderiv).fderiv_eq, hconst hy]
        rfl
      rw [hop, nonDivergenceOp_const] at hLy
      exact hcy (le_antisymm (hc y hy) (by nlinarith))
    · have hNz := hN z hz
      rw [huM (frontier_subset_closure hz), hDu0 (frontier_subset_closure hz)] at hNz
      simp only [Pi.zero_apply, zero_apply, add_zero] at hNz
      have := hγ z hz
      exact hγz (le_antisymm (by nlinarith) this)
  · -- boundary maximum: Hopf lemma
    simp only [not_exists, not_and] at hint
    have hpΩ : p ∉ Ω := fun h ↦ hint p h rfl
    have hpf : p ∈ frontier Ω := by
      rw [hΩ.frontier_eq]; exact ⟨hp, hpΩ⟩
    obtain ⟨y, R, hR, hballΩ, hpy, hβpos⟩ := hball p hpf
    have hlt : ∀ z ∈ ball y R, u z < u p := fun z hz ↦
      lt_of_le_of_ne (hmax (subset_closure (hballΩ hz))) (hint z (hballΩ hz))
    obtain ⟨ε, hε, δ, hδ, hhopf⟩ := exists_pos_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv
      (c := -c) (Λ := ∑ _i : Fin n, Λ) (β := B) (γ := C₀) hR
      (by rw [mem_sphere, dist_eq_norm]; exact hpy) hlam
      (fun z hz ↦ hQ z (hballΩ hz)) (fun z hz ↦ htr z (hballΩ hz))
      (fun z hz ↦ hb z (hballΩ hz))
      (fun z hz ↦ by simp only [Pi.neg_apply]; linarith [hcb z (hballΩ hz)])
      (fun z hz ↦ hcd z (hballΩ hz))
      ((hu p hp).mono (fun z hz ↦ subset_closure (hballΩ hz)))
      (fun z hz ↦ hsub z (hballΩ hz)) hlt
      (Or.inr (Or.inl ⟨fun z hz ↦ by simpa using hc z (hballΩ hz), hMpos.le⟩))
    set ν : EuclideanSpace ℝ (Fin n) := R⁻¹ • (p - y) with hν
    have hνy : ⟪ν, y - p⟫_ℝ = -R := by
      rw [hν, real_inner_smul_left, ← neg_sub p y, inner_neg_right, real_inner_self_eq_norm_sq,
        hpy]
      field_simp
    -- the normal derivative is at least `ε`
    obtain ⟨ε₁, hε₁, hseg₁⟩ := exists_add_smul_mem_ball (w := -ν) hpy
      (by rw [inner_neg_left, hνy, neg_neg]; exact hR)
    have hnormal : Du p (-ν) ≤ -ε :=
      apply_le_of_sub_le_mul (ε := min δ ε₁) hΩ hu hud hDu hDuEq hp (lt_min hδ hε₁)
        (fun t ht ↦ hballΩ (hseg₁ t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩))
        (fun t ht ↦ by
          have := hhopf t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
          rw [smul_neg, ← sub_eq_add_neg]
          linarith)
    rw [map_neg] at hnormal
    -- the oblique derivative is positive
    set s : ℝ := ⟪β p, ν⟫_ℝ with hs
    have hspos : 0 < s := by
      rw [hs, hν, real_inner_smul_right]; exact mul_pos (inv_pos.2 hR) hβpos
    set w : EuclideanSpace ℝ (Fin n) := -β p + (s / 2) • ν with hw
    have hwy : 0 < ⟪w, y - p⟫_ℝ := by
      have h1 : ⟪β p, y - p⟫_ℝ = -(R * s) := by
        rw [hs, hν, real_inner_smul_right, ← neg_sub p y, inner_neg_right]
        field_simp
      rw [hw, inner_add_left, inner_neg_left, real_inner_smul_left, h1, hνy]
      nlinarith
    obtain ⟨ε₂, hε₂, hseg₂⟩ := exists_add_smul_mem_ball hpy hwy
    have hDw := apply_nonpos_of_isMaxOn hΩ hu hud hDu hDuEq hp hmax hε₂
      fun t ht ↦ hballΩ (hseg₂ t ht)
    rw [hw, map_add, map_neg, map_smul, smul_eq_mul] at hDw
    have hNp := hN p hpf
    have := hγ p hpf
    nlinarith [mul_nonneg this hMpos.le]

/-- **Uniqueness for the oblique problem with `c ≤ 0`, `γ ≥ 0`** (hypotheses of
`ReactionDiffusionLib.ObliqueProblem.le_zero_of_oblique`): if `L u = 0` in `Ω` and
`γ u + Du · β = 0` on `∂Ω`, then `u = 0` on `Ω̄`. -/
theorem eqOn_zero_of_oblique {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c γ u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {lam Λ B C₀ : ℝ}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hconn : IsPreconnected Ω) (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (ha : ∀ x ∈ Ω, ∀ i j, |a x i j| ≤ Λ) (hb : ∀ x ∈ Ω, ‖b x‖ ≤ B)
    (hc : ∀ x ∈ Ω, c x ≤ 0) (hcb : ∀ x ∈ Ω, -C₀ ≤ c x) (hγ : ∀ z ∈ frontier Ω, 0 ≤ γ z)
    (hball : ∀ z ∈ frontier Ω, ∃ y R, 0 < R ∧ ball y R ⊆ Ω ∧ ‖z - y‖ = R ∧
      0 < ⟪β z, z - y⟫_ℝ)
    (hnondeg : (∃ x ∈ Ω, c x ≠ 0) ∨ (∃ z ∈ frontier Ω, γ z ≠ 0))
    (hu : ContinuousOn u (closure Ω)) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hDu : ContinuousOn Du (closure Ω)) (hDuEq : EqOn Du (fderiv ℝ u) Ω)
    (hL : ∀ x ∈ Ω, nonDivergenceOp a b c u x = 0)
    (hN : ∀ z ∈ frontier Ω, γ z * u z + Du z (β z) = 0) :
    EqOn u 0 (closure Ω) := by
  intro x hx
  have h1 := le_zero_of_oblique hΩ hΩb hconn hlam hell ha hb hc hcb hγ hball hnondeg hu hu2 hDu
    hDuEq (fun y hy ↦ (hL y hy).ge) (fun z hz ↦ (hN z hz).le) x hx
  have h2 := le_zero_of_oblique (u := -u) (Du := fun y ↦ -Du y) hΩ hΩb hconn hlam hell ha hb hc
    hcb hγ hball hnondeg hu.neg hu2.neg hDu.neg (fun y hy ↦ by simp only [fderiv_neg, hDuEq hy])
    (fun y hy ↦ by rw [nonDivergenceOp_neg, hL y hy, neg_zero])
    (fun z hz ↦ by
      simp only [Pi.neg_apply, neg_apply]
      linarith [hN z hz]) x hx
  simp only [Pi.neg_apply, Left.neg_nonpos_iff] at h2
  exact le_antisymm h1 h2

/-- **Gilbarg–Trudinger, remark after Theorem 6.31 (p. 130): uniqueness.** Let `Ω` be a
preconnected `C^{2,α}` domain, `L` strictly elliptic with bounded coefficients and `c ≤ 0`, and
`N u = γ u + β · Du` with `β · ν ≠ 0` and `γ (β · ν) ≥ 0` on `∂Ω` (`ν` the outward unit normal),
and suppose `c ≢ 0` in `Ω` or `γ ≢ 0` on `∂Ω`. If `u ∈ C(Ω̄) ∩ C²(Ω)` has gradient extension
`Du ∈ C(Ω̄)`, `L u = 0` in `Ω` and `N u = 0` on `∂Ω`, then `u = 0` on `Ω̄`. -/
theorem eqOn_zero_of_oblique_of_isC2AlphaDomain {hn : 0 < n} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c γ u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {lam Λ B C₀ : ℝ}
    (hΩ : IsC2AlphaDomain hn Ω α) (hconn : IsPreconnected Ω) (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (ha : ∀ x ∈ Ω, ∀ i j, |a x i j| ≤ Λ) (hb : ∀ x ∈ Ω, ‖b x‖ ≤ B)
    (hc : ∀ x ∈ Ω, c x ≤ 0) (hcb : ∀ x ∈ Ω, -C₀ ≤ c x)
    (hobl : ∀ z ∈ frontier Ω, ⟪β z, -inwardUnitNormal Ω z⟫_ℝ ≠ 0)
    (hγ_sign : ∀ z ∈ frontier Ω, 0 ≤ γ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ)
    (hnondeg : (∃ x ∈ Ω, c x ≠ 0) ∨ (∃ z ∈ frontier Ω, γ z ≠ 0))
    (hu : ContinuousOn u (closure Ω)) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hDu : ContinuousOn Du (closure Ω)) (hDuEq : EqOn Du (fderiv ℝ u) Ω)
    (hL : ∀ x ∈ Ω, nonDivergenceOp a b c u x = 0)
    (hN : ∀ z ∈ frontier Ω, γ z * u z + Du z (β z) = 0) :
    EqOn u 0 (closure Ω) := by
  classical
  -- normalise the sign of `(β, γ)` pointwise so that `β · ν > 0`
  set σ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ if 0 < ⟪β z, -inwardUnitNormal Ω z⟫_ℝ then 1 else -1 with hσ
  have hσ2 : ∀ z, σ z = 1 ∨ σ z = -1 := fun z ↦ by
    simp only [hσ]; split_ifs <;> simp
  have hσpos : ∀ z ∈ frontier Ω, 0 < σ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ := fun z hz ↦ by
    simp only [hσ]
    split_ifs with h
    · simpa using h
    · have := hobl z hz
      have : ⟪β z, -inwardUnitNormal Ω z⟫_ℝ < 0 := lt_of_le_of_ne (not_lt.1 h) this
      linarith
  refine eqOn_zero_of_oblique (β := fun z ↦ σ z • β z) (γ := fun z ↦ σ z * γ z) hΩ.isOpen
    hΩ.isBounded hconn hlam hell ha hb hc hcb (fun z hz ↦ ?_) (fun z hz ↦ ?_) ?_ hu hu2 hDu
    hDuEq hL (fun z hz ↦ ?_)
  · -- `σ γ ≥ 0`
    have h1 := hγ_sign z hz
    have h2 := hσpos z hz
    have h3 : 0 ≤ (σ z * γ z) * (σ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ) := by
      have : σ z * σ z = 1 := by rcases hσ2 z with h | h <;> rw [h] <;> norm_num
      calc (0 : ℝ) ≤ γ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ := h1
        _ = (σ z * σ z) * (γ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ) := by rw [this, one_mul]
        _ = _ := by ring
    exact nonneg_of_mul_nonneg_left h3 h2
  · -- interior balls
    obtain ⟨hν, R, hR, hsub⟩ := exists_ball_subset_of_isC2AlphaDomain hΩ hz
    refine ⟨z + R • inwardUnitNormal Ω z, R, hR, hsub, by simp [norm_smul, hν, abs_of_pos hR], ?_⟩
    rw [show z - (z + R • inwardUnitNormal Ω z) = R • -inwardUnitNormal Ω z by
      rw [sub_add_cancel_left, smul_neg], real_inner_smul_right, real_inner_smul_left]
    exact mul_pos hR (hσpos z hz)
  · rcases hnondeg with h | ⟨z, hz, hγz⟩
    · exact Or.inl h
    · refine Or.inr ⟨z, hz, ?_⟩
      rcases hσ2 z with h | h <;> simp [h, hγz]
  · simp only [map_smul, smul_eq_mul]
    rw [mul_assoc, ← mul_add, hN z hz, mul_zero]

end ReactionDiffusionLib.ObliqueProblem
