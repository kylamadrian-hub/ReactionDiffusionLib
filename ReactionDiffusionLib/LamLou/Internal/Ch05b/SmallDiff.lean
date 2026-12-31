/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05b.Bump2
public import ReactionDiffusionLib.LamLou.Internal.Ch05b.Thm524
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSolution
import ReactionDiffusionLib.LamLou.Internal.Ch05.Bridge
import ReactionDiffusionLib.LamLou.Internal.Ch05.Neumann
import ReactionDiffusionLib.LamLou.Internal.Ch05.Prop521
import ReactionDiffusionLib.LamLou.Internal.Ch05.Uniqueness
import ReactionDiffusionLib.LamLou.Ch01.Prop1_3_19
import ReactionDiffusionLib.LamLou.Ch05.Thm5_2_2_ii

/-!
# Small diffusion: interior bounds for the positive equilibrium (towards Lam–Lou, Thm 5.2.5(1))

For the positive equilibrium `θ` of (5.11) and a ball `B̄_r(x₀) ⊆ Ω`:

* `bump_le_equilibrium`: `s W` with `W = ((r² − |x − x₀|²)⁺)³` is a classical subequilibrium if
  `m − s r⁶ ≥ η ≥ d (N + 4)²/r²` in `B_r(x₀)` (`ΔW ≥ −((N + 4)²/r²) W`); hence `s r⁶ ≤ θ(x₀)`.
* `equilibrium_le_bump`: `A + K(r⁶ − W)` is a classical superequilibrium if `m + η ≤ A` in
  `B_r(x₀)`, `m ≤ A + K r⁶` in `Ω` and `d K (N + 4)² r⁴ ≤ A η`; hence `θ(x₀) ≤ A`.

Both barriers are constant near `∂Ω`, so the Neumann condition holds trivially; the comparison
is `Ch05.le_of_isClassicalSub_of_isClassicalSuper`. Consequence: `θ_d(x₀) → m(x₀)⁺` as `d → 0`
for every `x₀ ∈ Ω` (`tendsto_equilibrium_small_diffusion`).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology Metric TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.SmallDiffusion
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E} {m m' θ : E → ℝ} {d : ℝ}

/-- A positive equilibrium of (5.11) as a classical solution with zeroth-order coefficient
`m' − θ` (`m'` the continuous extension of `m`), positive on `Ω̄`. -/
theorem equilibrium_classical (hm'm : EqOn m' m Ω)
    (hθ : IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ ∧
      IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ)
    (hθpos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ x) :
    IsObliqueClassicalSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
        (fun x => m' x - (fun _ => (1 : ℝ)) x * θ x) (fun x => -inwardUnitNormal Ω x) 0 0 θ ∧
      ∀ x ∈ closure Ω, 0 < θ x := by
  have hθcl := Ch05.isObliqueClassicalSolution_congr_c
    (c' := fun x => m' x - (fun _ => (1 : ℝ)) x * θ x)
    (fun x hx => by simp only [hm'm hx, one_mul]) (Ch05.subSuper_iff_classical_one.mp hθ)
  obtain ⟨δ, hδ, hδθ⟩ := hθpos
  exact ⟨hθcl, fun x hx => lt_of_lt_of_le hδ (ContinuousWithinAt.closure_le hx
    continuousWithinAt_const ((hθcl.2.1 x hx).mono subset_closure) hδθ)⟩

theorem frontier_dist_gt {x₀ : E} {r : ℝ} (hΩo : IsOpen Ω) (hball : closedBall x₀ r ⊆ Ω)
    {z : E} (hz : z ∈ frontier Ω) : r < ‖z - x₀‖ := by
  by_contra h
  push Not at h
  have hzΩ : z ∈ Ω := hball (mem_closedBall.2 (by rw [dist_eq_norm]; exact h))
  exact hz.2 (by rwa [hΩo.interior_eq])

/-- **Interior lower bound** by the bump subequilibrium. -/
theorem bump_le_equilibrium (hΩ : IsSmoothConnectedDomain Ω) (hm'c : ContinuousOn m' (closure Ω))
    (hm'm : EqOn m' m Ω) (hd : 0 < d)
    (hθ : IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ ∧
      IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ)
    (hθpos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ x) {x₀ : E} {r s η : ℝ} (hr : 0 < r)
    (hball : closedBall x₀ r ⊆ Ω) (hs : 0 ≤ s) (hη : ∀ x ∈ ball x₀ r, η ≤ m x - s * r ^ 6)
    (hdη : d * (((N : ℝ) + 4) ^ 2 / r ^ 2) ≤ η) : s * r ^ 6 ≤ θ x₀ := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨hθcl, hθpos'⟩ := equilibrium_classical hm'm hθ hθpos
  have hsetN := Ch05.isObliqueEllipticSetting_neumann hΩ hd hm'c
  set w : E → ℝ := fun z => 0 + s * bump r x₀ z with hw
  have hwC : ContDiff ℝ 2 w := contDiff_const.add (contDiff_const.mul (contDiff_bump r x₀))
  have hκ : 0 ≤ ((N : ℝ) + 4) ^ 2 / r ^ 2 := by positivity
  have hsub : Ch05.IsClassicalSub Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => m' x - (fun _ => (1 : ℝ)) x * w x) (fun x => -inwardUnitNormal Ω x) 0 w := by
    refine ⟨hwC.contDiffOn, hwC.continuous.continuousOn, fderiv ℝ w,
      (hwC.continuous_fderiv two_ne_zero).continuousOn, fun _ _ => rfl, fun x hx => ?_,
      fun z hz => ?_⟩
    · rw [hw, nonDivergenceOp_const_add_mul_bump]
      have hL := neg_mul_bump_le_laplace hr x₀ x
      have hb0 := bump_nonneg r x₀ x
      have a1 : d * s * (-(((N : ℝ) + 4) ^ 2 / r ^ 2) * bump r x₀ x) ≤
          d * s * ∑ i, bumpD2 r x₀ i i x := mul_le_mul_of_nonneg_left hL (by positivity)
      have hdκ : 0 ≤ d * (((N : ℝ) + 4) ^ 2 / r ^ 2) := by positivity
      by_cases hxb : x ∈ ball x₀ r
      · have h1 := hη x hxb
        have h2 : s * bump r x₀ x ≤ s * r ^ 6 := mul_le_mul_of_nonneg_left (bump_le r x₀ x) hs
        have hmx : m' x = m x := hm'm hx
        have a2 : d * (((N : ℝ) + 4) ^ 2 / r ^ 2) * (s * bump r x₀ x) ≤
            (m' x - 1 * (0 + s * bump r x₀ x)) * (0 + s * bump r x₀ x) :=
          mul_le_mul (by rw [hmx]; linarith) (by linarith) (by positivity) (by
            rw [hmx]; linarith)
        nlinarith
      · have hb : bump r x₀ x = 0 := bump_eq_zero_of_le hr.le (by
          rw [mem_ball, dist_eq_norm, not_lt] at hxb
          exact hxb)
        rw [hb] at a1 ⊢
        nlinarith
    · have h0 : fderiv ℝ w z = 0 := by
        rw [hw, fderiv_const_add, fderiv_const_mul ((contDiff_bump r x₀).differentiable
          two_ne_zero z), fderiv_bump_eq_zero_of_lt hr.le (frontier_dist_gt hΩo hball hz),
          smul_zero]
      simp [h0]
  have key := Ch05.le_of_isClassicalSub_of_isClassicalSuper hsetN (g := fun _ => 1)
    continuousOn_const (fun _ _ => one_pos) hsub (Ch05.isClassicalSuper_of_classical hθcl)
    hθpos' x₀ (subset_closure (hball (mem_closedBall_self hr.le)))
  simpa [hw, bump_self] using key

/-- **Interior upper bound** by the superequilibrium `A + K(r⁶ − W)`. -/
theorem equilibrium_le_bump (hΩ : IsSmoothConnectedDomain Ω) (hm'c : ContinuousOn m' (closure Ω))
    (hm'm : EqOn m' m Ω) (hd : 0 < d)
    (hθ : IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ ∧
      IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ)
    (hθpos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ x) {x₀ : E} {r A K η : ℝ} (hr : 0 < r)
    (hball : closedBall x₀ r ⊆ Ω) (hA : 0 < A) (hK : 0 ≤ K) (hη0 : 0 < η)
    (hη : ∀ x ∈ ball x₀ r, m x + η ≤ A) (hM : ∀ x ∈ Ω, m x ≤ A + K * r ^ 6)
    (hdK : d * K * ((((N : ℝ) + 4) ^ 2 / r ^ 2) * r ^ 6) ≤ A * η) : θ x₀ ≤ A := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨hθcl, hθpos'⟩ := equilibrium_classical hm'm hθ hθpos
  have hsetN := Ch05.isObliqueEllipticSetting_neumann hΩ hd hm'c
  set W : E → ℝ := fun z => (A + K * r ^ 6) + -K * bump r x₀ z with hW
  have hWC : ContDiff ℝ 2 W := contDiff_const.add (contDiff_const.mul (contDiff_bump r x₀))
  have hκ : 0 ≤ ((N : ℝ) + 4) ^ 2 / r ^ 2 := by positivity
  have hWA : ∀ x, A ≤ W x := fun x => by
    have := mul_le_mul_of_nonneg_left (bump_le r x₀ x) hK
    simp only [hW]
    linarith
  have hsup : Ch05.IsClassicalSuper Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => m' x - (fun _ => (1 : ℝ)) x * W x) (fun x => -inwardUnitNormal Ω x) 0 W := by
    refine ⟨hWC.contDiffOn, hWC.continuous.continuousOn, fderiv ℝ W,
      (hWC.continuous_fderiv two_ne_zero).continuousOn, fun _ _ => rfl, fun x hx => ?_,
      fun z hz => ?_⟩
    · have hWx := hWA x
      rw [hW, nonDivergenceOp_const_add_mul_bump]
      have hL := neg_mul_bump_le_laplace hr x₀ x
      have hb0 := bump_nonneg r x₀ x
      have a1 : d * K * (-(((N : ℝ) + 4) ^ 2 / r ^ 2) * bump r x₀ x) ≤
          d * K * ∑ i, bumpD2 r x₀ i i x := mul_le_mul_of_nonneg_left hL (by positivity)
      have hmx : m' x = m x := hm'm hx
      by_cases hxb : x ∈ ball x₀ r
      · have h1 := hη x hxb
        have h2 : d * K * (((N : ℝ) + 4) ^ 2 / r ^ 2) * bump r x₀ x ≤
            d * K * ((((N : ℝ) + 4) ^ 2 / r ^ 2) * r ^ 6) := by
          rw [mul_assoc (d * K)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bump_le r x₀ x) hκ)
            (by positivity)
        have a2 : A * η ≤ (A + K * r ^ 6 + -K * bump r x₀ x) *
            (A + K * r ^ 6 + -K * bump r x₀ x - m' x) :=
          mul_le_mul (by simpa [hW] using hWx) (by
            have := hWx; simp only [hW] at this; rw [hmx]; linarith) hη0.le (by linarith)
        nlinarith
      · have hb : bump r x₀ x = 0 := bump_eq_zero_of_le hr.le (by
          rw [mem_ball, dist_eq_norm, not_lt] at hxb
          exact hxb)
        rw [hb] at a1 ⊢
        have h3 := hM x hx
        have a2 : 0 ≤ (A + K * r ^ 6 + -K * 0) * (A + K * r ^ 6 + -K * 0 - m' x) :=
          mul_nonneg (by nlinarith) (by rw [hmx]; linarith)
        simp only [hb] at ⊢
        ring_nf
        ring_nf at a1 a2
        linarith
    · have h0 : fderiv ℝ W z = 0 := by
        rw [hW, fderiv_const_add, fderiv_const_mul ((contDiff_bump r x₀).differentiable
          two_ne_zero z), fderiv_bump_eq_zero_of_lt hr.le (frontier_dist_gt hΩo hball hz),
          smul_zero]
      simp [h0]
  have key := Ch05.le_of_isClassicalSub_of_isClassicalSuper hsetN (g := fun _ => 1)
    continuousOn_const (fun _ _ => one_pos) (Ch05.isClassicalSub_of_classical hθcl) hsup
    (fun x _ => lt_of_lt_of_le hA (hWA x)) x₀ (subset_closure (hball (mem_closedBall_self hr.le)))
  calc θ x₀ ≤ W x₀ := key
    _ = A := by simp only [hW, bump_self]; ring

/-- **Pointwise small-diffusion limit in `Ω`**: `θ_d(x₀) → m(x₀)⁺` as `d → 0+`, for every
family of positive equilibria and every `x₀ ∈ Ω`. -/
theorem tendsto_equilibrium_small_diffusion (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0}
    (hα : 0 < α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω) {d₀ : ℝ} (hd₀ : 0 < d₀)
    {θ : ℝ → E → ℝ} (hθ : ∀ d : ℝ, 0 < d → d < d₀ →
      (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d) ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ d x))
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    Tendsto (fun d => θ d x₀) (𝓝[>] 0) (𝓝 (max (m x₀) 0)) := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨m', hm'c, hm'm⟩ := Ch05.exists_continuousOn_closure_eqOn_of_holderOnWith hα hm
  obtain ⟨B, hB⟩ := bddAbove_image_of_holderOnWith hΩ hα hm
  obtain ⟨Km, hKm⟩ := hm
  have hmc : ContinuousAt m x₀ := (hKm.continuousOn hα).continuousAt (hΩo.mem_nhds hx₀)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨r₀, hr₀, hr₀m⟩ := Metric.continuousAt_iff.1 hmc (ε / 4) (by positivity)
  obtain ⟨r₁, hr₁, hr₁Ω⟩ := Metric.isOpen_iff.1 hΩo x₀ hx₀
  set r : ℝ := min r₀ r₁ / 2 with hrdef
  have hr : 0 < r := by positivity
  have hrr₀ : r < r₀ := by
    have := min_le_left r₀ r₁
    rw [hrdef]
    linarith
  have hrr₁ : r < r₁ := by
    have := min_le_right r₀ r₁
    rw [hrdef]
    linarith
  have hball : closedBall x₀ r ⊆ Ω := (closedBall_subset_ball hrr₁).trans hr₁Ω
  have hmball : ∀ x ∈ ball x₀ r, |m x - m x₀| < ε / 4 := fun x hx => by
    have := hr₀m (lt_trans (mem_ball.1 hx) hrr₀)
    rwa [Real.dist_eq] at this
  set L : ℝ := max (m x₀) 0 with hLdef
  have hL0 : 0 ≤ L := le_max_right _ _
  set A : ℝ := L + ε / 2 with hAdef
  have hA : 0 < A := by positivity
  set K : ℝ := max (B - A) 0 / r ^ 6 with hKdef
  have hK : 0 ≤ K := by positivity
  have hKr : K * r ^ 6 = max (B - A) 0 := by rw [hKdef]; field_simp
  set κ : ℝ := ((N : ℝ) + 4) ^ 2 / r ^ 2 with hκdef
  have hκ : 0 ≤ κ := by positivity
  set δ₁ : ℝ := A * (ε / 4) / (K * (κ * r ^ 6) + 1) with hδ₁def
  set δ₂ : ℝ := (ε / 4) / (κ + 1) with hδ₂def
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := by positivity
  refine ⟨min (min δ₁ δ₂) d₀, by positivity, fun {d} hd hdist => ?_⟩
  have hd0 : (0 : ℝ) < d := hd
  rw [Real.dist_eq, sub_zero, abs_of_pos hd0] at hdist
  have hdδ₁ : d < δ₁ := hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdδ₂ : d < δ₂ := hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdd₀ : d < d₀ := hdist.trans_le (min_le_right _ _)
  obtain ⟨hθd, hθpos⟩ := hθ d hd0 hdd₀
  have hθx₀ : 0 < θ d x₀ := by
    obtain ⟨δ, hδ, hδθ⟩ := hθpos
    exact lt_of_lt_of_le hδ (hδθ x₀ hx₀)
  rw [Real.dist_eq, abs_lt]
  constructor
  · by_cases hmx : m x₀ ≤ ε / 2
    · have : L ≤ ε / 2 := max_le hmx (by positivity)
      linarith
    · push Not at hmx
      have hLm : L = m x₀ := max_eq_left (by linarith)
      set s : ℝ := (m x₀ - ε / 2) / r ^ 6 with hsdef
      have hs : 0 ≤ s := div_nonneg (by linarith) (by positivity)
      have hsr : s * r ^ 6 = m x₀ - ε / 2 := by rw [hsdef]; field_simp
      have hdκ : d * κ ≤ ε / 4 := by
        have h1 : d * (κ + 1) < ε / 4 := (lt_div_iff₀ (by positivity)).1 hdδ₂
        nlinarith
      have key := bump_le_equilibrium hΩ hm'c hm'm hd0 hθd hθpos hr hball hs
        (η := ε / 4) (fun x hx => by
          have := abs_lt.1 (hmball x hx)
          rw [hsr]
          linarith) hdκ
      rw [hsr] at key
      linarith
  · have hdK : d * K * (κ * r ^ 6) ≤ A * (ε / 4) := by
      have h1 : d * (K * (κ * r ^ 6) + 1) < A * (ε / 4) := (lt_div_iff₀ (by positivity)).1 hdδ₁
      nlinarith
    have key := equilibrium_le_bump hΩ hm'c hm'm hd0 hθd hθpos hr hball hA hK
      (η := ε / 4) (by positivity) (fun x hx => by
        have := abs_lt.1 (hmball x hx)
        have : m x₀ ≤ L := le_max_left _ _
        linarith)
      (fun x hx => by
        have h1 : m x ≤ B := hB ⟨x, hx, rfl⟩
        have h2 : B - A ≤ max (B - A) 0 := le_max_left _ _
        linarith) hdK
    linarith

/-- **Existence of the positive equilibrium for small diffusion** (Theorem 5.2.5(1), first
half): if `m > 0` somewhere, then `μ_1(d) < 0` for `0 < d < d₀` (Proposition 1.3.19:
`μ_1(d) → −max m < 0`), and Theorem 5.2.2(2) applies. -/
theorem exists_equilibrium_small_diffusion (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω) (hpos : ∃ x ∈ Ω, 0 < m x) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d < d₀ → ∃ θ : E → ℝ,
      (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ x) := by
  obtain ⟨μ1, hμ1⟩ := exists_neumann_mu1 hΩ hα hm
  have hlim := ((lamlou_prop_1_3_19 hΩ hα hα1 hm).2.1 μ1 hμ1).1
  have hbdd := bddAbove_image_of_holderOnWith hΩ hα hm
  obtain ⟨x₁, hx₁, hmx₁⟩ := hpos
  have hsup : 0 < sSup (m '' Ω) := lt_of_lt_of_le hmx₁ (le_csSup hbdd ⟨x₁, hx₁, rfl⟩)
  have hev : ∀ᶠ d in 𝓝[>] (0 : ℝ), μ1 d < 0 := hlim.eventually (gt_mem_nhds (by linarith))
  obtain ⟨d₀, hd₀, hd₀'⟩ := (Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev))
  refine ⟨d₀, hd₀, fun d hd hdd => ?_⟩
  have hneg : μ1 d < 0 := hd₀' (by rw [Real.dist_eq, sub_zero, abs_of_pos hd]; exact hdd) hd
  obtain ⟨θ, h1, h2, -, -, -⟩ := lamlou_thm_5_2_2_ii hΩ hα hα1 hm hd (hμ1 d hd) hneg
  exact ⟨θ, h1, h2⟩

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
