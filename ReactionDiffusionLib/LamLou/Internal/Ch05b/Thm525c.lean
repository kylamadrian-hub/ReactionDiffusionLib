/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05b.Thm525b
public import ReactionDiffusionLib.LamLou.Internal.Ch05b.Thm525
import ReactionDiffusionLib.LamLou.Internal.Ch05.Bridge
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Lam–Lou, Theorem 5.2.5 (small diffusion, uniformly on `Ω`)

"1. If `m > 0` somewhere, then `θ_d` exists for all `0 < d ≪ 1` and `lim_{d→0} θ_d = m_+`."

Route: for every base point `y ∈ Ω` the barriers `s (q⁺)³` and `C₀ − K (q⁺)³` of
`Ch05b.Thm525a`, with the bent bump argument `q = r² − |x − y|² + μ (ρ(x) − ρ(y))` of
`Ch05b.Thm525b` (`ρ` a defining function), satisfy the Neumann boundary inequalities, and all
constants are independent of `y`. Hence `m_+(y) − ε < θ_d(y) < m_+(y) + ε` for all `y ∈ Ω` once
`d` is small, with `r` fixed by the uniform continuity of `m` on `Ω̄`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.tendstoUniformlyOn_equilibrium_small_diffusion`
* `ReactionDiffusionLib.LamLou.Internal.Ch05b.lamlou_thm_5_2_5_internal`: the statement of the
  statement `ReactionDiffusionLib.LamLou.lamlou_thm_5_2_5`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology Metric TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

theorem eventually_lt_of_tendsto_zero {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {c : ℝ}
    (hc : 0 < c) : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r < c := by
  have : Tendsto f (𝓝 0) (𝓝 0) := by simpa [h0] using hf.tendsto 0
  exact (this.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds

theorem one_add_cube_le {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : (1 + γ) ^ 3 ≤ 1 + 7 * γ := by
  nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]

theorem super_hint {mx C₀ K c lap d K0 Bε ε : ℝ} (hK : 0 ≤ K) (hd : 0 ≤ d) (hK0 : 0 ≤ K0)
    (hl : -K0 * c ≤ lap) (hKc : K * c ≤ Bε) (hA' : ε / 2 ≤ C₀ + -K * c) (hε : 0 < ε)
    (hmW : 3 * ε / 8 ≤ C₀ + -K * c - mx) (hdK : d * K0 * Bε ≤ 3 * ε ^ 2 / 16) :
    (mx - (C₀ + -K * c)) * (C₀ + -K * c) ≤ d * K * lap := by
  set W := C₀ + -K * c
  have e1 : (mx - W) * W ≤ -(3 * ε / 8) * W :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e2 : -(3 * ε / 8) * W ≤ -(3 * ε / 8) * (ε / 2) :=
    mul_le_mul_of_nonpos_left hA' (by linarith)
  have e3 : d * K * (-K0 * c) ≤ d * K * lap := mul_le_mul_of_nonneg_left hl (mul_nonneg hd hK)
  have e4 : d * K0 * (K * c) ≤ d * K0 * Bε := mul_le_mul_of_nonneg_left hKc (mul_nonneg hd hK0)
  have e5 : d * K * (-K0 * c) = -(d * K0 * (K * c)) := by ring
  linarith

theorem sub_hint {mx s c lap d K0 ε : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hl : -K0 * c ≤ lap) (hmS : ε / 4 ≤ mx - s * c) (hdK : d * K0 ≤ ε / 4) :
    0 ≤ d * s * lap + (mx - s * c) * (s * c) := by
  have e1 : d * s * (-K0 * c) ≤ d * s * lap := mul_le_mul_of_nonneg_left hl (mul_nonneg hd hs)
  have e2 : ε / 4 * (s * c) ≤ (mx - s * c) * (s * c) :=
    mul_le_mul_of_nonneg_right hmS (mul_nonneg hs hc)
  have e3 : d * K0 * (s * c) ≤ ε / 4 * (s * c) :=
    mul_le_mul_of_nonneg_right hdK (mul_nonneg hs hc)
  have e4 : d * s * (-K0 * c) = -(d * K0 * (s * c)) := by ring
  linarith

/-- **Uniform small-diffusion limit**: `θ_d → m_+` uniformly on `Ω` as `d → 0+`. -/
theorem tendstoUniformlyOn_equilibrium_small_diffusion {Ω : Set E}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) {m : E → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω) {d₀ : ℝ} (hd₀ : 0 < d₀) {θ : ℝ → E → ℝ}
    (hθ : ∀ d : ℝ, 0 < d → d < d₀ →
      (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d) ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ d x)) :
    TendstoUniformlyOn θ (fun x => max (m x) 0) (𝓝[>] 0) Ω := by
  have hΩs := (isSmoothConnectedDomain_iff.1 hΩ).1
  have hcpt : IsCompact (closure Ω) := hΩs.isBounded.isCompact_closure
  obtain ⟨m', hm'c, hm'm⟩ := Ch05.exists_continuousOn_closure_eqOn_of_holderOnWith hα hm
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hm'c
  set B : ℝ := max C 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hmB : ∀ x ∈ closure Ω, |m' x| ≤ B := fun x hx => by
    have := hC x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨ρ, hρ, hρ0, hfr, G, L, H, m₀, hG, hL, hH, hm₀, hGb, hlip, hHb, hT, hn⟩ :=
    exists_defining_bounds hΩ
  have hρd : Differentiable ℝ ρ := hρ.differentiable two_ne_zero
  have hν : ∀ z ∈ frontier Ω, ‖inwardUnitNormal Ω z‖ = 1 := fun z hz =>
    (Internal.exists_ball_subset_of_isSmoothBoundedDomain hΩs hz).1
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- uniform continuity of `m'`
  obtain ⟨δm, hδm, hδm'⟩ := Metric.uniformContinuousOn_iff.1
    (hcpt.uniformContinuousOn_of_continuous hm'c) (ε / 8) (by positivity)
  -- the radius
  set β : ℝ := 2 * L / m₀ ^ 2 with hβdef
  have hβ : 0 ≤ β := by positivity
  set c4 : ℝ := ε / (56 * (B + ε)) with hc4def
  have hc4 : 0 < c4 := by positivity
  obtain ⟨r, ⟨hr0, hr1⟩, hr2, hr3, hr4⟩ :=
    (((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
    (eventually_lt_of_tendsto_zero (f := fun r => β * G * r) (by fun_prop) (by simp)
      (by norm_num : (0 : ℝ) < 1 / 4))).and
    ((eventually_lt_of_tendsto_zero (f := fun r => β * H * r ^ 2) (by fun_prop) (by simp)
      one_pos).and
    ((eventually_lt_of_tendsto_zero (f := fun r => r) (by fun_prop) (by simp)
      (by positivity : 0 < δm / 4)).and
    (eventually_lt_of_tendsto_zero (f := fun r => 2 * β * G * r) (by fun_prop) (by simp)
      hc4)))).exists
  simp only [mem_Ioi] at hr0
  set μ : ℝ := β * r ^ 2 with hμdef
  set γ : ℝ := 2 * β * G * r with hγdef
  have hμ : 0 ≤ μ := by positivity
  have hγ0 : 0 ≤ γ := by positivity
  have hμG : μ * G ≤ r / 4 := by
    have : μ * G = r * (β * G * r) := by rw [hμdef]; ring
    rw [this]; nlinarith
  have hμH : μ * H ≤ 1 := by
    have : μ * H = β * H * r ^ 2 := by rw [hμdef]; ring
    rw [this]; linarith
  have hμr : 2 * L * r ^ 2 ≤ μ * m₀ ^ 2 := by
    have : μ * m₀ ^ 2 = 2 * L * r ^ 2 := by rw [hμdef, hβdef]; field_simp
    rw [this]
  have hγc : γ < c4 := hr4
  have hc4le : c4 ≤ 1 / 56 := by
    rw [hc4def, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hγ1 : γ ≤ 1 := by linarith
  have h7γ : 7 * (B + ε) * γ ≤ ε / 8 := by
    have : γ * (56 * (B + ε)) ≤ ε := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 56 * (B + ε))).1 hγc
      linarith
    nlinarith
  have hcube := one_add_cube_le hγ0 hγ1
  set K0 : ℝ := 12 * (2 * (N : ℝ) + 1) ^ 2 / r ^ 2 with hK0def
  have hK0 : 0 ≤ K0 := by positivity
  -- the smallness of `d`
  have hd1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < d₀ :=
    eventually_lt_of_tendsto_zero (f := fun d => d) (by fun_prop) (by simp) hd₀
  have hd2 : ∀ᶠ d in 𝓝[>] (0 : ℝ), d * K0 < ε / 4 :=
    eventually_lt_of_tendsto_zero (f := fun d => d * K0) (by fun_prop) (by simp)
      (by positivity)
  have hd3 : ∀ᶠ d in 𝓝[>] (0 : ℝ), d * K0 * (B + ε) < 3 * ε ^ 2 / 16 :=
    eventually_lt_of_tendsto_zero (f := fun d => d * K0 * (B + ε)) (by fun_prop) (by simp)
      (by positivity)
  filter_upwards [self_mem_nhdsWithin, hd1, hd2, hd3] with d hd hdd₀ hdK hdK'
  simp only [mem_Ioi] at hd
  obtain ⟨hθd, hθpos⟩ := hθ d hd hdd₀
  intro y hy
  have hyc : y ∈ closure Ω := subset_closure hy
  have hθy : 0 < θ d y := by
    obtain ⟨δ, hδ, hδθ⟩ := hθpos
    exact lt_of_lt_of_le hδ (hδθ y hy)
  set q := bArg ρ μ r y with hqdef
  have hqC : ContDiff ℝ 2 q := contDiff_bArg hρ μ r y
  have hbd := bArg_boundary (Ω := Ω) hρd hL hm₀ hμ hμr hρ0 hfr hT hn hν hyc
  have hqy : q y = r ^ 2 := bArg_self ρ μ r y
  have hcy : cubePos q y = (r ^ 2) ^ 3 := by simp [cubePos, hqy, max_eq_left (sq_nonneg r)]
  have hlap : ∀ x ∈ closure Ω, -K0 * cubePos q x ≤ lapCubePos q x := fun x hx =>
    lapCubePos_bArg_ge hρ hr0 hG hμ hμG hμH hlip hGb hHb hx hyc
  have hsupp : ∀ x ∈ closure Ω, 0 < q x → |m' x - m' y| < ε / 8 := fun x hx hqx => by
    have h := norm_sub_lt_of_bArg_pos hr0 hμ hμG hlip hx hyc hqx
    have := hδm' x hx y hyc (by rw [dist_eq_norm]; linarith)
    rwa [Real.dist_eq] at this
  have hqle : ∀ x ∈ closure Ω, 0 < q x → q x ≤ r ^ 2 * (1 + γ) := fun x hx hqx => by
    have := bArg_le hr0 hμ hμG hG hlip hx hyc hqx
    have e : r ^ 2 + 2 * μ * G * r = r ^ 2 * (1 + γ) := by rw [hμdef, hγdef]; ring
    linarith
  have hcle : ∀ x ∈ closure Ω, cubePos q x ≤ (r ^ 2) ^ 3 * (1 + γ) ^ 3 := fun x hx => by
    by_cases hqx : 0 < q x
    · rw [cubePos, max_eq_left hqx.le, ← mul_pow]
      exact pow_le_pow_left₀ hqx.le (hqle x hx hqx) 3
    · rw [cubePos_of_nonpos (not_lt.1 hqx)]
      positivity
  have hmy : m' y = m y := hm'm hy
  have hr6 : 0 < (r ^ 2) ^ 3 := by positivity
  rw [Real.dist_eq, abs_sub_lt_iff, and_comm]
  constructor
  · -- upper bound
    set A' : ℝ := max (m y) 0 + ε / 2 with hA'def
    set C₀ : ℝ := B + ε with hC₀def
    have hmyB : m y ≤ B := by rw [← hmy]; exact (abs_le.1 (hmB y hyc)).2
    have hA'0 : 0 < A' := by positivity
    have hA'C : A' < C₀ := by
      rw [hA'def, hC₀def]
      have : max (m y) 0 ≤ B := max_le hmyB hB0
      linarith
    set K : ℝ := (C₀ - A') / ((r ^ 2) ^ 3 * (1 + γ) ^ 3) with hKdef
    have hK : 0 ≤ K := div_nonneg (by linarith) (by positivity)
    have hKe : K * ((r ^ 2) ^ 3 * (1 + γ) ^ 3) = C₀ - A' := by
      rw [hKdef]; field_simp
    have hKc : ∀ x ∈ closure Ω, K * cubePos q x ≤ C₀ - A' := fun x hx => by
      rw [← hKe]; exact mul_le_mul_of_nonneg_left (hcle x hx) hK
    have hA'2 : ε / 2 ≤ A' := by rw [hA'def]; linarith [le_max_right (m y) 0]
    have hup := equilibrium_le_const_sub_cubePos (C₀ := C₀) (K := K) hΩ hm'c hm'm hd hθd hθpos
      hqC hK hbd (fun x hx => by have := hKc x hx; linarith) (fun x hx => by
        have hxc : x ∈ closure Ω := subset_closure hx
        have hmx : m' x = m x := hm'm hx
        by_cases hqx : 0 < q x
        · have h1 := hsupp x hxc hqx
          rw [hmx, hmy] at h1
          have h2 := hKc x hxc
          have hmW : 3 * ε / 8 ≤ C₀ + -K * cubePos q x - m x := by
            have : m y ≤ max (m y) 0 := le_max_left _ _
            have := (abs_lt.1 h1).2
            linarith
          exact super_hint hK hd.le hK0 (hlap x hxc) (Bε := C₀) (by linarith) (by linarith) hε
            hmW hdK'.le
        · rw [cubePos_of_nonpos (not_lt.1 hqx), lapCubePos_of_nonpos (not_lt.1 hqx)]
          have : m x ≤ B := by rw [← hmx]; exact (abs_le.1 (hmB x hxc)).2
          have hC0 : 0 < C₀ := by linarith
          have h := mul_le_mul_of_nonneg_right (by linarith : m x - C₀ ≤ 0) hC0.le
          simp only [mul_zero, add_zero]
          linarith) y hyc
    rw [hcy] at hup
    -- `C₀ − K r⁶ ≤ A' + ε/8`
    have e3 : K * (r ^ 2) ^ 3 * ((1 + γ) ^ 3 - 1) ≤ K * (r ^ 2) ^ 3 * (7 * γ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e4 : K * (r ^ 2) ^ 3 ≤ C₀ - A' := by
      rw [← hKe]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hr6.le
        (one_le_pow₀ (by linarith))) hK
    have e5 : K * (r ^ 2) ^ 3 * (7 * γ) ≤ C₀ * (7 * γ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e6 : C₀ - A' = K * (r ^ 2) ^ 3 * (1 + γ) ^ 3 := by rw [← hKe]; ring
    have : θ d y ≤ A' + ε / 8 := by linarith
    rw [hA'def] at this
    linarith
  · -- lower bound
    by_cases hmy2 : m y ≤ ε / 2
    · have : max (m y) 0 ≤ ε / 2 := max_le hmy2 (by positivity)
      linarith
    push Not at hmy2
    have hmax : max (m y) 0 = m y := max_eq_left (by linarith)
    rw [hmax]
    set a : ℝ := m y - ε / 2 with hadef
    have ha : 0 < a := by linarith
    have haB : a ≤ B := by
      have := (abs_le.1 (hmB y hyc)).2
      rw [hmy] at this
      linarith
    set s : ℝ := a / (r ^ 2) ^ 3 with hsdef
    have hs : 0 ≤ s := by positivity
    have hse : s * (r ^ 2) ^ 3 = a := by rw [hsdef]; field_simp
    have hlow := cubePos_le_equilibrium hΩ hm'c hm'm hd hθd hθpos hqC hs hbd (fun x hx => by
      have hxc : x ∈ closure Ω := subset_closure hx
      have hmx : m' x = m x := hm'm hx
      by_cases hqx : 0 < q x
      · have h1 := hsupp x hxc hqx
        rw [hmx, hmy] at h1
        have h2 : s * cubePos q x ≤ a + ε / 8 := by
          have e0 := mul_le_mul_of_nonneg_left (hcle x hxc) hs
          have e : s * ((r ^ 2) ^ 3 * (1 + γ) ^ 3) = a * (1 + γ) ^ 3 := by
            rw [← hse]; ring
          have e1 : a * (1 + γ) ^ 3 ≤ a * (1 + 7 * γ) := mul_le_mul_of_nonneg_left hcube ha.le
          have e2 : a * (7 * γ) ≤ (B + ε) * (7 * γ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith
        have hmS : ε / 4 ≤ m x - s * cubePos q x := by
          have := (abs_lt.1 h1).1
          rw [hadef] at h2
          linarith
        exact sub_hint hs hd.le (cubePos_nonneg q x) (hlap x hxc) hmS hdK.le
      · rw [cubePos_of_nonpos (not_lt.1 hqx), lapCubePos_of_nonpos (not_lt.1 hqx)]
        simp) y hyc
    rw [hcy, hse] at hlow
    linarith

/-- **Lam–Lou, Theorem 5.2.5** (p. 104): the statement of
`ReactionDiffusionLib.LamLou.lamlou_thm_5_2_5`. -/
theorem lamlou_thm_5_2_5_internal {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {m : EuclideanSpace ℝ (Fin N) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω) :
    ((∃ x ∈ Ω, 0 < m x) → ∃ d₀ : ℝ, 0 < d₀ ∧
      (∀ d : ℝ, 0 < d → d < d₀ → ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ,
          (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
              x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈
                Ω, δ ≤ θ x)) ∧
      ∀ θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ, (∀ d : ℝ, 0 < d → d < d₀ →
          (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
              x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d) ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d)) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀
                x ∈ Ω, δ ≤ θ d x)) →
        TendstoUniformlyOn θ (fun x => max (m x) 0) (𝓝[>] 0) Ω) ∧
    (0 < ∫ x in Ω, m x →
      (∀ d : ℝ, 0 < d → ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω (fun
          _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun x s _
              => s * (m x - s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈
                Ω, δ ≤ θ x)) ∧
      ∀ θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ, (∀ d : ℝ, 0 < d → (IsObliqueClassicalSubequilibrium Ω
          (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun
              x s _ => s * (m x - s)) (θ d) ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d)) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀
                x ∈ Ω, δ ≤ θ d x)) →
        TendstoUniformlyOn θ (fun _ => ⨍ x in Ω, m x) atTop Ω) := by
  refine ⟨fun hpos => ?_, lamlou_thm_5_2_5_part2_internal hΩ hα hα1 hm⟩
  obtain ⟨d₀, hd₀, hex⟩ := exists_equilibrium_small_diffusion hΩ hα hα1 hm hpos
  exact ⟨d₀, hd₀, hex, fun θ hθ =>
    tendstoUniformlyOn_equilibrium_small_diffusion hΩ hα hm hd₀ hθ⟩

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
