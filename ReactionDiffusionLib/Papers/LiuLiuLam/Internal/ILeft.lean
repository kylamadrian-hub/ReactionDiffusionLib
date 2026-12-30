/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Analysis.SpecialFunctions.Exp
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IPair
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IPairCompare
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IHalfLine
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.KPPAhead
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVReflect
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The left zone: tools

Tools for Q. Liu, S. Liu, K.-Y. Lam I (the zone `x < c₋t` of Theorems 1.3 and 1.4). For a
classical solution of `u_t − u_xx = u(1 − u − av)`, `v_t − dv_xx = rv(1 − v − bu)` with data in
`[0, 1]`:

* `v_le_exp_left`: if `v₀` has compact support, then for every `μ > 0`,
  `v(t, x) ≤ e^{μR} e^{μ(x + (dμ + r/μ)t)}` (KPP barrier for the reflected `v`);
* `v_small_far_left`, `u_far_left`: `v → 0` and `u → 1` uniformly on `x ≤ −(d + r + 2)t`
  (`0 < a < 1`, `u₀ ≥ θ₀ > 0` on `(−∞, 0]`);
* `u_ge_of_v_small`: if `v → 0` uniformly on `x ≤ γt`, `γ ≤ 0`, then `u → 1` uniformly on
  `x ≤ (γ − ε')t`;
* `enlargedPair_decay`: let `(U, V)` be a strictly monotone wave `(u⋆, v⋆) → (0, 1)` of speed
  `c > 0` and `c' > c`. If `(u, v)` is close to `(u⋆, v⋆)` on the cones `0 ≤ x ≤ σt`,
  `u ≤ Ce^{−Λ(x − St)}` for every rate `Λ`, and `v → 1` on `x ≥ σ₀t`, then `u → 0` uniformly on
  `x ≥ (c' + ε₀)t` (comparison with the enlarged pair `(min(U + q₀, (1 + θ)U), V − p)` of speed
  `c'` on the right half-line `x ≥ 0`).
-/

public section

namespace LiuLiuLam.Internal.PartI

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  GirardinLam.Internal

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Exponential decay of `v` to the left.** If `v₀` has compact support, there is `R` with
`v(t, x) ≤ e^{μR} e^{μ(x + (dμ + r/μ)t)}` for every `μ > 0`, `t ≥ 0`. -/
theorem v_le_exp_left (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (hsupp : HasCompactSupport v₀) :
    ∃ R : ℝ, ∀ μ > (0 : ℝ), ∀ t, 0 ≤ t → ∀ x,
      v t x ≤ exp (μ * R) * exp (μ * (x + (d * μ + r / μ) * t)) := by
  have hsol' := lvClassical_reflect hsol
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  have hR0 : ∀ x, R < x → v₀ (-x) = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hmem => by
      have := hR hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg] at this
      linarith [le_abs_self x]
  have hmem := lvClassical_mem_Icc hd hr ha hb (fun x => hu₀I (-x)) (fun x => hv₀I (-x)) hsol'
  obtain ⟨-, hV, -, hVeq⟩ := lvClassical_hasC21 hsol'
  refine ⟨R, fun μ hμ t ht x => ?_⟩
  have key := LiuLiuLam.Internal.ThmB.exp_ahead (w := fun t x => v t (-x)) (D := d) (ρ := r)
    (μ := μ) hd hr hμ (exp_pos (μ * R)).le hV hsol'.2.1
    (fun t ht x => ⟨(hmem t ht x).2.1, (hmem t ht x).2.2⟩)
    (fun p hp => by
      have e := hVeq p hp
      have h0 := hmem p.1 (le_of_lt hp.1) p.2
      have h1 : 0 ≤ r * v p.1 (-p.2) * (b * u p.1 (-p.2)) := by
        have := h0.1.1; have := h0.2.1; positivity
      linarith)
    (fun y => by
      rw [(hsol.2.2.2.2.2.1 (-y)).2]
      exact LiuLiuLam.Internal.ThmB.init_le_of_support hμ (fun x => (hv₀I (-x)).2) hR0 y)
    t ht (-x)
  simp only [neg_neg] at key
  refine key.trans_eq ?_
  congr 2
  ring

/-- `v → 0` uniformly on `x ≤ −(d + r + 1)t` (compactly supported `v₀`). -/
theorem v_small_far_left (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (hsupp : HasCompactSupport v₀) :
    ∀ δ > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, x ≤ -(d + r + 1) * t → v t x ≤ δ := by
  obtain ⟨R, hR⟩ := v_le_exp_left hd hr ha hb hu₀I hv₀I hsol hsupp
  intro δ hδ
  refine ⟨max 0 (R - log δ), fun t ht x hx => ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have ht1 : R - log δ ≤ t := (le_max_right _ _).trans ht
  refine (hR 1 one_pos t ht0 x).trans ?_
  rw [← exp_add, ← exp_log hδ]
  refine exp_le_exp.2 ?_
  have : x + (d + r) * t ≤ -t := by linarith
  simp only [one_mul, mul_one, div_one]
  linarith

/-- **`u → 1` where `v → 0`.** If `u₀ ≥ θ₀ > 0` on `(−∞, 0]` and `v → 0` uniformly on
`x ≤ γt` with `γ ≤ 0`, then `u ≥ 1 − ε` on `x ≤ (γ − ε')t` for large `t`. -/
theorem u_ge_of_v_small (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hθ : ∀ x, x ≤ 0 → θ₀ ≤ u₀ x) {γ : ℝ} (hγ : γ ≤ 0)
    (hv : ∀ δ > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, x ≤ γ * t → v t x ≤ δ) :
    ∀ ε > (0 : ℝ), ∀ ε' > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, x ≤ (γ - ε') * t →
      1 - ε ≤ u t x := by
  intro ε hε ε' hε'
  have hsq : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨κ, hκ, T₁, h1⟩ := half_line_lower hd hr ha₀ ha₁ hb hu₀I hv₀I hsol hθ₀ hθ
    (β := γ) (by linarith)
  obtain ⟨T₂, h2⟩ := hv (ε / 2) (half_pos hε)
  obtain ⟨T', hT'⟩ := half_line_lower_of_v_small hd hr ha₀ hb hu₀I hv₀I hsol (T := max T₁ T₂)
    hκ (fun t ht x hx => h1 t ((le_max_left _ _).trans ht) x hx)
    (fun t ht x hx => h2 t ((le_max_right _ _).trans ht) x hx) (half_pos hε) hε'
  refine ⟨T', fun t ht x hx => ?_⟩
  have h3 := hT' t ht x hx
  have h4 : a * (ε / 2) ≤ ε / 2 := mul_le_of_le_one_left (by positivity) ha₁.le
  linarith

/-- `u → 1` uniformly on `x ≤ −(d + r + 2)t`. -/
theorem u_far_left (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (hsupp : HasCompactSupport v₀)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ : ∀ x, x ≤ 0 → θ₀ ≤ u₀ x) :
    ∀ p > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, x ≤ -(d + r + 2) * t → 1 - p ≤ u t x := by
  intro p hp
  obtain ⟨T, hT⟩ := u_ge_of_v_small hd hr ha₀ ha₁ hb hu₀I hv₀I hsol hθ₀ hθ
    (γ := -(d + r + 1)) (by linarith) (v_small_far_left hd hr ha₀.le hb hu₀I hv₀I hsol hsupp)
    p hp 1 one_pos
  refine ⟨T, fun t ht x hx => hT t ht x ?_⟩
  have e : (-(d + r + 1) - 1) * t = -(d + r + 2) * t := by ring
  rw [e]
  exact hx

/-- **Data of the enlarged pair.** For a strictly monotone wave `(u⋆, v⋆) → (0, 1)` of speed
`c > 0` and `c' > c`: the constants `p, q₀, θ` of `exists_enlargedPair`, a margin `m > 0` and a
point `ξ₁` such that `Ū ≥ u⋆ + m/2` and `V − p ≤ v⋆ − m/2` on `(−∞, ξ₁]`, and `U(z + ξ₁) ≥ κe^{−Lz}`
for `z ≥ 0`. -/
theorem enlargedPair_prep (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    {c c' : ℝ} {U V : ℝ → ℝ} (hw : IsLVTravelingWave d r a b c U V)
    (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) (hc : 0 < c) (hcc : c < c') :
    ∃ p q₀ θ m ξ₁ L κ : ℝ, 0 < p ∧ 0 < q₀ ∧ 0 < θ ∧ 0 < m ∧ 1 ≤ L ∧ 0 < κ ∧
      (∀ ξ, 0 < U ξ ∧ U ξ + q₀ ≤ 1) ∧ (∀ ξ, p < V ξ ∧ V ξ ≤ 1) ∧
      (∀ ξ, q₀ ≤ θ * U ξ → deriv (deriv U) ξ + c' * deriv U ξ +
          (U ξ + q₀) * (1 - (U ξ + q₀) - a * (V ξ - p)) ≤ 0) ∧
      (∀ ξ, θ * U ξ ≤ q₀ → (1 + θ) * deriv (deriv U) ξ + c' * ((1 + θ) * deriv U ξ) +
          (1 + θ) * U ξ * (1 - (1 + θ) * U ξ - a * (V ξ - p)) ≤ 0) ∧
      (∀ ξ, 0 ≤ d * deriv (deriv V) ξ + c' * deriv V ξ +
          r * (V ξ - p) * (1 - (V ξ - p) - b * min (U ξ + q₀) ((1 + θ) * U ξ))) ∧
      (∀ ξ, ξ ≤ ξ₁ → lvUStar a b + m / 2 ≤ min (U ξ + q₀) ((1 + θ) * U ξ) ∧
        V ξ - p ≤ lvVStar a b - m / 2) ∧
      ∀ z, 0 ≤ z → κ * exp (-(L * z)) ≤ U (z + ξ₁) := by
  obtain ⟨p, q₀, θ, hp, -, hq₀, -, hθ, -, -, hUb, hVb, hA₁, hA₂, hB⟩ :=
    exists_enlargedPair hr ha0 ha1 hb0 hb1 hw hmono hc hcc one_pos
  have hUm := hw.2.2.2.2.1
  have hVm := hw.2.2.2.2.2.1
  have hUanti : Antitone U :=
    antitone_of_deriv_nonpos (hw.1.differentiable (by norm_num)) fun ξ => (hmono ξ).1.le
  have hkU : U 0 ≤ lvUStar a b :=
    ge_of_tendsto hUm (eventually_atBot.2 ⟨0, fun ξ hξ => hUanti hξ⟩)
  set m := min (min q₀ (θ * U 0)) p with hmdef
  have hm0 : 0 < m := lt_min (lt_min hq₀ (mul_pos hθ (hUb 0).1)) hp
  have hm1 : m ≤ q₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ θ * U 0 := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ p := min_le_right _ _
  set e := m / (2 * (1 + θ)) with hedef
  have he0 : 0 < e := by positivity
  have he1 : (1 + θ) * e = m / 2 := by rw [hedef]; field_simp
  have hel : e ≤ m / 2 := by have := mul_nonneg hθ.le he0.le; linarith
  obtain ⟨ξ₁', hξ₁'⟩ := eventually_atBot.1
    ((hUm.eventually (lt_mem_nhds (show lvUStar a b - e < lvUStar a b by linarith))).and
      (hVm.eventually (gt_mem_nhds (show lvVStar a b < lvVStar a b + e by linarith))))
  set ξ₁ := min ξ₁' 0 with hξ₁def
  have hξ₁0 : ξ₁ ≤ 0 := min_le_right _ _
  obtain ⟨L₀, κ, hL₀, hκ, hexpl⟩ := lvWave_exp_lower ha0 hc hw hmono
    (fun ξ => by linarith [hUb ξ])
  have hU0κ : κ ≤ U 0 := by simpa using hexpl 0 le_rfl
  refine ⟨p, q₀, θ, m, ξ₁, L₀ + 1, κ, hp, hq₀, hθ, hm0, by linarith, hκ, hUb, hVb, hA₁, hA₂,
    hB, fun ξ hξ => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h2⟩ := hξ₁' ξ (hξ.trans (min_le_left _ _))
    refine ⟨le_min (by linarith) ?_, by linarith⟩
    have h3 : (1 + θ) * (lvUStar a b - e) ≤ (1 + θ) * U ξ :=
      mul_le_mul_of_nonneg_left h1.le (by linarith)
    have h4 := mul_le_mul_of_nonneg_left hkU hθ.le
    linarith
  · rcases le_or_gt 0 (z + ξ₁) with h | h
    · refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hκ.le) (hexpl _ h)
      have := mul_nonneg hL₀ (by linarith : 0 ≤ -ξ₁)
      linarith
    · calc κ * exp (-((L₀ + 1) * z)) ≤ κ * 1 :=
            mul_le_mul_of_nonneg_left (exp_le_one_iff.2
              (by have := mul_nonneg (by linarith : (0 : ℝ) ≤ L₀ + 1) hz; linarith)) hκ.le
        _ ≤ U 0 := by linarith
        _ ≤ U (z + ξ₁) := hUanti h.le

/-- **Decay ahead of an enlarged wave pair.** Let `(U, V)` be a strictly monotone wave
`(u⋆, v⋆) → (0, 1)` of speed `c > 0`, `c' > c`. If `(u, v)` is close to `(u⋆, v⋆)` on every cone
`0 ≤ x ≤ σt` for large `t`, `u ≤ Ce^{−Λ(x − St)}` for every `Λ > 0` (some `C ≥ 0`, `S`), and
`v ≥ 1 − p` on `x ≥ σ₀t` for large `t`, then `u → 0` uniformly on `x ≥ (c' + ε₀)t`. -/
theorem enlargedPair_decay (hd : 0 < d) (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {c c' : ℝ} {U V : ℝ → ℝ}
    (hw : IsLVTravelingWave d r a b c U V) (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ)
    (hc : 0 < c) (hcc : c < c')
    (hcone : ∀ σ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ τ, T ≤ τ → ∀ y, 0 ≤ y → y ≤ σ * τ →
      u τ y ≤ lvUStar a b + ε ∧ lvVStar a b - ε ≤ v τ y)
    (hexp : ∀ Λ > (0 : ℝ), ∃ C S : ℝ, 0 ≤ C ∧ ∀ τ, 0 ≤ τ → ∀ y,
      u τ y ≤ C * exp (-(Λ * (y - S * τ))))
    (hfar : ∀ p > (0 : ℝ), ∃ σ₀ T₀ : ℝ, ∀ τ, T₀ ≤ τ → ∀ y, σ₀ * τ ≤ y → 1 - p ≤ v τ y) :
    ∀ ε₀ > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ T : ℝ, ∀ τ, T ≤ τ → ∀ y, (c' + ε₀) * τ ≤ y →
      u τ y ≤ δ := by
  obtain ⟨p, q₀, θ, m, ξ₁, L, κ, hp, hq₀, hθ, hm0, hL, hκ, hUb, hVb, hA₁, hA₂, hB, hlow,
    hUlow⟩ := enlargedPair_prep hr ha0 ha1 hb0 hb1 hw hmono hc hcc
  have hUp := hw.2.2.2.2.2.2.1
  obtain ⟨C, S, hC, hCexp⟩ := hexp L (by linarith)
  obtain ⟨σ₀, T₀, hfarT⟩ := hfar p hp
  set σ := max (max (S + 1) σ₀) 1 with hσdef
  have hσ0 : 0 < σ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hσS : S + 1 ≤ σ := (le_max_left _ _).trans (le_max_left _ _)
  have hσσ₀ : σ₀ ≤ σ := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨Tc, hTc⟩ := hcone σ hσ0 (m / 2) (by positivity)
  set T₁ := max (max Tc T₀) (max (C / κ) 1) with hT₁def
  have hT1 : 1 ≤ T₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hTc1 : Tc ≤ T₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hT01 : T₀ ≤ T₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hCκ : C / κ ≤ T₁ := (le_max_left _ _).trans (le_max_right _ _)
  set Y := (σ - c') * T₁ - ξ₁ with hYdef
  have hc'0 : 0 < c' := by linarith
  have h0 : ∀ x, 0 ≤ x →
      u T₁ x ≤ min (U (x - c' * T₁ - Y) + q₀) ((1 + θ) * U (x - c' * T₁ - Y)) ∧
        V (x - c' * T₁ - Y) - p ≤ v T₁ x := by
    intro x hx
    have eξ : x - c' * T₁ - Y = (x - σ * T₁) + ξ₁ := by rw [hYdef]; ring
    rcases le_or_gt x (σ * T₁) with hxσ | hxσ
    · obtain ⟨h1, h2⟩ := hlow (x - c' * T₁ - Y) (by rw [eξ]; linarith)
      obtain ⟨h3, h4⟩ := hTc T₁ hTc1 x hx hxσ
      exact ⟨by linarith, by linarith⟩
    · have hz : 0 ≤ x - σ * T₁ := by linarith
      have hUx := hUlow _ hz
      rw [← eξ] at hUx
      have hCκ' : C ≤ κ * exp (L * T₁) := by
        have h1 : C ≤ κ * T₁ := by rwa [div_le_iff₀ hκ, mul_comm] at hCκ
        have h2 : T₁ ≤ exp (L * T₁) := by
          have := add_one_le_exp (L * T₁)
          have := mul_le_mul_of_nonneg_right hL (by linarith : (0 : ℝ) ≤ T₁)
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hκ.le)
      have hu : u T₁ x ≤ U (x - c' * T₁ - Y) := by
        refine (hCexp T₁ (by linarith) x).trans (le_trans ?_ hUx)
        have h5 : 0 ≤ L * T₁ * (σ - S - 1) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        calc C * exp (-(L * (x - S * T₁)))
            ≤ κ * exp (L * T₁) * exp (-(L * (x - S * T₁))) :=
              mul_le_mul_of_nonneg_right hCκ' (exp_pos _).le
          _ = κ * exp (L * T₁ + -(L * (x - S * T₁))) := by rw [mul_assoc, ← exp_add]
          _ ≤ κ * exp (-(L * (x - σ * T₁))) :=
              mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [h5])) hκ.le
      have hUpos := (hUb (x - c' * T₁ - Y)).1
      refine ⟨le_min (by linarith) (by linarith [mul_pos hθ hUpos]), ?_⟩
      have h6 := hfarT T₁ hT01 x
        (by linarith [mul_le_mul_of_nonneg_right hσσ₀ (by linarith : (0 : ℝ) ≤ T₁)])
      linarith [(hVb (x - c' * T₁ - Y)).2]
  have hbdry : ∀ t, T₁ ≤ t →
      u t 0 ≤ min (U (0 - c' * t - Y) + q₀) ((1 + θ) * U (0 - c' * t - Y)) ∧
        V (0 - c' * t - Y) - p ≤ v t 0 := by
    intro t ht
    have h5 := mul_le_mul_of_nonneg_left ht hc'0.le
    have h6 : 0 ≤ σ * T₁ := mul_nonneg hσ0.le (by linarith)
    obtain ⟨h1, h2⟩ := hlow (0 - c' * t - Y) (by rw [hYdef]; linarith)
    obtain ⟨h3, h4⟩ := hTc t (hTc1.trans ht) 0 le_rfl
      (mul_nonneg hσ0.le (by linarith))
    exact ⟨by linarith, by linarith⟩
  have key := lvClassical_le_enlargedPair hd hr ha0.le hb0.le hu₀I hv₀I hsol hw.1 hw.2.1 hp.le
    hq₀.le hθ.le hUb hVb hA₁ hA₂ hB (T := T₁) (Y := Y) (by linarith) (X := fun _ => 0)
    continuous_const h0 hbdry
  intro ε₀ hε₀ δ hδ
  obtain ⟨Z, hZ⟩ := eventually_atTop.1
    (hUp.eventually (gt_mem_nhds (show (0 : ℝ) < δ / (1 + θ) by positivity)))
  refine ⟨max T₁ ((Z + Y) / ε₀), fun τ hτ y hy => ?_⟩
  have hτ1 : T₁ ≤ τ := (le_max_left _ _).trans hτ
  have hτ2 : Z + Y ≤ ε₀ * τ := by
    have := (le_max_right _ _).trans hτ
    rwa [div_le_iff₀ hε₀, mul_comm] at this
  have hy0 : 0 ≤ y := le_trans (mul_nonneg (by linarith) (by linarith)) hy
  have k := (key τ hτ1 y hy0).1
  have hU := hZ (y - c' * τ - Y) (by linarith)
  rw [lt_div_iff₀ (by linarith)] at hU
  exact (k.trans (min_le_right _ _)).trans (by linarith)

end LiuLiuLam.Internal.PartI

end
