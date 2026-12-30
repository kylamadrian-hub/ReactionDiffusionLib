/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.KPPTravelingWaves.WaveUniqueUpToTranslation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest

/-!
# The normalised KPP wave and the profile `χ_c` of §4.1.11

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), §4.1.11: "For all `c ≥ 2√((1−a)/2)`, `χ_c` denotes the unique (decreasing)
profile of traveling wave solution of `∂ₜu − ∂ₓₓu = u((1−a)/2 − u)` connecting `0` to `(1−a)/2`
at speed `c` and satisfying `χ_c(0) = (1−a)/4`."

The normalised wave is taken from the library's `kpp_wave_existsUnique_half`. This file also proves
an exponential approach to the left state, used for `π_{δ,c,h}` (Lemma 4.9).

## Main definitions

* `kppHalfWave ν c`: the KPP wave of `u_t = u_xx + u(ν − u)` at speed `c` with value `ν/2` at `0`
  (junk value `0` outside `ν > 0`, `c ≥ 2√ν`).
* `chiWave a c`: `χ_c = kppHalfWave ((1−a)/2) c`.

## Main statements

* `kppHalfWave_spec`, `eq_kppHalfWave`, `kppHalfWave_shape`.
* `kpp_wave_neg_deriv_le`: `−Φ' ≤ (ν/c)(ν − Φ)`.
* `kpp_wave_left_tail`: `ν − Φ` and `−Φ'` are `O(e^{κξ})` at `−∞` for some `κ > 0`.
* `chiWave_spec`, `chiWave_shape`, `eq_chiWave`, `chiWave_tail` (two-sided bound
  `≍ e^{−λ ξ}` with `λ = kppLam ((1−a)/2) c` for `c > 2√((1−a)/2)`).
-/

@[expose] public section

namespace GirardinLam.Internal

open Real Set Filter Topology ReactionDiffusionLib ReactionDiffusionLib.KPP

/-- The normalised KPP wave: for `ν > 0` and `c ≥ 2√ν`, the unique `Φ` with
`IsKPPTravelingWave ν c Φ` and `Φ 0 = ν / 2`; the junk value `0` otherwise. -/
noncomputable def kppHalfWave (ν c : ℝ) : ℝ → ℝ :=
  if h : 0 < ν ∧ 2 * Real.sqrt ν ≤ c then (kpp_wave_existsUnique_half h.1 h.2).exists.choose
  else fun _ => 0

/-- **`χ_c`** (§4.1.11): the KPP wave of `u_t = u_xx + u((1−a)/2 − u)` at speed `c` with
`χ_c(0) = (1−a)/4`. -/
noncomputable def chiWave (a c : ℝ) : ℝ → ℝ :=
  kppHalfWave ((1 - a) / 2) c

end GirardinLam.Internal

end

public section

namespace GirardinLam.Internal

open Real Set Filter Topology ReactionDiffusionLib ReactionDiffusionLib.KPP

variable {ν c : ℝ}

theorem kppHalfWave_spec (hν : 0 < ν) (hc : 2 * Real.sqrt ν ≤ c) :
    IsKPPTravelingWave ν c (kppHalfWave ν c) ∧ kppHalfWave ν c 0 = ν / 2 := by
  unfold kppHalfWave
  split_ifs with h
  · exact (kpp_wave_existsUnique_half h.1 h.2).exists.choose_spec
  · exact absurd ⟨hν, hc⟩ h

/-- Every wave with value `ν/2` at `0` is the normalised one. -/
theorem eq_kppHalfWave (hν : 0 < ν) (hc : 2 * Real.sqrt ν ≤ c) {Φ : ℝ → ℝ}
    (hΦ : IsKPPTravelingWave ν c Φ) (h0 : Φ 0 = ν / 2) : Φ = kppHalfWave ν c :=
  (kpp_wave_existsUnique_half hν hc).unique ⟨hΦ, h0⟩ (kppHalfWave_spec hν hc)

theorem kppHalfWave_shape (hν : 0 < ν) (hc : 2 * Real.sqrt ν ≤ c) :
    (∀ x, 0 < kppHalfWave ν c x ∧ kppHalfWave ν c x < ν) ∧
      (∀ x, deriv (kppHalfWave ν c) x < 0) ∧ StrictAnti (kppHalfWave ν c) :=
  ⟨(wave_shape hν hc (kppHalfWave_spec hν hc).1).1,
    (wave_shape hν hc (kppHalfWave_spec hν hc).1).2.1,
    wave_strictAnti hν hc (kppHalfWave_spec hν hc).1⟩

/-- `Φ > ν/2` on `(−∞, 0)` and `Φ < ν/2` on `(0, ∞)`. -/
theorem kppHalfWave_gt_half (hν : 0 < ν) (hc : 2 * Real.sqrt ν ≤ c) {x : ℝ} (hx : x < 0) :
    ν / 2 < kppHalfWave ν c x := by
  have := (kppHalfWave_shape hν hc).2.2 hx
  rwa [(kppHalfWave_spec hν hc).2] at this

theorem kppHalfWave_lt_half (hν : 0 < ν) (hc : 2 * Real.sqrt ν ≤ c) {x : ℝ} (hx : 0 < x) :
    kppHalfWave ν c x < ν / 2 := by
  have := (kppHalfWave_shape hν hc).2.2 hx
  rwa [(kppHalfWave_spec hν hc).2] at this

/-- `−Φ' ≤ (ν/c)(ν − Φ)` for every wave (`c > 0`): `(e^{cy}(−Φ'))' = e^{cy}Φ(ν − Φ)`. -/
theorem kpp_wave_neg_deriv_le (hν : 0 < ν) (hc : 2 * Real.sqrt ν ≤ c) {Φ : ℝ → ℝ}
    (hΦ : IsKPPTravelingWave ν c Φ) (ξ : ℝ) : -deriv Φ ξ ≤ ν / c * (ν - Φ ξ) := by
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  obtain ⟨hr, hneg, hdbot⟩ := wave_shape hν hc hΦ
  have hle : ∀ x, Φ x ≤ ν := fun x => (hr x).2.le
  obtain ⟨hC2, hode, -, -⟩ := hΦ
  obtain ⟨hd1, hd2⟩ := ODE.hasDerivAt_of_contDiff_two hC2
  set K := ν / c * (ν - Φ ξ) with hK
  set F : ℝ → ℝ := fun y => exp (c * y) * (-deriv Φ y) - K * exp (c * y) with hF
  have hFd : ∀ y, HasDerivAt F (exp (c * y) * (Φ y * (ν - Φ y)) - ν * (ν - Φ ξ) * exp (c * y))
      y := by
    intro y
    have he : HasDerivAt (fun y => exp (c * y)) (exp (c * y) * c) y := by
      simpa using ((hasDerivAt_id y).const_mul c).exp
    have := (he.mul (hd2 y).neg).sub (he.const_mul K)
    convert this using 1
    have hKc : K * c = ν * (ν - Φ ξ) := by rw [hK]; field_simp
    simp only [Pi.neg_apply]
    linear_combination exp (c * y) * hode y + exp (c * y) * hKc
  have hanti : AntitoneOn F (Iic ξ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic ξ)
      (fun y _ => (hFd y).continuousAt.continuousWithinAt)
      (fun y _ => (hFd y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Iic] at hy
    rw [(hFd y).deriv]
    have hmono : Φ ξ ≤ Φ y := (strictAnti_of_deriv_neg hneg).antitone hy.le
    have h1 : Φ y * (ν - Φ y) ≤ ν * (ν - Φ ξ) := by
      have := (hr y).1
      nlinarith [hle y]
    have := exp_pos (c * y)
    nlinarith
  -- `F y ≤ e^{cy}(−Φ' y) → 0` at `−∞`
  have hlim : Tendsto (fun y => exp (c * y) * (-deriv Φ y)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun y => exp (c * y)) atBot (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc0)
    simpa using h1.mul hdbot.neg
  have hFξ : F ξ ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    rw [eventually_atBot]
    refine ⟨ξ, fun y hy => ?_⟩
    have h1 := hanti (show y ∈ Iic ξ from hy) (show ξ ∈ Iic ξ from le_refl ξ) hy
    have h2 : 0 ≤ K * exp (c * y) :=
      mul_nonneg (mul_nonneg (div_nonneg hν.le hc0.le) (sub_nonneg.2 (hle ξ))) (exp_pos _).le
    simp only [hF] at h1 ⊢
    linarith
  simp only [hF] at hFξ
  have he := exp_pos (c * ξ)
  nlinarith

/-- **Exponential approach to the left state.** For every wave there are `κ > 0` and `C` with
`ν − Φ ≤ C e^{κξ}` and `−Φ' ≤ C e^{κξ}` on `(−∞, 0]`. Proof: where `Φ > ν/2`,
`g = −Φ' − κ(ν − Φ)` has `g' > 0` wherever `g < 0`, and `g → 0` at `−∞`, so `g ≥ 0`. -/
theorem kpp_wave_left_tail (hν : 0 < ν) (hc : 2 * Real.sqrt ν ≤ c) {Φ : ℝ → ℝ}
    (hΦ : IsKPPTravelingWave ν c Φ) :
    ∃ κ > (0 : ℝ), ∃ C : ℝ, ∀ ξ ≤ 0, ν - Φ ξ ≤ C * exp (κ * ξ) ∧
      -deriv Φ ξ ≤ C * exp (κ * ξ) := by
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hnd := kpp_wave_neg_deriv_le hν hc hΦ
  obtain ⟨hr, hneg, hdbot⟩ := wave_shape hν hc hΦ
  obtain ⟨hC2, hode, hbot, -⟩ := hΦ
  obtain ⟨hd1, hd2⟩ := ODE.hasDerivAt_of_contDiff_two hC2
  obtain ⟨ξ₀', hξ₀'⟩ := eventually_atBot.1 (hbot.eventually (lt_mem_nhds
    (show ν / 2 < ν by linarith)))
  set ξ₀ := min ξ₀' 0 with hξ₀def
  have hξ₀ : ∀ y ≤ ξ₀, ν / 2 < Φ y := fun y hy => hξ₀' y (hy.trans (min_le_left _ _))
  set κ := min 1 (ν / (4 * (c + 1))) with hκdef
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ * (4 * (c + 1)) ≤ ν :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hκc : (c + κ) * κ ≤ ν / 4 := by nlinarith
  set g : ℝ → ℝ := fun y => -deriv Φ y - κ * (ν - Φ y) with hg
  have hgd : ∀ y, HasDerivAt g ((c + κ) * deriv Φ y + Φ y * (ν - Φ y)) y := by
    intro y
    have := (hd2 y).neg.sub ((hd1 y).const_sub ν |>.const_mul κ)
    convert this using 1
    linear_combination hode y
  have hglim : Tendsto g atBot (𝓝 0) := by
    have := hdbot.neg.sub (((tendsto_const_nhds (x := ν)).sub hbot).const_mul κ)
    simpa [hg] using this
  have hgpos : ∀ y ≤ ξ₀, g y < 0 → 0 < (c + κ) * deriv Φ y + Φ y * (ν - Φ y) := by
    intro y hy hgy
    have hW : 0 < ν - Φ y := sub_pos.2 (hr y).2
    have h1 : -deriv Φ y < κ * (ν - Φ y) := by simp only [hg] at hgy; linarith
    have h2 : (c + κ) * deriv Φ y > -((c + κ) * κ * (ν - Φ y)) := by
      have : 0 < c + κ := by linarith
      nlinarith
    have h3 : ν / 2 * (ν - Φ y) < Φ y * (ν - Φ y) := mul_lt_mul_of_pos_right (hξ₀ y hy) hW
    nlinarith
  have hgnn : ∀ y ≤ ξ₀, 0 ≤ g y := by
    intro y₁ hy₁
    by_contra hcon
    push Not at hcon
    obtain ⟨A, hA⟩ := eventually_atBot.1 (hglim.eventually (lt_mem_nhds
      (show g y₁ / 2 < 0 by linarith)))
    set y₂ := min A (y₁ - 1)
    have hy₂ : y₂ < y₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hgy₂ : g y₁ / 2 < g y₂ := hA y₂ (min_le_left _ _)
    obtain ⟨p, hp, hpmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hy₂.le)
      (fun y _ => (hgd y).continuousAt.continuousWithinAt)
    have hgp : g p ≤ g y₁ := hpmin ⟨hy₂.le, le_refl _⟩
    have hpne : p ≠ y₂ := by
      rintro rfl
      linarith
    have hp2 : y₂ < p := lt_of_le_of_ne hp.1 (Ne.symm hpne)
    have hd0 := hgpos p (hp.2.trans hy₁) (by linarith)
    have hev := ((hgd p).tendsto_slope_zero_left.eventually (lt_mem_nhds hd0)).and
      (Ioo_mem_nhdsLT (show y₂ - p < 0 by linarith))
    obtain ⟨t, ht, ht1, ht2⟩ := hev.exists
    rw [smul_eq_mul] at ht
    have hmem : p + t ∈ Icc y₂ y₁ := ⟨by linarith, by linarith [hp.2]⟩
    have h1 : g p ≤ g (p + t) := hpmin hmem
    have h3 : t⁻¹ * (g (p + t) - g p) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ht2.le) (by linarith)
    linarith
  -- `W = ν − Φ` grows at least like `e^{κξ}` on `(−∞, ξ₀]`
  set W0 := (ν - Φ ξ₀) * exp (-(κ * ξ₀))
  have hWbd : ∀ ξ ≤ ξ₀, ν - Φ ξ ≤ W0 * exp (κ * ξ) := by
    set H : ℝ → ℝ := fun y => (ν - Φ y) * exp (-(κ * y)) with hH
    have hHd : ∀ y, HasDerivAt H (g y * exp (-(κ * y))) y := by
      intro y
      have he : HasDerivAt (fun y => exp (-(κ * y))) (exp (-(κ * y)) * (-κ)) y := by
        simpa using ((hasDerivAt_id y).const_mul κ).neg.exp
      convert ((hd1 y).const_sub ν).mul he using 1
      simp only [hg]
      ring
    have hmono : MonotoneOn H (Iic ξ₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic ξ₀)
        (fun y _ => (hHd y).continuousAt.continuousWithinAt)
        (fun y _ => (hHd y).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      rw [interior_Iic] at hy
      rw [(hHd y).deriv]
      exact mul_nonneg (hgnn y hy.le) (exp_pos _).le
    intro ξ hξ
    have h1 : H ξ ≤ H ξ₀ := hmono hξ (le_refl ξ₀) hξ
    simp only [hH] at h1
    have h2 : (ν - Φ ξ) = (ν - Φ ξ) * exp (-(κ * ξ)) * exp (κ * ξ) := by
      rw [mul_assoc, ← exp_add]; simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
  -- on `[ξ₀, 0]` use boundedness
  have hW0 : 0 ≤ W0 := mul_nonneg (sub_nonneg.2 (hr ξ₀).2.le) (exp_pos _).le
  set C₁ := max W0 (ν * exp (-(κ * ξ₀)))
  refine ⟨κ, hκ0, max C₁ (ν / c * C₁), fun ξ hξ => ?_⟩
  have hWξ : ν - Φ ξ ≤ C₁ * exp (κ * ξ) := by
    rcases le_total ξ ξ₀ with h | h
    · exact (hWbd ξ h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
    · have h1 : ν - Φ ξ ≤ ν := by linarith [(hr ξ).1]
      have h2 : ν ≤ ν * exp (-(κ * ξ₀)) * exp (κ * ξ) := by
        rw [mul_assoc, ← exp_add]
        have : 0 ≤ -(κ * ξ₀) + κ * ξ := by nlinarith
        nlinarith [add_one_le_exp (-(κ * ξ₀) + κ * ξ)]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le))
  have hC₁ : 0 ≤ C₁ := hW0.trans (le_max_left _ _)
  have hνc : 0 ≤ ν / c := div_nonneg hν.le hc0.le
  constructor
  · exact hWξ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · have := (hnd ξ).trans (mul_le_mul_of_nonneg_left hWξ hνc)
    rw [← mul_assoc] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

/-! ### `χ_c` -/

variable {a : ℝ}

theorem chiWave_spec (ha : a < 1) (hc : 2 * Real.sqrt ((1 - a) / 2) ≤ c) :
    IsKPPTravelingWave ((1 - a) / 2) c (chiWave a c) ∧ chiWave a c 0 = (1 - a) / 4 := by
  obtain ⟨h1, h2⟩ := kppHalfWave_spec (show 0 < (1 - a) / 2 by linarith) hc
  refine ⟨h1, ?_⟩
  rw [chiWave, h2]
  ring

/-- `χ_c` is the unique wave of its equation with `χ(0) = (1−a)/4`. -/
theorem eq_chiWave (ha : a < 1) (hc : 2 * Real.sqrt ((1 - a) / 2) ≤ c) {Φ : ℝ → ℝ}
    (hΦ : IsKPPTravelingWave ((1 - a) / 2) c Φ) (h0 : Φ 0 = (1 - a) / 4) : Φ = chiWave a c :=
  eq_kppHalfWave (show 0 < (1 - a) / 2 by linarith) hc hΦ (by rw [h0]; ring)

/-- `χ_c ∈ C²` solves `χ'' + cχ' + χ((1−a)/2 − χ) = 0`, `0 < χ < (1−a)/2`, `χ' < 0`, `χ` strictly
decreasing, `χ(−∞) = (1−a)/2`, `χ(+∞) = 0`. -/
theorem chiWave_shape (ha : a < 1) (hc : 2 * Real.sqrt ((1 - a) / 2) ≤ c) :
    ContDiff ℝ 2 (chiWave a c) ∧
      (∀ ξ, deriv (deriv (chiWave a c)) ξ + c * deriv (chiWave a c) ξ +
        chiWave a c ξ * ((1 - a) / 2 - chiWave a c ξ) = 0) ∧
      (∀ ξ, 0 < chiWave a c ξ ∧ chiWave a c ξ < (1 - a) / 2) ∧
      (∀ ξ, deriv (chiWave a c) ξ < 0) ∧ StrictAnti (chiWave a c) ∧
      Tendsto (chiWave a c) atBot (𝓝 ((1 - a) / 2)) ∧ Tendsto (chiWave a c) atTop (𝓝 0) := by
  have hν : 0 < (1 - a) / 2 := by linarith
  obtain ⟨⟨hC2, hode, hbot, htop⟩, -⟩ := chiWave_spec ha hc
  obtain ⟨hr, hd, hanti⟩ := kppHalfWave_shape hν hc
  exact ⟨hC2, fun ξ => by linarith [hode ξ], hr, hd, hanti, hbot, htop⟩

/-- Tail of `χ_c` for `c > 2√((1−a)/2)`: `k e^{−λξ} ≤ χ_c ≤ K e^{−λξ}` for large `ξ`, with
`λ = kppLam ((1−a)/2) c` the smaller root of `m² − cm + (1−a)/2 = 0`. -/
theorem chiWave_tail (ha : a < 1) (hc : 2 * Real.sqrt ((1 - a) / 2) < c) :
    ∃ k K x₀ : ℝ, 0 < k ∧ ∀ x, x₀ ≤ x →
      k * exp (-(kppLam ((1 - a) / 2) c * x)) ≤ chiWave a c x ∧
        chiWave a c x ≤ K * exp (-(kppLam ((1 - a) / 2) c * x)) :=
  wave_tail_supercritical (show 0 < (1 - a) / 2 by linarith) hc (chiWave_spec ha hc.le).1

end GirardinLam.Internal

end
