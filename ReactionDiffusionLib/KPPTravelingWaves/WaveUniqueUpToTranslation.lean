/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.KPPTravelingWaves.WaveShapeMonotonePositive
public import ReactionDiffusionLib.KPPTravelingWaves.SupercriticalSpeedWave
import ReactionDiffusionLib.KPPTravelingWaves.CriticalSpeedWave
import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniqueness of KPP travelling waves up to translation

For `ν > 0` and `c ≥ 2√ν`, two waves `Φ, Ψ` in the sense of `IsKPPTravelingWave ν c`
are translates of each other (`kpp_wave_unique`). Hence there is exactly one wave with
`Φ(0) = ν/2` (`kpp_wave_existsUnique_half`, existence from `kpp_wave_supercritical` and
`kpp_wave_critical`), the normalised wave `Φ_c`, and every wave has
the two-sided tails of the constructed ones (`wave_tail_supercritical`, `wave_tail_critical`).

Proof (phase plane, no tail asymptotics needed). By `wave_shape` both waves are strictly
decreasing with values in `(0, ν)`. Let `τ = Ψ⁻¹ ∘ Φ`, so `Ψ ∘ τ = Φ` and `τ' = Φ'/Ψ'(τ)`.
For `q = Φ'² − Ψ'(τ)²` the equations give `q' = −2cΦ'(Φ' − Ψ'(τ))`, so
`(q²)' = −4cΦ'(Φ' + Ψ'(τ))(Φ' − Ψ'(τ))² ≤ 0`. Since `q → 0` at `−∞`, `q ≡ 0`, so
`Φ' = Ψ'(τ)`, `τ' = 1` and `Φ = Ψ(· − h)`.
-/

public section

namespace ReactionDiffusionLib.KPP

open Set Filter Topology Real

variable {ν c : ℝ}

/-- Waves are invariant under translation. -/
theorem IsKPPTravelingWave.comp_sub_const {Φ : ℝ → ℝ} (hΦ : IsKPPTravelingWave ν c Φ) (h : ℝ) :
    IsKPPTravelingWave ν c (fun x => Φ (x - h)) := by
  obtain ⟨hC2, hode, hbot, htop⟩ := hΦ
  have hd : deriv (fun x => Φ (x - h)) = fun x => deriv Φ (x - h) := by
    funext x; exact deriv_comp_sub_const Φ h x
  refine ⟨hC2.comp (contDiff_id.sub contDiff_const), fun x => ?_, ?_, ?_⟩
  · simp only [hd]
    rw [deriv_comp_sub_const (deriv Φ) h x]
    exact hode (x - h)
  · exact hbot.comp (tendsto_atBot_add_const_right _ (-h) tendsto_id)
  · exact htop.comp (tendsto_atTop_add_const_right _ (-h) tendsto_id)

/-- A continuous function from `ν` (at `−∞`) to `0` (at `+∞`) takes every value in `(0, ν)`. -/
theorem exists_eq_of_tendsto {f : ℝ → ℝ} (hf : Continuous f) (h₁ : Tendsto f atBot (𝓝 ν))
    (h₂ : Tendsto f atTop (𝓝 0)) {u : ℝ} (hu : u ∈ Ioo 0 ν) : ∃ x, f x = u := by
  obtain ⟨a, ha⟩ := (h₁.eventually (lt_mem_nhds hu.2)).exists
  obtain ⟨b, hb⟩ := (h₂.eventually (gt_mem_nhds hu.1)).exists
  exact intermediate_value_univ b a hf ⟨hb.le, ha.le⟩

/-- **Uniqueness of KPP waves up to translation.**
For `ν > 0` and `c ≥ 2√ν`, any two waves of speed `c` in the sense of
`IsKPPTravelingWave ν c` are translates of each other. -/
theorem kpp_wave_unique (hν : 0 < ν) (hc : 2 * Real.sqrt ν ≤ c) {Φ Ψ : ℝ → ℝ}
    (hΦ : IsKPPTravelingWave ν c Φ) (hΨ : IsKPPTravelingWave ν c Ψ) :
    ∃ h : ℝ, ∀ ξ, Φ ξ = Ψ (ξ - h) := by
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  obtain ⟨hΦr, hΦd, hΦl⟩ := wave_shape hν hc hΦ
  obtain ⟨hΨr, hΨd, hΨl⟩ := wave_shape hν hc hΨ
  obtain ⟨hΦC, hΦode, hΦbot, hΦtop⟩ := hΦ
  obtain ⟨hΨC, hΨode, hΨbot, hΨtop⟩ := hΨ
  obtain ⟨hΦ1, hΦ2⟩ := ODE.hasDerivAt_of_contDiff_two hΦC
  obtain ⟨hΨ1, hΨ2⟩ := ODE.hasDerivAt_of_contDiff_two hΨC
  have hΨanti : StrictAnti Ψ := strictAnti_of_deriv_neg hΨd
  -- the inverse `Y` of `Ψ` on `(0, ν)`
  set Y := Function.invFun Ψ with hYdef
  have hYΨ : ∀ x, Y (Ψ x) = x := Function.leftInverse_invFun hΨanti.injective
  have hΨY : ∀ u ∈ Ioo 0 ν, Ψ (Y u) = u := fun u hu =>
    Function.invFun_eq (exists_eq_of_tendsto hΨC.continuous hΨbot hΨtop hu)
  have hYanti : StrictAntiOn Y (Ioo 0 ν) := by
    intro u hu v hv huv
    by_contra hcon
    push Not at hcon
    have := hΨanti.antitone hcon
    rw [hΨY u hu, hΨY v hv] at this
    linarith
  have hYneg : StrictMonoOn (fun u => -Y u) (Ioo 0 ν) := fun u hu v hv huv =>
    neg_lt_neg (hYanti hu hv huv)
  have hYnegim : (fun u => -Y u) '' Ioo 0 ν = univ := by
    refine eq_univ_of_forall fun σ => ⟨Ψ (-σ), ⟨(hΨr (-σ)).1, (hΨr (-σ)).2⟩, ?_⟩
    simp only [hYΨ, neg_neg]
  have hYcont : ∀ u ∈ Ioo 0 ν, ContinuousAt Y u := fun u hu => by
    have := (hYneg.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hu.1 hu.2)
      (by rw [hYnegim]; exact univ_mem)).neg
    simpa using this
  have hYd : ∀ u ∈ Ioo 0 ν, HasDerivAt Y (deriv Ψ (Y u))⁻¹ u := fun u hu =>
    HasDerivAt.of_local_left_inverse (hYcont u hu) (hΨ1 (Y u)) (hΨd (Y u)).ne
      (Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv => hΨY v hv)
  -- the reparametrisation `τ = Ψ⁻¹ ∘ Φ`
  set τ : ℝ → ℝ := fun x => Y (Φ x) with hτdef
  have hΦmem : ∀ x, Φ x ∈ Ioo 0 ν := fun x => ⟨(hΦr x).1, (hΦr x).2⟩
  have hτ : ∀ x, Ψ (τ x) = Φ x := fun x => hΨY _ (hΦmem x)
  have hτmono : StrictMono τ := by
    intro x y hxy
    have h1 : Ψ (τ y) < Ψ (τ x) := by
      rw [hτ, hτ]; exact strictAnti_of_deriv_neg hΦd hxy
    exact hΨanti.lt_iff_gt.1 h1
  have hτsurj : Function.Surjective τ := by
    intro σ
    obtain ⟨x, hx⟩ := exists_eq_of_tendsto hΦC.continuous hΦbot hΦtop
      (show Ψ σ ∈ Ioo 0 ν from ⟨(hΨr σ).1, (hΨr σ).2⟩)
    exact ⟨x, by simp only [hτdef, hx, hYΨ]⟩
  have hτbot : Tendsto τ atBot atBot :=
    hτmono.monotone.tendsto_atBot_atBot fun b => ⟨(hτsurj b).choose, (hτsurj b).choose_spec.le⟩
  have hτd : ∀ x, HasDerivAt τ ((deriv Ψ (τ x))⁻¹ * deriv Φ x) x := fun x =>
    (hYd (Φ x) (hΦmem x)).comp x (hΦ1 x)
  -- `q = Φ'² − Ψ'(τ)²` and `Q = q²`
  set q : ℝ → ℝ := fun x => deriv Φ x ^ 2 - deriv Ψ (τ x) ^ 2 with hqdef
  have hq : ∀ x, HasDerivAt q (2 * deriv Φ x * deriv (deriv Φ) x -
      2 * deriv Ψ (τ x) * (deriv (deriv Ψ) (τ x) * ((deriv Ψ (τ x))⁻¹ * deriv Φ x))) x := by
    intro x
    have h1 := (hΦ2 x).mul (hΦ2 x)
    have h2' := (hΨ2 (τ x)).comp x (hτd x)
    have h3 := h1.sub (h2'.mul h2')
    have hfun : q = fun y => deriv Φ y * deriv Φ y - (deriv Ψ ∘ τ) y * (deriv Ψ ∘ τ) y := by
      funext y; simp only [hqdef, Function.comp_apply]; ring
    rw [hfun]
    convert h3 using 1
    simp only [Function.comp_apply]
    ring
  set Q : ℝ → ℝ := fun x => q x ^ 2 with hQdef
  have hQ : ∀ x, HasDerivAt Q (2 * q x * (2 * deriv Φ x * deriv (deriv Φ) x -
      2 * deriv Ψ (τ x) * (deriv (deriv Ψ) (τ x) * ((deriv Ψ (τ x))⁻¹ * deriv Φ x)))) x := by
    intro x
    have hfun : Q = fun y => q y * q y := by funext y; simp only [hQdef]; ring
    rw [hfun]
    convert (hq x).mul (hq x) using 1
    ring
  have hQanti : Antitone Q := by
    apply antitone_of_deriv_nonpos (fun x => (hQ x).differentiableAt)
    intro x
    rw [(hQ x).deriv]
    set a := deriv Φ x
    set b := deriv Ψ (τ x)
    have ha : a < 0 := hΦd x
    have hb : b < 0 := hΨd (τ x)
    have hbb : 2 * b * (deriv (deriv Ψ) (τ x) * (b⁻¹ * a)) =
        2 * (deriv (deriv Ψ) (τ x) * a) := by
      have hb0 : b ≠ 0 := hb.ne
      field_simp
    rw [hbb]
    have h1 := hΦode x
    have h2 := hΨode (τ x)
    rw [hτ x] at h2
    have h3 : 2 * q x * (2 * a * deriv (deriv Φ) x - 2 * (deriv (deriv Ψ) (τ x) * a)) =
        -(4 * c * (a * (a + b)) * (a - b) ^ 2) := by
      simp only [hqdef]
      linear_combination (4 * a * (a ^ 2 - b ^ 2)) * h1 - (4 * a * (a ^ 2 - b ^ 2)) * h2
    rw [h3]
    have h4 : 0 ≤ 4 * c * (a * (a + b)) * (a - b) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (mul_pos_of_neg_of_neg ha (by linarith)).le)
        (sq_nonneg _)
    linarith
  have hQlim : Tendsto Q atBot (𝓝 0) := by
    have := ((hΦl.pow 2).sub ((hΨl.comp hτbot).pow 2)).pow 2
    simpa [hQdef, hqdef, Function.comp_def] using this
  have hq0 : ∀ x, q x = 0 := by
    intro x
    have h1 : Q x ≤ 0 := ge_of_tendsto hQlim (eventually_atBot.2 ⟨x, fun a ha => hQanti ha⟩)
    have h2 : q x ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  have hτ1 : ∀ x, HasDerivAt (fun x => τ x - x) 0 x := by
    intro x
    have hqx := hq0 x
    simp only [hqdef] at hqx
    have ha := hΦd x
    have hb := hΨd (τ x)
    have hab : deriv Φ x = deriv Ψ (τ x) := by nlinarith
    have h1 : (deriv Ψ (τ x))⁻¹ * deriv Φ x = 1 := by rw [hab, inv_mul_cancel₀ hb.ne]
    have := (hτd x).sub (hasDerivAt_id' x)
    rw [h1, sub_self] at this
    exact this
  have hconst := is_const_of_deriv_eq_zero (fun x => (hτ1 x).differentiableAt)
    (fun x => (hτ1 x).deriv)
  refine ⟨-τ 0, fun ξ => ?_⟩
  have h1 : τ ξ - ξ = τ 0 - 0 := hconst ξ 0
  rw [← hτ ξ]
  congr 1
  linarith

/-- Any wave is strictly decreasing. -/
theorem wave_strictAnti (hν : 0 < ν) (hc : 2 * Real.sqrt ν ≤ c) {Φ : ℝ → ℝ}
    (hΦ : IsKPPTravelingWave ν c Φ) : StrictAnti Φ :=
  strictAnti_of_deriv_neg (wave_shape hν hc hΦ).2.1

/-- Existence of a KPP wave for every `c ≥ 2√ν`. -/
theorem kpp_wave_exists (hν : 0 < ν) (hc : 2 * Real.sqrt ν ≤ c) :
    ∃ Φ : ℝ → ℝ, IsKPPTravelingWave ν c Φ := by
  rcases hc.lt_or_eq with hlt | heq
  · obtain ⟨Φ, hΦ, -⟩ := kpp_wave_supercritical hν hlt
    exact ⟨Φ, hΦ⟩
  · obtain ⟨Φ, hΦ, -⟩ := kpp_wave_critical hν heq.symm
    exact ⟨Φ, hΦ⟩

/-- **The normalised wave `Φ_c`**: for `ν > 0` and `c ≥ 2√ν` there is exactly one
wave with `Φ(0) = ν/2`. -/
theorem kpp_wave_existsUnique_half (hν : 0 < ν) (hc : 2 * Real.sqrt ν ≤ c) :
    ∃! Φ : ℝ → ℝ, IsKPPTravelingWave ν c Φ ∧ Φ 0 = ν / 2 := by
  obtain ⟨Φ₀, hΦ₀⟩ := kpp_wave_exists hν hc
  obtain ⟨x₀, hx₀⟩ := exists_eq_of_tendsto hΦ₀.1.continuous hΦ₀.2.2.1 hΦ₀.2.2.2
    (show ν / 2 ∈ Ioo 0 ν from ⟨by positivity, by linarith⟩)
  refine ⟨fun x => Φ₀ (x - -x₀),
      ⟨IsKPPTravelingWave.comp_sub_const hΦ₀ (-x₀), by simpa using hx₀⟩, ?_⟩
  rintro Ψ ⟨hΨ, hΨ0⟩
  have hshift := IsKPPTravelingWave.comp_sub_const hΦ₀ (-x₀)
  obtain ⟨h, hh⟩ := kpp_wave_unique hν hc hΨ hshift
  have hh0 : h = 0 := by
    have h1 := hh 0
    rw [hΨ0] at h1
    have h2 : Φ₀ (0 - h - -x₀) = Φ₀ (0 - -x₀) := by
      rw [← h1]; simpa using hx₀.symm
    have := (wave_strictAnti hν hc hΦ₀).injective h2
    linarith
  funext ξ
  rw [hh ξ, hh0, sub_zero]

/-- **Tails of an arbitrary supercritical wave**: for `c > 2√ν`, every wave satisfies
`Φ ≍ e^{−λξ}` on a right half-line, `λ = kppLam ν c` the smaller root of `λ² − cλ + ν = 0`. -/
theorem wave_tail_supercritical (hν : 0 < ν) (hc : 2 * Real.sqrt ν < c) {Φ : ℝ → ℝ}
    (hΦ : IsKPPTravelingWave ν c Φ) : ∃ k K x₀ : ℝ, 0 < k ∧ ∀ x, x₀ ≤ x →
      k * exp (-(kppLam ν c * x)) ≤ Φ x ∧ Φ x ≤ K * exp (-(kppLam ν c * x)) := by
  obtain ⟨Φ₀, hΦ₀, -, -, k, K, x₀, hk, hb⟩ := kpp_wave_supercritical hν hc
  obtain ⟨h, hh⟩ := kpp_wave_unique hν hc.le hΦ hΦ₀
  set l := kppLam ν c
  refine ⟨k * exp (l * h), K * exp (l * h), x₀ + h, by positivity, fun x hx => ?_⟩
  have e : exp (-(l * (x - h))) = exp (l * h) * exp (-(l * x)) := by
    rw [← exp_add]; ring_nf
  have := hb (x - h) (by linarith)
  rw [e, ← hh x] at this
  simpa only [← mul_assoc] using this

/-- **Tails of an arbitrary critical wave**: for `c = 2√ν`, every wave satisfies
`Φ ≍ (1 + ξ) e^{−√ν ξ}` on a right half-line. -/
theorem wave_tail_critical (hν : 0 < ν) (hc : c = 2 * Real.sqrt ν) {Φ : ℝ → ℝ}
    (hΦ : IsKPPTravelingWave ν c Φ) : ∃ k K x₀ : ℝ, 0 < k ∧ ∀ x, x₀ ≤ x →
      k * ((1 + x) * exp (-(Real.sqrt ν * x))) ≤ Φ x ∧
        Φ x ≤ K * ((1 + x) * exp (-(Real.sqrt ν * x))) := by
  obtain ⟨Φ₀, hΦ₀, -, hr, k, K, x₀, hk, hb⟩ := kpp_wave_critical hν hc
  obtain ⟨h, hh⟩ := kpp_wave_unique hν hc.ge hΦ hΦ₀
  set s := Real.sqrt ν
  set A := exp (s * h)
  have hA : 0 < A := exp_pos _
  have hK : 0 < K := by
    set y := max x₀ 0
    have hy := (hb y (le_max_left _ _)).2
    have h1 : 0 < (1 + y) * exp (-(s * y)) :=
      mul_pos (by linarith [le_max_right x₀ 0]) (exp_pos _)
    have h2 := (hr y).1
    by_contra hcon
    push Not at hcon
    nlinarith
  refine ⟨k * A / 2, 2 * K * A, max (x₀ + h) (2 * |h| + 1), by positivity, fun x hx => ?_⟩
  have hx1 : x₀ + h ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 * |h| + 1 ≤ x := (le_max_right _ _).trans hx
  have hh1 := le_abs_self h
  have hh2 := neg_abs_le h
  set E := exp (-(s * x))
  have hE : 0 < E := exp_pos _
  have e : exp (-(s * (x - h))) = A * E := by
    simp only [A, E]; rw [← exp_add]; ring_nf
  obtain ⟨h1, h2⟩ := hb (x - h) (by linarith)
  rw [e, ← hh x] at h1 h2
  have hd1 : 0 ≤ (1 + (x - h)) - (1 + x) / 2 := by linarith
  have hd2 : 0 ≤ 2 * (1 + x) - (1 + (x - h)) := by linarith
  have p1 := mul_nonneg (mul_nonneg (mul_nonneg hk.le hA.le) hE.le) hd1
  have p2 := mul_nonneg (mul_nonneg (mul_nonneg hK.le hA.le) hE.le) hd2
  constructor <;> nlinarith

end ReactionDiffusionLib.KPP
