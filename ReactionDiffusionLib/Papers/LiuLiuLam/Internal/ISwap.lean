/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.LlwTildeSpeeds
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import ReactionDiffusionLib.Competition.ExistsMinimalLVWaveSpeed
import ReactionDiffusionLib.Papers.GirardinLam.Internal.HairTrigger
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LS3RightLowerLeOne

/-!
# Exchanging the two species: solutions and traveling waves

For `s = √(d/r)`, `(τ, y) ↦ (v, u)(τ/r, −sy)` turns a classical solution of
`u_t − u_xx = u(1 − u − av)`, `v_t − dv_xx = rv(1 − v − bu)` into a classical solution of the
same system with parameters `(1/d, 1/r, b, a)` (`lvClassical_swap`). For waves, the exchange of
the species together with `ξ ↦ √(r/d) ξ` maps nonnegative waves of the system with parameters
`(1/d, 1/r, b, a)` and speed `c` to nonnegative waves `(k₁, k₂) → (1, 0)` of the original system
with speed `√(dr) c`, and conversely (`sqrt_mul_mem_llwTildeSpeeds`,
`exists_wave_of_mem_llwTildeSpeeds`). Consequently the set of such speeds is nonempty and
bounded below by `2√(dr(1 − b))`. Applied to the exchanged solution, the hair-trigger cone and
the one-sided lower bound for the invading species give lower bounds for `v`
(`exists_v_cone_lower_bound`, `exists_v_left_lower_bound`).

## Main statements

* `lvClassical_swap`, `sqrt_mul_mem_llwTildeSpeeds`, `exists_wave_of_mem_llwTildeSpeeds`,
  `llwTildeSpeeds_nonempty`, `le_of_mem_llwTildeSpeeds`, `exists_v_cone_lower_bound`,
  `exists_v_left_lower_bound`
-/

public section

namespace LiuLiuLam.Internal.PartI

open Set Filter Topology ReactionDiffusionLib ReactionDiffusionLib.Competition

/-! ### Linear changes of variables in `C^{1,2}` functions -/

/-- `(f(β·))'' = β² f''(β·)`. -/
theorem deriv_deriv_comp_mul_left (f : ℝ → ℝ) (β x : ℝ) :
    deriv (deriv fun y => f (β * y)) x = β * β * deriv (deriv f) (β * x) := by
  have e : (deriv fun y => f (β * y)) = fun y => β * deriv f (β * y) :=
    funext fun y => by rw [deriv_comp_mul_left β f y, smul_eq_mul]
  have e2 : (fun y => β * deriv f (β * y)) = fun y => (fun z => β * deriv f z) (β * y) := rfl
  rw [e, e2, deriv_comp_mul_left β (fun z => β * deriv f z) x, smul_eq_mul,
    deriv_const_mul_field', mul_assoc]

/-- The time derivative of `w(αt, βx)`. -/
theorem deriv_time_comp_mul (w : ℝ → ℝ → ℝ) (α β t x : ℝ) :
    deriv (fun s => w (α * s) (β * x)) t = α * deriv (fun s => w s (β * x)) (α * t) := by
  rw [deriv_comp_mul_left α (fun s => w s (β * x)) t, smul_eq_mul]

/-- The change of variables `(t, x) ↦ (αt, βx)`, `α > 0`, preserves `IsC12On` on
`(0, ∞) × ℝ`. -/
theorem isC12On_comp_mul {w : ℝ → ℝ → ℝ} {α β : ℝ} (hα : 0 < α)
    (h : IsC12On w (Ioi 0 ×ˢ univ)) :
    IsC12On (fun t x => w (α * t) (β * x)) (Ioi 0 ×ˢ univ) := by
  obtain ⟨hd, hc, ht, hx, hxx⟩ := h
  have hmaps : MapsTo (fun p : ℝ × ℝ => (α * p.1, β * p.2)) (Ioi (0 : ℝ) ×ˢ univ)
      (Ioi 0 ×ˢ univ) := fun p hp => ⟨mul_pos hα hp.1, trivial⟩
  have hcont : Continuous fun p : ℝ × ℝ => (α * p.1, β * p.2) := by fun_prop
  have hdα : ∀ z : ℝ, DifferentiableAt ℝ (fun s : ℝ => α * s) z :=
    fun z => differentiableAt_id.const_mul α
  have hdβ : ∀ z : ℝ, DifferentiableAt ℝ (fun s : ℝ => β * s) z :=
    fun z => differentiableAt_id.const_mul β
  have ex : ∀ t, (deriv fun y => w (α * t) (β * y)) = fun y => β * deriv (w (α * t)) (β * y) :=
    fun t => funext fun y => by rw [deriv_comp_mul_left β (w (α * t)) y, smul_eq_mul]
  refine ⟨fun p hp => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (hd _ (hmaps hp)).1.comp p.1 (hdα p.1)
  · exact (hd _ (hmaps hp)).2.1.comp p.2 (hdβ p.2)
  · change DifferentiableAt ℝ (deriv fun y => w (α * p.1) (β * y)) p.2
    rw [ex]
    exact (((hd _ (hmaps hp)).2.2).comp p.2 (hdβ p.2)).const_mul β
  · exact hc.comp hcont.continuousOn hmaps
  · have e : (fun p : ℝ × ℝ => deriv (fun s => w (α * s) (β * p.2)) p.1) =
        fun p => α * (fun q : ℝ × ℝ => deriv (fun s => w s q.2) q.1) (α * p.1, β * p.2) :=
      funext fun p => deriv_time_comp_mul w α β p.1 p.2
    change ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => w (α * s) (β * p.2)) p.1) _
    rw [e]
    exact (ht.comp hcont.continuousOn hmaps).const_smul α
  · have e : (fun p : ℝ × ℝ => deriv (fun y => w (α * p.1) (β * y)) p.2) =
        fun p => β * (fun q : ℝ × ℝ => deriv (w q.1) q.2) (α * p.1, β * p.2) :=
      funext fun p => by rw [ex]
    change ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => w (α * p.1) (β * y)) p.2) _
    rw [e]
    exact (hx.comp hcont.continuousOn hmaps).const_smul β
  · have e : (fun p : ℝ × ℝ => deriv (deriv fun y => w (α * p.1) (β * y)) p.2) =
        fun p => β * β * (fun q : ℝ × ℝ => deriv (deriv (w q.1)) q.2) (α * p.1, β * p.2) :=
      funext fun p => deriv_deriv_comp_mul_left (w (α * p.1)) β p.2
    change ContinuousOn (fun p : ℝ × ℝ => deriv (deriv fun y => w (α * p.1) (β * y)) p.2) _
    rw [e]
    exact (hxx.comp hcont.continuousOn hmaps).const_smul (β * β)

/-! ### Exchange, reflection and rescaling of solutions -/

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Exchange of the species.** With `s = √(d/r)`, `ũ(τ, y) = v(τ/r, −sy)`,
`ṽ(τ, y) = u(τ/r, −sy)` is a classical solution of `ũ_τ − ũ_yy = ũ(1 − ũ − bṽ)`,
`ṽ_τ − (1/d)ṽ_yy = (1/r)ṽ(1 − ṽ − aũ)`. -/
theorem lvClassical_swap (hd : 0 < d) (hr : 0 < r)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    IsLVClassicalSolution (1 / d) (1 / r) b a
      (fun y => v₀ (-(Real.sqrt (d / r) * y))) (fun y => u₀ (-(Real.sqrt (d / r) * y)))
      (fun τ y => v (τ / r) (-(Real.sqrt (d / r) * y)))
      (fun τ y => u (τ / r) (-(Real.sqrt (d / r) * y))) := by
  obtain ⟨hcu, hcv, hu, hv, ⟨M, hM⟩, hinit, heq⟩ := hsol
  set s := Real.sqrt (d / r) with hs
  have hss : s * s = d / r := Real.mul_self_sqrt (div_pos hd hr).le
  have ew : ∀ w : ℝ → ℝ → ℝ, (fun τ y => w (τ / r) (-(s * y))) =
      fun τ y => w (r⁻¹ * τ) (-s * y) := fun w => by
    funext τ y
    rw [div_eq_inv_mul, neg_mul]
  rw [ew u, ew v]
  have hri : 0 < r⁻¹ := inv_pos.2 hr
  have hmaps : MapsTo (fun p : ℝ × ℝ => (r⁻¹ * p.1, -s * p.2)) (Ici (0 : ℝ) ×ˢ univ)
      (Ici 0 ×ˢ univ) := fun p hp => ⟨mul_nonneg hri.le hp.1, trivial⟩
  have hcont : Continuous fun p : ℝ × ℝ => (r⁻¹ * p.1, -s * p.2) := by fun_prop
  refine ⟨hcv.comp hcont.continuousOn hmaps, hcu.comp hcont.continuousOn hmaps,
    isC12On_comp_mul hri hv, isC12On_comp_mul hri hu,
    ⟨M, fun t ht x => (hM _ (mul_nonneg hri.le ht) _).symm⟩, fun x => ?_, fun t ht x => ?_⟩
  · simp only [mul_zero]
    exact ⟨by rw [(hinit _).2, neg_mul], by rw [(hinit _).1, neg_mul]⟩
  · obtain ⟨h1, h2⟩ := heq (r⁻¹ * t) (mul_pos hri ht) (-s * x)
    have ht1 := deriv_time_comp_mul u r⁻¹ (-s) t x
    have ht2 := deriv_time_comp_mul v r⁻¹ (-s) t x
    have hx1 := deriv_deriv_comp_mul_left (u (r⁻¹ * t)) (-s) x
    have hx2 := deriv_deriv_comp_mul_left (v (r⁻¹ * t)) (-s) x
    have hrr : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
    have hdd : d⁻¹ * d = 1 := inv_mul_cancel₀ hd.ne'
    simp only [one_div]
    rw [ht1, ht2, hx1, hx2]
    constructor
    · linear_combination r⁻¹ * h2 - deriv (deriv (v (r⁻¹ * t))) (-s * x) * hss +
        (v (r⁻¹ * t) (-s * x) * (1 - v (r⁻¹ * t) (-s * x) - b * u (r⁻¹ * t) (-s * x))) * hrr
    · linear_combination r⁻¹ * h1 - d⁻¹ * deriv (deriv (u (r⁻¹ * t))) (-s * x) * hss -
        r⁻¹ * deriv (deriv (u (r⁻¹ * t))) (-s * x) * hdd

/-! ### Traveling waves -/

/-- Rescaling `ξ ↦ λξ` of a wave, with the equations multiplied by `m`. -/
theorem waveConnecting_rescale {d₁ d₂ r₁ r₂ κ₁ κ₂ a₁ a₂ c : ℝ} {Em Ep : ℝ × ℝ}
    {U V : ℝ → ℝ} (h : IsLVWaveConnecting d₁ d₂ r₁ r₂ κ₁ κ₂ a₁ a₂ c Em Ep U V) {lam m : ℝ}
    (hl : 0 < lam) {D₁ D₂ R₁ R₂ C : ℝ} (hD₁ : D₁ * lam ^ 2 = m * d₁)
    (hD₂ : D₂ * lam ^ 2 = m * d₂) (hR₁ : R₁ = m * r₁) (hR₂ : R₂ = m * r₂)
    (hC : C * lam = m * c) :
    IsLVWaveConnecting D₁ D₂ R₁ R₂ κ₁ κ₂ a₁ a₂ C Em Ep (fun ξ => U (lam * ξ))
      (fun ξ => V (lam * ξ)) := by
  obtain ⟨hU, hV, hUe, hVe, h1, h2, h3, h4⟩ := h
  have hlin : ContDiff ℝ 2 fun ξ : ℝ => lam * ξ := contDiff_const.mul contDiff_id
  have hT : Tendsto (fun ξ : ℝ => lam * ξ) atTop atTop := tendsto_id.const_mul_atTop hl
  have hB : Tendsto (fun ξ : ℝ => lam * ξ) atBot atBot := tendsto_id.const_mul_atBot hl
  have hd1 : ∀ (f : ℝ → ℝ) ξ, deriv (fun ξ => f (lam * ξ)) ξ = lam * deriv f (lam * ξ) :=
    fun f ξ => by rw [deriv_comp_mul_left lam f ξ, smul_eq_mul]
  refine ⟨hU.comp hlin, hV.comp hlin, fun ξ => ?_, fun ξ => ?_, h1.comp hB, h2.comp hB,
    h3.comp hT, h4.comp hT⟩
  · rw [deriv_deriv_comp_mul_left, hd1, hR₁]
    linear_combination m * hUe (lam * ξ) + deriv (deriv U) (lam * ξ) * hD₁ +
      deriv U (lam * ξ) * hC
  · rw [deriv_deriv_comp_mul_left, hd1, hR₂]
    linear_combination m * hVe (lam * ξ) + deriv (deriv V) (lam * ξ) * hD₂ +
      deriv V (lam * ξ) * hC

/-- Exchanging the two components of a wave. -/
theorem waveConnecting_swap {d₁ d₂ r₁ r₂ κ₁ κ₂ a₁ a₂ c : ℝ} {Em Ep : ℝ × ℝ} {U V : ℝ → ℝ}
    (h : IsLVWaveConnecting d₁ d₂ r₁ r₂ κ₁ κ₂ a₁ a₂ c Em Ep U V) :
    IsLVWaveConnecting d₂ d₁ r₂ r₁ κ₂ κ₁ a₂ a₁ c Em.swap Ep.swap V U := by
  obtain ⟨hU, hV, hUe, hVe, h1, h2, h3, h4⟩ := h
  exact ⟨hV, hU, fun ξ => by linear_combination hVe ξ, fun ξ => by linear_combination hUe ξ,
    h2, h1, h4, h3⟩

/-- The standard waves as waves `(u⋆, v⋆) → (0, 1)`. -/
theorem isLVTravelingWave_iff {c : ℝ} {U V : ℝ → ℝ} :
    IsLVTravelingWave d r a b c U V ↔
      IsLVWaveConnecting 1 d 1 r 1 1 a b c (lvUStar a b, lvVStar a b) (0, 1) U V := by
  constructor <;> rintro ⟨hU, hV, hUe, hVe, h1, h2, h3, h4⟩ <;>
    exact ⟨hU, hV, fun ξ => by linear_combination hUe ξ, fun ξ => by linear_combination hVe ξ,
      h1, h2, h3, h4⟩

theorem lvUStar_swap (ha₁ : a < 1) : lvUStar b a = (1 - b) / (1 - a * b) := by
  rw [lvUStar, ite_eq_right (not_le.2 ha₁), mul_comm]

theorem lvVStar_swap (ha₁ : a < 1) : lvVStar b a = (1 - a) / (1 - a * b) := by
  rw [lvVStar, ite_eq_right (not_le.2 ha₁), mul_comm]

theorem sqrt_mul_mul_sqrt_div (hd : 0 < d) (hr : 0 < r) :
    Real.sqrt (d * r) * Real.sqrt (r / d) = r := by
  rw [← Real.sqrt_mul (mul_pos hd hr).le, show d * r * (r / d) = r ^ 2 by field_simp]
  exact Real.sqrt_sq hr.le

theorem sqrt_div_mul (hd : 0 < d) (hr : 0 < r) : Real.sqrt (d / r) * r = Real.sqrt (d * r) := by
  calc Real.sqrt (d / r) * r = Real.sqrt (d / r) * Real.sqrt (r ^ 2) := by
        rw [Real.sqrt_sq hr.le]
    _ = Real.sqrt (d / r * r ^ 2) := (Real.sqrt_mul (div_pos hd hr).le _).symm
    _ = Real.sqrt (d * r) := by congr 1; field_simp

/-- **Wave-speed bridge.** A nonnegative wave of speed `c` of the system with parameters
`(1/d, 1/r, b, a)` gives a nonnegative wave `(k₁, k₂) → (1, 0)` of speed `√(dr) c`. -/
theorem sqrt_mul_mem_llwTildeSpeeds (hd : 0 < d) (hr : 0 < r) (ha₁ : a < 1) {c : ℝ}
    (h : ∃ U V : ℝ → ℝ, IsLVTravelingWave (1 / d) (1 / r) b a c U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) :
    Real.sqrt (d * r) * c ∈ LiuLiuLam.I.llwTildeSpeeds d r a b := by
  obtain ⟨U, V, hw, hn⟩ := h
  have h1 := waveConnecting_swap (isLVTravelingWave_iff.1 hw)
  rw [lvUStar_swap ha₁, lvVStar_swap ha₁] at h1
  have hl : 0 < Real.sqrt (r / d) := Real.sqrt_pos.2 (div_pos hr hd)
  have hsq : Real.sqrt (r / d) ^ 2 = r / d := Real.sq_sqrt (div_pos hr hd).le
  refine ⟨fun ξ => V (Real.sqrt (r / d) * ξ), fun ξ => U (Real.sqrt (r / d) * ξ),
    waveConnecting_rescale h1 hl (m := r) ?_ ?_ ?_ ?_ ?_, fun ξ => ⟨(hn _).2, (hn _).1⟩⟩
  · rw [hsq]; ring
  · rw [hsq]; field_simp
  · field_simp
  · ring
  · rw [mul_right_comm, sqrt_mul_mul_sqrt_div hd hr]

/-- **Wave-speed bridge, converse.** A nonnegative wave `(k₁, k₂) → (1, 0)` of speed `c'` gives
a nonnegative wave of speed `c'/√(dr)` of the system with parameters `(1/d, 1/r, b, a)`. -/
theorem exists_wave_of_mem_llwTildeSpeeds (hd : 0 < d) (hr : 0 < r) (ha₁ : a < 1) {c' : ℝ}
    (h : c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b) :
    ∃ U V : ℝ → ℝ, IsLVTravelingWave (1 / d) (1 / r) b a (c' / Real.sqrt (d * r)) U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ := by
  obtain ⟨U, V, hw, hn⟩ := h
  have h1 := waveConnecting_swap hw
  have hl : 0 < Real.sqrt (d / r) := Real.sqrt_pos.2 (div_pos hd hr)
  have hsq : Real.sqrt (d / r) ^ 2 = d / r := Real.sq_sqrt (div_pos hd hr).le
  have h2 := waveConnecting_rescale h1 hl (m := 1 / r) (D₁ := 1) (D₂ := 1 / d) (R₁ := 1)
    (R₂ := 1 / r) (C := c' / Real.sqrt (d * r)) (by rw [hsq]; ring) (by rw [hsq]; field_simp)
    (by field_simp) (by ring)
    (by rw [← sqrt_div_mul hd hr]; field_simp)
  refine ⟨fun ξ => V (Real.sqrt (d / r) * ξ), fun ξ => U (Real.sqrt (d / r) * ξ),
    isLVTravelingWave_iff.2 ?_, fun ξ => ⟨(hn _).2, (hn _).1⟩⟩
  rw [lvUStar_swap ha₁, lvVStar_swap ha₁]
  exact h2

/-- The speeds of nonnegative waves `(k₁, k₂) → (1, 0)` form a nonempty set. -/
theorem llwTildeSpeeds_nonempty (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) : (LiuLiuLam.I.llwTildeSpeeds d r a b).Nonempty := by
  obtain ⟨cS, -, -, hex, -⟩ := exists_minimal_lvWave_speed (d := 1 / d) (r := 1 / r)
    (by positivity) (by positivity) hb₀ hb₁ ha₀
  obtain ⟨U, V, hw, hn, -⟩ := hex cS le_rfl
  exact ⟨_, sqrt_mul_mem_llwTildeSpeeds hd hr ha₁ ⟨U, V, hw, hn⟩⟩

/-- Every speed of a nonnegative wave `(k₁, k₂) → (1, 0)` is at least `2√(dr(1 − b))`. -/
theorem le_of_mem_llwTildeSpeeds (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) {c' : ℝ} (h : c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b) :
    2 * Real.sqrt (d * r * (1 - b)) ≤ c' := by
  obtain ⟨cS, hcS, -, -, hmin⟩ := exists_minimal_lvWave_speed (d := 1 / d) (r := 1 / r)
    (by positivity) (by positivity) hb₀ hb₁ ha₀
  obtain ⟨U, V, hw, hn⟩ := exists_wave_of_mem_llwTildeSpeeds hd hr ha₁ h
  have hq : 0 < Real.sqrt (d * r) := Real.sqrt_pos.2 (mul_pos hd hr)
  have h1 := (le_div_iff₀ hq).1 (hcS.trans (hmin _ U V hw hn))
  rw [Real.sqrt_mul (mul_pos hd hr).le]
  linarith [mul_comm (Real.sqrt (d * r)) (Real.sqrt (1 - b))]

/-! ### Lower bounds for `v` from the exchanged system -/

/-- **Hair-trigger cone for `v`.** For data in `[0, 1]` with `v₀ ≢ 0` and `c < 2√(dr(1 − b))`
there are `κ > 0`, `T`, `x⋆` with `v ≥ κ` on `|x − x⋆| ≤ ct`, `t ≥ T`. -/
theorem exists_v_cone_lower_bound (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (hb₀ : 0 < b)
    (hb₁ : b < 1) (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (hv₀ne : v₀ ≠ 0) {c : ℝ}
    (hc : c < 2 * Real.sqrt (d * r * (1 - b))) :
    ∃ κ > (0 : ℝ), ∃ T xs : ℝ, ∀ t, T ≤ t → ∀ x, |x - xs| ≤ c * t → κ ≤ v t x := by
  have hsol' := lvClassical_swap hd hr hsol
  have hs0 : 0 < Real.sqrt (d / r) := Real.sqrt_pos.2 (div_pos hd hr)
  have hsr := sqrt_div_mul hd hr
  generalize Real.sqrt (d / r) = s at hsol' hs0 hsr
  have hs0' := hs0.ne'
  have hq0 : 0 < Real.sqrt (d * r) := Real.sqrt_pos.2 (mul_pos hd hr)
  have hne : (fun y => v₀ (-(s * y))) ≠ 0 := by
    intro h0
    apply hv₀ne
    funext x
    have h1 := congrFun h0 (-x / s)
    rwa [show -(s * (-x / s)) = x by field_simp] at h1
  have hc' : c / Real.sqrt (d * r) < 2 * Real.sqrt (1 - b) := by
    rw [div_lt_iff₀ hq0]
    rw [Real.sqrt_mul (mul_pos hd hr).le] at hc
    linarith [mul_comm (Real.sqrt (d * r)) (Real.sqrt (1 - b))]
  obtain ⟨κ, hκ, T, ys, hT⟩ := GirardinLam.Internal.exists_cone_lower_bound
    (by positivity : (0 : ℝ) < 1 / d) (by positivity : (0 : ℝ) < 1 / r) hb₀ hb₁ ha₀.le
    (fun _ => hv₀I _) (fun _ => hu₀I _) hsol' hne hc'
  refine ⟨κ, hκ, T / r, -(s * ys), fun t ht x hx => ?_⟩
  have hrt : T ≤ r * t := by rwa [div_le_iff₀ hr, mul_comm] at ht
  have h1 := hT (r * t) hrt (-x / s) ?_
  · simpa only [show r * t / r = t by field_simp, show -(s * (-x / s)) = x by field_simp]
      using h1
  · have e1 : -x / s - ys = -(x - -(s * ys)) / s := by field_simp; ring
    have e2 : c / Real.sqrt (d * r) * (r * t) = c * t / s := by rw [← hsr]; field_simp
    rw [e1, e2, abs_div, abs_neg, abs_of_pos hs0]
    exact div_le_div_of_nonneg_right hx hs0.le

/-- **`v` on the left.** If every speed of a nonnegative wave `(k₁, k₂) → (1, 0)` is at least
some `c₁ > c > 0` and `liminf v(t, X₀) ≥ k₂`, `limsup u(t, X₀) ≤ k₁`, then `v` is bounded below by
a positive constant on `−ct + K ≤ x ≤ X₀` for large `t`. -/
theorem exists_v_left_lower_bound (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1)
    (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1) (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    {X₀ : ℝ} (hX : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, (1 - b) / (1 - a * b) - ε ≤ v t X₀ ∧
      u t X₀ ≤ (1 - a) / (1 - a * b) + ε)
    {c : ℝ} (hc : 0 < c)
    (hc₁ : ∃ c₁ > c, ∀ c' ∈ LiuLiuLam.I.llwTildeSpeeds d r a b, c₁ ≤ c') :
    ∃ κ > (0 : ℝ), ∃ T K : ℝ, ∀ t, T ≤ t → ∀ x, -(c * t) + K ≤ x → x ≤ X₀ → κ ≤ v t x := by
  obtain ⟨c₁, hcc₁, hc₁⟩ := hc₁
  have hq0 : 0 < Real.sqrt (d * r) := Real.sqrt_pos.2 (mul_pos hd hr)
  have hlt : ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave (1 / d) (1 / r) b a c' U V →
      (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) → c / Real.sqrt (d * r) < c' := fun c' U V hw hn => by
    have := hc₁ _ (sqrt_mul_mem_llwTildeSpeeds hd hr ha₁ ⟨U, V, hw, hn⟩)
    rw [div_lt_iff₀ hq0]
    linarith [mul_comm c' (Real.sqrt (d * r))]
  have hsol' := lvClassical_swap hd hr hsol
  have hs0 : 0 < Real.sqrt (d / r) := Real.sqrt_pos.2 (div_pos hd hr)
  have hsr := sqrt_div_mul hd hr
  generalize Real.sqrt (d / r) = s at hsol' hs0 hsr
  have hs0' := hs0.ne'
  have hX' : ∀ ε > (0 : ℝ), ∀ᶠ τ in atTop,
      (1 - b) / (1 - b * a) - ε ≤ v (τ / r) (-(s * (-X₀ / s))) ∧
        u (τ / r) (-(s * (-X₀ / s))) ≤ (1 - a) / (1 - b * a) + ε := fun ε hε => by
    rw [show -(s * (-X₀ / s)) = X₀ by field_simp, mul_comm b a]
    exact (tendsto_id.atTop_div_const hr).eventually (hX ε hε)
  obtain ⟨κ, hκ, T, K, -, hT⟩ := GirardinLam.Internal.exists_right_lower_bound_le_one
    (by positivity : (0 : ℝ) < 1 / d) (by positivity : (0 : ℝ) < 1 / r) hb₀ hb₁ ha₀ ha₁.le
    (fun _ => hv₀I _) (fun _ => hu₀I _) hsol' (div_pos hc hq0) hlt (X₀ := -X₀ / s) hX'
  refine ⟨κ, hκ, T / r, s * K, fun t ht x hx1 hx2 => ?_⟩
  have hrt : T ≤ r * t := by rwa [div_le_iff₀ hr, mul_comm] at ht
  have h1 := hT (r * t) hrt (-x / s) (div_le_div_of_nonneg_right (neg_le_neg hx2) hs0.le) ?_
  · simpa only [show r * t / r = t by field_simp, show -(s * (-x / s)) = x by field_simp]
      using h1
  · have e2 : c / Real.sqrt (d * r) * (r * t) - K - -x / s = (c * t - s * K + x) / s := by
      rw [← hsr]
      field_simp
      ring
    linarith [div_nonneg (by linarith : 0 ≤ c * t - s * K + x) hs0.le]

end LiuLiuLam.Internal.PartI

end
