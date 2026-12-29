/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Wave.WholeLineLimit
public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
import ReactionDiffusionLib.Competition.Internal.LVStarIdent
import ReactionDiffusionLib.Foundations.LinearODETools.MonotoneWaveLimits
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A normalised monotone solution of the wave system is a traveling wave

Let `(U, V)` be a solution of the Lotka–Volterra wave system on the line with speed `c > 0`,
`U` nonincreasing, `V` nondecreasing, `0 ≤ U ≤ u⋆`, `v⋆ ≤ V ≤ 1`, normalised by
`V(0) = (1 + v⋆)/2`. Then `(U, V)` connects `(u⋆, v⋆)` at `−∞` to `(0, 1)` at `+∞`, and
`U' < 0 < V'`.

The limits are zeros of the kinetics. At `+∞`, `V ≥ (1 + v⋆)/2 > v⋆` leaves only `(0, 1)`. At
`−∞`, `V ≤ (1 + v⋆)/2 < 1` leaves `(u⋆, v⋆)` and, with `U ≡ 0`, the state `(0, 0)`; in the latter
case `Φ = dV' + cV` is nonincreasing and `Φ ≥ cV`, so `dV' ≥ Φ(0) − cV ≥ cV(0)/2` near `−∞`,
which contradicts `V ≥ 0`. Strict monotonicity: `−U'` and `V'` are nonnegative and satisfy
`y'' + p y' + q y ≤ 0`, so they vanish identically if they vanish at one point.

## Main statements

* `eq_zero_of_nonneg_of_supersolution`: the strong maximum principle used here.
* `IsLVMonotoneProfile.isLVTravelingWave`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology

/-- **Strong maximum principle on the line.** If `y ≥ 0`, `y'' + p y' + q y ≤ 0` with `q`
bounded, and `y` vanishes at one point, then `y ≡ 0`. -/
theorem eq_zero_of_nonneg_of_supersolution {p Kq x₀ : ℝ} {y y1 y2 q : ℝ → ℝ}
    (hy : ∀ x, HasDerivAt y (y1 x) x) (hy1 : ∀ x, HasDerivAt y1 (y2 x) x)
    (hineq : ∀ x, y2 x + p * y1 x + q x * y x ≤ 0) (hq : ∀ x, |q x| ≤ Kq)
    (hnn : ∀ x, 0 ≤ y x) (h0 : y x₀ = 0) : ∀ x, y x = 0 := by
  have hy1₀ : y1 x₀ = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun x => by rw [h0]; exact hnn x)
      (hy x₀)
  have hKq : 0 ≤ Kq := (abs_nonneg _).trans (hq 0)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = |p| + Kq + 1 := ⟨_, rfl⟩
  have hlp : Kq + 1 ≤ lam + p := by linarith [neg_abs_le p]
  have hl1 : 1 ≤ lam := by linarith [abs_nonneg p]
  have hcoef : Kq ≤ lam ^ 2 + p * lam := by
    nlinarith [mul_le_mul hl1 hlp (by linarith) (by linarith : (0 : ℝ) ≤ lam)]
  -- `G = e^{(λ + p)x} (y' − λ y)` is nonincreasing and vanishes at `x₀`
  have hG : ∀ x, HasDerivAt (fun x => Real.exp ((lam + p) * x) * (y1 x - lam * y x))
      (Real.exp ((lam + p) * x) * ((lam + p) * (y1 x - lam * y x) + (y2 x - lam * y1 x)))
      x := by
    intro x
    have h2 : HasDerivAt (fun x => Real.exp ((lam + p) * x))
        (Real.exp ((lam + p) * x) * (lam + p)) x := by
      simpa using ((hasDerivAt_id x).const_mul (lam + p)).exp
    convert h2.mul ((hy1 x).sub ((hy x).const_mul lam)) using 1
    simp only [Pi.sub_apply]
    ring
  have hGanti : Antitone fun x => Real.exp ((lam + p) * x) * (y1 x - lam * y x) := by
    refine antitone_of_deriv_nonpos (fun x => (hG x).differentiableAt) fun x => ?_
    rw [(hG x).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have h1 := (abs_le.1 (hq x)).1
    have hprod := mul_nonneg (by linarith : 0 ≤ q x + (lam ^ 2 + p * lam)) (hnn x)
    nlinarith [hineq x]
  have hsign₁ : ∀ x, x₀ ≤ x → y1 x - lam * y x ≤ 0 := by
    intro x hx
    have h := hGanti hx
    simp only [hy1₀, h0, mul_zero, sub_zero] at h
    by_contra hpos
    exact absurd h (not_le.2 (mul_pos (Real.exp_pos _) (not_le.1 hpos)))
  have hsign₂ : ∀ x, x ≤ x₀ → 0 ≤ y1 x - lam * y x := by
    intro x hx
    have h := hGanti hx
    simp only [hy1₀, h0, mul_zero, sub_zero] at h
    by_contra hneg
    exact absurd h (not_le.2 (mul_neg_of_pos_of_neg (Real.exp_pos _) (not_le.1 hneg)))
  -- `ρ = y e^{−λx}` increases up to `x₀` and decreases afterwards
  have hρ : ∀ x, HasDerivAt (fun x => y x * Real.exp (-lam * x))
      ((y1 x - lam * y x) * Real.exp (-lam * x)) x := by
    intro x
    have h2 : HasDerivAt (fun x => Real.exp (-lam * x)) (Real.exp (-lam * x) * -lam) x := by
      simpa using ((hasDerivAt_id x).const_mul (-lam)).exp
    convert (hy x).mul h2 using 1
    ring
  have hρc : Continuous fun x => y x * Real.exp (-lam * x) :=
    continuous_iff_continuousAt.2 fun x => (hρ x).continuousAt
  have hle : ∀ x, y x * Real.exp (-lam * x) ≤ 0 := by
    intro x
    rcases le_total x x₀ with hx | hx
    · have hmono : MonotoneOn (fun x => y x * Real.exp (-lam * x)) (Iic x₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Iic x₀) hρc.continuousOn
          (fun t _ => (hρ t).differentiableAt.differentiableWithinAt) fun t ht => ?_
        rw [interior_Iic] at ht
        rw [(hρ t).deriv]
        exact mul_nonneg (hsign₂ t ht.le) (Real.exp_pos _).le
      have h := hmono (mem_Iic.2 hx) (mem_Iic.2 le_rfl) hx
      simpa [h0] using h
    · have hanti : AntitoneOn (fun x => y x * Real.exp (-lam * x)) (Ici x₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici x₀) hρc.continuousOn
          (fun t _ => (hρ t).differentiableAt.differentiableWithinAt) fun t ht => ?_
        rw [interior_Ici] at ht
        rw [(hρ t).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (hsign₁ t ht.le) (Real.exp_pos _).le
      have h := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
      simpa [h0] using h
  intro x
  have h := hle x
  have he := Real.exp_pos (-lam * x)
  have h1 : y x ≤ 0 := by
    by_contra hc
    exact absurd h (not_le.2 (mul_pos (not_le.1 hc) he))
  exact le_antisymm h1 (hnn x)

variable {d r a b c : ℝ} {U V : ℝ → ℝ}

/-- **Limits of a normalised monotone profile.** -/
theorem IsLVMonotoneProfile.tendsto (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hc : 0 < c) (h : IsLVMonotoneProfile d r a b c U V)
    (h0 : V 0 = (1 + lvVStar a b) / 2) :
    Tendsto U atBot (𝓝 (lvUStar a b)) ∧ Tendsto V atBot (𝓝 (lvVStar a b)) ∧
      Tendsto U atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 1) := by
  obtain ⟨hU2, hV2, hUeq, hVeq, hUanti, hVmono, hUb, hVb⟩ := h
  obtain ⟨hu0, hu1, hv0, hv1, hvpos⟩ := lvStar_bounds ha₀ ha₁ hb₀
  have hUd : ∀ x, HasDerivAt U (deriv U x) x := fun x =>
    ((hU2.differentiable (by norm_num)) x).hasDerivAt
  have hUd' : ∀ x, HasDerivAt (deriv U) (deriv (deriv U) x) x := fun x =>
    (hU2.differentiable_deriv_two x).hasDerivAt
  have hVd : ∀ x, HasDerivAt V (deriv V x) x := fun x =>
    ((hV2.differentiable (by norm_num)) x).hasDerivAt
  have hVd' : ∀ x, HasDerivAt (deriv V) (deriv (deriv V) x) x := fun x =>
    (hV2.differentiable_deriv_two x).hasDerivAt
  -- the limits exist and are zeros of the kinetics
  obtain ⟨Lm₁, Lm₂, Lp₁, Lp₂, tUm, tWm, tUp, tWp, zm₁, zm₂, zp₁, zp₂⟩ :=
    ODE.wave_limits (U := U) (W := fun x => 1 - V x) (U' := deriv U)
      (U'' := deriv (deriv U)) (W' := fun x => -deriv V x)
      (W'' := fun x => -deriv (deriv V) x) (D₁ := 1) (D₂ := d) (c := c)
      (lo₁ := 0) (hi₁ := lvUStar a b) (lo₂ := 0) (hi₂ := 1 - lvVStar a b)
      (F₁ := Internal.lvF₁ a) (F₂ := Internal.lvF₂ r b) one_pos hd
      (by simp only [Function.uncurry_def, Internal.lvF₁]; fun_prop)
      (by simp only [Function.uncurry_def, Internal.lvF₂]; fun_prop)
      hUd hUd' (fun x => (hVd x).const_sub 1) (fun x => (hVd' x).neg)
      (fun x => by rw [Internal.lvF₁]; linear_combination hUeq x)
      (fun x => by rw [Internal.lvF₂]; linear_combination -hVeq x)
      hUanti (fun x y hxy => by linarith [hVmono hxy]) hUb
      (fun x => ⟨by linarith [(hVb x).2], by linarith [(hVb x).1]⟩)
  have tVm : Tendsto V atBot (𝓝 (1 - Lm₂)) := by simpa using tWm.const_sub 1
  have tVp : Tendsto V atTop (𝓝 (1 - Lp₂)) := by simpa using tWp.const_sub 1
  rw [Internal.lvF₁] at zm₁ zp₁
  rw [Internal.lvF₂] at zm₂ zp₂
  have hθ0 : 0 < V 0 := by rw [h0]; linarith
  have hθ1 : V 0 < 1 := by rw [h0]; linarith
  have hθv : lvVStar a b < V 0 := by rw [h0]; linarith
  have hLp₁ : 0 ≤ Lp₁ := ge_of_tendsto' tUp fun x => (hUb x).1
  have hLm₁ : 0 ≤ Lm₁ := ge_of_tendsto' tUm fun x => (hUb x).1
  have hvp : V 0 ≤ 1 - Lp₂ :=
    ge_of_tendsto tVp ((eventually_ge_atTop 0).mono fun x hx => hVmono hx)
  have hvm : 1 - Lm₂ ≤ V 0 :=
    le_of_tendsto tVm ((eventually_le_atBot 0).mono fun x hx => hVmono hx)
  have hvm' : lvVStar a b ≤ 1 - Lm₂ := ge_of_tendsto' tVm fun x => (hVb x).1
  -- the limit at `+∞`
  have hLp₁0 : Lp₁ = 0 := by
    by_contra hne
    have hpos : 0 < Lp₁ := lt_of_le_of_ne hLp₁ (Ne.symm hne)
    have e := (Internal.eq_lvStar_of_reaction_eq_zero (β := b) ha₀ ha₁ hr hpos (by linarith)
      (by rw [Internal.lvF₁]; exact zp₁) (by rw [Internal.lvF₂]; exact zp₂)
      (fun _ => by linarith)).2
    linarith
  have hLp₂0 : Lp₂ = 0 := by
    rw [hLp₁0] at zp₂
    have h1 : (1 - Lp₂) * Lp₂ = 0 := by
      have h2 : r * ((1 - Lp₂) * Lp₂) = 0 := by linear_combination -zp₂
      exact (mul_eq_zero.1 h2).resolve_left hr.ne'
    rcases mul_eq_zero.1 h1 with h3 | h3
    · linarith
    · exact h3
  -- the limit at `−∞`
  have hLm : Lm₁ = lvUStar a b ∧ 1 - Lm₂ = lvVStar a b := by
    by_cases hne : Lm₁ = 0
    · exfalso
      -- `U ≡ 0` and `V → 0` at `−∞`
      have hU0 : ∀ x, U x = 0 := fun x =>
        le_antisymm (by
          have h1 := ge_of_tendsto tUm ((eventually_le_atBot x).mono fun y hy => hUanti hy)
          linarith) (hUb x).1
      have hLm₂ : 1 - Lm₂ = 0 := by
        rw [hne] at zm₂
        have h1 : (1 - Lm₂) * Lm₂ = 0 := by
          have h2 : r * ((1 - Lm₂) * Lm₂) = 0 := by linear_combination -zm₂
          exact (mul_eq_zero.1 h2).resolve_left hr.ne'
        rcases mul_eq_zero.1 h1 with h3 | h3
        · exact h3
        · linarith
      rw [hLm₂] at tVm
      -- `Φ = dV' + cV` is nonincreasing
      have hΦ : ∀ x, HasDerivAt (fun x => d * deriv V x + c * V x)
          (-(r * V x * (1 - V x))) x := by
        intro x
        convert ((hVd' x).const_mul d).add ((hVd x).const_mul c) using 1
        have := hVeq x
        rw [hU0 x] at this
        linarith
      have hΦanti : Antitone fun x => d * deriv V x + c * V x := by
        refine antitone_of_deriv_nonpos (fun x => (hΦ x).differentiableAt) fun x => ?_
        rw [(hΦ x).deriv]
        have h1 := hv0.trans (hVb x).1
        have h2 := mul_nonneg (mul_nonneg hr.le h1) (by linarith [(hVb x).2] : 0 ≤ 1 - V x)
        linarith
      have hV'0 : 0 ≤ deriv V 0 := hVmono.deriv_nonneg
      obtain ⟨x₁, hx₁⟩ := eventually_atBot.1 (tVm.eventually (gt_mem_nhds
        (by linarith : (0 : ℝ) < V 0 / 2)))
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = min x₁ 0 := ⟨_, rfl⟩
      obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = c * V 0 / (2 * d) := ⟨_, rfl⟩
      have hκ0 : 0 < κ := by rw [hκ]; positivity
      have hV'κ : ∀ x ≤ x₀, κ ≤ deriv V x := by
        intro x hx
        have hx1 : x ≤ x₁ := hx.trans (hx₀ ▸ min_le_left _ _)
        have hx0 : x ≤ 0 := hx.trans (hx₀ ▸ min_le_right _ _)
        have h1 := hΦanti hx0
        simp only at h1
        have h2 := hx₁ x hx1
        have h3 : c * V x ≤ c * (V 0 / 2) := mul_le_mul_of_nonneg_left h2.le hc.le
        have h4 : 0 ≤ d * deriv V 0 := mul_nonneg hd.le hV'0
        rw [hκ, div_le_iff₀ (by positivity)]
        nlinarith
      have hmono : MonotoneOn (fun x => V x - κ * x) (Iic x₀) := by
        have hder : ∀ t, HasDerivAt (fun x => V x - κ * x) (deriv V t - κ) t := fun t => by
          convert (hVd t).sub ((hasDerivAt_id t).const_mul κ) using 1
          · rfl
          · ring
        refine monotoneOn_of_deriv_nonneg (convex_Iic x₀)
          (continuous_iff_continuousAt.2 fun t => (hder t).continuousAt).continuousOn
          (fun t _ => (hder t).differentiableAt.differentiableWithinAt) fun t ht => ?_
        rw [interior_Iic] at ht
        rw [(hder t).deriv]
        linarith [hV'κ t ht.le]
      have h1 := hmono (show x₀ - 2 / κ ∈ Iic x₀ by
        rw [mem_Iic]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hκ0]) (mem_Iic.2 le_rfl)
        (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hκ0])
      simp only at h1
      have h2 : κ * (x₀ - 2 / κ) = κ * x₀ - 2 := by
        field_simp
      have h3 := hv0.trans (hVb (x₀ - 2 / κ)).1
      have h4 := (hVb x₀).2
      linarith
    · have hpos : 0 < Lm₁ := lt_of_le_of_ne hLm₁ (Ne.symm hne)
      exact Internal.eq_lvStar_of_reaction_eq_zero (β := b) ha₀ ha₁ hr hpos (by linarith)
        (by rw [Internal.lvF₁]; exact zm₁) (by rw [Internal.lvF₂]; exact zm₂)
        (fun hb => by linarith [hvpos hb])
  rw [hLm.1] at tUm
  rw [hLm.2] at tVm
  rw [hLp₁0] at tUp
  rw [hLp₂0, sub_zero] at tVp
  exact ⟨tUm, tVm, tUp, tVp⟩

/-- **A normalised monotone profile is a strictly monotone traveling wave.** Let `c > 0` and let
`(U, V)` solve the Lotka–Volterra wave system on the line with `U` nonincreasing, `V`
nondecreasing, `0 ≤ U ≤ u⋆`, `v⋆ ≤ V ≤ 1` and `V(0) = (1 + v⋆)/2`. Then `(U, V)` is a traveling
wave connecting `(u⋆, v⋆)` to `(0, 1)`, and `U' < 0 < V'`. -/
theorem IsLVMonotoneProfile.isLVTravelingWave (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a)
    (ha₁ : a < 1) (hb₀ : 0 < b) (hc : 0 < c) (h : IsLVMonotoneProfile d r a b c U V)
    (h0 : V 0 = (1 + lvVStar a b) / 2) :
    IsLVTravelingWave d r a b c U V ∧ ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ := by
  obtain ⟨tUm, tVm, tUp, tVp⟩ := h.tendsto hd hr ha₀ ha₁ hb₀ hc h0
  obtain ⟨hU2, hV2, hUeq, hVeq, hUanti, hVmono, hUb, hVb⟩ := h
  obtain ⟨hu0, hu1, hv0, hv1, -⟩ := lvStar_bounds ha₀ ha₁ hb₀
  have hUdiff : Differentiable ℝ U := hU2.differentiable (by norm_num)
  have hVdiff : Differentiable ℝ V := hV2.differentiable (by norm_num)
  have hUd : ∀ x, HasDerivAt U (deriv U x) x := fun x => (hUdiff x).hasDerivAt
  have hVd : ∀ x, HasDerivAt V (deriv V x) x := fun x => (hVdiff x).hasDerivAt
  have hV01 : ∀ x, 0 ≤ V x ∧ V x ≤ 1 := fun x => ⟨hv0.trans (hVb x).1, (hVb x).2⟩
  have hU01 : ∀ x, 0 ≤ U x ∧ U x ≤ 1 := fun x => ⟨(hUb x).1, (hUb x).2.trans hu1⟩
  have hU'nonpos : ∀ x, deriv U x ≤ 0 := fun x => hUanti.deriv_nonpos
  have hV'nonneg : ∀ x, 0 ≤ deriv V x := fun x => hVmono.deriv_nonneg
  -- the second derivatives, from the equations
  have hUd' : ∀ x, HasDerivAt (deriv U)
      (-(c * deriv U x + U x * (1 - U x - a * V x))) x := fun x => by
    convert (hU2.differentiable_deriv_two x).hasDerivAt using 1
    linarith [hUeq x]
  have hVd' : ∀ x, HasDerivAt (deriv V)
      ((-(c * deriv V x) - r * V x * (1 - V x - b * U x)) / d) x := fun x => by
    convert (hV2.differentiable_deriv_two x).hasDerivAt using 1
    rw [div_eq_iff hd.ne']
    linarith [hVeq x]
  refine ⟨⟨hU2, hV2, hUeq, hVeq, tUm, tVm, tUp, tVp⟩, fun ξ => ⟨?_, ?_⟩⟩
  · -- `U' < 0`
    refine lt_of_le_of_ne (hU'nonpos ξ) fun hξ => ?_
    have hzero := eq_zero_of_nonneg_of_supersolution (p := c) (Kq := 2 + a) (x₀ := ξ)
      (y := fun x => -deriv U x) (y1 := fun x => c * deriv U x + U x * (1 - U x - a * V x))
      (y2 := fun x => c * -(c * deriv U x + U x * (1 - U x - a * V x)) +
        (deriv U x * (1 - U x - a * V x) + U x * (0 - deriv U x - a * deriv V x)))
      (q := fun x => 1 - 2 * U x - a * V x)
      (fun x => by
        convert (hUd' x).neg using 1
        ring)
      (fun x => ((hUd' x).const_mul c).add ((hUd x).mul
        (((hasDerivAt_const x (1 : ℝ)).sub (hUd x)).sub ((hVd x).const_mul a))))
      (fun x => by
        have h1 := mul_nonneg (mul_nonneg ha₀.le (hU01 x).1) (hV'nonneg x)
        have e : c * -(c * deriv U x + U x * (1 - U x - a * V x)) +
            (deriv U x * (1 - U x - a * V x) + U x * (0 - deriv U x - a * deriv V x)) +
            c * (c * deriv U x + U x * (1 - U x - a * V x)) +
            (1 - 2 * U x - a * V x) * -deriv U x = -(a * U x * deriv V x) := by ring
        rw [e]
        linarith)
      (fun x => by
        have h1 := mul_nonneg ha₀.le (hV01 x).1
        have h2 := mul_le_mul_of_nonneg_left (hV01 x).2 ha₀.le
        rw [abs_le]
        constructor <;> linarith [(hU01 x).1, (hU01 x).2])
      (fun x => by linarith [hU'nonpos x]) (by simp [hξ])
    have hconst : ∀ x, U x = U 0 := fun x =>
      is_const_of_deriv_eq_zero hUdiff (fun t => by linarith [hzero t]) x 0
    have e1 := tendsto_nhds_unique tUm (tendsto_const_nhds.congr fun x => (hconst x).symm)
    have e2 := tendsto_nhds_unique tUp (tendsto_const_nhds.congr fun x => (hconst x).symm)
    linarith
  · -- `V' > 0`
    refine lt_of_le_of_ne (hV'nonneg ξ) fun hξ => ?_
    have hzero := eq_zero_of_nonneg_of_supersolution (p := c / d) (Kq := r * (2 + b) / d)
      (x₀ := ξ) (y := deriv V)
      (y1 := fun x => (-(c * deriv V x) - r * V x * (1 - V x - b * U x)) / d)
      (y2 := fun x => (-(c * ((-(c * deriv V x) - r * V x * (1 - V x - b * U x)) / d)) -
        (r * deriv V x * (1 - V x - b * U x) +
          r * V x * (0 - deriv V x - b * deriv U x))) / d)
      (q := fun x => r * (1 - 2 * V x - b * U x) / d) hVd'
      (fun x => ((((hVd' x).const_mul c).neg).sub (((hVd x).const_mul r).mul
        (((hasDerivAt_const x (1 : ℝ)).sub (hVd x)).sub ((hUd x).const_mul b)))).div_const d)
      (fun x => by
        have h1 : r * b * V x * deriv U x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hr.le hb₀.le) (hV01 x).1)
            (hU'nonpos x)
        have e : (-(c * ((-(c * deriv V x) - r * V x * (1 - V x - b * U x)) / d)) -
            (r * deriv V x * (1 - V x - b * U x) +
              r * V x * (0 - deriv V x - b * deriv U x))) / d +
            c / d * ((-(c * deriv V x) - r * V x * (1 - V x - b * U x)) / d) +
            r * (1 - 2 * V x - b * U x) / d * deriv V x = r * b * V x * deriv U x / d := by
          field_simp
          ring
        rw [e]
        exact div_nonpos_of_nonpos_of_nonneg h1 hd.le)
      (fun x => by
        have h1 := mul_nonneg hb₀.le (hU01 x).1
        have h2 := mul_le_mul_of_nonneg_left (hU01 x).2 hb₀.le
        rw [abs_div, abs_of_pos hd, abs_mul, abs_of_pos hr]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hr.le) hd.le
        rw [abs_le]
        constructor <;> linarith [(hV01 x).1, (hV01 x).2])
      hV'nonneg hξ.symm
    have hconst : ∀ x, V x = V 0 := fun x =>
      is_const_of_deriv_eq_zero hVdiff hzero x 0
    have e1 := tendsto_nhds_unique tVm (tendsto_const_nhds.congr fun x => (hconst x).symm)
    have e2 := tendsto_nhds_unique tVp (tendsto_const_nhds.congr fun x => (hconst x).symm)
    linarith

end ReactionDiffusionLib.Competition.Internal.Wave

end
