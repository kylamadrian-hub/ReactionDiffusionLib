/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Wave.SpeedLimit
public import ReactionDiffusionLib.Competition.Internal.Wave.MonotoneProfileWave
import ReactionDiffusionLib.Competition.Internal.Wave.HalfLineLimit
import ReactionDiffusionLib.Competition.Internal.LVStarIdent
import ReactionDiffusionLib.Papers.GirardinLam.Internal.HalfLineODE
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# The boundary profile

A step of the Lean proof of the lower bound of the spreading speed (our route differs from the
paper's: it replaces the citation of Lewis–Li–Weinberger 2002 in Girardin–Lam, arXiv:1803.00454v5,
§3.2). If the Lotka–Volterra wave system `U'' + cU' + U(1 − U − aV) = 0`,
`dV'' + cV' + rV(1 − V − bU) = 0` has no nonnegative traveling wave of speed `c > 0`, then it has a
solution on `(−∞, 0]` with the Dirichlet data `U(0) = 0`, `V(0) = 1`, `U` nonincreasing, `V`
nondecreasing, `0 < U ≤ u⋆`, `0 < V ≤ 1` on `(−∞, 0)`, and limit `(u⋆, v⋆)` at `−∞`. Stated for
every `b > 0` (for `b ≥ 1`, `(u⋆, v⋆) = (1, 0)`; for `b < 1` the coexistence state).

Proof: half-line solutions `(Uₙ, Vₙ)` on `(−∞, 0]` with boundary values `(sₙ, 1 − sₙb)`,
`sₙ → 0` (`exists_isLVHalfLineSol`), and points `xₙ ≤ 0` with `Vₙ(xₙ) = (1 + v⋆)/2`. If `−xₙ` is
unbounded along a subsequence, a limit of translates is a monotone profile and hence a
nonnegative wave of speed `c` (`exists_isLVMonotoneProfile_of_tendsto`,
`IsLVMonotoneProfile.isLVTravelingWave`), which is excluded. Otherwise the limit of the
`(Uₙ, Vₙ)` (`exists_limit_of_isLVHalfLineSol`) is the boundary profile; its limit at `−∞` is an
equilibrium, not of the form `(0, ·)` (then `V` would be concave, nondecreasing and bounded below
on `(−∞, 0)`, hence constant), so it is `(u⋆, v⋆)` (`eq_lvStar_of_reaction_eq_zero`). Positivity
by uniqueness for the linear equations satisfied by `U` and `V`.

## Main statements

* `exists_boundaryProfile`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology ReactionDiffusionLib ReactionDiffusionLib.Competition.Internal.Wave

/-- The derivative at an interior point of a function monotone on `(−∞, 0]` is nonnegative. -/
theorem nonneg_of_hasDerivAt_of_monotoneOn_Iic {f : ℝ → ℝ} {f' x : ℝ} (hx : x < 0)
    (hf : HasDerivAt f f' x) (hmono : MonotoneOn f (Iic 0)) : 0 ≤ f' := by
  refine ge_of_tendsto hf.tendsto_slope_zero_left ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [mem_Iio] at ht
  rw [smul_eq_mul]
  have h := hmono (show x + t ∈ Iic 0 by rw [mem_Iic]; linarith) (show x ∈ Iic 0 from hx.le)
    (by linarith)
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 ht.le) (by linarith)

/-- At a point of an open set where `f` is constant, `f' = 0`. -/
theorem eq_zero_of_hasDerivAt_of_eqOn {f : ℝ → ℝ} {f' x k : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 x)
    (hf : HasDerivAt f f' x) (hk : ∀ y ∈ S, f y = k) : f' = 0 :=
  hf.unique ((hasDerivAt_const x k).congr_of_eventuallyEq
    (by filter_upwards [hS] with y hy using hk y hy))

variable {d r a b c : ℝ}

/-- **The boundary profile.** If there is no nonnegative wave of speed `c > 0`, there is a
monotone solution of the wave system on `(−∞, 0]` with `U(0) = 0`, `V(0) = 1`, positive on
`(−∞, 0)`, with limit `(u⋆, v⋆)` at `−∞`. -/
theorem exists_boundaryProfile (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hc : 0 < c)
    (hno : ¬ ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) :
    ∃ U P V Q : ℝ → ℝ, Continuous U ∧ Continuous P ∧ Continuous V ∧ Continuous Q ∧
      IsLVSolOn d r a b c (Iio 0) U P V Q ∧ U 0 = 0 ∧ V 0 = 1 ∧
      AntitoneOn U (Iic 0) ∧ MonotoneOn V (Iic 0) ∧
      (∀ x < 0, 0 < U x ∧ U x ≤ lvUStar a b ∧ 0 < V x ∧ lvVStar a b ≤ V x ∧ V x ≤ 1) ∧
      Tendsto U atBot (𝓝 (lvUStar a b)) ∧ Tendsto V atBot (𝓝 (lvVStar a b)) := by
  obtain ⟨hu0, hu1, hv0, hv1, hvpos⟩ := lvStar_bounds ha₀ ha₁ hb₀
  set θ := (1 + lvVStar a b) / 2 with hθ
  have hθ1 : θ < 1 := by linarith
  have hθv : lvVStar a b < θ := by linarith
  obtain ⟨C, hC⟩ := exists_isLVHalfLineSol (r := r) (a := a) (b := b) c hd hr ha₀ ha₁ hb₀
  have h1v : 0 < 1 - lvVStar a b := by linarith
  set m := min (1 - a) ((1 - lvVStar a b) / (4 * b)) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by positivity)
  set s : ℕ → ℝ := fun n => m / ((n : ℝ) + 1) with hs
  have hs0 : ∀ n, 0 < s n := fun n => by positivity
  have hsm : ∀ n, s n ≤ m := fun n =>
    div_le_self hm0.le (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  have hslim : Tendsto s atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have h2 := h1.inv_tendsto_atTop.const_mul m
    rw [mul_zero] at h2
    exact h2.congr fun n => by simp only [hs, div_eq_mul_inv, Pi.inv_apply]
  have hsb : ∀ n, s n * b ≤ (1 - lvVStar a b) / 4 := by
    intro n
    have h1 : s n ≤ (1 - lvVStar a b) / (4 * b) := (hsm n).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 hb₀.le
    rwa [show (1 - lvVStar a b) / (4 * b) * b = (1 - lvVStar a b) / 4 by field_simp] at h2
  have hex : ∀ n, ∃ U V : ℝ → ℝ, IsLVHalfLineSol d r a b c C 0 (s n) U V := fun n =>
    hC 0 (s n) (hs0 n) ((hsm n).trans (min_le_left _ _)) (by linarith [hsb n])
  choose U V hsol using hex
  -- points `x n ≤ 0` with `V n (x n) = θ`
  have hx : ∀ n, ∃ x ≤ (0 : ℝ), V n x = θ := by
    intro n
    have hVlim := ((hsol n).tendsto_atBot hd hr ha₀ ha₁ hb₀ (hs0 n)).2
    obtain ⟨y, hy⟩ := eventually_atBot.1 (hVlim.eventually (gt_mem_nhds hθv))
    have hVy : V n (min y 0) < θ := hy _ (min_le_left _ _)
    have hV0 : θ < V n 0 := by
      rw [(hsol n).2.2.2.2.2.1]
      linarith [hsb n]
    have hcont : ContinuousOn (V n) (Icc (min y 0) 0) :=
      ((hsol n).2.2.1).continuous.continuousOn
    obtain ⟨x, hx, hVx⟩ := intermediate_value_Icc (min_le_right _ _) hcont ⟨hVy.le, hV0.le⟩
    exact ⟨x, hx.2, hVx⟩
  choose x hx0 hVx using hx
  by_cases hfar : ∀ M : ℝ, ∃ᶠ n in atTop, M ≤ 0 - x n
  · -- far layer: a wave of speed `c`, excluded
    exfalso
    obtain ⟨φ, -, hφM⟩ := extraction_forall_of_frequently
      (P := fun (n k : ℕ) => (n : ℝ) ≤ 0 - x k) fun n => hfar n
    have htend : Tendsto (fun n => (0 : ℝ) - x (φ n)) atTop atTop :=
      tendsto_atTop_mono hφM tendsto_natCast_atTop_atTop
    obtain ⟨UL, VL, hprof, hV0⟩ := exists_isLVMonotoneProfile_of_tendsto (θ := θ)
      (c := fun _ : ℕ => c) (U := fun n => U (φ n)) (V := fun n => V (φ n))
      (β := fun _ => 0) (s := fun n => s (φ n)) (x := fun n => x (φ n)) hd ha₀ ha₁ hb₀
      tendsto_const_nhds (fun n => hs0 (φ n)) (fun n => hsol (φ n)) (fun n => hVx (φ n)) htend
    obtain ⟨hw, -⟩ := hprof.isLVTravelingWave hd hr ha₀ ha₁ hb₀ hc hV0
    exact hno ⟨UL, VL, hw, fun ξ => ⟨(hprof.2.2.2.2.2.2.1 ξ).1,
      hv0.trans (hprof.2.2.2.2.2.2.2 ξ).1⟩⟩
  push Not at hfar
  obtain ⟨M, hM⟩ := hfar
  obtain ⟨φ, hφ, UL, P, VL, Q, hULc, hPc, hVLc, hQc, hlim⟩ :=
    exists_limit_of_isLVHalfLineSol (β := fun _ => (0 : ℝ)) hd ha₀ ha₁ hb₀ hs0 hsol
  obtain ⟨hconv, hODE, hUb, hVb, hUanti, hVmono⟩ :=
    hlim 0 (Eventually.of_forall fun _ => le_rfl)
  have hsφ : Tendsto (fun n => s (φ n)) atTop (𝓝 0) := hslim.comp hφ.tendsto_atTop
  have hU0 : UL 0 = 0 :=
    tendsto_nhds_unique (hconv 0 le_rfl).1 (hsφ.congr fun n => ((hsol (φ n)).2.2.2.2.1).symm)
  have hV0 : VL 0 = 1 := by
    have h1 : Tendsto (fun n => 1 - s (φ n) * b) atTop (𝓝 1) := by
      simpa using (hsφ.mul_const b).const_sub 1
    exact tendsto_nhds_unique (hconv 0 le_rfl).2.2.1
      (h1.congr fun n => ((hsol (φ n)).2.2.2.2.2.1).symm)
  set M' := max M 0 + 1 with hM'
  have hM'0 : 0 < M' := by have := le_max_right M 0; linarith
  have hVM : VL (-M') ≤ θ := by
    have hev : ∀ᶠ n in atTop, V (φ n) (-M') ≤ θ := by
      filter_upwards [hφ.tendsto_atTop.eventually hM] with n hn
      have h1 : -M' ≤ x (φ n) := by have := le_max_left M 0; linarith
      rw [← hVx (φ n)]
      exact (hsol (φ n)).2.2.2.2.2.2.2.2.2.1 (mem_Iic.2 (by linarith))
        (mem_Iic.2 (hx0 _)) h1
    exact le_of_tendsto (hconv (-M') (by linarith)).2.2.1 hev
  have hU01 : ∀ y ≤ 0, 0 ≤ UL y ∧ UL y ≤ 1 := fun y hy =>
    ⟨(hUb y hy).1, (hUb y hy).2.trans hu1⟩
  have hV01 : ∀ y ≤ 0, 0 ≤ VL y ∧ VL y ≤ 1 := fun y hy =>
    ⟨hv0.trans (hVb y hy).1, (hVb y hy).2⟩
  -- limits at `−∞`
  have hmin : ∀ᶠ y : ℝ in atBot, min y 0 = y :=
    (eventually_le_atBot 0).mono fun y hy => min_eq_left hy
  obtain ⟨ub, hub⟩ : ∃ ub, Tendsto UL atBot (𝓝 ub) := by
    have hanti : Antitone fun y => UL (min y 0) := fun y z hyz =>
      hUanti (min_le_right _ _) (min_le_right _ _) (min_le_min_right 0 hyz)
    have hbdd : BddAbove (range fun y => UL (min y 0)) :=
      ⟨1, by rintro _ ⟨y, rfl⟩; exact (hU01 _ (min_le_right _ _)).2⟩
    exact ⟨_, (tendsto_atBot_ciSup hanti hbdd).congr' (hmin.mono fun y hy => by simp [hy])⟩
  obtain ⟨vb, hvb⟩ : ∃ vb, Tendsto VL atBot (𝓝 vb) := by
    have hmono : Monotone fun y => VL (min y 0) := fun y z hyz =>
      hVmono (min_le_right _ _) (min_le_right _ _) (min_le_min_right 0 hyz)
    have hbdd : BddBelow (range fun y => VL (min y 0)) :=
      ⟨0, by rintro _ ⟨y, rfl⟩; exact (hV01 _ (min_le_right _ _)).1⟩
    exact ⟨_, (tendsto_atBot_ciInf hmono hbdd).congr' (hmin.mono fun y hy => by simp [hy])⟩
  have hev0 : ∀ᶠ y in atBot, y ≤ (0 : ℝ) := eventually_le_atBot 0
  have hUle : ∀ y ≤ 0, UL y ≤ ub := fun y hy =>
    ge_of_tendsto hub ((eventually_le_atBot y).mono fun z hz =>
      hUanti (mem_Iic.2 (hz.trans hy)) (mem_Iic.2 hy) hz)
  have hub0 : 0 ≤ ub := (hU01 0 le_rfl).1.trans (hUle 0 le_rfl)
  have hvb0 : lvVStar a b ≤ vb := ge_of_tendsto hvb (hev0.mono fun y hy => (hVb y hy).1)
  have hvbθ : vb ≤ θ := le_of_tendsto hvb ((eventually_le_atBot (-M')).mono fun y hy =>
    (hVmono (mem_Iic.2 (by linarith)) (mem_Iic.2 (by linarith)) hy).trans hVM)
  -- the limit is an equilibrium
  have hF₁ : ub * (1 - ub - a * vb) = 0 := by
    refine reaction_limit_eq_zero_Iio (D := 1) (c := c) (M := 1) (U := UL) (U' := P)
      (U'' := fun y => -(c * P y) - UL y * (1 - UL y - a * VL y))
      (G := fun y => UL y * (1 - UL y - a * VL y)) one_pos
      (fun y hy => (hODE y hy).1) (fun y hy => (hODE y hy).2.1) (fun y _ => by ring)
      (fun y hy => abs_le.2 ⟨by linarith [(hU01 y hy.le).1], (hU01 y hy.le).2⟩) ?_
    exact hub.mul (((tendsto_const_nhds (x := (1 : ℝ))).sub hub).sub (hvb.const_mul a))
  have hF₂ : r * vb * (1 - vb - b * ub) = 0 := by
    refine reaction_limit_eq_zero_Iio (D := d) (c := c) (M := 1) (U := VL) (U' := Q)
      (U'' := fun y => (-(c * Q y) - r * VL y * (1 - VL y - b * UL y)) / d)
      (G := fun y => r * VL y * (1 - VL y - b * UL y)) hd
      (fun y hy => (hODE y hy).2.2.1) (fun y hy => (hODE y hy).2.2.2)
      (fun y _ => by field_simp; ring)
      (fun y hy => abs_le.2 ⟨by linarith [(hV01 y hy.le).1], (hV01 y hy.le).2⟩) ?_
    exact (hvb.const_mul r).mul (((tendsto_const_nhds (x := (1 : ℝ))).sub hvb).sub
      (hub.const_mul b))
  -- `ub > 0`: otherwise `U ≡ 0` and `V` is concave and nondecreasing, hence constant
  have hub_pos : 0 < ub := by
    rcases hub0.lt_or_eq with h | h
    · exact h
    exfalso
    have hUz : ∀ y ≤ 0, UL y = 0 := fun y hy =>
      le_antisymm (h ▸ hUle y hy) (hU01 y hy).1
    have hQnn : ∀ y < 0, 0 ≤ Q y := fun y hy =>
      nonneg_of_hasDerivAt_of_monotoneOn_Iic hy (hODE y hy).2.2.1 hVmono
    obtain ⟨ξ, hξ, hξQ⟩ := exists_hasDerivAt_eq_slope VL Q (show -M' < 0 by linarith)
      hVLc.continuousOn (fun y hy => (hODE y hy.2).2.2.1)
    have hq : 0 < Q ξ := by
      rw [hξQ, hV0]
      exact div_pos (by linarith) (by linarith)
    have hQanti : AntitoneOn Q (Iic ξ) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic ξ) hQc.continuousOn ?_ ?_
      · rw [interior_Iic]
        exact fun y hy => (hODE y (hy.trans hξ.2)).2.2.2.differentiableAt.differentiableWithinAt
      · rw [interior_Iic]
        intro y hy
        have hy0 : y < 0 := hy.trans hξ.2
        rw [(hODE y hy0).2.2.2.deriv, hUz y hy0.le]
        have h1 := hQnn y hy0
        have h2 := hV01 y hy0.le
        have h3 : 0 ≤ r * VL y * (1 - VL y - b * 0) := by
          rw [mul_zero, sub_zero]
          exact mul_nonneg (mul_nonneg hr.le h2.1) (by linarith [h2.2])
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hd.le
    set y := ξ - 2 / Q ξ with hy
    have hyξ : y < ξ := by have : 0 < 2 / Q ξ := by positivity
                           linarith
    obtain ⟨η, hη, hηQ⟩ := exists_hasDerivAt_eq_slope VL Q hyξ hVLc.continuousOn
      (fun z hz => (hODE z (hz.2.trans hξ.2)).2.2.1)
    have hQη : Q ξ ≤ Q η := hQanti (mem_Iic.2 hη.2.le) (mem_Iic.2 le_rfl) hη.2.le
    rw [hηQ, le_div_iff₀ (by linarith)] at hQη
    have h1 : Q ξ * (ξ - y) = 2 := by rw [hy]; field_simp; ring
    have h2 := hV01 ξ hξ.2.le
    have h3 := hV01 y (by linarith [hξ.2])
    linarith
  -- identification of the limit
  obtain ⟨e1, e2⟩ := Competition.Internal.eq_lvStar_of_reaction_eq_zero (β := b) (L₁ := ub)
    (L₂ := 1 - vb) ha₀ ha₁ hr hub_pos (by linarith)
    (by rw [Competition.Internal.lvF₁]; linear_combination hF₁)
    (by rw [Competition.Internal.lvF₂]; linear_combination -hF₂)
    (fun hb => by linarith [hvpos hb])
  have e2' : vb = lvVStar a b := by linarith
  rw [e1] at hub hUle
  rw [e2'] at hvb
  -- positivity of `U`
  have hUpos : ∀ y < 0, 0 < UL y := by
    intro x₀ hx₀
    rcases (hU01 x₀ hx₀.le).1.lt_or_eq with h | h
    · exact h
    exfalso
    have hz : ∀ y ∈ Icc x₀ 0, UL y = 0 := fun y hy =>
      le_antisymm (h ▸ hUanti (mem_Iic.2 hx₀.le) (mem_Iic.2 hy.2) hy.1) (hU01 y hy.2).1
    obtain ⟨x₁, hx₁d⟩ : ∃ x₁ : ℝ, x₁ = x₀ / 2 := ⟨_, rfl⟩
    have hx₁ : x₀ < x₁ ∧ x₁ < 0 := ⟨by linarith, by linarith⟩
    have hP1 : P x₁ = 0 := eq_zero_of_hasDerivAt_of_eqOn (Ioo_mem_nhds hx₁.1 hx₁.2)
      (hODE x₁ hx₁.2).1 fun y hy => hz y ⟨hy.1.le, hy.2.le⟩
    have hlin := eq_zero_of_linear_ode_Iic (p := c) (Kq := 1 + a)
      (y := fun y => UL (y + x₁)) (z := fun y => P (y + x₁))
      (q := fun y => 1 - UL (y + x₁) - a * VL (y + x₁))
      (fun y hy => (hODE (y + x₁) (show y + x₁ < 0 by linarith)).1.comp_add_const y x₁)
      (fun y hy => ((hODE (y + x₁) (show y + x₁ < 0 by linarith)).2.1.comp_add_const y
        x₁).congr_deriv (by ring))
      (by fun_prop) (by fun_prop)
      (fun y hy => by
        have h1 := hU01 (y + x₁) (by linarith)
        have h2 := hV01 (y + x₁) (by linarith)
        rw [abs_le]
        constructor <;> nlinarith)
      (by simpa using hz x₁ ⟨hx₁.1.le, hx₁.2.le⟩) (by simpa using hP1)
    have hlim0 : Tendsto UL atBot (𝓝 0) := tendsto_const_nhds.congr'
      ((eventually_le_atBot x₁).mono fun y hy => by
        have := (hlin (y - x₁) (by linarith)).1
        simp only [sub_add_cancel] at this
        exact this.symm)
    linarith [tendsto_nhds_unique hub hlim0]
  -- positivity of `V`
  have hVpos : ∀ y < 0, 0 < VL y := by
    intro x₀ hx₀
    rcases (hV01 x₀ hx₀.le).1.lt_or_eq with h | h
    · exact h
    exfalso
    have hz : ∀ y ≤ x₀, VL y = 0 := fun y hy =>
      le_antisymm (h ▸ hVmono (mem_Iic.2 (hy.trans hx₀.le)) (mem_Iic.2 hx₀.le) hy)
        (hV01 y (hy.trans hx₀.le)).1
    have hQ1 : Q (x₀ - 1) = 0 := eq_zero_of_hasDerivAt_of_eqOn (Iio_mem_nhds (by linarith))
      (hODE (x₀ - 1) (show x₀ - 1 < 0 by linarith)).2.2.1 fun y hy => hz y hy.le
    have hlin := eq_zero_of_linear_ode_Icc (p := c / d) (Kq := r * (1 + b) / d)
      (x₀ := x₀ - 1) (x₁ := 0) (y := VL) (z := Q)
      (q := fun y => r * (1 - VL y - b * UL y) / d)
      (fun y hy => (hODE y hy.2).2.2.1)
      (fun y hy => (hODE y hy.2).2.2.2.congr_deriv (by field_simp))
      hVLc.continuousOn hQc.continuousOn
      (fun y hy => by
        have h1 := hU01 y hy.2.le
        have h2 := hV01 y hy.2.le
        rw [abs_div, abs_of_pos hd, div_le_div_iff_of_pos_right hd, abs_mul, abs_of_pos hr]
        refine mul_le_mul_of_nonneg_left ?_ hr.le
        rw [abs_le]
        constructor <;> nlinarith)
      (hz _ (by linarith)) hQ1
    have := (hlin 0 ⟨by linarith, le_rfl⟩).1
    linarith
  exact ⟨UL, P, VL, Q, hULc, hPc, hVLc, hQc, hODE, hU0, hV0, hUanti, hVmono,
    fun y hy => ⟨hUpos y hy, (hUb y hy.le).2, hVpos y hy, (hVb y hy.le).1, (hVb y hy.le).2⟩,
    hub, hvb⟩

end GirardinLam.Internal

end
