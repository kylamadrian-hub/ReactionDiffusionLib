/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.BerestyckiFangForcedWaves.ForcedProfileDefs

/-!
# Forced-wave profiles: ODE uniqueness and the family `θ ↦ U_θ`

Comparison and continuous dependence for the scalar ODE `U'' + 2U' + U(g − U) = 0`, valid for
bounded measurable `g`: the initial-value problem is unique, solutions belong to `W^{2,∞}_loc`,
and bounded families are compact in `C¹_loc`.

* `IsForcedSol g U U'`: the first three fields of `IsForcedProfile` (a `C¹` solution of
  `U'' + 2U' + U(g − U) = 0` in integral form).
* `IsForcedSol.P_eq`: `U' + 2U` is a primitive of `−U(g − U)`.
* `IsForcedSol.deriv_bound`: `0 ≤ U ≤ C` gives `|U'| ≤ 3C + C(1 + C)`.
* `IsForcedSol.unique` (Grönwall), `IsForcedSol.eq_of_le` (ordered solutions touching at a point
  coincide).
* `IsForcedSol.of_tendsto`: a pointwise limit of solutions bounded in `[0, C]` is a solution, with
  pointwise convergence of the derivatives (environments `gₙ → g` a.e. allowed).
* The family `θ ↦ U_θ`: monotone, continuous in `θ` at every point, `U_θ → 0` as `θ → 0`,
  `U_θ → Umax` as `θ → Umax(0)`.
-/

public section
namespace ReactionDiffusionLib.ForcedWave

open Set Filter Topology MeasureTheory

/-- A `C¹` solution of `U'' + 2U' + U(g − U) = 0` in integral form: the first three fields of
`IsForcedProfile`. -/
structure IsForcedSol (g U U' : ℝ → ℝ) : Prop where
  hasDerivAt : ∀ y, HasDerivAt U (U' y) y
  continuous_deriv : Continuous U'
  deriv_eq_integral : ∀ y₁ y₂,
    U' y₂ - U' y₁ = ∫ y in y₁..y₂, (-(2 * U' y) - U y * (g y - U y))

variable {a : ℝ} {g U U' : ℝ → ℝ}

theorem IsForcedProfile.isForcedSol (h : IsForcedProfile a g U U') : IsForcedSol g U U' :=
  ⟨h.hasDerivAt, h.continuous_deriv, h.deriv_eq_integral⟩

theorem isForcedSol_zero (g : ℝ → ℝ) : IsForcedSol g (fun _ => 0) (fun _ => 0) :=
  ⟨fun _ => hasDerivAt_const _ _, continuous_const, fun _ _ => by simp⟩

/-! ## Environments -/

theorem IsEnvironment.le_one (hg : IsEnvironment a g) (y : ℝ) : g y ≤ 1 :=
  hg.mono.ge_of_tendsto hg.tendsto_atTop y

theorem IsEnvironment.ge (hg : IsEnvironment a g) (y : ℝ) : 1 - a ≤ g y :=
  hg.mono.le_of_tendsto hg.tendsto_atBot y

theorem IsEnvironment.nonneg (hg : IsEnvironment a g) (y : ℝ) : 0 ≤ g y := by
  linarith [IsEnvironment.ge hg y, hg.lt_one]

private theorem fw_env_intervalIntegrable (hg : IsEnvironment a g) (y₁ y₂ : ℝ) :
    IntervalIntegrable g volume y₁ y₂ := hg.mono.intervalIntegrable

/-! ## Basic calculus for solutions -/

theorem IsForcedSol.continuous (h : IsForcedSol g U U') : Continuous U :=
  continuous_iff_continuousAt.2 fun y => (h.hasDerivAt y).continuousAt

theorem IsForcedSol.integral_deriv (h : IsForcedSol g U U') (y₁ y₂ : ℝ) :
    ∫ y in y₁..y₂, U' y = U y₂ - U y₁ :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h.hasDerivAt y)
    (h.continuous_deriv.intervalIntegrable _ _)

theorem intervalIntegrable_reaction (hg : IsEnvironment a g) (hU : Continuous U)
    (y₁ y₂ : ℝ) : IntervalIntegrable (fun y => U y * (g y - U y)) volume y₁ y₂ := by
  have h1 : IntervalIntegrable (fun y => g y - U y) volume y₁ y₂ :=
    (fw_env_intervalIntegrable hg y₁ y₂).sub (hU.intervalIntegrable _ _)
  exact h1.continuousOn_mul hU.continuousOn

private theorem fw_reaction_aesm (hg : IsEnvironment a g) (hU : Continuous U) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun y => U y * (g y - U y)) μ :=
  (hU.measurable.mul (hg.mono.measurable.sub hU.measurable)).aestronglyMeasurable

/-- `U' + 2U` is a primitive of `−U(g − U)`. -/
theorem IsForcedSol.P_eq (hg : IsEnvironment a g) (h : IsForcedSol g U U') (y₁ y₂ : ℝ) :
    U' y₂ - U' y₁ = -2 * (U y₂ - U y₁) - ∫ y in y₁..y₂, U y * (g y - U y) := by
  have hi1 : IntervalIntegrable (fun y => -(2 * U' y)) volume y₁ y₂ :=
    ((h.continuous_deriv.intervalIntegrable y₁ y₂).const_mul 2).neg
  rw [h.deriv_eq_integral y₁ y₂, intervalIntegral.integral_sub hi1
    (intervalIntegrable_reaction hg h.continuous y₁ y₂),
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, h.integral_deriv]
  ring

private theorem fw_reaction_bound (hg : IsEnvironment a g) {C u : ℝ} (y : ℝ) (h0 : 0 ≤ u)
    (hC : u ≤ C) : |u * (g y - u)| ≤ C * (1 + C) := by
  have h1 := IsEnvironment.le_one hg y
  have h2 := IsEnvironment.nonneg hg y
  rw [abs_mul, abs_of_nonneg h0]
  have : |g y - u| ≤ 1 + C := by rw [abs_le]; constructor <;> linarith
  exact mul_le_mul hC this (abs_nonneg _) (by linarith)

/-- A priori bound on the derivative of a solution with `0 ≤ U ≤ C`. -/
theorem IsForcedSol.deriv_bound (hg : IsEnvironment a g) (h : IsForcedSol g U U') {C : ℝ}
    (h0 : ∀ y, 0 ≤ U y) (hC : ∀ y, U y ≤ C) (y : ℝ) : |U' y| ≤ 3 * C + C * (1 + C) := by
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope U U' (by linarith : y - 1 < y)
    h.continuous.continuousOn (fun x _ => h.hasDerivAt x)
  rw [show y - (y - 1) = 1 by ring, div_one] at hξeq
  have hP := h.P_eq hg ξ y
  have hC0 : 0 ≤ C := (h0 y).trans (hC y)
  have hI : |∫ z in ξ..y, U z * (g z - U z)| ≤ C * (1 + C) * |y - ξ| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := ξ) (b := y)
      (C := C * (1 + C)) (f := fun z => U z * (g z - U z))
      (fun z _ => by rw [Real.norm_eq_abs]; exact fw_reaction_bound hg z (h0 z) (hC z))
    simpa [Real.norm_eq_abs] using this
  have hξ1 : |y - ξ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
  have hI' : |∫ z in ξ..y, U z * (g z - U z)| ≤ C * (1 + C) :=
    hI.trans (mul_le_of_le_one_right (by positivity) hξ1)
  rw [abs_le] at hI' ⊢
  have := h0 y; have := hC y; have := h0 ξ; have := hC ξ; have := h0 (y - 1)
  have := hC (y - 1)
  constructor <;> nlinarith

theorem IsForcedSol.lipschitz (h : IsForcedSol g U U') {K : ℝ} (hK : ∀ y, |U' y| ≤ K) (y z : ℝ) :
    |U y - U z| ≤ K * |y - z| := by
  rw [← h.integral_deriv z y]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := z) (b := y) (f := U')
    (C := K) (fun x _ => by rw [Real.norm_eq_abs]; exact hK x)
  simpa [Real.norm_eq_abs] using this

/-! ## Grönwall and uniqueness -/

private theorem fw_gronwall_right {F : ℝ → ℝ} (hF : Continuous F) {L y₀ : ℝ}
    (h : ∀ y, y₀ ≤ y → |F y| ≤ L * |∫ z in y₀..y, F z|) : ∀ y, y₀ ≤ y → F y = 0 := by
  intro y hy
  have hΦ : ∀ x ∈ Icc y₀ y, ‖∫ z in y₀..x, F z‖ ≤ gronwallBound 0 L 0 (x - y₀) := by
    apply norm_le_gronwallBound_of_norm_deriv_right_le (f' := F)
    · exact (intervalIntegral.continuous_primitive
        (fun a b => hF.intervalIntegrable a b) y₀).continuousOn
    · intro x _
      exact (hF.integral_hasStrictDerivAt y₀ x).hasDerivAt.hasDerivWithinAt
    · simp
    · intro x hx
      simpa [Real.norm_eq_abs] using h x hx.1
  have h0 := hΦ y ⟨hy, le_rfl⟩
  rw [gronwallBound_ε0_δ0, Real.norm_eq_abs] at h0
  have h1 : |∫ z in y₀..y, F z| = 0 := le_antisymm h0 (abs_nonneg _)
  have := h y hy
  rw [h1, mul_zero] at this
  exact abs_nonpos_iff.1 this

private theorem fw_gronwall {F : ℝ → ℝ} (hF : Continuous F) {L y₀ : ℝ}
    (h : ∀ y, |F y| ≤ L * |∫ z in y₀..y, F z|) : ∀ y, F y = 0 := by
  intro y
  rcases le_total y₀ y with hy | hy
  · exact fw_gronwall_right hF (fun y _ => h y) y hy
  · have key := fw_gronwall_right (F := fun t => F (2 * y₀ - t))
      (hF.comp (continuous_const.sub continuous_id)) (L := L) (y₀ := y₀) (fun t _ => by
        have e : ∫ z in y₀..t, F (2 * y₀ - z) = -∫ z in y₀..(2 * y₀ - t), F z := by
          rw [intervalIntegral.integral_comp_sub_left, show 2 * y₀ - y₀ = y₀ by ring,
            intervalIntegral.integral_symm]
        rw [e, abs_neg]
        exact h _) (2 * y₀ - y) (by linarith)
    simpa using key

private theorem fw_abs_integral_le {f h : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (hh : IntervalIntegrable h volume a b) (hfh : ∀ x, |f x| ≤ h x) :
    |∫ x in a..b, f x| ≤ |∫ x in a..b, h x| := by
  have key : ∀ a b : ℝ, a ≤ b → IntervalIntegrable f volume a b →
      IntervalIntegrable h volume a b → |∫ x in a..b, f x| ≤ |∫ x in a..b, h x| := by
    intro a b hab hf hh
    calc |∫ x in a..b, f x| ≤ ∫ x in a..b, |f x| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ x in a..b, h x := intervalIntegral.integral_mono_on hab hf.abs hh (fun x _ => hfh x)
      _ ≤ |∫ x in a..b, h x| := le_abs_self _
  rcases le_total a b with hab | hab
  · exact key a b hab hf hh
  · have e1 : |∫ x in a..b, f x| = |∫ x in b..a, f x| := by
      rw [intervalIntegral.integral_symm, abs_neg]
    have e2 : |∫ x in a..b, h x| = |∫ x in b..a, h x| := by
      rw [intervalIntegral.integral_symm, abs_neg]
    rw [e1, e2]
    exact key b a hab hf.symm hh.symm

/-- **Uniqueness for the initial-value problem** (Grönwall), for bounded solutions. -/
theorem IsForcedSol.unique (hg : IsEnvironment a g) {U₁ U₁' U₂ U₂' : ℝ → ℝ}
    (h₁ : IsForcedSol g U₁ U₁') (h₂ : IsForcedSol g U₂ U₂') {C : ℝ}
    (hb₁ : ∀ y, |U₁ y| ≤ C) (hb₂ : ∀ y, |U₂ y| ≤ C) {y₀ : ℝ}
    (e0 : U₁ y₀ = U₂ y₀) (e0' : U₁' y₀ = U₂' y₀) : ∀ y, U₁ y = U₂ y ∧ U₁' y = U₂' y := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hb₁ 0)
  set F : ℝ → ℝ := fun y => |U₁ y - U₂ y| + |U₁' y - U₂' y| with hFdef
  have hFc : Continuous F :=
    ((h₁.continuous.sub h₂.continuous).abs).add
      ((h₁.continuous_deriv.sub h₂.continuous_deriv).abs)
  have hδ : ∀ y, U₁ y - U₂ y = ∫ z in y₀..y, (U₁' z - U₂' z) := by
    intro y
    rw [intervalIntegral.integral_sub (h₁.continuous_deriv.intervalIntegrable _ _)
      (h₂.continuous_deriv.intervalIntegrable _ _), h₁.integral_deriv, h₂.integral_deriv, e0]
    ring
  have hδ' : ∀ y, U₁' y - U₂' y = -2 * (U₁ y - U₂ y) -
      ∫ z in y₀..y, (U₁ z - U₂ z) * (g z - U₁ z - U₂ z) := by
    intro y
    have p1 := h₁.P_eq hg y₀ y
    have p2 := h₂.P_eq hg y₀ y
    have hi : ∫ z in y₀..y, (U₁ z - U₂ z) * (g z - U₁ z - U₂ z) =
        (∫ z in y₀..y, U₁ z * (g z - U₁ z)) - ∫ z in y₀..y, U₂ z * (g z - U₂ z) := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_reaction hg h₁.continuous _ _)
        (intervalIntegrable_reaction hg h₂.continuous _ _)]
      congr 1; ext z; ring
    rw [hi]; linarith
  have hL : ∀ y, |F y| ≤ (4 + 2 * C) * |∫ z in y₀..y, F z| := by
    intro y
    have hFint : IntervalIntegrable F volume y₀ y := hFc.intervalIntegrable _ _
    have a1 : |U₁ y - U₂ y| ≤ |∫ z in y₀..y, F z| := by
      rw [hδ y]
      refine fw_abs_integral_le
        ((h₁.continuous_deriv.sub h₂.continuous_deriv).intervalIntegrable _ _) hFint
        (fun z => ?_)
      simp only [hFdef]; linarith [abs_nonneg (U₁ z - U₂ z)]
    have a2 : |∫ z in y₀..y, (U₁ z - U₂ z) * (g z - U₁ z - U₂ z)| ≤
        (1 + 2 * C) * |∫ z in y₀..y, F z| := by
      have hint : IntervalIntegrable (fun z => (U₁ z - U₂ z) * (g z - U₁ z - U₂ z))
          volume y₀ y := by
        have : IntervalIntegrable (fun z => g z - U₁ z - U₂ z) volume y₀ y :=
          ((fw_env_intervalIntegrable hg y₀ y).sub (h₁.continuous.intervalIntegrable _ _)).sub
            (h₂.continuous.intervalIntegrable _ _)
        exact this.continuousOn_mul (h₁.continuous.sub h₂.continuous).continuousOn
      have := fw_abs_integral_le (f := fun z => (U₁ z - U₂ z) * (g z - U₁ z - U₂ z))
        (h := fun z => (1 + 2 * C) * F z) hint (hFint.const_mul _) (fun z => ?_)
      · rwa [intervalIntegral.integral_const_mul, abs_mul,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * C)] at this
      · have hgz1 := IsEnvironment.le_one hg z
        have hgz0 := IsEnvironment.nonneg hg z
        have b1 := hb₁ z
        have b2 := hb₂ z
        rw [abs_le] at b1 b2
        have hgb : |g z - U₁ z - U₂ z| ≤ 1 + 2 * C := by
          rw [abs_le]; constructor <;> linarith
        simp only [hFdef]
        rw [abs_mul, mul_comm (1 + 2 * C)]
        calc |U₁ z - U₂ z| * |g z - U₁ z - U₂ z| ≤ |U₁ z - U₂ z| * (1 + 2 * C) :=
              mul_le_mul_of_nonneg_left hgb (abs_nonneg _)
          _ ≤ (|U₁ z - U₂ z| + |U₁' z - U₂' z|) * (1 + 2 * C) :=
              mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (U₁' z - U₂' z)])
                (by linarith)
    have hFn : |F y| = F y := abs_of_nonneg (by simp only [hFdef]; positivity)
    rw [hFn]
    simp only [hFdef]
    rw [hδ' y]
    have a3 : |-2 * (U₁ y - U₂ y) - ∫ z in y₀..y, (U₁ z - U₂ z) * (g z - U₁ z - U₂ z)| ≤
        2 * |U₁ y - U₂ y| + |∫ z in y₀..y, (U₁ z - U₂ z) * (g z - U₁ z - U₂ z)| := by
      calc _ ≤ |-2 * (U₁ y - U₂ y)| + |∫ z in y₀..y, (U₁ z - U₂ z) * (g z - U₁ z - U₂ z)| :=
            abs_sub _ _
        _ = _ := by rw [abs_mul]; norm_num
    have := abs_nonneg (∫ z in y₀..y, F z)
    nlinarith
  have hF0 := fw_gronwall hFc hL
  intro y
  have h := hF0 y
  simp only [hFdef] at h
  have h1 := abs_nonneg (U₁ y - U₂ y)
  have h2 := abs_nonneg (U₁' y - U₂' y)
  constructor
  · have : |U₁ y - U₂ y| = 0 := by linarith
    linarith [abs_eq_zero.1 this]
  · have : |U₁' y - U₂' y| = 0 := by linarith
    linarith [abs_eq_zero.1 this]

/-- **Two ordered solutions that touch at a point coincide.** -/
theorem IsForcedSol.eq_of_le (hg : IsEnvironment a g) {U₁ U₁' U₂ U₂' : ℝ → ℝ}
    (h₁ : IsForcedSol g U₁ U₁') (h₂ : IsForcedSol g U₂ U₂') {C : ℝ}
    (hb₁ : ∀ y, |U₁ y| ≤ C) (hb₂ : ∀ y, |U₂ y| ≤ C) (hle : ∀ y, U₁ y ≤ U₂ y) {y₀ : ℝ}
    (e0 : U₁ y₀ = U₂ y₀) : ∀ y, U₁ y = U₂ y ∧ U₁' y = U₂' y := by
  have hmin : IsLocalMin (fun y => U₂ y - U₁ y) y₀ :=
    Filter.Eventually.of_forall (fun y => by simp only; linarith [hle y])
  have hd := hmin.hasDerivAt_eq_zero ((h₂.hasDerivAt y₀).sub (h₁.hasDerivAt y₀))
  exact IsForcedSol.unique hg h₁ h₂ hb₁ hb₂ e0 (by linarith)

/-! ## Limits of bounded families of solutions -/

/-- Dominated convergence on `[a, b]` for a sequence, with a pointwise bound. -/
private theorem fw_tendsto_integral {F : ℕ → ℝ → ℝ} {f bound : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) volume) (hb : ∀ n x, |F n x| ≤ bound x)
    (hbi : IntervalIntegrable bound volume a b)
    (hl : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x in a..b, F n x) atTop (𝓝 (∫ x in a..b, f x)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
  · exact Eventually.of_forall fun n => (hF n).restrict
  · exact Eventually.of_forall fun n => Eventually.of_forall fun x _ => by
      rw [Real.norm_eq_abs]; exact hb n x
  · exact hbi
  · filter_upwards [hl] with x hx _ using hx

/-- **A pointwise limit of solutions bounded in `[0, C]` is a solution**, and the derivatives
converge pointwise. The environments may vary (`gₙ → g` a.e.). -/
theorem IsForcedSol.of_tendsto {gs : ℕ → ℝ → ℝ} {Us Us' : ℕ → ℝ → ℝ}
    (hgs : ∀ n, IsEnvironment a (gs n)) (hg : IsEnvironment a g)
    (hgl : ∀ᵐ y, Tendsto (fun n => gs n y) atTop (𝓝 (g y)))
    (hs : ∀ n, IsForcedSol (gs n) (Us n) (Us' n)) {C : ℝ}
    (h0 : ∀ n y, 0 ≤ Us n y) (hC : ∀ n y, Us n y ≤ C)
    (hlim : ∀ y, Tendsto (fun n => Us n y) atTop (𝓝 (U y))) :
    ∃ U' : ℝ → ℝ, IsForcedSol g U U' ∧ ∀ y, Tendsto (fun n => Us' n y) atTop (𝓝 (U' y)) := by
  set K := 3 * C + C * (1 + C) with hK
  have hC0 : 0 ≤ C := (h0 0 0).trans (hC 0 0)
  have hK0 : 0 ≤ K := by positivity
  have hd : ∀ n y, |Us' n y| ≤ K := fun n y => (hs n).deriv_bound (hgs n) (h0 n) (hC n) y
  have hUlip : ∀ y z, |U y - U z| ≤ K * |y - z| := fun y z =>
    le_of_tendsto' (((hlim y).sub (hlim z)).abs) (fun n => (hs n).lipschitz (hd n) y z)
  have hUc : Continuous U := by
    have : LipschitzWith (Real.toNNReal K) U := LipschitzWith.of_dist_le_mul fun y z => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK0]; exact hUlip y z
    exact this.continuous
  have hUsc : ∀ n, Continuous (Us n) := fun n => (hs n).continuous
  have hUsc' : ∀ n, Continuous (Us' n) := fun n => (hs n).continuous_deriv
  -- the reaction terms
  set f : ℕ → ℝ → ℝ := fun n y => Us n y * (gs n y - Us n y) with hf
  set fl : ℝ → ℝ := fun y => U y * (g y - U y) with hfl
  have hfb : ∀ n y, |f n y| ≤ C * (1 + C) := fun n y =>
    fw_reaction_bound (hgs n) y (h0 n y) (hC n y)
  have hfint : ∀ n y₁ y₂, IntervalIntegrable (f n) volume y₁ y₂ := fun n =>
    intervalIntegrable_reaction (hgs n) (hUsc n)
  have hflint : ∀ y₁ y₂, IntervalIntegrable fl volume y₁ y₂ :=
    intervalIntegrable_reaction hg hUc
  have hflim : ∀ᵐ y, Tendsto (fun n => f n y) atTop (𝓝 (fl y)) := by
    filter_upwards [hgl] with y hy
    exact (hlim y).mul (hy.sub (hlim y))
  set I : ℕ → ℝ → ℝ := fun n z => ∫ y in (0 : ℝ)..z, f n y with hI
  set Il : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..z, fl y with hIl
  have hIlim : ∀ z, Tendsto (fun n => I n z) atTop (𝓝 (Il z)) := fun z =>
    fw_tendsto_integral (fun n => fw_reaction_aesm (hgs n) (hUsc n) volume)
      (fun n y => hfb n y) intervalIntegrable_const hflim
  have hIc : ∀ n, Continuous (I n) := fun n => intervalIntegral.continuous_primitive (hfint n) 0
  have hIlc : Continuous Il := intervalIntegral.continuous_primitive hflint 0
  have hIb : ∀ n z, |I n z| ≤ C * (1 + C) * |z| := fun n z => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := z) (f := f n)
      (C := C * (1 + C)) (fun y _ => by rw [Real.norm_eq_abs]; exact hfb n y)
    simpa [Real.norm_eq_abs] using this
  -- the formula for `Us' n`
  have hform : ∀ n z, Us' n z = Us' n 0 - 2 * (Us n z - Us n 0) - I n z := fun n z => by
    have := (hs n).P_eq (hgs n) 0 z
    simp only [hI, hf]; linarith
  have hform0 : ∀ n, Us' n 0 = (Us n 1 - Us n 0) + 2 * (∫ z in (0 : ℝ)..1, (Us n z - Us n 0))
      + ∫ z in (0 : ℝ)..1, I n z := fun n => by
    have h1 := (hs n).integral_deriv 0 1
    have h2 : ∫ z in (0 : ℝ)..1, Us' n z =
        ∫ z in (0 : ℝ)..1, ((Us' n 0 - 2 * (Us n z - Us n 0)) - I n z) := by
      congr 1; ext z; exact hform n z
    have i1 : IntervalIntegrable (fun z => Us' n 0 - 2 * (Us n z - Us n 0)) volume 0 1 :=
      (continuous_const.sub (continuous_const.mul
        ((hUsc n).sub continuous_const))).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun z => 2 * (Us n z - Us n 0)) volume 0 1 :=
      (continuous_const.mul ((hUsc n).sub continuous_const)).intervalIntegrable _ _
    rw [h2, intervalIntegral.integral_sub i1 ((hIc n).intervalIntegrable _ _),
      intervalIntegral.integral_sub intervalIntegrable_const i2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at h1
    simp only [sub_zero, one_smul] at h1
    linarith
  set c := (U 1 - U 0) + 2 * (∫ z in (0 : ℝ)..1, (U z - U 0)) + ∫ z in (0 : ℝ)..1, Il z with hc
  have hclim : Tendsto (fun n => Us' n 0) atTop (𝓝 c) := by
    have t1 : Tendsto (fun n => ∫ z in (0 : ℝ)..1, (Us n z - Us n 0)) atTop
        (𝓝 (∫ z in (0 : ℝ)..1, (U z - U 0))) :=
      fw_tendsto_integral (bound := fun _ => C)
        (fun n => ((hUsc n).sub continuous_const).aestronglyMeasurable)
        (fun n z => by
          rw [abs_le]; constructor <;> linarith [h0 n z, hC n z, h0 n 0, hC n 0])
        intervalIntegrable_const (Eventually.of_forall fun z => (hlim z).sub (hlim 0))
    have t2 : Tendsto (fun n => ∫ z in (0 : ℝ)..1, I n z) atTop
        (𝓝 (∫ z in (0 : ℝ)..1, Il z)) :=
      fw_tendsto_integral (bound := fun z => C * (1 + C) * |z|)
        (fun n => (hIc n).aestronglyMeasurable) hIb
        ((continuous_const.mul continuous_abs).intervalIntegrable _ _)
        (Eventually.of_forall hIlim)
    have := (((hlim 1).sub (hlim 0)).add (t1.const_mul 2)).add t2
    exact this.congr (fun n => (hform0 n).symm)
  set U' : ℝ → ℝ := fun z => c - 2 * (U z - U 0) - Il z with hU'
  have hU'lim : ∀ z, Tendsto (fun n => Us' n z) atTop (𝓝 (U' z)) := fun z => by
    have := (hclim.sub (((hlim z).sub (hlim 0)).const_mul 2)).sub (hIlim z)
    exact this.congr (fun n => (hform n z).symm)
  have hU'c : Continuous U' :=
    (continuous_const.sub (continuous_const.mul (hUc.sub continuous_const))).sub hIlc
  have hUint : ∀ y, U y - U 0 = ∫ z in (0 : ℝ)..y, U' z := fun y => by
    have t : Tendsto (fun n => ∫ z in (0 : ℝ)..y, Us' n z) atTop
        (𝓝 (∫ z in (0 : ℝ)..y, U' z)) :=
      fw_tendsto_integral (bound := fun _ => K) (fun n => (hUsc' n).aestronglyMeasurable)
        hd intervalIntegrable_const (Eventually.of_forall hU'lim)
    have t' : Tendsto (fun n => ∫ z in (0 : ℝ)..y, Us' n z) atTop (𝓝 (U y - U 0)) :=
      ((hlim y).sub (hlim 0)).congr (fun n => ((hs n).integral_deriv 0 y).symm)
    exact tendsto_nhds_unique t' t
  have hderiv : ∀ y, HasDerivAt U (U' y) y := fun y => by
    have h1 := (hU'c.integral_hasStrictDerivAt 0 y).hasDerivAt
    have e : (fun u => ∫ x in (0 : ℝ)..u, U' x) = fun u => U u - U 0 :=
      funext fun u => (hUint u).symm
    rw [e] at h1
    have h2 := h1.add_const (U 0)
    simpa using h2
  refine ⟨U', ⟨hderiv, hU'c, fun y₁ y₂ => ?_⟩, hU'lim⟩
  have hi1 : IntervalIntegrable (fun y => -(2 * U' y)) volume y₁ y₂ :=
    ((hU'c.intervalIntegrable y₁ y₂).const_mul 2).neg
  rw [intervalIntegral.integral_sub hi1 (hflint y₁ y₂), intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
      (hU'c.intervalIntegrable _ _)]
  have e2 : ∫ y in y₁..y₂, fl y = Il y₂ - Il y₁ :=
    (intervalIntegral.integral_interval_sub_left (hflint 0 y₂) (hflint 0 y₁)).symm
  rw [e2]
  simp only [hU']
  ring

/-- Monotone (in `n`) bounded sequences of solutions converge pointwise to a solution. -/
private theorem fw_mono_limit (hg : IsEnvironment a g) {Us Us' : ℕ → ℝ → ℝ}
    (hs : ∀ n, IsForcedSol g (Us n) (Us' n)) {C : ℝ}
    (h0 : ∀ n y, 0 ≤ Us n y) (hC : ∀ n y, Us n y ≤ C)
    (hmono : ∀ y, Monotone (fun n => Us n y)) :
    ∃ L L' : ℝ → ℝ, IsForcedSol g L L' ∧ ∀ y, Tendsto (fun n => Us n y) atTop (𝓝 (L y)) := by
  have hlim : ∀ y, Tendsto (fun n => Us n y) atTop (𝓝 (⨆ n, Us n y)) := fun y =>
    tendsto_atTop_ciSup (hmono y) ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n y⟩
  obtain ⟨L', hL', -⟩ := IsForcedSol.of_tendsto (gs := fun _ => g) (fun _ => hg) hg
    (Eventually.of_forall fun _ => tendsto_const_nhds) hs h0 hC hlim
  exact ⟨_, L', hL', hlim⟩

private theorem fw_anti_limit (hg : IsEnvironment a g) {Us Us' : ℕ → ℝ → ℝ}
    (hs : ∀ n, IsForcedSol g (Us n) (Us' n)) {C : ℝ}
    (h0 : ∀ n y, 0 ≤ Us n y) (hC : ∀ n y, Us n y ≤ C)
    (hanti : ∀ y, Antitone (fun n => Us n y)) :
    ∃ L L' : ℝ → ℝ, IsForcedSol g L L' ∧ ∀ y, Tendsto (fun n => Us n y) atTop (𝓝 (L y)) := by
  have hlim : ∀ y, Tendsto (fun n => Us n y) atTop (𝓝 (⨅ n, Us n y)) := fun y =>
    tendsto_atTop_ciInf (hanti y) ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 n y⟩
  obtain ⟨L', hL', -⟩ := IsForcedSol.of_tendsto (gs := fun _ => g) (fun _ => hg) hg
    (Eventually.of_forall fun _ => tendsto_const_nhds) hs h0 hC hlim
  exact ⟨_, L', hL', hlim⟩

private theorem fw_tendsto_div_nat_add_two (c : ℝ) :
    Tendsto (fun n : ℕ => c / ((n : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

private theorem fw_div_nat_add_two_lt {c : ℝ} (hc : 0 < c) (n : ℕ) : c / ((n : ℝ) + 2) < c := by
  rw [div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem fw_div_nat_add_two_anti {c : ℝ} (hc : 0 ≤ c) : Antitone
    (fun n : ℕ => c / ((n : ℝ) + 2)) :=
  fun n m hnm => div_le_div_of_nonneg_left hc (by positivity)
    (by have : (n : ℝ) ≤ m := Nat.cast_le.2 hnm; linarith)

/-! ## The family `θ ↦ U_θ` -/

section Family

variable {Umax Umax' : ℝ → ℝ} {Uf Uf' : ℝ → ℝ → ℝ} {C : ℝ}

/-- **At most one profile with a given `U(0)`** inside a totally ordered family. -/
theorem forcedProfile_eq_of_apply_zero_eq (hg : IsEnvironment a g) (hCmax : ∀ y, Umax y ≤ C)
    (habove : ∀ U U', IsForcedProfile a g U U' → ∀ y, U y ≤ Umax y)
    (horder : ∀ U₁ U₁' U₂ U₂' : ℝ → ℝ, IsForcedProfile a g U₁ U₁' →
      IsForcedProfile a g U₂ U₂' → (∀ y, U₁ y ≤ U₂ y) ∨ (∀ y, U₂ y ≤ U₁ y))
    {U₁ U₁' U₂ U₂' : ℝ → ℝ} (h₁ : IsForcedProfile a g U₁ U₁')
    (h₂ : IsForcedProfile a g U₂ U₂') (e : U₁ 0 = U₂ 0) : ∀ y, U₁ y = U₂ y := by
  have hb : ∀ {V V' : ℝ → ℝ}, IsForcedProfile a g V V' → ∀ y, |V y| ≤ C := fun hV y => by
    rw [abs_of_pos (hV.pos y)]; exact (habove _ _ hV y).trans (hCmax y)
  rcases horder _ _ _ _ h₁ h₂ with h | h
  · exact fun y =>
      (IsForcedSol.eq_of_le hg (IsForcedProfile.isForcedSol h₁) (IsForcedProfile.isForcedSol h₂)
      (hb h₁) (hb h₂) h e y).1
  · exact fun y =>
      ((IsForcedSol.eq_of_le hg (IsForcedProfile.isForcedSol h₂) (IsForcedProfile.isForcedSol h₁)
      (hb h₂) (hb h₁) h e.symm y).1).symm

/-- A profile with `U(0) < Umax(0)` lies strictly below `Umax`. -/
theorem forcedProfile_lt_max (hg : IsEnvironment a g) (hmax : IsForcedProfile a g Umax Umax')
    (hCmax : ∀ y, Umax y ≤ C)
    (habove : ∀ U U', IsForcedProfile a g U U' → ∀ y, U y ≤ Umax y)
    (h : IsForcedProfile a g U U') (h0 : U 0 < Umax 0) : ∀ y, U y < Umax y := by
  intro y
  refine lt_of_le_of_ne (habove _ _ h y) fun e => ?_
  have hb : ∀ {V V' : ℝ → ℝ}, IsForcedProfile a g V V' → ∀ y, |V y| ≤ C := fun hV y => by
    rw [abs_of_pos (hV.pos y)]; exact (habove _ _ hV y).trans (hCmax y)
  have := (IsForcedSol.eq_of_le hg (IsForcedProfile.isForcedSol h)
      (IsForcedProfile.isForcedSol hmax) (hb h)
    (hb hmax) (habove _ _ h) e 0).1
  linarith

variable (hg : IsEnvironment a g) (hmax : IsForcedProfile a g Umax Umax')
  (hCmax : ∀ y, Umax y ≤ C)
  (habove : ∀ U U', IsForcedProfile a g U U' → ∀ y, U y ≤ Umax y)
  (horder : ∀ U₁ U₁' U₂ U₂' : ℝ → ℝ, IsForcedProfile a g U₁ U₁' →
    IsForcedProfile a g U₂ U₂' → (∀ y, U₁ y ≤ U₂ y) ∨ (∀ y, U₂ y ≤ U₁ y))
  (hUf : ∀ θ, 0 < θ → θ < Umax 0 → IsForcedProfile a g (Uf θ) (Uf' θ))
  (hUf0 : ∀ θ, 0 < θ → θ < Umax 0 → Uf θ 0 = θ)

include horder hUf hUf0 in
/-- The family is nondecreasing in `θ`. -/
theorem profileFamily_mono {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ < Umax 0) (y : ℝ) :
    Uf θ₁ y ≤ Uf θ₂ y := by
  rcases horder _ _ _ _ (hUf θ₁ h1 (h12.trans_lt h2)) (hUf θ₂ (h1.trans_le h12) h2) with h | h
  · exact h y
  · rcases eq_or_lt_of_le h12 with e | lt
    · rw [e]
    · exfalso
      have := h 0
      rw [hUf0 θ₁ h1 (h12.trans_lt h2), hUf0 θ₂ (h1.trans_le h12) h2] at this
      linarith

include hmax hCmax in
private theorem fw_C_nonneg : 0 ≤ C := (hmax.pos 0).le.trans (hCmax 0)

include habove hCmax hUf in
theorem profileFamily_abs_le {θ : ℝ} (h1 : 0 < θ) (h2 : θ < Umax 0) (y : ℝ) : |Uf θ y| ≤ C := by
  rw [abs_of_pos ((hUf θ h1 h2).pos y)]; exact (habove _ _ (hUf θ h1 h2) y).trans (hCmax y)

include hg hmax hCmax habove horder hUf hUf0 in
/-- Limit of the family along a nondecreasing sequence of parameters. -/
theorem profileFamily_limit_mono {θs : ℕ → ℝ} (hθ : ∀ n, 0 < θs n ∧ θs n < Umax 0)
    (hmono : Monotone θs) {θl : ℝ} (hθl : Tendsto θs atTop (𝓝 θl)) :
    ∃ L L' : ℝ → ℝ, IsForcedSol g L L' ∧ (∀ y, Tendsto (fun n => Uf (θs n) y) atTop (𝓝 (L y))) ∧
      L 0 = θl ∧ (∀ n y, Uf (θs n) y ≤ L y) ∧ (∀ y, 0 ≤ L y ∧ |L y| ≤ C) := by
  have hC0 := fw_C_nonneg hmax hCmax
  have hs : ∀ n, IsForcedSol g (Uf (θs n)) (Uf' (θs n)) := fun n =>
    IsForcedProfile.isForcedSol (hUf _ (hθ n).1 (hθ n).2)
  have h0 : ∀ n y, 0 ≤ Uf (θs n) y := fun n y => ((hUf _ (hθ n).1 (hθ n).2).pos y).le
  have hC : ∀ n y, Uf (θs n) y ≤ C := fun n y =>
    (habove _ _ (hUf _ (hθ n).1 (hθ n).2) y).trans (hCmax y)
  have hm : ∀ y, Monotone (fun n => Uf (θs n) y) := fun y n m hnm =>
    profileFamily_mono horder hUf hUf0 (hθ n).1 (hmono hnm) (hθ m).2 y
  obtain ⟨L, L', hL, hlim⟩ := fw_mono_limit hg hs h0 hC hm
  refine ⟨L, L', hL, hlim, ?_, fun n y => (hm y).ge_of_tendsto (hlim y) n, fun y => ?_⟩
  · have : Tendsto (fun n => Uf (θs n) 0) atTop (𝓝 θl) :=
      hθl.congr (fun n => (hUf0 _ (hθ n).1 (hθ n).2).symm)
    exact tendsto_nhds_unique (hlim 0) this
  · have a1 := ge_of_tendsto' (hlim y) (fun n => h0 n y)
    have a2 := le_of_tendsto' (hlim y) (fun n => hC n y)
    exact ⟨a1, by rw [abs_le]; constructor <;> linarith⟩

include hg hmax hCmax habove horder hUf hUf0 in
/-- Limit of the family along a nonincreasing sequence of parameters. -/
theorem profileFamily_limit_anti {θs : ℕ → ℝ} (hθ : ∀ n, 0 < θs n ∧ θs n < Umax 0)
    (hanti : Antitone θs) {θl : ℝ} (hθl : Tendsto θs atTop (𝓝 θl)) :
    ∃ L L' : ℝ → ℝ, IsForcedSol g L L' ∧ (∀ y, Tendsto (fun n => Uf (θs n) y) atTop (𝓝 (L y))) ∧
      L 0 = θl ∧ (∀ n y, L y ≤ Uf (θs n) y) ∧ (∀ y, 0 ≤ L y ∧ |L y| ≤ C) := by
  have hC0 := fw_C_nonneg hmax hCmax
  have hs : ∀ n, IsForcedSol g (Uf (θs n)) (Uf' (θs n)) := fun n =>
    IsForcedProfile.isForcedSol (hUf _ (hθ n).1 (hθ n).2)
  have h0 : ∀ n y, 0 ≤ Uf (θs n) y := fun n y => ((hUf _ (hθ n).1 (hθ n).2).pos y).le
  have hC : ∀ n y, Uf (θs n) y ≤ C := fun n y =>
    (habove _ _ (hUf _ (hθ n).1 (hθ n).2) y).trans (hCmax y)
  have hm : ∀ y, Antitone (fun n => Uf (θs n) y) := fun y n m hnm =>
    profileFamily_mono horder hUf hUf0 (hθ m).1 (hanti hnm) (hθ n).2 y
  obtain ⟨L, L', hL, hlim⟩ := fw_anti_limit hg hs h0 hC hm
  refine ⟨L, L', hL, hlim, ?_, fun n y => (hm y).le_of_tendsto (hlim y) n, fun y => ?_⟩
  · have : Tendsto (fun n => Uf (θs n) 0) atTop (𝓝 θl) :=
      hθl.congr (fun n => (hUf0 _ (hθ n).1 (hθ n).2).symm)
    exact tendsto_nhds_unique (hlim 0) this
  · have a1 := ge_of_tendsto' (hlim y) (fun n => h0 n y)
    have a2 := le_of_tendsto' (hlim y) (fun n => hC n y)
    exact ⟨a1, by rw [abs_le]; constructor <;> linarith⟩

include hg hmax hCmax habove horder hUf hUf0 in
/-- Left continuity of the family at `θ₀`. -/
theorem profileFamily_left_continuous {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀' : θ₀ < Umax 0) (y : ℝ) :
    Tendsto (fun n : ℕ => Uf (θ₀ - θ₀ / ((n : ℝ) + 2)) y) atTop (𝓝 (Uf θ₀ y)) := by
  have hθ : ∀ n : ℕ, 0 < θ₀ - θ₀ / ((n : ℝ) + 2) ∧ θ₀ - θ₀ / ((n : ℝ) + 2) < Umax 0 :=
    fun n => ⟨by linarith [fw_div_nat_add_two_lt hθ₀ n],
      by have : 0 < θ₀ / ((n : ℝ) + 2) := by positivity
         linarith⟩
  have hmono : Monotone (fun n : ℕ => θ₀ - θ₀ / ((n : ℝ) + 2)) := fun n m hnm => by
    have := fw_div_nat_add_two_anti hθ₀.le hnm; simp only at this ⊢; linarith
  have hl : Tendsto (fun n : ℕ => θ₀ - θ₀ / ((n : ℝ) + 2)) atTop (𝓝 θ₀) := by
    simpa using (tendsto_const_nhds (x := θ₀)).sub (fw_tendsto_div_nat_add_two θ₀)
  obtain ⟨L, L', hL, hlim, hL0, -, hLb⟩ :=
    profileFamily_limit_mono hg hmax hCmax habove horder hUf hUf0 hθ hmono hl
  have hle : ∀ z, L z ≤ Uf θ₀ z := fun z => le_of_tendsto' (hlim z) (fun n =>
    profileFamily_mono horder hUf hUf0 (hθ n).1
      (by have : 0 < θ₀ / ((n : ℝ) + 2) := by positivity
          linarith) hθ₀' z)
  have heq := IsForcedSol.eq_of_le hg hL (IsForcedProfile.isForcedSol (hUf θ₀ hθ₀ hθ₀'))
    (fun z => (hLb z).2) (profileFamily_abs_le hCmax habove hUf hθ₀ hθ₀') hle
    (by rw [hL0, hUf0 θ₀ hθ₀ hθ₀']) y
  rw [← heq.1]; exact hlim y

include hg hmax hCmax habove horder hUf hUf0 in
/-- Right continuity of the family at `θ₀`. -/
theorem profileFamily_right_continuous {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀' : θ₀ < Umax 0) (y : ℝ) :
    Tendsto (fun n : ℕ => Uf (θ₀ + (Umax 0 - θ₀) / ((n : ℝ) + 2)) y) atTop
      (𝓝 (Uf θ₀ y)) := by
  have hd : 0 < Umax 0 - θ₀ := by linarith
  have hθ : ∀ n : ℕ, 0 < θ₀ + (Umax 0 - θ₀) / ((n : ℝ) + 2) ∧
      θ₀ + (Umax 0 - θ₀) / ((n : ℝ) + 2) < Umax 0 :=
    fun n => ⟨by have : 0 < (Umax 0 - θ₀) / ((n : ℝ) + 2) := by positivity
                 linarith,
      by linarith [fw_div_nat_add_two_lt hd n]⟩
  have hanti : Antitone (fun n : ℕ => θ₀ + (Umax 0 - θ₀) / ((n : ℝ) + 2)) := fun n m hnm => by
    have := fw_div_nat_add_two_anti hd.le hnm; simp only at this ⊢; linarith
  have hl : Tendsto (fun n : ℕ => θ₀ + (Umax 0 - θ₀) / ((n : ℝ) + 2)) atTop (𝓝 θ₀) := by
    simpa using (tendsto_const_nhds (x := θ₀)).add (fw_tendsto_div_nat_add_two (Umax 0 - θ₀))
  obtain ⟨L, L', hL, hlim, hL0, -, hLb⟩ :=
    profileFamily_limit_anti hg hmax hCmax habove horder hUf hUf0 hθ hanti hl
  have hle : ∀ z, Uf θ₀ z ≤ L z := fun z => ge_of_tendsto' (hlim z) (fun n =>
    profileFamily_mono horder hUf hUf0 hθ₀
      (by have : 0 < (Umax 0 - θ₀) / ((n : ℝ) + 2) := by positivity
          linarith) (hθ n).2 z)
  have heq := IsForcedSol.eq_of_le hg (IsForcedProfile.isForcedSol (hUf θ₀ hθ₀ hθ₀')) hL
    (profileFamily_abs_le hCmax habove hUf hθ₀ hθ₀') (fun z => (hLb z).2) hle
    (by rw [hL0, hUf0 θ₀ hθ₀ hθ₀']) y
  rw [heq.1]; exact hlim y

include hg hmax hCmax habove horder hUf hUf0 in
/-- `U_θ → 0` pointwise as `θ → 0` (along `θ = Umax(0)/(n+2)`). -/
theorem profileFamily_tendsto_zero (y : ℝ) :
    Tendsto (fun n : ℕ => Uf (Umax 0 / ((n : ℝ) + 2)) y) atTop (𝓝 0) := by
  have hpos := hmax.pos 0
  have hθ : ∀ n : ℕ, 0 < Umax 0 / ((n : ℝ) + 2) ∧ Umax 0 / ((n : ℝ) + 2) < Umax 0 :=
    fun n => ⟨by positivity, fw_div_nat_add_two_lt hpos n⟩
  obtain ⟨L, L', hL, hlim, hL0, -, hLb⟩ :=
    profileFamily_limit_anti hg hmax hCmax habove horder hUf hUf0 hθ
      (fw_div_nat_add_two_anti hpos.le) (fw_tendsto_div_nat_add_two _)
  have hC0 := fw_C_nonneg hmax hCmax
  have heq := IsForcedSol.eq_of_le hg (isForcedSol_zero g) hL (C := C) (fun _ => by simpa using hC0)
    (fun z => (hLb z).2) (fun z => (hLb z).1) (by rw [hL0]) y
  have h2 := hlim y
  rw [← heq.1] at h2
  simpa using h2

include hg hmax hCmax habove horder hUf hUf0 in
/-- `U_θ → Umax` pointwise as `θ → Umax(0)` (along `θ = Umax(0) − Umax(0)/(n+2)`). -/
theorem profileFamily_tendsto_max (y : ℝ) :
    Tendsto (fun n : ℕ => Uf (Umax 0 - Umax 0 / ((n : ℝ) + 2)) y) atTop (𝓝 (Umax y)) := by
  have hpos := hmax.pos 0
  have hθ : ∀ n : ℕ, 0 < Umax 0 - Umax 0 / ((n : ℝ) + 2) ∧
      Umax 0 - Umax 0 / ((n : ℝ) + 2) < Umax 0 :=
    fun n => ⟨by linarith [fw_div_nat_add_two_lt hpos n],
      by have : 0 < Umax 0 / ((n : ℝ) + 2) := by positivity
         linarith⟩
  have hmono : Monotone (fun n : ℕ => Umax 0 - Umax 0 / ((n : ℝ) + 2)) := fun n m hnm => by
    have := fw_div_nat_add_two_anti hpos.le hnm; simp only at this ⊢; linarith
  have hl : Tendsto (fun n : ℕ => Umax 0 - Umax 0 / ((n : ℝ) + 2)) atTop (𝓝 (Umax 0)) := by
    simpa using (tendsto_const_nhds (x := Umax 0)).sub (fw_tendsto_div_nat_add_two (Umax 0))
  obtain ⟨L, L', hL, hlim, hL0, -, hLb⟩ :=
    profileFamily_limit_mono hg hmax hCmax habove horder hUf hUf0 hθ hmono hl
  have hle : ∀ z, L z ≤ Umax z := fun z => le_of_tendsto' (hlim z) (fun n =>
    habove _ _ (hUf _ (hθ n).1 (hθ n).2) z)
  have hbmax : ∀ z, |Umax z| ≤ C := fun z => by rw [abs_of_pos (hmax.pos z)]; exact hCmax z
  have heq := IsForcedSol.eq_of_le hg hL (IsForcedProfile.isForcedSol hmax)
      (fun z => (hLb z).2) hbmax
    hle hL0 y
  rw [← heq.1]; exact hlim y

include hg hmax hCmax habove horder hUf hUf0 in
/-- **Continuity of `θ ↦ U_θ(y)`** on `(0, Umax(0))`, for each `y`. -/
theorem profileFamily_continuous {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀' : θ₀ < Umax 0) (y : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ θ, 0 < θ → θ < Umax 0 → |θ - θ₀| < δ →
      |Uf θ y - Uf θ₀ y| < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
    (profileFamily_left_continuous hg hmax hCmax habove horder hUf hUf0 hθ₀ hθ₀' y) ε hε
  obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.1
    (profileFamily_right_continuous hg hmax hCmax habove horder hUf hUf0 hθ₀ hθ₀' y) ε hε
  have hd : 0 < Umax 0 - θ₀ := by linarith
  set δ₁ := θ₀ / ((N : ℝ) + 2) with hδ₁
  set δ₂ := (Umax 0 - θ₀) / ((N' : ℝ) + 2) with hδ₂
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδ₂0 : 0 < δ₂ := by positivity
  have hδ₁l : δ₁ < θ₀ := fw_div_nat_add_two_lt hθ₀ N
  have hδ₂l : δ₂ < Umax 0 - θ₀ := fw_div_nat_add_two_lt hd N'
  refine ⟨min δ₁ δ₂, lt_min hδ₁0 hδ₂0, fun θ h0 h1 hθ => ?_⟩
  have hab := abs_lt.1 hθ
  have hlo : θ₀ - δ₁ ≤ θ := by linarith [min_le_left δ₁ δ₂]
  have hhi : θ ≤ θ₀ + δ₂ := by linarith [min_le_right δ₁ δ₂]
  have m1 := profileFamily_mono horder hUf hUf0 (by linarith) hlo h1 y
  have m2 := profileFamily_mono horder hUf hUf0 h0 hhi (by linarith) y
  have m3 := profileFamily_mono horder hUf hUf0 (by linarith) (by linarith : θ₀ - δ₁ ≤ θ₀) hθ₀' y
  have m4 := profileFamily_mono horder hUf hUf0 hθ₀ (by linarith : θ₀ ≤ θ₀ + δ₂) (by linarith) y
  have d1 := hN N le_rfl
  have d2 := hN' N' le_rfl
  rw [Real.dist_eq, abs_lt] at d1 d2
  rw [abs_lt]; constructor <;> linarith

end Family

end ReactionDiffusionLib.ForcedWave
