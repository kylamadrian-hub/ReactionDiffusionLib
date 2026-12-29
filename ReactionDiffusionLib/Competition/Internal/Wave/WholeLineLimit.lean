/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Wave.HalfLineLV
public import ReactionDiffusionLib.Competition.Internal.Wave.SturmExclusion
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# From the half-line problems to a monotone solution on the whole line

Let `(U n, V n)` be solutions of the half-line problems for the Lotka–Volterra wave system on
`(−∞, β n]` with boundary values `(s n, 1 − s n b)`, `s n → 0`, and let `x n ≤ β n` be points
with `V n (x n) = θ < 1`.

* If `c ≥ 2`, then `β n − x n → ∞`: the point where `V n = θ` does not stay at bounded distance
  from the end point. Otherwise a limit of translates would solve the wave system on `(−∞, 0]`
  with the boundary values `(0, 1)` and with `V ≤ θ` somewhere, which is impossible
  (`eq_zero_and_eq_one_of_boundary`).
* Consequently a subsequence of the translates `(U n, V n)(· + x n)` converges to a solution on
  the whole line with `U` nonincreasing, `V` nondecreasing, `0 ≤ U ≤ u⋆`, `v⋆ ≤ V ≤ 1` and
  `V(0) = θ`.

## Main definitions

* `IsLVHalfLineSol`: the solutions of the half-line problem given by `exists_lvHalfLine_const`.
* `IsLVMonotoneProfile`: monotone solutions of the wave system on the line with values between
  `(u⋆, v⋆)` and `(0, 1)`.

## Main statements

* `tendsto_sub_atTop_of_isLVHalfLineSol`
* `exists_isLVMonotoneProfile_of_seq`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology

/-- `(U, V)` is a solution of the half-line problem for the Lotka–Volterra wave system on
`(−∞, β]` with the boundary values `(s, 1 − sb)`: `U` is nonincreasing with `s ≤ U ≤ u⋆`, `V` is
nondecreasing with `v⋆ ≤ V ≤ 1 − sb`, and `|U'|, |U''|, |V'|, |V''| ≤ C` on `(−∞, β]`. -/
@[expose] def IsLVHalfLineSol (d r a b c C β s : ℝ) (U V : ℝ → ℝ) : Prop :=
  Differentiable ℝ U ∧ Differentiable ℝ (deriv U) ∧ Differentiable ℝ V ∧
    Differentiable ℝ (deriv V) ∧ U β = s ∧ V β = 1 - s * b ∧
    (∀ x ≤ β, s ≤ U x ∧ U x ≤ lvUStar a b) ∧
    (∀ x ≤ β, lvVStar a b ≤ V x ∧ V x ≤ 1 - s * b) ∧
    AntitoneOn U (Iic β) ∧ MonotoneOn V (Iic β) ∧
    (∀ x ≤ β, deriv (deriv U) x + c * deriv U x + U x * (1 - U x - a * V x) = 0) ∧
    (∀ x ≤ β, d * deriv (deriv V) x + c * deriv V x + r * V x * (1 - V x - b * U x) = 0) ∧
    ∀ x ≤ β, |deriv U x| ≤ C ∧ |deriv (deriv U) x| ≤ C ∧ |deriv V x| ≤ C ∧
      |deriv (deriv V) x| ≤ C

/-- `(U, V)` is a `C²` solution of the Lotka–Volterra wave system on the line with `U`
nonincreasing, `V` nondecreasing, `0 ≤ U ≤ u⋆` and `v⋆ ≤ V ≤ 1`. -/
@[expose] def IsLVMonotoneProfile (d r a b c : ℝ) (U V : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
    (∀ ξ, deriv (deriv U) ξ + c * deriv U ξ + U ξ * (1 - U ξ - a * V ξ) = 0) ∧
    (∀ ξ, d * deriv (deriv V) ξ + c * deriv V ξ + r * V ξ * (1 - V ξ - b * U ξ) = 0) ∧
    Antitone U ∧ Monotone V ∧ (∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ lvUStar a b) ∧
    ∀ ξ, lvVStar a b ≤ V ξ ∧ V ξ ≤ 1

variable {d r a b c C : ℝ}

/-- The half-line problem has a solution, with a bound `C` which does not depend on `β`, `s`. -/
theorem exists_isLVHalfLineSol (c : ℝ) (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) :
    ∃ C : ℝ, ∀ β s : ℝ, 0 < s → s ≤ 1 - a → s * b ≤ 1 →
      ∃ U V : ℝ → ℝ, IsLVHalfLineSol d r a b c C β s U V :=
  exists_lvHalfLine_const c hd hr ha₀ ha₁ hb₀

/-- The state `(u⋆, v⋆)`: `0 < u⋆ ≤ 1`, `0 ≤ v⋆ < 1`, and `v⋆ > 0` if `b < 1`. -/
theorem lvStar_bounds (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) :
    0 < lvUStar a b ∧ lvUStar a b ≤ 1 ∧ 0 ≤ lvVStar a b ∧ lvVStar a b < 1 ∧
      (b < 1 → 0 < lvVStar a b) := by
  by_cases hb : 1 ≤ b
  · simp [lvUStar, lvVStar, hb, not_lt.2 hb]
  · have hb' : b < 1 := not_le.1 hb
    have hD0 : 0 < 1 - a * b := by nlinarith
    simp only [lvUStar, lvVStar, hb, ite_false]
    refine ⟨div_pos (by linarith) hD0, ?_, div_nonneg (by linarith) hD0.le, ?_,
      fun _ => div_pos (by linarith) hD0⟩
    · rw [div_le_one hD0]
      nlinarith
    · rw [div_lt_one hD0]
      nlinarith

/-- A translate of a solution of the half-line problem. -/
theorem IsLVHalfLineSol.translate {β s : ℝ} {U V : ℝ → ℝ}
    (h : IsLVHalfLineSol d r a b c C β s U V) (τ : ℝ) :
    IsLVHalfLineSol d r a b c C (β - τ) s (fun x => U (x + τ)) fun x => V (x + τ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have e1 : deriv (fun x => U (x + τ)) = fun x => deriv U (x + τ) :=
    funext fun x => deriv_comp_add_const U τ x
  have e2 : deriv (fun x => deriv U (x + τ)) = fun x => deriv (deriv U) (x + τ) :=
    funext fun x => deriv_comp_add_const (deriv U) τ x
  have e3 : deriv (fun x => V (x + τ)) = fun x => deriv V (x + τ) :=
    funext fun x => deriv_comp_add_const V τ x
  have e4 : deriv (fun x => deriv V (x + τ)) = fun x => deriv (deriv V) (x + τ) :=
    funext fun x => deriv_comp_add_const (deriv V) τ x
  have hτ : Differentiable ℝ fun x : ℝ => x + τ := differentiable_id.add_const τ
  have hle : ∀ x, x ≤ β - τ → x + τ ≤ β := fun x hx => by linarith
  unfold IsLVHalfLineSol
  rw [e1, e2, e3, e4]
  refine ⟨h1.comp hτ, h2.comp hτ, h3.comp hτ, h4.comp hτ, ?_, ?_, fun x hx => h7 _ (hle x hx),
    fun x hx => h8 _ (hle x hx), fun x hx y hy hxy => h9 (hle x hx) (hle y hy) (by linarith),
    fun x hx y hy hxy => h10 (hle x hx) (hle y hy) (by linarith), fun x hx => h11 _ (hle x hx),
    fun x hx => h12 _ (hle x hx), fun x hx => h13 _ (hle x hx)⟩
  · simpa using h5
  · simpa using h6

/-- A function with a continuous second derivative is `C²`. -/
private theorem contDiff_two_of_hasDerivAt {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (h3 : Continuous f'') : ContDiff ℝ 2 f := by
  have e1 : deriv f = f' := funext fun x => (h1 x).deriv
  have e2 : deriv f' = f'' := funext fun x => (h2 x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h1 x).differentiableAt, by simp, ?_⟩
  rw [e1, contDiff_one_iff_deriv, e2]
  exact ⟨fun x => (h2 x).differentiableAt, h3⟩

/-- **Limits of solutions of half-line problems.** A sequence of solutions of half-line problems
on `(−∞, β n]` with a common bound `C` has a subsequence which converges, with the first
derivatives, on every half-line `(−∞, M]` with `M ≤ β n` eventually; the limit solves the wave
system on `(−∞, M)` and inherits the bounds and the monotonicity. -/
theorem exists_limit_of_isLVHalfLineSol (hd : 0 < d) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    {U V : ℕ → ℝ → ℝ} {β s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n)
    (hsol : ∀ n, IsLVHalfLineSol d r a b c C (β n) (s n) (U n) (V n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ UL P VL Q : ℝ → ℝ, Continuous UL ∧ Continuous P ∧
      Continuous VL ∧ Continuous Q ∧ ∀ M : ℝ, (∀ᶠ n in atTop, M ≤ β (φ n)) →
        (∀ x ≤ M, Tendsto (fun n => U (φ n) x) atTop (𝓝 (UL x)) ∧
          Tendsto (fun n => deriv (U (φ n)) x) atTop (𝓝 (P x)) ∧
          Tendsto (fun n => V (φ n) x) atTop (𝓝 (VL x)) ∧
          Tendsto (fun n => deriv (V (φ n)) x) atTop (𝓝 (Q x))) ∧
        IsLVSolOn d r a b c (Iio M) UL P VL Q ∧
        (∀ x ≤ M, 0 ≤ UL x ∧ UL x ≤ lvUStar a b) ∧ (∀ x ≤ M, lvVStar a b ≤ VL x ∧ VL x ≤ 1) ∧
        AntitoneOn UL (Iic M) ∧ MonotoneOn VL (Iic M) := by
  obtain ⟨-, hu1, hv0, -, -⟩ := lvStar_bounds ha₀ ha₁ hb₀
  have hsb : ∀ n, 0 < s n * b := fun n => mul_pos (hs0 n) hb₀
  obtain ⟨φ, hφ, UL, P, VL, Q, hULc, hPc, hVLc, hQc, hlim⟩ :=
    exists_lvLimit (C := max C 1) (a := a) (b := b) (r := r) hd
      (tendsto_const_nhds (x := c) (f := (atTop : Filter ℕ))) U V β
      (fun n => (hsol n).1) (fun n => (hsol n).2.1) (fun n => (hsol n).2.2.1)
      (fun n => (hsol n).2.2.2.1)
      (fun n x hx => by
        obtain ⟨-, -, -, -, -, -, h7, h8, -, -, -, -, h13⟩ := hsol n
        obtain ⟨k1, k2, k3, k4⟩ := h13 x hx
        have hm := le_max_left C 1
        refine ⟨le_max_of_le_right ?_, le_max_of_le_right ?_, k1.trans hm, k2.trans hm,
          k3.trans hm, k4.trans hm⟩
        · rw [abs_le]
          constructor <;> linarith [(h7 x hx).1, (h7 x hx).2, hs0 n]
        · rw [abs_le]
          constructor <;> linarith [(h8 x hx).1, (h8 x hx).2, hsb n])
      (fun n => (hsol n).2.2.2.2.2.2.2.2.2.2.1)
      (fun n => (hsol n).2.2.2.2.2.2.2.2.2.2.2.1)
  refine ⟨φ, hφ, UL, P, VL, Q, hULc, hPc, hVLc, hQc, fun M hM => ?_⟩
  obtain ⟨hconv, hODE⟩ := hlim M hM
  have hev : ∀ x ≤ M, ∀ᶠ n in atTop, x ≤ β (φ n) := fun x hx => hM.mono fun n hn => hx.trans hn
  refine ⟨hconv, hODE, fun x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩, fun x hx y hy hxy => ?_,
    fun x hx y hy hxy => ?_⟩
  · exact ge_of_tendsto (hconv x hx).1 ((hev x hx).mono fun n hn =>
      (hs0 (φ n)).le.trans ((hsol (φ n)).2.2.2.2.2.2.1 x hn).1)
  · exact le_of_tendsto (hconv x hx).1 ((hev x hx).mono fun n hn =>
      ((hsol (φ n)).2.2.2.2.2.2.1 x hn).2)
  · exact ge_of_tendsto (hconv x hx).2.2.1 ((hev x hx).mono fun n hn =>
      ((hsol (φ n)).2.2.2.2.2.2.2.1 x hn).1)
  · exact le_of_tendsto (hconv x hx).2.2.1 ((hev x hx).mono fun n hn =>
      (((hsol (φ n)).2.2.2.2.2.2.2.1 x hn).2).trans (by linarith [hsb (φ n)]))
  · exact le_of_tendsto_of_tendsto (hconv y hy).1 (hconv x hx).1 ((hev y hy).mono fun n hn =>
      (hsol (φ n)).2.2.2.2.2.2.2.2.1 (hxy.trans hn) hn hxy)
  · exact le_of_tendsto_of_tendsto (hconv x hx).2.2.1 (hconv y hy).2.2.1
      ((hev y hy).mono fun n hn =>
        (hsol (φ n)).2.2.2.2.2.2.2.2.2.1 (hxy.trans hn) hn hxy)

/-- **The layer is far from the end point.** Let `c ≥ 2`, and let `(U n, V n)` be solutions of
the half-line problems on `(−∞, β n]` with boundary values `(s n, 1 − s n b)`, `s n → 0`. If
`x n ≤ β n` and `V n (x n) ≤ θ < 1`, then `β n − x n → ∞`. -/
theorem tendsto_sub_atTop_of_isLVHalfLineSol {θ : ℝ} (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a)
    (ha₁ : a < 1) (hb₀ : 0 < b) (hc : 2 ≤ c) (hθ : θ < 1) {U V : ℕ → ℝ → ℝ} {β s x : ℕ → ℝ}
    (hs0 : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0))
    (hsol : ∀ n, IsLVHalfLineSol d r a b c C (β n) (s n) (U n) (V n))
    (hx : ∀ n, x n ≤ β n) (hVx : ∀ n, V n (x n) ≤ θ) :
    Tendsto (fun n => β n - x n) atTop atTop := by
  by_contra hnot
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∃ᶠ n in atTop, β n - x n < M := by
    by_contra h
    refine hnot (tendsto_atTop.2 fun M => ?_)
    have h' := not_exists.1 h M
    rw [not_frequently] at h'
    exact h'.mono fun n hn => not_lt.1 hn
  obtain ⟨ψ, hψ, hψM⟩ := extraction_of_frequently_atTop hM
  obtain ⟨hu0, hu1, hv0, -, -⟩ := lvStar_bounds ha₀ ha₁ hb₀
  -- translate the end points to `0` and pass to the limit
  have hT : ∀ n, IsLVHalfLineSol d r a b c C ((fun _ : ℕ => (0 : ℝ)) n) (s (ψ n))
      (fun y => U (ψ n) (y + β (ψ n))) fun y => V (ψ n) (y + β (ψ n)) := by
    intro n
    have h := (hsol (ψ n)).translate (β (ψ n))
    rwa [sub_self] at h
  obtain ⟨φ, hφ, UL, P, VL, Q, hULc, hPc, hVLc, hQc, hlim⟩ :=
    exists_limit_of_isLVHalfLineSol hd ha₀ ha₁ hb₀ (fun n => hs0 (ψ n)) hT
  obtain ⟨hconv, hODE, hUb, hVb, -, -⟩ := hlim 0 (Eventually.of_forall fun _ => le_rfl)
  have hsφ : Tendsto (fun n => s (ψ (φ n))) atTop (𝓝 0) :=
    hs.comp (hψ.tendsto_atTop.comp hφ.tendsto_atTop)
  have hU0 : UL 0 = 0 := by
    refine tendsto_nhds_unique (hconv 0 le_rfl).1 (hsφ.congr fun n => ?_)
    rw [zero_add, (hsol (ψ (φ n))).2.2.2.2.1]
  have hV0 : VL 0 = 1 := by
    have h1 : Tendsto (fun n => 1 - s (ψ (φ n)) * b) atTop (𝓝 1) := by
      simpa using (hsφ.mul_const b).const_sub 1
    refine tendsto_nhds_unique (hconv 0 le_rfl).2.2.1 (h1.congr fun n => ?_)
    rw [zero_add, (hsol (ψ (φ n))).2.2.2.2.2.1]
  have hVM : VL (-(max M 0)) ≤ θ := by
    refine le_of_tendsto' (hconv (-(max M 0)) (by simp)).2.2.1 fun n => ?_
    have h1 := hψM (φ n)
    have h2 := hx (ψ (φ n))
    have h3 := le_max_left M 0
    have h4 := le_max_right M 0
    exact ((hsol (ψ (φ n))).2.2.2.2.2.2.2.2.2.1 (show _ ∈ Iic _ by rw [mem_Iic]; linarith)
      (mem_Iic.2 h2) (by linarith)).trans (hVx _)
  have h := eq_zero_and_eq_one_of_boundary hd hr ha₀.le hc hODE hULc hPc hVLc hQc
    (fun y hy => ⟨(hUb y hy).1, (hUb y hy).2.trans hu1⟩)
    (fun y hy => ⟨hv0.trans (hVb y hy).1, (hVb y hy).2⟩) hU0 hV0 (-(max M 0)) (by simp)
  linarith [h.2]

/-- **Passage to the whole line.** Let `c ≥ 2`, and let `(U n, V n)` be solutions of the
half-line problems on `(−∞, β n]` with boundary values `(s n, 1 − s n b)`, `s n → 0`. If
`x n ≤ β n` and `V n (x n) = θ < 1`, then the wave system has a solution `(U, V)` on the line with
`U` nonincreasing, `V` nondecreasing, `0 ≤ U ≤ u⋆`, `v⋆ ≤ V ≤ 1` and `V(0) = θ`. -/
theorem exists_isLVMonotoneProfile_of_seq {θ : ℝ} (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a)
    (ha₁ : a < 1) (hb₀ : 0 < b) (hc : 2 ≤ c) (hθ : θ < 1) {U V : ℕ → ℝ → ℝ} {β s x : ℕ → ℝ}
    (hs0 : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0))
    (hsol : ∀ n, IsLVHalfLineSol d r a b c C (β n) (s n) (U n) (V n))
    (hx : ∀ n, x n ≤ β n) (hVx : ∀ n, V n (x n) = θ) :
    ∃ UL VL : ℝ → ℝ, IsLVMonotoneProfile d r a b c UL VL ∧ VL 0 = θ := by
  have hfar := tendsto_sub_atTop_of_isLVHalfLineSol hd hr ha₀ ha₁ hb₀ hc hθ hs0 hs hsol hx
    fun n => (hVx n).le
  have hT : ∀ n, IsLVHalfLineSol d r a b c C ((fun n => β n - x n) n) (s n)
      (fun y => U n (y + x n)) fun y => V n (y + x n) := fun n => (hsol n).translate (x n)
  obtain ⟨φ, hφ, UL, P, VL, Q, hULc, hPc, hVLc, hQc, hlim⟩ :=
    exists_limit_of_isLVHalfLineSol hd ha₀ ha₁ hb₀ hs0 hT
  have hM : ∀ M : ℝ, ∀ᶠ n in atTop, M ≤ (fun n => β n - x n) (φ n) := fun M =>
    (hfar.comp hφ.tendsto_atTop).eventually_ge_atTop M
  have hODE : ∀ y, HasDerivAt UL (P y) y ∧
      HasDerivAt P (-(c * P y) - UL y * (1 - UL y - a * VL y)) y ∧ HasDerivAt VL (Q y) y ∧
      HasDerivAt Q ((-(c * Q y) - r * VL y * (1 - VL y - b * UL y)) / d) y := fun y =>
    (hlim (y + 1) (hM _)).2.1 y (by rw [mem_Iio]; linarith)
  have e1 : deriv UL = P := funext fun y => (hODE y).1.deriv
  have e2 : deriv VL = Q := funext fun y => (hODE y).2.2.1.deriv
  refine ⟨UL, VL, ⟨?_, ?_, fun y => ?_, fun y => ?_, fun y z hyz => ?_, fun y z hyz => ?_,
    fun y => (hlim y (hM _)).2.2.1 y le_rfl, fun y => (hlim y (hM _)).2.2.2.1 y le_rfl⟩, ?_⟩
  · exact contDiff_two_of_hasDerivAt (fun y => (hODE y).1) (fun y => (hODE y).2.1)
      (by fun_prop)
  · exact contDiff_two_of_hasDerivAt (fun y => (hODE y).2.2.1) (fun y => (hODE y).2.2.2)
      (by fun_prop)
  · rw [e1, (hODE y).2.1.deriv]
    ring
  · rw [e2, (hODE y).2.2.2.deriv]
    field_simp
    ring
  · exact (hlim z (hM _)).2.2.2.2.1 (mem_Iic.2 hyz) (mem_Iic.2 le_rfl) hyz
  · exact (hlim z (hM _)).2.2.2.2.2 (mem_Iic.2 hyz) (mem_Iic.2 le_rfl) hyz
  · refine tendsto_nhds_unique ((hlim 0 (hM _)).1 0 le_rfl).2.2.1 ?_
    exact tendsto_const_nhds.congr fun n => by rw [zero_add, hVx]

end ReactionDiffusionLib.Competition.Internal.Wave

end
