/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Wave.WholeLineLimit
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Passage to the whole line along a sequence of speeds

Let `(U n, V n)` be solutions of the half-line problems for the Lotka–Volterra wave system with
speeds `c n → c` on `(−∞, β n]`, with a common bound for the derivatives, and let `x n ≤ β n` be
points with `V n (x n) = θ` and `β n − x n → ∞`. Then a subsequence of the translates
`(U n, V n)(· + x n)` converges to a solution of the wave system with speed `c` on the whole
line, with `U` nonincreasing, `V` nondecreasing, `0 ≤ U ≤ u⋆`, `v⋆ ≤ V ≤ 1` and `V(0) = θ`.
The same statements for a fixed speed are in the module `WholeLineLimit`.

## Main statements

* `exists_limit_of_isLVHalfLineSol_of_tendsto`
* `exists_isLVMonotoneProfile_of_tendsto`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology

variable {d r a b cL C : ℝ}

/-- A function with a continuous second derivative is `C²`. -/
private theorem contDiff_two_of_hasDerivAt {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (h3 : Continuous f'') : ContDiff ℝ 2 f := by
  have e1 : deriv f = f' := funext fun x => (h1 x).deriv
  have e2 : deriv f' = f'' := funext fun x => (h2 x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h1 x).differentiableAt, by simp, ?_⟩
  rw [e1, contDiff_one_iff_deriv, e2]
  exact ⟨fun x => (h2 x).differentiableAt, h3⟩

/-- **Limits of solutions of half-line problems, with convergent speeds.** A sequence of
solutions of half-line problems on `(−∞, β n]` with speeds `c n → c` and a common bound `C` has a
subsequence which converges, with the first derivatives, on every half-line `(−∞, M]` with
`M ≤ β n` eventually; the limit solves the wave system with speed `c` on `(−∞, M)` and inherits
the bounds and the monotonicity. -/
theorem exists_limit_of_isLVHalfLineSol_of_tendsto (hd : 0 < d) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 cL)) {U V : ℕ → ℝ → ℝ} {β s : ℕ → ℝ}
    (hs0 : ∀ n, 0 < s n)
    (hsol : ∀ n, IsLVHalfLineSol d r a b (c n) C (β n) (s n) (U n) (V n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ UL P VL Q : ℝ → ℝ, Continuous UL ∧ Continuous P ∧
      Continuous VL ∧ Continuous Q ∧ ∀ M : ℝ, (∀ᶠ n in atTop, M ≤ β (φ n)) →
        (∀ x ≤ M, Tendsto (fun n => U (φ n) x) atTop (𝓝 (UL x)) ∧
          Tendsto (fun n => deriv (U (φ n)) x) atTop (𝓝 (P x)) ∧
          Tendsto (fun n => V (φ n) x) atTop (𝓝 (VL x)) ∧
          Tendsto (fun n => deriv (V (φ n)) x) atTop (𝓝 (Q x))) ∧
        IsLVSolOn d r a b cL (Iio M) UL P VL Q ∧
        (∀ x ≤ M, 0 ≤ UL x ∧ UL x ≤ lvUStar a b) ∧ (∀ x ≤ M, lvVStar a b ≤ VL x ∧ VL x ≤ 1) ∧
        AntitoneOn UL (Iic M) ∧ MonotoneOn VL (Iic M) := by
  obtain ⟨-, hu1, hv0, -, -⟩ := lvStar_bounds ha₀ ha₁ hb₀
  have hsb : ∀ n, 0 < s n * b := fun n => mul_pos (hs0 n) hb₀
  obtain ⟨φ, hφ, UL, P, VL, Q, hULc, hPc, hVLc, hQc, hlim⟩ :=
    exists_lvLimit (C := max C 1) (a := a) (b := b) (r := r) hd hc U V β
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

/-- **Passage to the whole line, with convergent speeds.** Let `(U n, V n)` be solutions of
half-line problems on `(−∞, β n]` with speeds `c n → c` and a common bound for the derivatives.
If `x n ≤ β n`, `V n (x n) = θ` and `β n − x n → ∞`, then the wave system with speed `c` has a
solution `(U, V)` on the line with `U` nonincreasing, `V` nondecreasing, `0 ≤ U ≤ u⋆`,
`v⋆ ≤ V ≤ 1` and `V(0) = θ`. -/
theorem exists_isLVMonotoneProfile_of_tendsto {θ : ℝ} (hd : 0 < d) (ha₀ : 0 < a)
    (ha₁ : a < 1) (hb₀ : 0 < b) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 cL))
    {U V : ℕ → ℝ → ℝ} {β s x : ℕ → ℝ} (hs0 : ∀ n, 0 < s n)
    (hsol : ∀ n, IsLVHalfLineSol d r a b (c n) C (β n) (s n) (U n) (V n))
    (hVx : ∀ n, V n (x n) = θ) (hfar : Tendsto (fun n => β n - x n) atTop atTop) :
    ∃ UL VL : ℝ → ℝ, IsLVMonotoneProfile d r a b cL UL VL ∧ VL 0 = θ := by
  have hT : ∀ n, IsLVHalfLineSol d r a b (c n) C ((fun n => β n - x n) n) (s n)
      (fun y => U n (y + x n)) fun y => V n (y + x n) := fun n => (hsol n).translate (x n)
  obtain ⟨φ, hφ, UL, P, VL, Q, hULc, hPc, hVLc, hQc, hlim⟩ :=
    exists_limit_of_isLVHalfLineSol_of_tendsto hd ha₀ ha₁ hb₀ hc hs0 hT
  have hM : ∀ M : ℝ, ∀ᶠ n in atTop, M ≤ (fun n => β n - x n) (φ n) := fun M =>
    (hfar.comp hφ.tendsto_atTop).eventually_ge_atTop M
  have hODE : ∀ y, HasDerivAt UL (P y) y ∧
      HasDerivAt P (-(cL * P y) - UL y * (1 - UL y - a * VL y)) y ∧ HasDerivAt VL (Q y) y ∧
      HasDerivAt Q ((-(cL * Q y) - r * VL y * (1 - VL y - b * UL y)) / d) y := fun y =>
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
