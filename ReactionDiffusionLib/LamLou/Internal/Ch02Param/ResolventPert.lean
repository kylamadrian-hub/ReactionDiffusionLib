/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# The resolvent family of an unbounded perturbation by a parameter (internal)

Abstract step. For `R(d) = (∂_t − dΔ + k)⁻¹` (periodic, Neumann) and
`B = Δ R(d₀)` (bounded on `L^q` by maximal regularity), the identity
`∂_t − dΔ + k = (I − (d − d₀) Δ R(d₀)) (∂_t − d₀Δ + k)` gives
`R(d) = R(d₀) (I − (d − d₀) B)⁻¹` for `|d − d₀| ‖B‖ < 1`, as soon as the problem at `d` has
uniqueness. This file treats the right side abstractly: for bounded `R₀, B` on a Banach space,
`pertRes R₀ B s₀ s = R₀ ∘ Ring.inverse (1 − (s − s₀) B)` is `C^n` (indeed analytic) on
`|s − s₀| ‖B‖ < 1` (`contDiffAt_pertRes`), compact if `R₀` is, has the derivative `R₀ B` at `s₀`
(`hasDerivAt_pertRes_self`), and its values are `R₀ g` with `g − (s − s₀) B g = f`
(`pertRes_spec`): the PDE side only has to check that `R₀ g` solves the problem at `s`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.pertRes`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.contDiffAt_pertRes`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.hasDerivAt_pertRes_self`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.pertRes_spec`, `pertRes_spec₂`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open scoped ContDiff Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- `R(s) = R₀ ∘ (1 − (s − s₀) B)⁻¹` (`Ring.inverse`, the inverse where it exists). The target `Y`
of `R₀` may differ from `X` (e.g. `X = L^q`, `Y = C(Ω̄ × [0, 1])`). -/
@[expose] def pertRes (R0 : X →L[ℝ] Y) (B : X →L[ℝ] X) (s0 s : ℝ) : X →L[ℝ] Y :=
  R0 ∘L Ring.inverse (1 - (s - s0) • B)

theorem pertRes_self (R0 : X →L[ℝ] Y) (B : X →L[ℝ] X) (s0 : ℝ) : pertRes R0 B s0 s0 = R0 := by
  simp only [pertRes, sub_self, zero_smul, sub_zero, Ring.inverse_one]
  exact ContinuousLinearMap.comp_id R0

theorem isCompactOperator_pertRes {R0 : X →L[ℝ] Y} (hR0 : IsCompactOperator R0)
    (B : X →L[ℝ] X) (s0 s : ℝ) : IsCompactOperator (pertRes R0 B s0 s) :=
  hR0.comp_clm _

variable [CompleteSpace X]

/-- `1 − (s − s₀) B` is invertible for `|s − s₀| ‖B‖ < 1` (Neumann series). -/
theorem isUnit_one_sub_smul {B : X →L[ℝ] X} {s0 s : ℝ} (h : |s - s0| * ‖B‖ < 1) :
    IsUnit (1 - (s - s0) • B) := by
  have hn : ‖(s - s0) • B‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact h
  exact ⟨Units.oneSub _ hn, rfl⟩

/-- The values of `R(s)`: `R(s) f = R₀ g` with `g − (s − s₀) B g = f`. -/
theorem pertRes_spec {R0 : X →L[ℝ] Y} {B : X →L[ℝ] X} {s0 s : ℝ} (h : |s - s0| * ‖B‖ < 1)
    (f : X) : ∃ g : X, pertRes R0 B s0 s f = R0 g ∧ g - (s - s0) • B g = f := by
  refine ⟨Ring.inverse (1 - (s - s0) • B) f, rfl, ?_⟩
  have hu := Ring.mul_inverse_cancel _ (isUnit_one_sub_smul (B := B) h)
  have := congrArg (fun F : X →L[ℝ] X => F f) hu
  exact this

/-- One preimage for two targets: `R(s) f = R₀ g` and `R_Y(s) f = R_Y g` with the same `g`,
`g − (s − s₀) B g = f` (e.g. `R₀` into `L^q` and `R_Y` into `C(Ω̄ × [0, 1])`). -/
theorem pertRes_spec₂ {R0 : X →L[ℝ] X} {RY : X →L[ℝ] Y} {B : X →L[ℝ] X} {s0 s : ℝ}
    (h : |s - s0| * ‖B‖ < 1) (f : X) :
    ∃ g : X, pertRes R0 B s0 s f = R0 g ∧ pertRes RY B s0 s f = RY g ∧
      g - (s - s0) • B g = f := by
  refine ⟨Ring.inverse (1 - (s - s0) • B) f, rfl, rfl, ?_⟩
  exact congrArg (fun F : X →L[ℝ] X => F f)
    (Ring.mul_inverse_cancel _ (isUnit_one_sub_smul (B := B) h))

/-- `R(s)` is `C^n` (any `n`) at every `s` with `|s − s₀| ‖B‖ < 1`. -/
theorem contDiffAt_pertRes (R0 : X →L[ℝ] Y) (B : X →L[ℝ] X) {s0 s : ℝ}
    (h : |s - s0| * ‖B‖ < 1) {n : WithTop ℕ∞} : ContDiffAt ℝ n (pertRes R0 B s0) s := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_smul (B := B) h
  have hinv : ContDiffAt ℝ n (Ring.inverse : (X →L[ℝ] X) → X →L[ℝ] X)
      (1 - (s - s0) • B) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have haff : ContDiff ℝ n (fun s' : ℝ => (1 : X →L[ℝ] X) - (s' - s0) • B) := by fun_prop
  have hcomp : ContDiff ℝ n (fun F : X →L[ℝ] X => R0 ∘L F) :=
    (ContinuousLinearMap.compL ℝ X X Y R0).contDiff
  have h2 : ContDiffAt ℝ n (fun s' : ℝ => Ring.inverse ((1 : X →L[ℝ] X) - (s' - s0) • B)) s :=
    ContDiffAt.comp (g := Ring.inverse) s hinv haff.contDiffAt
  exact ContDiffAt.comp (g := fun F : X →L[ℝ] X => R0 ∘L F) s hcomp.contDiffAt h2

/-- The derivative at `s₀`: `R'(s₀) = R₀ B` (for `R(d) = (∂_t − dΔ + k)⁻¹`, `R' = R Δ R`). -/
theorem hasDerivAt_pertRes_self (R0 : X →L[ℝ] Y) (B : X →L[ℝ] X) (s0 : ℝ) :
    HasDerivAt (pertRes R0 B s0) (R0 ∘L B) s0 := by
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (X →L[ℝ] X)ˣ)
  have haff : HasDerivAt (fun s' : ℝ => (1 : X →L[ℝ] X) - (s' - s0) • B) (-B) s0 := by
    have h0 := HasDerivAt.smul_const ((hasDerivAt_id' s0).sub_const s0) B
    have h2 := HasDerivAt.const_sub (1 : X →L[ℝ] X) h0
    simpa only [one_smul] using h2
  have h1 : (1 : X →L[ℝ] X) - (s0 - s0) • B = ((1 : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) := by simp
  rw [← h1] at hinv
  have hc := hinv.comp_hasDerivAt s0 haff
  have hR := (ContinuousLinearMap.compL ℝ X X Y R0).hasFDerivAt.comp_hasDerivAt s0 hc
  convert hR using 1
  · funext s
    rfl
  · simp

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
