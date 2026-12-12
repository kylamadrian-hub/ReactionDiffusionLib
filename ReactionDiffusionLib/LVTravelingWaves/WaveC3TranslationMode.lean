/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.WaveTailAsymptotics
public import ReactionDiffusionLib.LVTravelingWaves.CorrectorHalfLine
public import ReactionDiffusionLib.LVTravelingWaves.LinearSysExtensionToLine

/-!
# Regularity of waves and the translation mode

* `lvWave_contDiff_three`: a Lotka–Volterra wave is `C³`, with `U'''`, `V'''` from the profile
  equations, and the translation mode `(U', V')` solves the linearised system
  (`lvWave_translationMode`);
* `exists_A`: a compactness choice of the multiple of the translation mode;
* `exists_le_mul_on_Ici`: a ratio bound on `[L, ∞)` from an eventual one.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Real

/-- **`C³` regularity of an LV wave.** -/
theorem lvWave_contDiff_three {d r a β c : ℝ} {U V : ℝ → ℝ} (hd : 0 < d)
    (h : IsLVTravelingWave d r a β c U V) :
    (∀ ξ, HasDerivAt (deriv (deriv U))
      (-c * deriv (deriv U) ξ -
        (deriv U ξ * (1 - U ξ - a * V ξ) + U ξ * (-deriv U ξ - a * deriv V ξ))) ξ) ∧
    (∀ ξ, HasDerivAt (deriv (deriv V))
      ((-c * deriv (deriv V) ξ -
        r * (deriv V ξ * (1 - V ξ - β * U ξ) + V ξ * (-deriv V ξ - β * deriv U ξ))) / d) ξ) := by
  obtain ⟨hU2, hV2, heU, heV, -⟩ := h
  obtain ⟨hU, hU'⟩ := hasDerivAt_of_contDiff_two hU2
  obtain ⟨hV, hV'⟩ := hasDerivAt_of_contDiff_two hV2
  have eU : deriv (deriv U) = fun x => -c * deriv U x - U x * (1 - U x - a * V x) := by
    funext x; linear_combination heU x
  have eV : deriv (deriv V) =
      fun x => (-c * deriv V x - r * (V x * (1 - V x - β * U x))) / d := by
    funext x; field_simp; linear_combination heV x
  refine ⟨fun ξ => ?_, fun ξ => ?_⟩
  · have h1 := ((hU' ξ).const_mul (-c)).sub
      ((hU ξ).mul (((hasDerivAt_const ξ (1 : ℝ)).sub (hU ξ)).sub ((hV ξ).const_mul a)))
    refine (h1.congr_deriv (by simp only [Pi.sub_apply]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [eU, Pi.sub_apply, Pi.mul_apply]
  · have h1 := (((hV' ξ).const_mul (-c)).sub (((hV ξ).mul
      (((hasDerivAt_const ξ (1 : ℝ)).sub (hV ξ)).sub ((hU ξ).const_mul β))).const_mul r)).div_const
      d
    refine (h1.congr_deriv (by simp only [Pi.sub_apply]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [eV, Pi.sub_apply, Pi.mul_apply]

/-- **The translation mode** solves the linearised system. -/
theorem lvWave_translationMode {d r a β c : ℝ} {U V : ℝ → ℝ} (hd : 0 < d) (ξ : ℝ) :
    let U3 := -c * deriv (deriv U) ξ -
      (deriv U ξ * (1 - U ξ - a * V ξ) + U ξ * (-deriv U ξ - a * deriv V ξ))
    let V3 := (-c * deriv (deriv V) ξ -
      r * (deriv V ξ * (1 - V ξ - β * U ξ) + V ξ * (-deriv V ξ - β * deriv U ξ))) / d
    U3 + c * deriv (deriv U) ξ + (1 - 2 * U ξ - a * V ξ) * deriv U ξ -
        a * U ξ * deriv V ξ = 0 ∧
      d * V3 + c * deriv (deriv V) ξ + r * (1 - 2 * V ξ - β * U ξ) * deriv V ξ -
        r * β * V ξ * deriv U ξ = 0 := by
  intro U3 V3
  constructor
  · simp only [U3]; ring
  · simp only [V3]; field_simp; ring

/-- `C²` of `A f + g` with its derivatives. -/
theorem contDiff_two_lin {f f₁ f₂ g g₁ g₂ : ℝ → ℝ} (A : ℝ)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x) (cf : Continuous f₂)
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (g₂ x) x) (cg : Continuous g₂) :
    ContDiff ℝ 2 (fun x => A * f x + g x) ∧
      deriv (fun x => A * f x + g x) = (fun x => A * f₁ x + g₁ x) ∧
      deriv (deriv (fun x => A * f x + g x)) = (fun x => A * f₂ x + g₂ x) := by
  have d1 : ∀ x, HasDerivAt (fun x => A * f x + g x) (A * f₁ x + g₁ x) x :=
    fun x => ((hf x).const_mul A).add (hg x)
  have d2 : ∀ x, HasDerivAt (fun x => A * f₁ x + g₁ x) (A * f₂ x + g₂ x) x :=
    fun x => ((hf₁ x).const_mul A).add (hg₁ x)
  have e1 : deriv (fun x => A * f x + g x) = fun x => A * f₁ x + g₁ x :=
    funext fun x => (d1 x).deriv
  refine ⟨contDiff_two_of_hasDerivAt d1 d2 (by fun_prop), e1, ?_⟩
  rw [e1]; exact funext fun x => (d2 x).deriv

/-- **Compactness choice.** If `g > 0` on `[a, b]` and `f` is continuous, then `f < A g` on
`[a, b]` for all large `A`. -/
theorem exists_A {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (hpos : ∀ x ∈ Icc a b, 0 < g x) :
    ∃ A₀, 0 ≤ A₀ ∧ ∀ A, A₀ ≤ A → ∀ x ∈ Icc a b, f x < A * g x := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hg.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hf.continuousOn
  have hm : 0 < g x₀ := hpos x₀ hx₀
  refine ⟨(|M| + 1) / g x₀, by positivity, fun A hA x hx => ?_⟩
  have h1 : f x ≤ |M| := by
    have := hM x hx; rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_abs_self _))
  have h2 : g x₀ ≤ g x := hmin hx
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have h3 : |M| + 1 ≤ A * g x₀ := by rwa [div_le_iff₀ hm] at hA
  have h4 : A * g x₀ ≤ A * g x := mul_le_mul_of_nonneg_left h2 hA0
  linarith

/-- **A ratio bound on `[L, ∞)`** from an eventual one. -/
theorem exists_le_mul_on_Ici {f g : ℝ → ℝ} (L : ℝ) (hf : Continuous f) (hg : Continuous g)
    (hpos : ∀ x, L ≤ x → 0 < g x) {X C : ℝ} (hX : ∀ x, X ≤ x → f x ≤ C * g x) :
    ∃ K, 0 ≤ K ∧ ∀ x, L ≤ x → f x ≤ K * g x := by
  obtain ⟨K, hK, h⟩ := exists_le_mul_on_Ici_zero (f := fun x => f (x + L)) (g := fun x => g (x + L))
    (by fun_prop) (by fun_prop) (fun x hx => hpos _ (by linarith)) (X := X - L) (C := C)
    (fun x hx => hX _ (by linarith))
  refine ⟨K, hK, fun x hx => ?_⟩
  have := h (x - L) (by linarith)
  simpa using this

end ReactionDiffusionLib.LV
