/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.GenSuperSubDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The moving sine bump `z̲_{δ,c,c̃}` (§4.1.15, Lemma 4.6)

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), §4.1.15: "`z̲(t, x) = e^{−λ(c)(c̃−c)t} e^{−c̃(x−c̃t)/2}
sin(π(x − c̃t)/(2R_z))` if `x − c̃t ∈ [0, 2R_z]`", and Lemma 4.6: `z̲_t − z̲_xx = (1 − δ)z̲`.

Here the bump is written with a general time decay `ρ` (the paper's `λ(c)(c̃ − c)`), a frequency
`ω` (the paper's `π/(2R_z)`), an amplitude `M`, a start time `T` and a shift `P`:
`ẑ(t, x) = M e^{−ρ(t−T)} e^{−c̃y/2} sin(ωy)`, `y = x − c̃(t − T) − P`. It solves
`ẑ_t − ẑ_xx = (ω² + c̃²/4 − ρ)ẑ` (`zhat_eq`), which is `(1 − δ)ẑ` when
`ω² = 1 − δ + ρ − c̃²/4` (the paper's choice of `R_z`).

## Main statements

* `GirardinLam.Internal.hasDerivAt_sineG`, `hasDerivAt_sineG1`
* `GirardinLam.Internal.hasC21_zhat`, `zhat_eq`
-/

@[expose] public section

namespace GirardinLam.Internal

open Set Real ReactionDiffusionLib ReactionDiffusionLib.Comparison

/-- The profile `G(y) = e^{−c̃y/2} sin(ωy)`. -/
noncomputable def sineG (ct ω y : ℝ) : ℝ := exp (-(ct / 2 * y)) * sin (ω * y)

/-- `G'(y) = e^{−c̃y/2}(ω cos(ωy) − (c̃/2) sin(ωy))`. -/
noncomputable def sineG1 (ct ω y : ℝ) : ℝ :=
  exp (-(ct / 2 * y)) * (ω * cos (ω * y) - ct / 2 * sin (ω * y))

/-- `G''(y) = e^{−c̃y/2}((c̃²/4 − ω²) sin(ωy) − c̃ω cos(ωy))`. -/
noncomputable def sineG2 (ct ω y : ℝ) : ℝ :=
  exp (-(ct / 2 * y)) * ((ct ^ 2 / 4 - ω ^ 2) * sin (ω * y) - ct * ω * cos (ω * y))

theorem hasDerivAt_sineG (ct ω y : ℝ) : HasDerivAt (sineG ct ω) (sineG1 ct ω y) y := by
  have h1 : HasDerivAt (fun y => exp (-(ct / 2 * y))) (exp (-(ct / 2 * y)) * (-(ct / 2))) y := by
    have := ((hasDerivAt_id y).const_mul (ct / 2)).neg.exp
    simpa using this
  have h2 : HasDerivAt (fun y => sin (ω * y)) (cos (ω * y) * ω) y := by
    have := ((hasDerivAt_id y).const_mul ω).sin
    simpa using this
  have := h1.mul h2
  unfold sineG sineG1
  exact this.congr_deriv (by ring)

theorem hasDerivAt_sineG1 (ct ω y : ℝ) : HasDerivAt (sineG1 ct ω) (sineG2 ct ω y) y := by
  have h1 : HasDerivAt (fun y => exp (-(ct / 2 * y))) (exp (-(ct / 2 * y)) * (-(ct / 2))) y := by
    have := ((hasDerivAt_id y).const_mul (ct / 2)).neg.exp
    simpa using this
  have h2 : HasDerivAt (fun y => ω * cos (ω * y) - ct / 2 * sin (ω * y))
      (ω * (-sin (ω * y) * ω) - ct / 2 * (cos (ω * y) * ω)) y := by
    have hc : HasDerivAt (fun y => cos (ω * y)) (-sin (ω * y) * ω) y := by
      have := ((hasDerivAt_id y).const_mul ω).cos
      simpa using this
    have hs : HasDerivAt (fun y => sin (ω * y)) (cos (ω * y) * ω) y := by
      have := ((hasDerivAt_id y).const_mul ω).sin
      simpa using this
    exact (hc.const_mul ω).sub (hs.const_mul (ct / 2))
  have := h1.mul h2
  unfold sineG1 sineG2
  exact this.congr_deriv (by ring)

theorem continuous_sineG (ct ω : ℝ) : Continuous (sineG ct ω) := by
  unfold sineG; fun_prop

theorem continuous_sineG1 (ct ω : ℝ) : Continuous (sineG1 ct ω) := by
  unfold sineG1; fun_prop

theorem continuous_sineG2 (ct ω : ℝ) : Continuous (sineG2 ct ω) := by
  unfold sineG2; fun_prop

/-- The smooth bump `ẑ(t, x) = M e^{−ρ(t−T)} G(x − c̃(t − T) − P)`. -/
noncomputable def zhat (ct ω ρ M T P : ℝ) (q : ℝ × ℝ) : ℝ :=
  M * exp (-(ρ * (q.1 - T))) * sineG ct ω (q.2 - ct * (q.1 - T) - P)

/-- `C^{2,1}` structure of `ẑ`. -/
theorem hasC21_zhat (ct ω ρ M T P : ℝ) (O : Set (ℝ × ℝ)) :
    HasC21 (zhat ct ω ρ M T P)
      (fun q => M * exp (-(ρ * (q.1 - T))) * (-ρ * sineG ct ω (q.2 - ct * (q.1 - T) - P) -
        ct * sineG1 ct ω (q.2 - ct * (q.1 - T) - P)))
      (fun q => M * exp (-(ρ * (q.1 - T))) * sineG1 ct ω (q.2 - ct * (q.1 - T) - P))
      (fun q => M * exp (-(ρ * (q.1 - T))) * sineG2 ct ω (q.2 - ct * (q.1 - T) - P)) O := by
  have hG := continuous_sineG ct ω
  have hG1 := continuous_sineG1 ct ω
  have hG2 := continuous_sineG2 ct ω
  refine ⟨fun q _ => ?_, fun q _ => ?_, fun q _ => ?_, ?_, ?_, ?_⟩
  · have hE : HasDerivAt (fun s => M * exp (-(ρ * (s - T))))
        (M * (exp (-(ρ * (q.1 - T))) * (-ρ))) q.1 := by
      have := (((hasDerivAt_id q.1).sub_const T).const_mul ρ).neg.exp
      exact (this.const_mul M).congr_deriv (by simp)
    have hin : HasDerivAt (fun s => q.2 - ct * (s - T) - P) (-ct) q.1 := by
      have := ((((hasDerivAt_id q.1).sub_const T).const_mul ct).const_sub q.2).sub_const P
      exact this.congr_deriv (by simp)
    have hS := (hasDerivAt_sineG ct ω _).comp q.1 hin
    have := hE.mul hS
    unfold zhat
    exact this.congr_deriv (by simp only [Function.comp]; ring)
  · have hin : HasDerivAt (fun y => y - ct * (q.1 - T) - P) 1 q.2 :=
      ((hasDerivAt_id q.2).sub_const _).sub_const _
    have hS := (hasDerivAt_sineG ct ω _).comp q.2 hin
    have := hS.const_mul (M * exp (-(ρ * (q.1 - T))))
    unfold zhat
    exact this.congr_deriv (by simp)
  · have hin : HasDerivAt (fun y => y - ct * (q.1 - T) - P) 1 q.2 :=
      ((hasDerivAt_id q.2).sub_const _).sub_const _
    have hS := (hasDerivAt_sineG1 ct ω _).comp q.2 hin
    have := hS.const_mul (M * exp (-(ρ * (q.1 - T))))
    exact this.congr_deriv (by simp)
  · exact Continuous.continuousOn (by fun_prop)
  · exact Continuous.continuousOn (by fun_prop)
  · exact Continuous.continuousOn (by fun_prop)

/-- **Lemma 4.6** (general form): `ẑ_t − ẑ_xx = (ω² + c̃²/4 − ρ)ẑ`. -/
theorem zhat_eq (ct ω ρ M T P : ℝ) (q : ℝ × ℝ) :
    M * exp (-(ρ * (q.1 - T))) * (-ρ * sineG ct ω (q.2 - ct * (q.1 - T) - P) -
        ct * sineG1 ct ω (q.2 - ct * (q.1 - T) - P)) -
      1 * (M * exp (-(ρ * (q.1 - T))) * sineG2 ct ω (q.2 - ct * (q.1 - T) - P)) =
      (ω ^ 2 + ct ^ 2 / 4 - ρ) * zhat ct ω ρ M T P q := by
  unfold zhat sineG sineG1 sineG2
  ring

end GirardinLam.Internal

end
