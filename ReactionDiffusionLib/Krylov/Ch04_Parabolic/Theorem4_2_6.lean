/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.ParabolicCylinder
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.TimeDeriv
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.SpaceDeriv2
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ModelOperator
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ReactionDiffusionLib.Proof.Krylov_4_2_6

/-!
# Krylov, Theorem 4.2.6 (p. 103)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 4, p. 103:
"**6. Theorem.** Let `ν ≥ 2` and `r ∈ (0,∞)` be some constants and let `u ∈ C^∞_loc(ℝ^{d+1})`
be such that `f := Lu + u_t` vanishes in `Q_{νr}`. Then there is a constant `N = N(d,κ)` such
that `⨍_{Q_r} |u_xx(t,x) − (u_xx)_{Q_r}|² dxdt ≤ N ν^{−2} ⨍_{Q_{νr}} |u_xx|² dxdt`. (10)"

Chapter 4 setting (p. 93): `Lu(t,x) = a^{ij}(t) u_{x^i x^j}(t,x)` with `a` as in `IsCh4Coeff`,
`κ ∈ (0,1)`; `Q_r = Q_r(0,0) = (0, r²) × B_r(0)`; `f_Q` is the average over `Q` (p. 93).

Encoding. `u ∈ C^∞_loc(ℝ^{d+1})`: `ContDiff ℝ ∞ u`, complex valued; `u_t`, `u_{x^i x^j}` are
`dTc`, `dXXc`; "vanishes in `Q_{νr}`" is read almost everywhere in `Q_{νr}`; `(u_xx)_{Q_r}` is
the matrix of the averages of the entries; `|·|` is `hessNorm` (Euclidean norm of the matrix).
`N = N(d,κ)`: chosen after `d, κ` and before `a, ν, r, u`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ContDiff

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Theorem 4.2.6 (p. 103).** Let `κ ∈ (0,1)`. There is `N = N(d,κ)` such that for
every Chapter 4 coefficient `a`, all `ν ≥ 2`, `r > 0` and every `u ∈ C^∞_loc(ℝ^{d+1})` with
`Lu + u_t = 0` in `Q_{νr}`: `⨍_{Q_r} |u_xx − (u_xx)_{Q_r}|² ≤ N ν^{−2} ⨍_{Q_{νr}} |u_xx|²`. -/
theorem krylov_thm_4_2_6 (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) :
    ∃ N : ℝ, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ ν r : ℝ, 2 ≤ ν → 0 < r →
      ∀ u : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ u →
        (∀ᵐ z ∂(volume.restrict (parabolicCylinder (ν * r) 0)),
          modelOp a (dXXc u) z + dTc u z = 0) →
        ⨍ z in parabolicCylinder r (0 : ℝ × (Fin d → ℝ)),
            hessNorm (fun i j z => dXXc u i j z - ⨍ w in parabolicCylinder r 0, dXXc u i j w) z ^ 2
          ≤ N * ν ^ (-2 : ℤ) * ⨍ z in parabolicCylinder (ν * r) 0, hessNorm (dXXc u) z ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_thm_4_2_6 d hκ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
