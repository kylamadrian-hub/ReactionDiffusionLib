/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.HeatKernelP
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The operator `𝒢_λ` of Remark 2.1.3 (Krylov, p. 48, (6))

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, Remark 2.1.3, p. 48: "Then as in Section 1.7 from (4) we find that, if
`u ∈ C_0^{1,2}(ℝ^{d+1}_T)`, then `u = 𝒢_λ(λu − u_t − Lu)` (5) in `ℝ^{d+1}_T`, where
`𝒢_λ f(t, x) = ∫_0^∞ e^{−λr} ∫_{ℝ^d} f(t + r, x − y) p(t, t + r, y) dy dr`. (6)"

`p` is `heatKernelP a` (Remark 2.1.3), so `𝒢_λ` depends on the coefficients `a` of `L`.
Functions are complex-valued (Preface, p. xv). The integrals are iterated Bochner integrals,
as printed (`∫_0^∞` over `(0, ∞)`, which differs from `[0, ∞)` by a null set).

Junk values. A Bochner integral of a non-integrable function is `0`. Statements using `𝒢_λ`
(Lemma 2.2.11) also assert that the double integrand is integrable for almost every `(t, x)`,
so that (by Fubini) the iterated integrals are absolutely convergent there.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory

variable {d : ℕ}

/-- **Krylov, Remark 2.1.3, (6) (p. 48).**
`𝒢_λ f(t, x) = ∫_0^∞ e^{−λr} ∫_{ℝ^d} f(t + r, x − y) p(t, t + r, y) dy dr`. -/
noncomputable def greenOp (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (f : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ∫ r in Set.Ioi (0 : ℝ), (Real.exp (-(lam * r)) : ℂ) *
    ∫ y : Fin d → ℝ, f (z.1 + r, z.2 - y) * (heatKernelP a z.1 (z.1 + r) y : ℂ)

end ReactionDiffusionLib.Krylov

end
