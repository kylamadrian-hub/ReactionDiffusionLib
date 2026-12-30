/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Viscosity supersolutions of `∂ₜu + F(t, x, Dₓu) = 0` with measurable time dependence

Calvez–Lam (arXiv:1809.05317v1), Definition 13 (p. 15), written for `F(t, x, p) = H(I(t), x, p)`
("The criterion for super-solution for time-measurable Hamiltonians that we adopt is the following
one. (See [12, 14] for various other equivalent definitions.)"):
"Let `φ ∈ C¹(ℝᵈ)` be such that the minima of `u(t,·) − φ` are reached in a ball of radius `R` for
all `t ∈ [0,T]`. Let `𝔐(t)` be the set of minimum points of `u(t,·) − φ`, and
`m(t) = min u(t,·) − φ`. Then, it is required that the following inequality holds true in the
distributional sense: `m′(t) + sup_{y∈𝔐(t)} H(I(t), y, dₓφ(y)) ≥ 0` in `𝒟′(0,T)`." (A.5)

This is the supersolution counterpart of Lions–Perthame (1987), formulation (9) (`m′ + inf ≤ 0`
over the maximum points for subsolutions; "The case of supersolutions is treated in a similar
way"): under `u ↦ −u`, `H(t, x, p) ↦ −H(t, x, −p)` their (9) becomes exactly (A.5), with `sup` over
the minimum points. By their Theorem 1, (9) is equivalent to (10) and to Ishii's formulations.

Encoding:
* time-localised: the requirement is imposed on every subinterval
  `(a, b)` with `0 ≤ a < b ≤ T` separately, as Lions–Perthame allow ("in (9) (or (10)), we may
  'localize' as follows: … `]t₁, t₂[ ⊂ ]0, T[` …"); the case `(a, b) = (0, T)` contains the
  printed definition (on `(0, T)`, the only times a distribution on `(0, T)` sees);
* on `(a, b)`: the minimum `m(t)` of `u(t,·) − φ` is attained and every minimum point lies in the
  closed ball `‖y‖ ≤ R`;
* `S(t) = sup_{y∈𝔐(t)} F(t, y, ∇φ(y))` as a least upper bound (`IsLUB`, no `sSup` junk);
* "in `𝒟′(a, b)`": `m` and `S` are locally integrable on `(a, b)` (so that `m′ + S` is a
  distribution) and `-∫ m ψ′ + ∫ S ψ ≥ 0` for every smooth `ψ ≥ 0` with compact support in
  `(a, b)`;
* the notion is the one of Lions–Perthame and Calvez–Lam when `E` is finite-dimensional (there
  the extrema of `u(t,·) − φ` exist for suitable `φ`); it is stated for any complete real inner
  product space, where it may be weak.

## Main definitions

* `ReactionDiffusionLib.Viscosity.IsTimeMeasurableHJSupersolution`

## References

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1, 2018, Definition 13 and Theorem 2.
* P.-L. Lions, B. Perthame, *Remarks on Hamilton–Jacobi equations with measurable time-dependent
  Hamiltonians*, Nonlinear Anal. 11 (1987), 613–621, §2, formulations (9)–(10), Theorem 1 and
  the Remarks after it.
* H. Ishii, *Hamilton–Jacobi equations with discontinuous Hamiltonians on arbitrary open sets*,
  Bull. Fac. Sci. Engrg. Chuo Univ. 28 (1985), 33–77.
-/

@[expose] public section

namespace ReactionDiffusionLib.Viscosity

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Viscosity supersolution of `∂ₜu + F(t, x, Dₓu) = 0` on `(0, T) × E`, for a Hamiltonian
`F(t, x, p)` that may depend only measurably on `t` (Calvez–Lam, Definition 13, localised in time
as in Lions–Perthame 1987). On every subinterval `(a, b) ⊆ (0, T)`, for every `φ ∈ C¹(E)` whose
minimum points of `u(t,·) − φ` exist and stay in a fixed ball for `t ∈ (a, b)`, the minimum value
`m(t)` and `S(t) = sup_{y∈𝔐(t)} F(t, y, ∇φ(y))` satisfy `m′ + S ≥ 0` in `𝒟′(a, b)`. -/
def IsTimeMeasurableHJSupersolution (F : ℝ → E → E → ℝ) (T : ℝ) (u : ℝ → E → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T →
  ∀ (φ : E → ℝ) (R : ℝ) (m S : ℝ → ℝ), ContDiff ℝ 1 φ →
    (∀ t ∈ Set.Ioo a b, IsLeast (Set.range fun y => u t y - φ y) (m t)) →
    (∀ t ∈ Set.Ioo a b, ∀ y, u t y - φ y = m t → ‖y‖ ≤ R) →
    (∀ t ∈ Set.Ioo a b,
      IsLUB ((fun y => F t y (gradient φ y)) '' {y | u t y - φ y = m t}) (S t)) →
    LocallyIntegrableOn m (Set.Ioo a b) ∧ LocallyIntegrableOn S (Set.Ioo a b) ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo a b →
        (∀ t, 0 ≤ ψ t) → ∫ t, m t * deriv ψ t ≤ ∫ t, S t * ψ t

end ReactionDiffusionLib.Viscosity
