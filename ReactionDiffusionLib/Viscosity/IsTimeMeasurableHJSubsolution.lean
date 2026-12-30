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
# Viscosity subsolutions of `∂ₜu + F(t, x, Dₓu) = 0` with measurable time dependence

Lions–Perthame (1987), §2, p. 615, formulation (9) of a subsolution of
`∂u/∂t + H(x, t, u, ∇u) ≤ 0` in `ℝᴺ × ]0, T[` (8): test functions
"`φ ∈ C¹(ℝᴺ)`; `∃ R > 0, ∀ t ∈ [0, T], ∀ |x| ≥ R, u(x, t) − φ(x) < sup_{ℝᴺ} u(·, t) − φ(·)`
[…] We then denote by `K(t)` the set of maximum points of `u(·, t) − φ(·)` over `ℝᴺ` (for all
`t ∈ [0, T]`), and we denote by `m(t) = max_{ℝᴺ} u(x, t) − φ(x)`. […]
(9) `m′(t) + inf_{x∈K(t)} H(x, t, u(x, t), ∇φ(x)) ≤ 0` in `𝒟′(0, T)`. […] Observe that
`K(t) ⊂ B_R` for all `t` and thus (9), (10) are meaningful." By their Theorem 1, (9) is equivalent
to (10) (`sup` in place of `inf`) and to Ishii's formulations (11), (11′), (12). Calvez–Lam print
only the supersolution definition (Definition 13, the mirror image of (9)); this definition is (9)
for `H(x, t, s, p) = F(t, x, p)`.

Encoding:
* time-localised: imposed on every subinterval `(a, b)`, `0 ≤ a < b ≤ T`, as in
  the Remarks after Theorem 1 ("in (9) (or (10)), we may 'localize' …, `]t₁, t₂[ ⊂ ]0, T[`");
  the case `(a, b) = (0, T)` contains (9) (with the test condition asked on `(0, T)`);
* the test condition of Lions–Perthame on `(a, b)`: the maximum `m(t)` of `u(t,·) − φ` is attained
  and `u(t, y) − φ(y) < m(t)` for `‖y‖ ≥ R` (so `K(t) ⊂ B_R`);
* `S(t) = inf_{y∈K(t)} F(t, y, ∇φ(y))` as a greatest lower bound (`IsGLB`, no `sInf` junk);
* "in `𝒟′(a, b)`": `m` and `S` locally integrable on `(a, b)` and `-∫ m ψ′ + ∫ S ψ ≤ 0` for every
  smooth `ψ ≥ 0` with compact support in `(a, b)`. (Lions–Perthame: "(9), (10) are meaningful";
  the local integrability of `S` is the explicit form of this.)
* the notion is the one of Lions–Perthame and Calvez–Lam when `E` is finite-dimensional (there
  the extrema of `u(t,·) − φ` exist for suitable `φ`); it is stated for any complete real inner
  product space, where it may be weak.

## Main definitions

* `ReactionDiffusionLib.Viscosity.IsTimeMeasurableHJSubsolution`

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

/-- Viscosity subsolution of `∂ₜu + F(t, x, Dₓu) = 0` on `(0, T) × E`, for a Hamiltonian
`F(t, x, p)` that may depend only measurably on `t` (Lions–Perthame 1987, formulation (9),
localised in time). On every subinterval `(a, b) ⊆ (0, T)`, for every `φ ∈ C¹(E)` such that the
maximum `m(t)` of `u(t,·) − φ` is attained and `u(t,·) − φ < m(t)` outside a fixed ball, for
`t ∈ (a, b)`, the function `S(t) = inf_{y∈K(t)} F(t, y, ∇φ(y))` (`K(t)` the maximum points)
satisfies `m′ + S ≤ 0` in `𝒟′(a, b)`. -/
def IsTimeMeasurableHJSubsolution (F : ℝ → E → E → ℝ) (T : ℝ) (u : ℝ → E → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T →
  ∀ (φ : E → ℝ) (R : ℝ) (m S : ℝ → ℝ), ContDiff ℝ 1 φ →
    (∀ t ∈ Set.Ioo a b, IsGreatest (Set.range fun y => u t y - φ y) (m t)) →
    (∀ t ∈ Set.Ioo a b, ∀ y, R ≤ ‖y‖ → u t y - φ y < m t) →
    (∀ t ∈ Set.Ioo a b,
      IsGLB ((fun y => F t y (gradient φ y)) '' {y | u t y - φ y = m t}) (S t)) →
    LocallyIntegrableOn m (Set.Ioo a b) ∧ LocallyIntegrableOn S (Set.Ioo a b) ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo a b →
        (∀ t, 0 ≤ ψ t) → ∫ t, S t * ψ t ≤ ∫ t, m t * deriv ψ t

end ReactionDiffusionLib.Viscosity
