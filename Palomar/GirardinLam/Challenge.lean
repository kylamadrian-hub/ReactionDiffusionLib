/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousOn

/-!
# Girardin–Lam, Theorems 1.1–1.3: spreading of two competitors into open space

Statements of L. Girardin and K.-Y. Lam, *Invasion of open space by two competitors: spreading
properties of monostable two-species competition–diffusion systems*, Proc. London Math. Soc. (3)
119 (2019), no. 5, 1279–1335 (arXiv:1803.00454v5; page numbers below are those of arXiv v5),
Theorems 1.1(1)–(3), 1.2 and 1.3, for the Lotka–Volterra competition–diffusion system (1.1)
`∂ₜu − ∂ₓₓu = u(1 − u − av)`, `∂ₜv − d∂ₓₓv = rv(1 − v − bu)` on `(0, ∞) × ℝ`, with
`d, r > 0`, `0 < a < 1 < b`.

The definitions `ReactionDiffusionLib.Competition.IsC12On`,
`ReactionDiffusionLib.Competition.IsLVClassicalSolution`, `ReactionDiffusionLib.lvUStar` and
`ReactionDiffusionLib.lvVStar` below are, name for name and body for body, those of the library
ReactionDiffusionLib; Comparator checks that they are identical to the ones the proofs use. The
definitions `IsLVTravelingWave`, `fSpeed`, `fSpeedInv`, `cNlp` and `lambdaV` of the namespace
`GirardinLam2019` have the bodies of the library definitions
`ReactionDiffusionLib.IsLVTravelingWave`, `GirardinLam.fSpeed`, `GirardinLam.fSpeedInv`,
`GirardinLam.cNlp` and `GirardinLam.lambdaV`; they are defined here, and in the same order in
`Palomar.GirardinLam.Solution`, because their elaborated terms name auxiliary proofs (of
`Nat.AtLeastTwo` for the numerals) after the module that creates them, so a single-file copy of the
library's one-definition-per-file layout cannot be constant-for-constant identical. The library
theorems apply to them by unfolding. The theorem statements are those of the library's
`GirardinLam.thm1_1_i`, …, `GirardinLam.thm1_3`, text for text.

Conventions. A solution of (1.1) is a bounded classical solution (`IsLVClassicalSolution`).
`lim_{t→∞} sup_{x ∈ A(t)} |g(t, x)| = 0` is written
`∀ η > 0, ∀ᶠ t in atTop, ∀ x ∈ A(t), |g t x| ≤ η`. The minimal wave speed `c_LLW` is not
introduced as an object: each hypothesis or conclusion involving it is stated through the speeds
of nonnegative traveling waves (`IsLVTravelingWave` with `U, V ≥ 0`), since `c_LLW` is their
infimum.
-/

@[expose] public section

namespace ReactionDiffusionLib.Competition

/-- **Classical `C^{1,2}` regularity on `Q`** (used for open `Q ⊆ ℝ × ℝ`; time first): at every
`(t, x) ∈ Q` the partial derivatives `∂ₜw`, `∂ₓw`, `∂ₓₓw` exist (`deriv` paired with
differentiability), and `w`, `∂ₜw`, `∂ₓw`, `∂ₓₓw` are continuous on `Q`. -/
def IsC12On (w : ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ Q, DifferentiableAt ℝ (fun s => w s p.2) p.1 ∧ DifferentiableAt ℝ (w p.1) p.2 ∧
      DifferentiableAt ℝ (deriv (w p.1)) p.2) ∧
    ContinuousOn (Function.uncurry w) Q ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => w s p.2) p.1) Q ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (w p.1) p.2) Q ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (w p.1)) p.2) Q

/-- **Bounded classical solution of the competition–diffusion system (1.1)** of Girardin–Lam (p. 2)
with data `(u₀, v₀)`: `u`, `v` are continuous on `[0,+∞) × ℝ`, of class `C^{1,2}` on `(0,+∞) × ℝ`,
bounded on `[0,+∞) × ℝ`, take the initial values `u(0,·) = u₀`, `v(0,·) = v₀`, and satisfy
`∂ₜu − ∂ₓₓu = u(1 − u − av)`, `∂ₜv − d∂ₓₓv = rv(1 − v − bu)` at every point of `(0,+∞) × ℝ`. No sign
or range condition on the parameters or the data is built in. -/
def IsLVClassicalSolution (d r a b : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.Ici 0 ×ˢ Set.univ) ∧
    ContinuousOn (Function.uncurry v) (Set.Ici 0 ×ˢ Set.univ) ∧
    IsC12On u (Set.Ioi 0 ×ˢ Set.univ) ∧ IsC12On v (Set.Ioi 0 ×ˢ Set.univ) ∧
    (∃ M : ℝ, ∀ t, 0 ≤ t → ∀ x, |u t x| ≤ M ∧ |v t x| ≤ M) ∧
    (∀ x, u 0 x = u₀ x ∧ v 0 x = v₀ x) ∧
    ∀ t, 0 < t → ∀ x,
      deriv (fun s => u s x) t - deriv (deriv (u t)) x = u t x * (1 - u t x - a * v t x) ∧
        deriv (fun s => v s x) t - d * deriv (deriv (v t)) x =
          r * v t x * (1 - v t x - b * u t x)

end ReactionDiffusionLib.Competition

namespace ReactionDiffusionLib

/-- First component of the state `(u⋆, v⋆)`: `1` if `b ≥ 1`, `(1 − a)/(1 − ab)` if `b < 1`. -/
noncomputable def lvUStar (a b : ℝ) : ℝ := if 1 ≤ b then 1 else (1 - a) / (1 - a * b)

/-- Second component of the state `(u⋆, v⋆)`: `0` if `b ≥ 1`, `(1 − b)/(1 − ab)` if `b < 1`. -/
noncomputable def lvVStar (a b : ℝ) : ℝ := if 1 ≤ b then 0 else (1 - b) / (1 - a * b)

end ReactionDiffusionLib

namespace GirardinLam2019

open Filter Topology ReactionDiffusionLib ReactionDiffusionLib.Competition

/-- A `C²` travelling wave of speed `c` of the Lotka–Volterra competition system:
`U'' + cU' + U(1 − U − aV) = 0`, `dV'' + cV' + rV(1 − V − bU) = 0`, connecting
`(u⋆, v⋆)` at `−∞` to `(0, 1)` at `+∞`. -/
def IsLVTravelingWave (d r a b c : ℝ) (U V : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
    (∀ ξ, deriv (deriv U) ξ + c * deriv U ξ + U ξ * (1 - U ξ - a * V ξ) = 0) ∧
    (∀ ξ, d * deriv (deriv V) ξ + c * deriv V ξ + r * V ξ * (1 - V ξ - b * U ξ) = 0) ∧
    Tendsto U atBot (𝓝 (lvUStar a b)) ∧ Tendsto V atBot (𝓝 (lvVStar a b)) ∧
    Tendsto U atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 1)

/-- **The function `f` of (1.3)** (p. 5): `f(c) = c − √(c² − 4(1 − a)) + 2√a`. Total function of
`c`; the paper's domain is `c ≥ 2√(1 − a)` (for smaller `c` the Mathlib square root returns `0`;
every use in the theorems is at `c ≥ c_LLW ≥ 2√(1 − a)`). -/
noncomputable def fSpeed (a c : ℝ) : ℝ :=
  c - Real.sqrt (c ^ 2 - 4 * (1 - a)) + 2 * Real.sqrt a

/-- **The inverse `f⁻¹` of (1.3)** (p. 5), by the printed formula
`f⁻¹(c̃) = c̃/2 − √a + 2(1 − a)/(c̃ − 2√a)`; the paper's domain is `c̃ ∈ (2√a, 2(√(1 − a) + √a)]`
(at `c̃ = 2√a` the Lean division returns `0`; it is used only at `c̃ = 2√(rd) ≥ 2 > 2√a`). -/
noncomputable def fSpeedInv (a c : ℝ) : ℝ :=
  c / 2 - Real.sqrt a + 2 * (1 - a) / (c - 2 * Real.sqrt a)

/-- **`c_nlp = f⁻¹(2√(rd))`** (Theorem 1.1(2), p. 6). The printed closed form is part of the
conclusion of `thm1_1_ii`. -/
noncomputable def cNlp (d r a : ℝ) : ℝ :=
  fSpeedInv a (2 * Real.sqrt (r * d))

/-- **`λ_v(c) = (c − √(c² − 4rd))/(2d)`** (p. 6). Total function of `c`; the paper's domain is
`c ≥ 2√(rd)`, and it is used (Theorem 1.2) only there. -/
noncomputable def lambdaV (d r c : ℝ) : ℝ :=
  (c - Real.sqrt (c ^ 2 - 4 * r * d)) / (2 * d)

/-- **Girardin–Lam, Theorem 1.1(1)** (pp. 5–6). Standing assumptions of (1.1): `d > 0`, `a ∈ (0,1)`,
`b > 1`, `r > 0`. Each `lim_{t→+∞} sup_{x ∈ A(t)} |g(t,x)| = 0` is written
`∀ η > 0, eventually in t, ∀ x ∈ A(t), |g(t,x)| ≤ η`. -/
theorem thm1_1_i {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hu₀supp : ∃ x₀ : ℝ, tsupport u₀ ⊆ Set.Iic x₀)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) (hv₀ne : v₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hrd : 2 * Real.sqrt (r * d) < 2) :
    (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → |v t x| ≤ η) ∧
      (∀ ε, 0 < ε → ε < 2 → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < (2 - ε) * t →
        |u t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 + ε) * t < x → |u t x| ≤ η) := by
  sorry

/-- **Girardin–Lam, Theorem 1.1(2)** (p. 6). The minimal wave speed `c_LLW` is not introduced as an
object: writing `W` for the set of speeds of nonnegative traveling waves (`IsLVTravelingWave` with
`U, V ≥ 0`), `c_LLW = inf W`, and the case hypothesis `2√(rd) ∈ (2, f(c_LLW))` is expressed as
`2 < 2√(rd) < 2(√(1−a) + √a)` (the range of `f`) together with "some nonnegative wave has a speed
`c' < c_nlp`", i.e. `c_LLW < c_nlp = f⁻¹(2√(rd))`; this is equivalent because `f` is a decreasing
bijection onto its range. The printed "`c_nlp = … ∈ (c_LLW, 2)`" gives the closed form and
`c_nlp < 2` in the conclusion (`c_LLW < c_nlp` is the hypothesis `hNP`). -/
theorem thm1_1_ii {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hu₀supp : ∃ x₀ : ℝ, tsupport u₀ ⊆ Set.Iic x₀)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) (hv₀ne : v₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hrd₁ : 2 < 2 * Real.sqrt (r * d))
    (hrd₂ : 2 * Real.sqrt (r * d) < 2 * (Real.sqrt (1 - a) + Real.sqrt a))
    (hNP : ∃ c' < cNlp d r a, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) :
    cNlp d r a = Real.sqrt (r * d) - Real.sqrt a + (1 - a) / (Real.sqrt (r * d) - Real.sqrt a) ∧
      cNlp d r a < 2 ∧
      (∀ ε, 0 < ε → ε < cNlp d r a → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x →
        x < (cNlp d r a - ε) * t → |u t x - 1| + |v t x| ≤ η) ∧
      (∀ ε, 0 < ε → ε < (2 * Real.sqrt (r * d) - cNlp d r a) / 2 → ∀ η > (0 : ℝ),
        ∀ᶠ t in atTop, ∀ x, (cNlp d r a + ε) * t < x → x < (2 * Real.sqrt (r * d) - ε) * t →
        |u t x| + |v t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 * Real.sqrt (r * d) + ε) * t < x →
        |u t x| + |v t x| ≤ η) := by
  sorry

/-- **Girardin–Lam, Theorem 1.1(3)** (p. 6). The minimal wave speed `c_LLW` is not introduced as an
object: writing `W` for the set of speeds of nonnegative traveling waves (`IsLVTravelingWave` with
`U, V ≥ 0`), `c_LLW = inf W`, and the case hypothesis `2√(rd) ≥ f(c_LLW)` is expressed as
`2√(rd) ≥ 2` and either `2√(rd) ≥ 2(√(1−a) + √a)` (then `f(c_LLW) ≤ max f ≤ 2√(rd)`) or every
nonnegative wave has speed `≥ c_nlp = f⁻¹(2√(rd))` (i.e. `c_LLW ≥ f⁻¹(2√(rd))`). The hypothesis
`hrd₁` follows from the printed one because `c_LLW ≤ 2`, and it excludes the junk value of `f⁻¹`
(`cNlp = 0` at `rd = a`). The limits at `(c_LLW ∓ ε)t` are stated for every `c₀ > 0` such that some
`c₁ > c₀` is at most every nonnegative wave speed (that is, `c₀ < c_LLW = inf W`, whether or not the
infimum is attained), and for every `c₀` above some nonnegative wave speed (`c₀ > c_LLW`) with an
independent `ε > 0` on the right (equivalent to the printed coupled range). -/
theorem thm1_1_iii {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hu₀supp : ∃ x₀ : ℝ, tsupport u₀ ⊆ Set.Iic x₀)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) (hv₀ne : v₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hrd₁ : 2 ≤ 2 * Real.sqrt (r * d))
    (hrd₂ : 2 * (Real.sqrt (1 - a) + Real.sqrt a) ≤ 2 * Real.sqrt (r * d) ∨
      ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V → (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) →
        cNlp d r a ≤ c') :
    (∀ c₀ > (0 : ℝ), (∃ c₁ > c₀, ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V →
        (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) → c₁ ≤ c') →
        ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < c₀ * t → |u t x - 1| + |v t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' < c₀, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
          ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) →
        ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
          x < (2 * Real.sqrt (r * d) - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 * Real.sqrt (r * d) + ε) * t < x →
        |u t x| + |v t x| ≤ η) := by
  sorry

/-- **Girardin–Lam, Theorem 1.2** (p. 7). The minimal wave speed `c_LLW` is not introduced as an
object: writing `W` for the set of speeds of nonnegative traveling waves (`IsLVTravelingWave` with
`U, V ≥ 0`), `c_LLW = inf W`, and `c₂ ≥ c_LLW` is expressed as: for every `c'' > c₂` some
nonnegative wave has a speed `< c''`. "`(u, v)` a solution of (1.1)": a bounded classical solution
with data `u₀, v₀ ∈ C(ℝ, [0,1])`; the standing assumption `u₀, v₀ ≠ 0` of (1.1) is not needed (the
Discussion, p. 47, applies the theorem with `v₀ = 0`). The supremum defining `c₂` is `IsLUB` (false
for an empty or unbounded set, as `sup = c₂ ∈ ℝ` requires). In (2), `c₁ ≥ inf T` is written
`∀ c' > c₁, ∃ c ∈ T, c < c'` (false for `T = ∅`, where `inf T = +∞`). -/
theorem thm1_2 {d r a b c₁ c₂ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hc₁ : 2 * Real.sqrt (r * d) ≤ c₁) (hc₂₁ : c₂ ≤ c₁)
    (hc₂ : ∀ c'' > c₂, ∃ c' < c'', ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hspeed : IsLUB {c : ℝ | 0 < c ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x ≤ c * t →
      |u t x - 1| + |v t x| ≤ η} c₂)
    (hv : (∃ M : ℝ, ∀ x, |v 0 x * Real.exp (lambdaV d r c₁ * x)| ≤ M) ∨
      ∀ c' > c₁, ∃ c : ℝ, (0 < c ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c * t ≤ x →
        |v t x| ≤ η) ∧ c < c') :
    fSpeed a c₂ ≤ c₁ := by
  sorry

/-- **Girardin–Lam, Theorem 1.3** (p. 7). The hypothesis `c₂ > c_LLW` (`c_LLW` the infimum of the
speeds of nonnegative traveling waves) is expressed as: some nonnegative wave has a speed `c' < c₂`.
The data are continuous, `[0,1]`-valued and nonzero (standing assumption of (1.1)); the conclusion
holds for every bounded classical solution with these data (existence of the solution is
proved separately and is not part of the statement). -/
theorem thm1_3 {d r a b c₁ c₂ : ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hc₁ : 2 * Real.sqrt (r * d) < c₁) (hc₂₁ : c₂ < c₁)
    (hc₂ : ∃ c' < c₂, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hf : fSpeed a c₂ < c₁) :
    ∃ u₀ v₀ : ℝ → ℝ, Continuous u₀ ∧ Continuous v₀ ∧
      (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1 ∧ v₀ x ∈ Set.Icc (0 : ℝ) 1) ∧ u₀ ≠ 0 ∧ v₀ ≠ 0 ∧
      ∀ u v : ℝ → ℝ → ℝ, IsLVClassicalSolution d r a b u₀ v₀ u v →
        (∀ ε, 0 < ε → ε < c₂ → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < (c₂ - ε) * t →
          |u t x - 1| + |v t x| ≤ η) ∧
        (∀ ε, 0 < ε → ε < (c₁ - c₂) / 2 → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
          (c₂ + ε) * t < x → x < (c₁ - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
        (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₁ + ε) * t < x →
          |u t x| + |v t x| ≤ η) := by
  sorry

end GirardinLam2019

end
