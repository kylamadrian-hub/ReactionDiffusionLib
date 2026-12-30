/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Liu–Liu–Lam I–III: spreading of two and three competing species

Statements of three papers by Q. Liu, S. Liu and K.-Y. Lam on the asymptotic spreading of
competing species with several fronts:

* I. *Asymptotic spreading of interacting species with multiple fronts I: a geometric optics
  approach*, arXiv:1908.05025v2 (Discrete Contin. Dyn. Syst. 40 (2020), 3683–3714),
  Theorems 1.3 and 1.4;
* II. *Asymptotic spreading of interacting species with multiple fronts II: exponentially decaying
  initial data*, arXiv:1908.05026v3 (J. Differential Equations 303 (2021), 407–455),
  Theorems 1.3 and 1.5;
* III. *Stacked invasion waves in a competition–diffusion model with three species*,
  arXiv:1910.04217v2 (J. Differential Equations 271 (2021), 665–718), Theorems 1.2, A, B and C.
  The published version of III omits Theorem C (the explicit formula for `s_nlp`).

Numbers and pages are those of the arXiv versions. I and II concern the two-species system
`∂ₜu − ∂ₓₓu = u(1 − u − av)`, `∂ₜv − d∂ₓₓv = rv(1 − bu − v)` with `0 < a, b < 1`; III concerns
the three-species system (1.1) of III.

All definitions are restated here, in the namespace `LiuLiuLam2019` and its subnamespaces `I`,
`II`, `III`, and in the same order in `Palomar.LiuLiuLam.Solution`. Their bodies are those of the
library ReactionDiffusionLib (`ReactionDiffusionLib.Competition.IsC12On`,
`ReactionDiffusionLib.Competition.IsLVClassicalSolution`,
`ReactionDiffusionLib.Competition.IsLVnClassicalSolution`,
`ReactionDiffusionLib.Competition.IsLVWaveConnecting`, `ReactionDiffusionLib.IsLVTravelingWave`,
`ReactionDiffusionLib.lvUStar`, `ReactionDiffusionLib.lvVStar`,
`ReactionDiffusionLib.Spreading.upperSpeedSet`, `ReactionDiffusionLib.Spreading.lowerSpeedSet`,
`ReactionDiffusionLib.Viscosity.IsSpeedVISolution` and the definitions of `LiuLiuLam.I`,
`LiuLiuLam.II`, `LiuLiuLam.III`), with references to library names replaced by the names of
this file. They are restated rather than reused because their elaborated terms name auxiliary
proofs after the module that creates them, so a single-file copy of the library's
one-definition-per-file layout cannot be constant-for-constant identical to it. The library
theorems apply to them by unfolding. The theorem statements are those of the library's
`LiuLiuLam.I.thm1_3`, …, `LiuLiuLam.III.thmC`, text for text.

Conventions. A solution is a bounded classical solution. `lim_{t→∞} sup_{x ∈ A(t)} |g(t, x)| = 0`
is written `∀ η > 0, ∀ᶠ t in atTop, ∀ x ∈ A(t), |g t x| ≤ η`. Minimal wave speeds (`c_LLW`,
`c̃_LLW`, `ĉ_LLW`) and the maximal and minimal spreading speeds `c̄₃`, `c̲₃` are not introduced as
numbers: each statement involving them is written through the sets of speeds whose infimum or
supremum they are (`llwSpeeds`, `llwTildeSpeeds`, `hatLlwSpeeds`, `llwSpeeds3`,
`upperSpeedSet`, `lowerSpeedSet`). `ρ_nlp` is not introduced as an object: the statements
quantify over all solutions `ρ` of (1.9) (`IsRhoNlp`), and Theorem C asserts that one exists.
Theorem C carries the hypothesis `σ₃(λ) < c₂` of Definition 1.4(i) of III, the setting of
Theorem A, in which Theorem C is used.
-/

@[expose] public section

namespace LiuLiuLam2019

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

end LiuLiuLam2019

namespace LiuLiuLam2019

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

end LiuLiuLam2019

namespace LiuLiuLam2019.I

/-- **Hypothesis `(H_∞)`** (p. 2): `u₀, v₀` continuous with values in `[0,1]`; there are
`θ₀ > 0`, `x₀ > 0` with `θ₀ ≤ u₀ ≤ 1` on `(−∞, 0]` and `u₀ = 0` on `[x₀, ∞)`; `v₀ ≢ 0` has
compact support. -/
def SatisfiesHInfty (u₀ v₀ : ℝ → ℝ) : Prop :=
  Continuous u₀ ∧ (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) ∧
    Continuous v₀ ∧ (∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∃ θ₀ > (0 : ℝ), ∃ x₀ > (0 : ℝ), (∀ x ≤ 0, θ₀ ≤ u₀ x ∧ u₀ x ≤ 1) ∧ ∀ x ≥ x₀, u₀ x = 0) ∧
    v₀ ≠ 0 ∧ HasCompactSupport v₀

end LiuLiuLam2019.I

namespace LiuLiuLam2019.I

/-- **`c_nlp`** ((4), p. 4): `√(dr) − √a + (1 − a)/(√(dr) − √a)` if `√(dr) ≤ √a + √(1 − a)`,
`2√(1 − a)` otherwise. Used for `dr > 1 > a`, where `√(dr) − √a > 0` (no division by zero). -/
noncomputable def cNlp (d r a : ℝ) : ℝ :=
  if Real.sqrt (d * r) ≤ Real.sqrt a + Real.sqrt (1 - a) then
    Real.sqrt (d * r) - Real.sqrt a + (1 - a) / (Real.sqrt (d * r) - Real.sqrt a)
  else 2 * Real.sqrt (1 - a)

end LiuLiuLam2019.I

namespace LiuLiuLam2019

/-- First component of the state `(u⋆, v⋆)`: `1` if `b ≥ 1`, `(1 − a)/(1 − ab)` if `b < 1`. -/
noncomputable def lvUStar (a b : ℝ) : ℝ := if 1 ≤ b then 1 else (1 - a) / (1 - a * b)

end LiuLiuLam2019

namespace LiuLiuLam2019

/-- Second component of the state `(u⋆, v⋆)`: `0` if `b ≥ 1`, `(1 − b)/(1 − ab)` if `b < 1`. -/
noncomputable def lvVStar (a b : ℝ) : ℝ := if 1 ≤ b then 0 else (1 - b) / (1 - a * b)

end LiuLiuLam2019

namespace LiuLiuLam2019

open Filter Topology

/-- A `C²` travelling wave of speed `c` of the Lotka–Volterra competition system:
`U'' + cU' + U(1 − U − aV) = 0`, `dV'' + cV' + rV(1 − V − bU) = 0`, connecting
`(u⋆, v⋆)` at `−∞` to `(0, 1)` at `+∞`. -/
def IsLVTravelingWave (d r a b c : ℝ) (U V : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
    (∀ ξ, deriv (deriv U) ξ + c * deriv U ξ + U ξ * (1 - U ξ - a * V ξ) = 0) ∧
    (∀ ξ, d * deriv (deriv V) ξ + c * deriv V ξ + r * V ξ * (1 - V ξ - b * U ξ) = 0) ∧
    Tendsto U atBot (𝓝 (lvUStar a b)) ∧ Tendsto V atBot (𝓝 (lvVStar a b)) ∧
    Tendsto U atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 1)

end LiuLiuLam2019

namespace LiuLiuLam2019.I

/-- **Speeds of nonnegative waves `(k₁, k₂) → (0, 1)`**: the `c` for which
`IsLVTravelingWave d r a b c U V` holds for some `U, V ≥ 0`. For `0 < a, b < 1`, `c_LLW` is the
infimum of this set. -/
def llwSpeeds (d r a b : ℝ) : Set ℝ :=
  {c | ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ}

end LiuLiuLam2019.I

namespace LiuLiuLam2019

open Filter Topology

/-- **Traveling wave of speed `c` from `E⁻` to `E⁺`** of the two-species Lotka–Volterra system with
diffusion rates `d₁, d₂`, growth rates `r₁, r₂`, carrying capacities `κ₁, κ₂` and competition
coefficients `a₁, a₂`: `U, V ∈ C²`, `d₁U'' + cU' + r₁U(κ₁ − U − a₁V) = 0`,
`d₂V'' + cV' + r₂V(κ₂ − a₂U − V) = 0`, `(U, V)(−∞) = E⁻`, `(U, V)(+∞) = E⁺`. No sign condition. -/
def IsLVWaveConnecting (d₁ d₂ r₁ r₂ κ₁ κ₂ a₁ a₂ c : ℝ) (Eminus Eplus : ℝ × ℝ)
    (U V : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
    (∀ ξ, d₁ * deriv (deriv U) ξ + c * deriv U ξ + r₁ * U ξ * (κ₁ - U ξ - a₁ * V ξ) = 0) ∧
    (∀ ξ, d₂ * deriv (deriv V) ξ + c * deriv V ξ + r₂ * V ξ * (κ₂ - a₂ * U ξ - V ξ) = 0) ∧
    Tendsto U atBot (𝓝 Eminus.1) ∧ Tendsto V atBot (𝓝 Eminus.2) ∧
    Tendsto U atTop (𝓝 Eplus.1) ∧ Tendsto V atTop (𝓝 Eplus.2)

end LiuLiuLam2019

namespace LiuLiuLam2019.I

/-- **Speeds of nonnegative waves `(k₁, k₂) → (1, 0)`** of `∂ₜu − ∂ₓₓu = u(1 − u − av)`,
`∂ₜv − d∂ₓₓv = rv(1 − bu − v)`, `k₁ = (1 − a)/(1 − ab)`, `k₂ = (1 − b)/(1 − ab)`. For
`0 < a, b < 1`, `c̃_LLW` is the infimum of this set. -/
def llwTildeSpeeds (d r a b : ℝ) : Set ℝ :=
  {c | ∃ U V : ℝ → ℝ,
    IsLVWaveConnecting 1 d 1 r 1 1 a b c ((1 - a) / (1 - a * b), (1 - b) / (1 - a * b)) (1, 0)
      U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ}

end LiuLiuLam2019.I

namespace LiuLiuLam2019.II

open Filter

/-- **`g(x) ∼ e^{−ℓx}` at `+∞`** (p. 5): `0 < liminf_{x→∞} e^{ℓx}g(x)` and
`limsup_{x→∞} e^{ℓx}g(x) < ∞`, written (equivalently) as: there are `0 < m ≤ M` with
`m ≤ e^{ℓx}g(x) ≤ M` for all large `x`. -/
def simExpAtTop (g : ℝ → ℝ) (ℓ : ℝ) : Prop :=
  ∃ m M : ℝ, 0 < m ∧ ∀ᶠ x in atTop, m ≤ Real.exp (ℓ * x) * g x ∧ Real.exp (ℓ * x) * g x ≤ M

end LiuLiuLam2019.II

namespace LiuLiuLam2019.II

open Filter

/-- **`g(x) ∼ e^{ℓx}` at `−∞`** (p. 5): `0 < liminf_{x→−∞} e^{−ℓx}g(x)` and
`limsup_{x→−∞} e^{−ℓx}g(x) < ∞`, i.e. there are `0 < m ≤ M` with `m ≤ e^{−ℓx}g(x) ≤ M` for all
sufficiently negative `x`. -/
def simExpAtBot (g : ℝ → ℝ) (ℓ : ℝ) : Prop :=
  ∃ m M : ℝ, 0 < m ∧
    ∀ᶠ x in atBot, m ≤ Real.exp (-(ℓ * x)) * g x ∧ Real.exp (-(ℓ * x)) * g x ≤ M

end LiuLiuLam2019.II

namespace LiuLiuLam2019.II

/-- **Hypothesis `(H_λ)` with rates `λ_u = lu`, `λ_v⁺ = lvp`, `λ_v⁻ = lvm`** (p. 5): `u₀, v₀`
continuous, with values in `[0,1]`, strictly positive; `lu, lvp, lvm > 0`; some `θ₀ > 0` has
`u₀ ≥ θ₀` on `(−∞, 0]`; `u₀ ∼ e^{−lu·x}` at `+∞`, `v₀ ∼ e^{lvm·x}` at `−∞`, `v₀ ∼ e^{−lvp·x}` at
`+∞`. -/
def SatisfiesHLambda (lu lvp lvm : ℝ) (u₀ v₀ : ℝ → ℝ) : Prop :=
  Continuous u₀ ∧ (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) ∧
    Continuous v₀ ∧ (∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x, 0 < u₀ x ∧ 0 < v₀ x) ∧ 0 < lu ∧ 0 < lvp ∧ 0 < lvm ∧
    (∃ θ₀ > (0 : ℝ), ∀ x ≤ 0, θ₀ ≤ u₀ x) ∧
    simExpAtTop u₀ lu ∧ simExpAtBot v₀ lvm ∧ simExpAtTop v₀ lvp

end LiuLiuLam2019.II

namespace LiuLiuLam2019.II

/-- **`σ₁ = d(λ_v⁺ ∧ √(r/d)) + r/(λ_v⁺ ∧ √(r/d))`** ((1.3), p. 5; `lvp = λ_v⁺ > 0`, `d, r > 0`). -/
noncomputable def sigma1 (d r lvp : ℝ) : ℝ :=
  d * min lvp (Real.sqrt (r / d)) + r / min lvp (Real.sqrt (r / d))

end LiuLiuLam2019.II

namespace LiuLiuLam2019.II

/-- **`σ₂ = (λ_u ∧ 1) + 1/(λ_u ∧ 1)`** ((1.3), p. 5; `lu = λ_u > 0`). -/
noncomputable def sigma2 (lu : ℝ) : ℝ :=
  min lu 1 + 1 / min lu 1

end LiuLiuLam2019.II

namespace LiuLiuLam2019.II

/-- **`σ₃ = d(λ_v⁻ ∧ √(r(1−b)/d)) + r(1−b)/(λ_v⁻ ∧ √(r(1−b)/d))`** ((1.3), p. 5;
`lvm = λ_v⁻ > 0`, `d, r > 0`, `b < 1`). -/
noncomputable def sigma3 (d r b lvm : ℝ) : ℝ :=
  d * min lvm (Real.sqrt (r * (1 - b) / d)) + r * (1 - b) / min lvm (Real.sqrt (r * (1 - b) / d))

end LiuLiuLam2019.II

namespace LiuLiuLam2019.II

/-- **`λ̃_nlp = (σ₁ − √((σ₁ − 2λ_u)² + 4a))/2`** ((1.7), p. 6). -/
noncomputable def lambdaTildeNlp (a σ₁ lu : ℝ) : ℝ :=
  (σ₁ - Real.sqrt ((σ₁ - 2 * lu) ^ 2 + 4 * a)) / 2

end LiuLiuLam2019.II

namespace LiuLiuLam2019.II

/-- **`ĉ_nlp`** ((1.6), p. 6), as a function of `a`, `σ₁` and `λ_u = lu`. Used for `σ₁ > σ₂`, where
`σ₁/2 − √a > 0` and `λ̃_nlp > 0` (no division by zero; see the theorem docstring). -/
noncomputable def cHatNlp (a σ₁ lu : ℝ) : ℝ :=
  if σ₁ < 2 * lu ∧ σ₁ ≤ 2 * (Real.sqrt a + Real.sqrt (1 - a)) then
    σ₁ / 2 - Real.sqrt a + (1 - a) / (σ₁ / 2 - Real.sqrt a)
  else if 2 * lu ≤ σ₁ ∧ lambdaTildeNlp a σ₁ lu ≤ Real.sqrt (1 - a) then
    lambdaTildeNlp a σ₁ lu + (1 - a) / lambdaTildeNlp a σ₁ lu
  else 2 * Real.sqrt (1 - a)

end LiuLiuLam2019.II

namespace LiuLiuLam2019

/-- **Bounded classical solution of the `n`-species competition–diffusion system** with data `u₀`:
each `uᵢ` is continuous on `[0,∞) × ℝ`, of class `C^{1,2}` on `(0,∞) × ℝ`, bounded on
`[0,∞) × ℝ`, takes the initial value `uᵢ(0,·) = u₀ᵢ`, and satisfies
`∂ₜuᵢ − dᵢ∂ₓₓuᵢ = rᵢuᵢ(1 − Σⱼ Aᵢⱼuⱼ)` at every point of `(0,∞) × ℝ`. No sign or range condition on
the parameters or the data is built in. -/
def IsLVnClassicalSolution {n : ℕ} (d r : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (u₀ : Fin n → ℝ → ℝ) (u : Fin n → ℝ → ℝ → ℝ) : Prop :=
  ∀ i : Fin n,
    ContinuousOn (Function.uncurry (u i)) (Set.Ici 0 ×ˢ Set.univ) ∧
      IsC12On (u i) (Set.Ioi 0 ×ˢ Set.univ) ∧
      (∃ M : ℝ, ∀ t, 0 ≤ t → ∀ x, |u i t x| ≤ M) ∧
      (∀ x, u i 0 x = u₀ i x) ∧
      ∀ t, 0 < t → ∀ x,
        deriv (fun s => u i s x) t - d i * deriv (deriv (u i t)) x =
          r i * u i t x * (1 - ∑ j, A i j * u j t x)

end LiuLiuLam2019

namespace LiuLiuLam2019.III

/-- **Bounded classical solution of (1.1)** (p. 1). Species are indexed by `Fin 3`: `u 0, u 1, u 2`
are `u₁, u₂, u₃` (and `u₀ 0, u₀ 1, u₀ 2` the data `u_{1,0}, u_{2,0}, u_{3,0}`). -/
def IsSolution (d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ) (u₀ : Fin 3 → ℝ → ℝ)
    (u : Fin 3 → ℝ → ℝ → ℝ) : Prop :=
  IsLVnClassicalSolution ![d₁, 1, d₃] ![r₁, 1, r₃]
    ![![1, a₁₂, a₁₃], ![a₂₁, 1, a₂₃], ![a₃₁, a₃₂, 1]] u₀ u

end LiuLiuLam2019.III

namespace LiuLiuLam2019.III

open scoped ENNReal

/-- **`(H_λ)` for `λ = lam ∈ (0,∞]`** (p. 3): for `lam = ∞` it is `(H_∞)` (all three data
continuous, `[0,1]`-valued, `≢ 0`, compactly supported); for finite `lam` the first two data are as
in `(H_∞)` and `u_{3,0}` is continuous, `[0,1]`-valued, strictly positive and `∼ e^{−lam·x}` at
`+∞`. -/
def SatisfiesH (lam : ℝ≥0∞) (u₀ : Fin 3 → ℝ → ℝ) : Prop :=
  (∀ i, Continuous (u₀ i) ∧ ∀ x, u₀ i x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ i : Fin 3, i ≠ 2 → u₀ i ≠ 0 ∧ HasCompactSupport (u₀ i)) ∧
    if lam = ∞ then u₀ 2 ≠ 0 ∧ HasCompactSupport (u₀ 2)
    else (∀ x, 0 < u₀ 2 x) ∧ LiuLiuLam2019.II.simExpAtTop (u₀ 2) lam.toReal

end LiuLiuLam2019.III

namespace LiuLiuLam2019.III

open scoped ENNReal

/-- **`σ₃(λ)`** ((1.7), p. 4) for `λ = lam ∈ (0,∞]`: `d₃λ + r₃/λ` if `λ < √(r₃/d₃)`, else
`2√(d₃r₃)`. -/
noncomputable def sigma3 (d₃ r₃ : ℝ) (lam : ℝ≥0∞) : ℝ :=
  if lam < ENNReal.ofReal (Real.sqrt (r₃ / d₃)) then d₃ * lam.toReal + r₃ / lam.toReal
  else 2 * Real.sqrt (d₃ * r₃)

end LiuLiuLam2019.III

namespace LiuLiuLam2019

open Filter

/-- **The set whose infimum is the maximal spreading speed `c̄`**:
`{c > 0 | limsup_{t→∞} sup_{x>ct} w(t,x) ≤ 0}` (for `w ≥ 0`: `= 0`). -/
def upperSpeedSet (w : ℝ → ℝ → ℝ) : Set ℝ :=
  {c | 0 < c ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c * t < x → w t x ≤ η}

end LiuLiuLam2019

namespace LiuLiuLam2019.III

open Filter
open scoped ENNReal

/-- **`(H_{c₁,c₂,λ})`** (Definition 1.4, p. 4) for `λ = lam`, data `u₀` and solution `u`
(`u 0, u 1, u 2 = u₁, u₂, u₃`): `c₁ > c₂ > σ₃(λ)`, `(H_λ)`, and (1.8).
`c̄₃ = inf upperSpeedSet (u 2)` is not introduced as a number: `c₀ > c̄₃` is
`∃ c' ∈ upperSpeedSet (u 2), c' < c₀`. Limits for every `ε > 0` (equivalent to "each small `η > 0`")
and every admissible `c₀`. -/
def SatisfiesHc1c2 (d₃ r₃ c₁ c₂ : ℝ) (lam : ℝ≥0∞) (u₀ : Fin 3 → ℝ → ℝ)
    (u : Fin 3 → ℝ → ℝ → ℝ) : Prop :=
  (c₂ < c₁ ∧ sigma3 d₃ r₃ lam < c₂) ∧ SatisfiesH lam u₀ ∧
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₁ + ε) * t < x →
      |u 0 t x| + |u 1 t x| ≤ η) ∧
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₂ + ε) * t < x →
      x < (c₁ - ε) * t → |u 0 t x - 1| + |u 1 t x| ≤ η) ∧
    (∀ c₀ : ℝ, (∃ c' ∈ upperSpeedSet (u 2), c' < c₀) → ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ),
      ∀ᶠ t in atTop, ∀ x, c₀ * t < x → x < (c₂ - ε) * t → |u 0 t x| + |u 1 t x - 1| ≤ η) ∧
    (∀ c₀ : ℝ, (∃ c' ∈ upperSpeedSet (u 2), c' < c₀) → ∀ η > (0 : ℝ),
      ∀ᶠ t in atTop, ∀ x, c₀ * t < x → |u 2 t x| ≤ η)

end LiuLiuLam2019.III

namespace LiuLiuLam2019.III

/-- **`ŝ_nlp(c₁)`** ((1.6), p. 3). Used for `c₁ = 2√(d₁r₁) > 2 > 2√a₂₁` (nonzero denominator). -/
noncomputable def sHatNlp (a₂₁ c₁ : ℝ) : ℝ :=
  if c₁ ≤ 2 * (Real.sqrt a₂₁ + Real.sqrt (1 - a₂₁)) then
    c₁ / 2 - Real.sqrt a₂₁ + (1 - a₂₁) / (c₁ / 2 - Real.sqrt a₂₁)
  else 2 * Real.sqrt (1 - a₂₁)

end LiuLiuLam2019.III

namespace LiuLiuLam2019.III

/-- **Speeds of nonnegative waves of (1.3) connecting `(u₁, u₂) = (1, 0)` (ahead) to `(0, 1)`
(behind)**; `ĉ_LLW` is the infimum of this set. -/
def hatLlwSpeeds (d₁ r₁ a₁₂ a₂₁ : ℝ) : Set ℝ :=
  {c | ∃ U V : ℝ → ℝ, IsLVTravelingWave d₁ r₁ a₂₁ a₁₂ c U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ}

end LiuLiuLam2019.III

namespace LiuLiuLam2019

open Filter Topology

/-- **Viscosity solution of `min{ρ − sρ' + d|ρ'|² + R(s), ρ} = 0` on `Ω`**: `R` is bounded near
every point of `Ω` ("we will henceforth assume that the function `R̂(s)` is bounded …");
(super-solution) `ρ` is lower semicontinuous on `Ω`, `ρ ≥ 0` on `Ω`, and for every `φ ∈ C¹` and
every strict local minimum point `s₀ ∈ Ω` of `ρ − φ`,
`ρ(s₀) − s₀φ'(s₀) + d|φ'(s₀)|² + R*(s₀) ≥ 0`; (sub-solution) `ρ` is upper semicontinuous on `Ω`
and for every `φ ∈ C¹` and every strict local maximum point `s₀ ∈ Ω` of `ρ − φ` with `ρ(s₀) > 0`,
`ρ(s₀) − s₀φ'(s₀) + d|φ'(s₀)|² + R_*(s₀) ≤ 0`. Here `R*(s₀) = limsup_{s→s₀} R(s)`,
`R_*(s₀) = liminf_{s→s₀} R(s)`. -/
def IsSpeedVISolution (d : ℝ) (R : ℝ → ℝ) (Ω : Set ℝ) (ρ : ℝ → ℝ) : Prop :=
  (∀ s₀ ∈ Ω, ∃ M : ℝ, ∀ᶠ s in 𝓝 s₀, |R s| ≤ M) ∧
    (LowerSemicontinuousOn ρ Ω ∧ (∀ s ∈ Ω, 0 ≤ ρ s) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → ∀ s₀ ∈ Ω,
        (∃ δ > (0 : ℝ), ∀ s ∈ Ω, |s - s₀| < δ → s ≠ s₀ → ρ s₀ - φ s₀ < ρ s - φ s) →
        0 ≤ ρ s₀ - s₀ * deriv φ s₀ + d * deriv φ s₀ ^ 2 + limsup R (𝓝 s₀)) ∧
    (UpperSemicontinuousOn ρ Ω ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → ∀ s₀ ∈ Ω,
        (∃ δ > (0 : ℝ), ∀ s ∈ Ω, |s - s₀| < δ → s ≠ s₀ → ρ s - φ s < ρ s₀ - φ s₀) →
        0 < ρ s₀ →
        ρ s₀ - s₀ * deriv φ s₀ + d * deriv φ s₀ ^ 2 + liminf R (𝓝 s₀) ≤ 0)

end LiuLiuLam2019

namespace LiuLiuLam2019.III

/-- **`𝓡(s) = r₃(1 − a₃₁χ_{[c₂,c₁]}(s) − a₃₂χ_{(−∞,c₂]}(s))`** (Definition 1.5, p. 4). -/
noncomputable def calR (r₃ a₃₁ a₃₂ c₁ c₂ : ℝ) (s : ℝ) : ℝ :=
  r₃ * (1 - a₃₁ * (Set.Icc c₂ c₁).indicator (fun _ => (1 : ℝ)) s -
    a₃₂ * (Set.Iic c₂).indicator (fun _ => (1 : ℝ)) s)

end LiuLiuLam2019.III

namespace LiuLiuLam2019.III

open Filter Topology
open scoped ENNReal

/-- **`ρ` solves (1.9)** (Definition 1.5, p. 4) for `λ = lam ∈ (0,∞]`: `ρ ≥ 0` on `[0,∞)`, `ρ` is a
viscosity solution (Definition 2.1, `IsSpeedVISolution`) of `min{ρ − sρ' + d₃|ρ'|² + 𝓡(s), ρ} = 0`
on `(0,∞)`, `ρ(0) = 0`, and `ρ(s)/s → λ` as `s → ∞` in `[0,∞]` (`ENNReal.ofReal` is exact here, as
`ρ(s)/s ≥ 0` for `s > 0`). Values of `ρ` on `(−∞,0)` are irrelevant. -/
def IsRhoNlp (d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ) (lam : ℝ≥0∞) (ρ : ℝ → ℝ) : Prop :=
  (∀ s, 0 ≤ s → 0 ≤ ρ s) ∧ IsSpeedVISolution d₃ (calR r₃ a₃₁ a₃₂ c₁ c₂) (Set.Ioi 0) ρ ∧
    ρ 0 = 0 ∧ Tendsto (fun s => ENNReal.ofReal (ρ s / s)) atTop (𝓝 lam)

end LiuLiuLam2019.III

namespace LiuLiuLam2019.III

/-- **`(u*, v*)`** (Definition 1.8, p. 5): `(0, 1)` if `1 − a₂₁ ≤ a₂₃`, otherwise
`((1 − a₂₁ − a₂₃)/(1 − a₂₃a₃₂), (1 − a₃₂(1 − a₂₁))/(1 − a₂₃a₃₂))`. -/
noncomputable def auxStar (a₂₁ a₂₃ a₃₂ : ℝ) : ℝ × ℝ :=
  if 1 - a₂₁ ≤ a₂₃ then (0, 1)
  else ((1 - a₂₁ - a₂₃) / (1 - a₂₃ * a₃₂), (1 - a₃₂ * (1 - a₂₁)) / (1 - a₂₃ * a₃₂))

end LiuLiuLam2019.III

namespace LiuLiuLam2019.III

/-- **Speeds of nonnegative waves of (1.11) from `(u*, v*)` to `(1 − a₂₁, 0)`**; `c_LLW` of
Definition 1.8 is the infimum of this set. -/
def llwSpeeds3 (d₃ r₃ a₂₁ a₂₃ a₃₂ : ℝ) : Set ℝ :=
  {c | ∃ U V : ℝ → ℝ,
    IsLVWaveConnecting 1 d₃ 1 r₃ (1 - a₂₁) 1 a₂₃ a₃₂ c (auxStar a₂₁ a₂₃ a₃₂) (1 - a₂₁, 0) U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ}

end LiuLiuLam2019.III

namespace LiuLiuLam2019

open Filter

/-- **The set whose supremum is the minimal spreading speed `c̲`**:
`{c > 0 | liminf_{t→∞} inf_{ct−1<x<ct} w(t,x) > 0}`. -/
def lowerSpeedSet (w : ℝ → ℝ → ℝ) : Set ℝ :=
  {c | 0 < c ∧ ∃ δ > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c * t - 1 < x → x < c * t → δ ≤ w t x}

end LiuLiuLam2019

namespace LiuLiuLam2019.III

open scoped ENNReal

/-- **`ζ₁`** ((1.18), p. 7) for `λ = lam ∈ (0,∞]`. -/
noncomputable def zeta1 (d₃ r₃ a₃₁ c₁ : ℝ) (lam : ℝ≥0∞) : ℝ :=
  if ENNReal.ofReal (c₁ / (2 * d₃)) ≤ lam then c₁ / (2 * d₃) - Real.sqrt (r₃ * a₃₁ / d₃)
  else c₁ / (2 * d₃) -
    Real.sqrt ((c₁ - 2 * d₃ * lam.toReal) ^ 2 + 4 * d₃ * r₃ * a₃₁) / (2 * d₃)

end LiuLiuLam2019.III

namespace LiuLiuLam2019.III

/-- **`ζ₂ = c₂/(2d₃) + √(r₃(a₃₁ − a₃₂)/d₃)`** ((1.18), p. 7); used only for `a₃₁ ≥ a₃₂`. -/
noncomputable def zeta2 (d₃ r₃ a₃₁ a₃₂ c₂ : ℝ) : ℝ :=
  c₂ / (2 * d₃) + Real.sqrt (r₃ * (a₃₁ - a₃₂) / d₃)

end LiuLiuLam2019.III

namespace LiuLiuLam2019.III

/-- **`λ_nlp1 = c₂/(2d₃) − √(r₃(a₃₂ − a₃₁)/d₃)`** ((1.18), p. 7); used only for `a₃₁ < a₃₂`. -/
noncomputable def lambdaNlp1 (d₃ r₃ a₃₁ a₃₂ c₂ : ℝ) : ℝ :=
  c₂ / (2 * d₃) - Real.sqrt (r₃ * (a₃₂ - a₃₁) / d₃)

end LiuLiuLam2019.III

namespace LiuLiuLam2019.III

/-- **`λ_nlp2 = (c₂ − √((c₂ − 2d₃ζ₁)² + 4d₃r₃(a₃₂ − a₃₁)))/(2d₃)`** ((1.18), p. 7), with `ζ₁` as an
argument. Where Theorem C uses it the radicand is positive (for `a₃₁ ≥ a₃₂` because
`ζ₁ + ζ₂ < c₂/d₃`). -/
noncomputable def lambdaNlp2 (d₃ r₃ a₃₁ a₃₂ c₂ ζ₁ : ℝ) : ℝ :=
  (c₂ - Real.sqrt ((c₂ - 2 * d₃ * ζ₁) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁))) / (2 * d₃)

end LiuLiuLam2019.III

namespace LiuLiuLam2019.III

open scoped ENNReal

/-- **Right-hand side of (1.17)** (pp. 6–7), with `ζ₁ = zeta1 d₃ r₃ a₃₁ c₁ lam`, `ζ₂`, `λ_nlp1`,
`λ_nlp2` as in (1.18). -/
noncomputable def sNlpFormula (d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ) (lam : ℝ≥0∞) : ℝ :=
  let ζ₁ := zeta1 d₃ r₃ a₃₁ c₁ lam
  let l₁ := lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂
  let l₂ := lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ₁
  if c₂ / (2 * d₃) < ζ₁ ∧ a₃₁ < a₃₂ ∧ l₁ ≤ Real.sqrt (r₃ * (1 - a₃₂) / d₃) then
    d₃ * l₁ + r₃ * (1 - a₃₂) / l₁
  else if ζ₁ ≤ c₂ / (2 * d₃) ∧ l₂ ≤ Real.sqrt (r₃ * (1 - a₃₂) / d₃) ∧
      (a₃₁ < a₃₂ ∨ (a₃₂ ≤ a₃₁ ∧ ζ₁ + zeta2 d₃ r₃ a₃₁ a₃₂ c₂ < c₂ / d₃)) then
    d₃ * l₂ + r₃ * (1 - a₃₂) / l₂
  else 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₂))

end LiuLiuLam2019.III

namespace LiuLiuLam2019.I

open Filter

/-- **Liu–Liu–Lam I, Theorem 1.3** (pp. 3–4). "Any solution of (1)": a bounded classical solution
(`IsLVClassicalSolution`). The speeds are given by their printed values, `c₁ = 2√(dr)`; `c_LLW` and
`c̃_LLW` are not introduced as numbers: with `W = llwSpeeds d r a b`, `W̃ = llwTildeSpeeds d r a b`
(speeds of nonnegative waves), `c_LLW = inf W`, `c̃_LLW = inf W̃`, `c₂ = max{inf W, c_nlp}`,
`c₃ = −inf W̃`, and
* `c₃ ∈ ℝ` is `W̃ ≠ ∅` (some nonnegative wave `(k₁, k₂) → (1, 0)` exists); `c₃ ≤ −2√(dr(1 − b))` is
  `∀ c' ∈ W̃, 2√(dr(1 − b)) ≤ c'`; `2√(1 − a) ≤ c₂` is the disjunction
  `2√(1 − a) ≤ c_nlp ∨ ∀ c' ∈ W, 2√(1 − a) ≤ c'`; `c₂ ≤ 2` is
  `c_nlp ≤ 2 ∧ ∀ c > 2, ∃ c' ∈ W, c' < c` (so `W ≠ ∅`);
* `c₀ > c₂` is `c_nlp < c₀ ∧ ∃ c' ∈ W, c' < c₀`; `c₊ < c₂` is
  `c₊ < c_nlp ∨ ∃ c₁ > c₊, ∀ c' ∈ W, c₁ ≤ c'`; `c₋ > c₃` is `∃ c₁ > −c₋, ∀ c' ∈ W̃, c₁ ≤ c'`;
  `c₋ < c₃` is `∃ c' ∈ W̃, c' < −c₋` (exact for infima, attained or not). The limits at `(cᵢ ± η)t`
  are stated for every admissible `c₀, c₋, c₊` and every `ε > 0` on the `c₁` side (equivalent to
  "each small `η > 0`"); `lim sup … = 0` of a nonnegative quantity is written
  `∀ η > 0, eventually … ≤ η`. -/
theorem thm1_3 {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hdr : 1 < d * r) (hH : SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ((llwTildeSpeeds d r a b).Nonempty ∧
      (∀ c' ∈ llwTildeSpeeds d r a b, 2 * Real.sqrt (d * r * (1 - b)) ≤ c') ∧
      -(2 * Real.sqrt (d * r * (1 - b))) < 0 ∧ 0 < 2 * Real.sqrt (1 - a) ∧
      (2 * Real.sqrt (1 - a) ≤ cNlp d r a ∨
        ∀ c' ∈ llwSpeeds d r a b, 2 * Real.sqrt (1 - a) ≤ c') ∧
      (cNlp d r a ≤ 2 ∧ ∀ c > (2 : ℝ), ∃ c' ∈ llwSpeeds d r a b, c' < c) ∧
      2 < 2 * Real.sqrt (d * r)) ∧
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (2 * Real.sqrt (d * r) + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ c₀ : ℝ, cNlp d r a < c₀ → (∃ c' ∈ llwSpeeds d r a b, c' < c₀) →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
        x < (2 * Real.sqrt (d * r) - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
    (∀ cm cp : ℝ, (∃ c₁ > -cm, ∀ c' ∈ llwTildeSpeeds d r a b, c₁ ≤ c') →
      (cp < cNlp d r a ∨ ∃ c₁ > cp, ∀ c' ∈ llwSpeeds d r a b, c₁ ≤ c') →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x → x < cp * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, (∃ c' ∈ llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) :=
  sorry

end LiuLiuLam2019.I

namespace LiuLiuLam2019.I

open Filter

/-- **Liu–Liu–Lam I, Theorem 1.4** (p. 5). "The solution of (1)": a bounded classical solution.
`c̃_LLW = inf W̃`, `W̃ = llwTildeSpeeds d r a b` (speeds of nonnegative waves `(k₁, k₂) → (1, 0)`),
is not introduced as a number: `c₋ > −c̃_LLW` is `∃ c₁ > −c₋, ∀ c' ∈ W̃, c₁ ≤ c'` and `c₋ < −c̃_LLW`
is `∃ c' ∈ W̃, c' < −c₋`. Limits for every admissible `c₋` and every `ε > 0` on the side of `2`. -/
theorem thm1_4 {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hdr : d * r = 1) (hH : SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (2 + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ cm : ℝ, (∃ c₁ > -cm, ∀ c' ∈ llwTildeSpeeds d r a b, c₁ ≤ c') →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x → x < (2 - ε) * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, (∃ c' ∈ llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) :=
  sorry

end LiuLiuLam2019.I

namespace LiuLiuLam2019.II

open Filter LiuLiuLam2019.I

/-- **Liu–Liu–Lam II, Theorem 1.3** (p. 6). "The solution of (1.1)": a bounded classical solution.
`(H_λ)` with rates `lu, lvp, lvm`; `σ₁ = sigma1 d r lvp`, `σ₂ = sigma2 lu`, `σ₃ = sigma3 d r b lvm`,
`ĉ_nlp = cHatNlp a σ₁ lu`. `c_LLW = inf W`, `c̃_LLW = inf W̃` (`W = llwSpeeds d r a b`,
`W̃ = llwTildeSpeeds d r a b`: speeds of nonnegative waves; p. 3 of the paper identifies the
spreading speeds of Theorem 1.1/Remark 1.2 with these minimal wave speeds) are not introduced as
numbers:
* `c₃ ∈ ℝ`: `W̃ ≠ ∅` (some nonnegative wave `(k₁, k₂) → (1, 0)` exists); `c₃ < 0`:
  `0 < σ₃ ∨ ∃ c₁ > 0, ∀ c' ∈ W̃, c₁ ≤ c'`; `0 < c₂`: `0 < ĉ_nlp ∨ ∃ c₁ > 0, ∀ c' ∈ W, c₁ ≤ c'`;
  `c₂ < c₁`: `ĉ_nlp < σ₁ ∧ ∃ c' ∈ W, c' < σ₁`;
* `c₀ > c₂`: `ĉ_nlp < c₀ ∧ ∃ c' ∈ W, c' < c₀`; `c₊ < c₂`:
  `c₊ < ĉ_nlp ∨ ∃ c₁ > c₊, ∀ c' ∈ W, c₁ ≤ c'`; `c₋ > c₃`:
  `−c₋ < σ₃ ∨ ∃ c₁ > −c₋, ∀ c' ∈ W̃, c₁ ≤ c'`; `c₋ < c₃`: `σ₃ < −c₋ ∧ ∃ c' ∈ W̃, c' < −c₋`. Under
  `σ₁ > σ₂ ≥ 2` the closed forms in `ĉ_nlp` have nonzero denominators (`σ₁/2 > 1 > √a`, and
  `λ̃_nlp > 0` because `λ_u(σ₁ − λ_u) > 1 > a` when `σ₁ ≥ 2λ_u`). Limits for every admissible
  `c₀, c₋, c₊` and every `ε > 0` on the `c₁` side (equivalent to "each small `η > 0`"). -/
theorem thm1_3 {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hσ : sigma2 lu < sigma1 d r lvp) (hH : SatisfiesHLambda lu lvp lvm u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ((llwTildeSpeeds d r a b).Nonempty ∧
      (0 < sigma3 d r b lvm ∨ ∃ c₁ > (0 : ℝ), ∀ c' ∈ llwTildeSpeeds d r a b, c₁ ≤ c') ∧
      (0 < cHatNlp a (sigma1 d r lvp) lu ∨ ∃ c₁ > (0 : ℝ), ∀ c' ∈ llwSpeeds d r a b, c₁ ≤ c') ∧
      (cHatNlp a (sigma1 d r lvp) lu < sigma1 d r lvp ∧
        ∃ c' ∈ llwSpeeds d r a b, c' < sigma1 d r lvp)) ∧
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (sigma1 d r lvp + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ c₀ : ℝ, cHatNlp a (sigma1 d r lvp) lu < c₀ → (∃ c' ∈ llwSpeeds d r a b, c' < c₀) →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
        x < (sigma1 d r lvp - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
    (∀ cm cp : ℝ,
      (-cm < sigma3 d r b lvm ∨ ∃ c₁ > -cm, ∀ c' ∈ llwTildeSpeeds d r a b, c₁ ≤ c') →
      (cp < cHatNlp a (sigma1 d r lvp) lu ∨ ∃ c₁ > cp, ∀ c' ∈ llwSpeeds d r a b, c₁ ≤ c') →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x → x < cp * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, sigma3 d r b lvm < -cm → (∃ c' ∈ llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) :=
  sorry

end LiuLiuLam2019.II

namespace LiuLiuLam2019.II

open Filter LiuLiuLam2019.I

/-- **Liu–Liu–Lam II, Theorem 1.5** (p. 7). Conventions as in `LiuLiuLam2019.II.thm1_3`:
`c̃_LLW = inf W̃`, `W̃ = llwTildeSpeeds d r a b`; `c₋ > c₃ = −max{c̃_LLW, σ₃}` is
`−c₋ < σ₃ ∨ ∃ c₁ > −c₋, ∀ c' ∈ W̃, c₁ ≤ c'`, and `c₋ < c₃` is `σ₃ < −c₋ ∧ ∃ c' ∈ W̃, c' < −c₋`. -/
theorem thm1_5 {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hσ : sigma1 d r lvp = sigma2 lu) (hH : SatisfiesHLambda lu lvp lvm u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (sigma1 d r lvp + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ cm : ℝ,
      (-cm < sigma3 d r b lvm ∨ ∃ c₁ > -cm, ∀ c' ∈ llwTildeSpeeds d r a b, c₁ ≤ c') →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x →
        x < (sigma1 d r lvp - ε) * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, sigma3 d r b lvm < -cm → (∃ c' ∈ llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) :=
  sorry

end LiuLiuLam2019.II

namespace LiuLiuLam2019.III

open scoped ENNReal

/-- **Liu–Liu–Lam III, Theorem 1.2** (pp. 3–4). Cases (i) and (ii) are the cases `lam = ∞` and
`lam < ∞` of `SatisfiesH lam u₀` (`σ₃(∞) = 2√(d₃r₃)`). `ĉ_LLW = inf hatLlwSpeeds d₁ r₁ a₁₂ a₂₁`
(speeds of nonnegative waves) is not introduced as a number; the hypothesis `ĉ_LLW = 2√(1 − a₂₁)` is
used in the weaker form `ĉ_LLW ≤ 2√(1 − a₂₁)`, i.e.
`∀ c > 2√(1 − a₂₁), ∃ c' ∈ hatLlwSpeeds …, c' < c` (the reverse inequality is the linearisation
bound recalled on p. 2). The conclusion is `σ₃(λ) ≥ c̄₃`
(`∀ c > σ₃(λ), ∃ c' ∈ upperSpeedSet (u 2), c' < c`) together with `(H_{c₁,c₂,λ})`, which contains
`c₁ > c₂ > σ₃(λ)` and (1.8) (the paper: "The conclusion of Theorem 1.2 can be rephrased as
`(H_{c₁,c₂,λ})` being satisfied"). "A solution": a bounded classical solution. -/
theorem thm1_2 {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {lam : ℝ≥0∞}
    {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hdr₃ : d₃ * r₃ < 1) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃ : a₃₁ + a₃₂ < 1)
    (hlin : ∀ c > 2 * Real.sqrt (1 - a₂₁), ∃ c' ∈ hatLlwSpeeds d₁ r₁ a₁₂ a₂₁, c' < c)
    (hlam : 0 < lam) (hH : SatisfiesH lam u₀)
    (hσ : sigma3 d₃ r₃ lam < sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)))
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    (∀ c > sigma3 d₃ r₃ lam, ∃ c' ∈ upperSpeedSet (u 2), c' < c) ∧
      SatisfiesHc1c2 d₃ r₃ (2 * Real.sqrt (d₁ * r₁)) (sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁))) lam
        u₀ u :=
  sorry

end LiuLiuLam2019.III

namespace LiuLiuLam2019.III

open Filter
open scoped ENNReal

/-- **Liu–Liu–Lam III, Theorem A** (p. 5). Encodings: `Sₗ = lowerSpeedSet (u 2)`,
`Sᵤ = upperSpeedSet (u 2)`, `c̲₃ = sup Sₗ`, `c̄₃ = inf Sᵤ`; `W = llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂`
(speeds of nonnegative waves of (1.11)), `c_LLW = inf W`; `s_nlp = sSup {s ≥ 0 | ρ(s) = 0}` for
every solution `ρ` of (1.9) (`IsRhoNlp`; none of these numbers is introduced as an object):
* `m ≤ c̲₃`: `∀ c < m, ∃ c' ∈ Sₗ, c < c'`; `c̲₃ ≤ c̄₃`: every element of `Sₗ` is `≤` every element
  of `Sᵤ`; `c̄₃ ≤ max{s_nlp, c_LLW}`: every `c > s_nlp` above some element of `W` is above some
  element of `Sᵤ`; `max{s_nlp, c_LLW} < c₂`: `s_nlp < c₂ ∧ ∃ c' ∈ W, c' < c₂`;
* `c₀ > c̄₃`: `∃ c' ∈ Sᵤ, c' < c₀`; `c₀ < c̲₃`: `∃ c' ∈ Sₗ, c₀ < c'`; `liminf inf … > 0`:
  `∃ δ > 0, eventually … δ ≤ u₃`;
* `s_nlp ≥ c_LLW`: `∀ c > s_nlp, ∃ c' ∈ W, c' < c`; `c̲₃ = c̄₃ = s_nlp`:
  `IsLUB Sₗ s_nlp ∧ IsGLB Sᵤ s_nlp`. Limits for every admissible `c₀` and every `ε > 0` (equivalent
  to "each small `η > 0`"). -/
theorem thmA {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {c₁ c₂ : ℝ}
    {lam : ℝ≥0∞} {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hdr₃ : d₃ * r₃ < 1) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃ : a₃₁ + a₃₂ < 1)
    (hd₁₁ : d₁ = 1) (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) :
    ((∀ c < 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₁ - a₃₂)), ∃ c' ∈ lowerSpeedSet (u 2), c < c') ∧
      (∀ c ∈ lowerSpeedSet (u 2), ∀ c' ∈ upperSpeedSet (u 2), c ≤ c') ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₁ + ε) * t < x →
        |u 0 t x| + |u 1 t x| + |u 2 t x| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₂ + ε) * t < x →
        x < (c₁ - ε) * t → |u 0 t x - 1| + |u 1 t x| + |u 2 t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' ∈ upperSpeedSet (u 2), c' < c₀) → ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ),
        ∀ᶠ t in atTop, ∀ x, c₀ * t < x → x < (c₂ - ε) * t →
          |u 0 t x| + |u 1 t x - 1| + |u 2 t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' ∈ lowerSpeedSet (u 2), c₀ < c') →
        ∃ δ > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < c₀ * t → δ ≤ u 2 t x)) ∧
    ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
      (∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, (∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        ∃ c' ∈ upperSpeedSet (u 2), c' < c) ∧
      (sSup {s | 0 ≤ s ∧ ρ s = 0} < c₂ ∧ ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c₂) ∧
      ((∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        IsLUB (lowerSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0}) ∧
          IsGLB (upperSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0})) :=
  sorry

end LiuLiuLam2019.III

namespace LiuLiuLam2019.III

open Filter

/-- **Liu–Liu–Lam III, Theorem B** (p. 6). "Any solution of (1.1) with `u_{3,0} ≢ 0`": a bounded
classical solution with data in `C(ℝ; [0,1])` (the class of `(H_∞)`, `(H_λ)`, read as the standing
class) and `u_{3,0} ≢ 0`. `c̲₃ = sup Sₗ`, `Sₗ = lowerSpeedSet (u 2)`: `c̲₃ ≥ m` is
`∀ c < m, ∃ c' ∈ Sₗ, c < c'`, and `c₀ < c̲₃` is `∃ c' ∈ Sₗ, c₀ < c'`. -/
theorem thmB {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {u₀ : Fin 3 → ℝ → ℝ}
    {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hdr₃ : d₃ * r₃ < 1) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃ : a₃₁ + a₃₂ < 1)
    (ha₁₃₁ : 1 < a₁₃) (ha₂₃₁ : 1 < a₂₃)
    (hu₀ : ∀ i, Continuous (u₀ i) ∧ ∀ x, u₀ i x ∈ Set.Icc (0 : ℝ) 1) (hu₃ : u₀ 2 ≠ 0)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    (∀ c < 2 * Real.sqrt (d₃ * r₃) * Real.sqrt (1 - a₃₁ - a₃₂), ∃ c' ∈ lowerSpeedSet (u 2),
      c < c') ∧
    ∀ c₀ : ℝ, (∃ c' ∈ lowerSpeedSet (u 2), c₀ < c') → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
      0 < x → x < c₀ * t → |u 0 t x| + |u 1 t x| + |u 2 t x - 1| ≤ η :=
  sorry

end LiuLiuLam2019.III

namespace LiuLiuLam2019.III

open scoped ENNReal

/-- **Liu–Liu–Lam III, Theorem C** (pp. 6–7), closest true reading. Of the standing assumption
(1.2) only the parts on the parameters of (1.9) are kept (`d₃r₃ < 1`, `a₃₁ + a₃₂ < 1`; weaker
hypotheses). The hypothesis `σ₃(λ) < c₂` is added (Definition 1.4(i), the setting of Theorem A, in
which Theorem C is used): with only `c₁ > c₂ > 0` the formula fails for small `c₂` (e.g.
`d₃ = 1`, `r₃ = 0.9`, `a₃₁ = 0.05`, `a₃₂ = 0.9`, `c₁ = 10`, `c₂ = 0.5`, `λ = ∞`: first branch,
`λ_nlp1 < 0`, and (1.17) gives a negative number, while `s_nlp ≥ 0` because `ρ(0) = 0`). The
conclusion also asserts that a solution `ρ` of (1.9) exists (Definition 1.5 asserts it; the proof
constructs it), and `s_nlp = sSup {s ≥ 0 | ρ(s) = 0}` for every solution `ρ`. -/
theorem thmC {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
    (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (hdr₃ : d₃ * r₃ < 1)
    (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂) :
    (∃ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) ∧
      ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
        sSup {s | 0 ≤ s ∧ ρ s = 0} = sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam :=
  sorry

end LiuLiuLam2019.III

end
