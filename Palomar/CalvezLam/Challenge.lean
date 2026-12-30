/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Calvez–Lam: uniqueness for a constrained Hamilton–Jacobi equation (Challenge)

Statements of V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained
Hamilton–Jacobi equation*, arXiv:1809.05317v1: Theorem 1 (p. 4), Theorem 2 (p. 5; uniqueness
among solutions `u ≥ 0`, "the solution is nonnegative by definition", p. 5) and Theorem 9 (p. 13,
the pessimization principle; Theorem 5 in the journal version, hence the name `thm5`),
for the problem `∂ₜu + H(I(t), x, dₓu) = 0`, `min_x u(t, x) = 0`, `u(0, ·) = g`.

The definitions of the namespaces `ReactionDiffusionLib.Viscosity` and `CalvezLam` below are, name
for name and body for body, those of the library ReactionDiffusionLib; Comparator checks that they
are identical to the ones the proofs use. The definitions `SatisfiesH1`, `SatisfiesL1` and
`IsSolutionPair` of the namespace `CalvezLam2018` have the bodies of the library definitions
`CalvezLam.SatisfiesH1`, `CalvezLam.SatisfiesL1` and `CalvezLam.IsSolutionPair`; they are defined
here, and in the same order in `Palomar.CalvezLam.Solution`, because their elaborated terms name
auxiliary proofs after the declaration that first creates them in a module, so a single-file copy
of the library's one-definition-per-file layout cannot be constant-for-constant identical. The
library theorems apply to them by unfolding. The three theorems are the library's
`CalvezLam.thm1`, `CalvezLam.thm2_v2` and `CalvezLam.thm5`, text for text, here in the namespace
`CalvezLamHJ`; their proofs are in `Palomar.CalvezLam.Solution`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Viscosity

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Legendre transform (convex conjugate) `f^*(v) = sup_p (⟪p, v⟫ - f p)` of `f : E → ℝ`
(Calvez–Lam (1.5)). Real-valued; the value is meaningful when the supremum is finite (e.g. `f`
superlinear). -/
noncomputable def legendreTransform (f : E → ℝ) (v : E) : ℝ :=
  ⨆ p : E, (inner ℝ p v - f p)

end

section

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

end

end ReactionDiffusionLib.Viscosity

namespace CalvezLam

open ReactionDiffusionLib.Viscosity Filter MeasureTheory

/-- The Lagrangian `L(I, x, v) = sup_p (p · v − H(I, x, p))` of a Hamiltonian
`H : ℝ × ℝᵈ × ℝᵈ → ℝ` (Calvez–Lam (1.5)). -/
noncomputable def lagrangian {d : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (I : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  legendreTransform (H I x) v

/-- Assumption (L2) of Calvez–Lam (p. 4): `∂L/∂I (I, x, v) > 0` for all `(I, x, v)`. -/
def SatisfiesL2 {d : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (I : ℝ) (x v : EuclideanSpace ℝ (Fin d)), 0 < deriv (fun J => L J x v) I

/-- Assumption (L3) of Calvez–Lam (p. 4): for every `J > 0` there are a constant `C_Θ > 0`
and a superlinear `Θ : ℝ₊ → ℝ₊` with `L(I, x, v) ≥ Θ(|v|) − C_Θ` for `I ∈ (−J, J)`, `x, v ∈ ℝᵈ`. -/
def SatisfiesL3 {d : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ J > (0 : ℝ), ∃ CΘ > (0 : ℝ), ∃ Θ : ℝ → ℝ, (∀ r, 0 ≤ r → 0 ≤ Θ r) ∧
    Tendsto (fun r => Θ r / r) atTop atTop ∧
    ∀ I ∈ Set.Ioo (-J) J, ∀ x v : EuclideanSpace ℝ (Fin d), Θ ‖v‖ - CΘ ≤ L I x v

/-- Assumption (L4) of Calvez–Lam (p. 4): for every `J > 0` and `K > 0` there are `α, β > 0`
with `|dₓL(I, x, v)| ≤ α + β L(I, x, v)` for `I ∈ (−J, J)`, `|x| < K`, `v ∈ ℝᵈ`. -/
def SatisfiesL4 {d : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ J > (0 : ℝ), ∀ K > (0 : ℝ), ∃ α > (0 : ℝ), ∃ β > (0 : ℝ),
    ∀ I ∈ Set.Ioo (-J) J, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) K,
      ∀ v : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fun y => L I y v) x‖ ≤ α + β * L I x v

/-- Assumption (L5) of Calvez–Lam (p. 13): `L(I, x, v) ≥ L(I, x, 0)` for all `(I, x, v)`. -/
def SatisfiesL5 {d : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (I : ℝ) (x v : EuclideanSpace ℝ (Fin d)), L I x 0 ≤ L I x v

/-- Assumption (G) of Calvez–Lam (p. 4): `g` is locally Lipschitz, `min g = 0`, and
`g(x) → +∞` as `|x| → ∞`. -/
def SatisfiesG {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LocallyLipschitz g ∧ (∀ x, 0 ≤ g x) ∧ (∃ x, g x = 0) ∧
    Tendsto g (cocompact (EuclideanSpace ℝ (Fin d))) atTop

/-- The variational solution of Calvez–Lam (1.4): `V(t, x)` is the infimum, over absolutely
continuous `γ` on `[0, t]` with `γ(t) = x` (and integrable action integrand), of
`∫₀ᵗ L(I(s), γ(s), γ̇(s)) ds + g(γ(0))`, as an extended real. -/
noncomputable def variationalSolution {d : ℕ}
    (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (I : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  ⨅ (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (_ : AbsolutelyContinuousOnInterval γ 0 t ∧ γ t = x ∧
      IntervalIntegrable (fun s => L (I s) (γ s) (deriv γ s)) volume 0 t),
    (((∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + g (γ 0) : ℝ) : EReal)

end CalvezLam

namespace CalvezLam2018

open ReactionDiffusionLib.Viscosity Filter MeasureTheory

/-- Assumption (H1) of Calvez–Lam (p. 3): `d²_{p,p} H(I, x, p)` is positive definite for all
`(I, x, p)`, and `H(I, x, p) / |p| → +∞` as `|p| → ∞`, for all `(I, x)`. -/
def SatisfiesH1 {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ (I : ℝ) (x p w : EuclideanSpace ℝ (Fin d)), w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (H I x)) p w w) ∧
    ∀ (I : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun p => H I x p / ‖p‖) (cocompact (EuclideanSpace ℝ (Fin d))) atTop

/-- Assumption (L1) of Calvez–Lam (p. 4): `d²_{v,v} L(I, x, v)` is positive definite for all
`(I, x, v)`. -/
def SatisfiesL1 {d : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (I : ℝ) (x v w : EuclideanSpace ℝ (Fin d)), w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (L I x)) v w w

/-- `(u, I)` is a solution pair of the constrained problem (1.1) of Calvez–Lam on `[0, T)`: `u` is
a locally Lipschitz viscosity solution of `∂ₜu + H(I(t), x, dₓu) = 0` with `u(0, ·) = g` and
`min_x u(t, x) = 0` for `t ∈ (0, T)`, and `I` has bounded variation on `(0, T)`. -/
def IsSolutionPair {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (I : ℝ → ℝ) : Prop :=
  LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ) (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u z.1 z.2) ∧
    IsTimeMeasurableHJSubsolution (fun t x p => H (I t) x p) T u ∧
    IsTimeMeasurableHJSupersolution (fun t x p => H (I t) x p) T u ∧
    (∀ x, u 0 x = g x) ∧
    (∀ t ∈ Set.Ioo 0 T, (∀ x, 0 ≤ u t x) ∧ ∃ x, u t x = 0) ∧
    BoundedVariationOn I (Set.Ioo 0 T)

end CalvezLam2018

namespace CalvezLamHJ

open CalvezLam2018 ReactionDiffusionLib.Viscosity MeasureTheory
open CalvezLam (lagrangian SatisfiesL2 SatisfiesL3 SatisfiesL4 SatisfiesL5 SatisfiesG
  variationalSolution)

/-- **Calvez–Lam, Theorem 1.** Under (H1), (L1)–(L4) and (G), if `I₁, I₂` have bounded variation
on `(0, T)` and their variational solutions satisfy the constraint
`min_x Vⱼ(t, x) = 0` for `t ∈ (0, T)`, then `I₁ = I₂` a.e. on `(0, T)` and `V₁ = V₂` on
`(0, T) × ℝᵈ`. -/
theorem thm1 {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (I₁ I₂ : ℝ → ℝ)
    (hH : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => H z.1 z.2.1 z.2.2))
    (hH1 : SatisfiesH1 H)
    (hL1 : SatisfiesL1 (lagrangian H)) (hL2 : SatisfiesL2 (lagrangian H))
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hg : SatisfiesG g)
    (hI₁ : BoundedVariationOn I₁ (Set.Ioo 0 T)) (hI₂ : BoundedVariationOn I₂ (Set.Ioo 0 T))
    (hV₁ : ∀ t ∈ Set.Ioo 0 T, (∀ x, 0 ≤ variationalSolution (lagrangian H) I₁ g t x) ∧
      ∃ x, variationalSolution (lagrangian H) I₁ g t x = 0)
    (hV₂ : ∀ t ∈ Set.Ioo 0 T, (∀ x, 0 ≤ variationalSolution (lagrangian H) I₂ g t x) ∧
      ∃ x, variationalSolution (lagrangian H) I₂ g t x = 0) :
    I₁ =ᵐ[volume.restrict (Set.Ioo 0 T)] I₂ ∧
      ∀ t ∈ Set.Ioo 0 T, ∀ x,
        variationalSolution (lagrangian H) I₁ g t x =
          variationalSolution (lagrangian H) I₂ g t x :=
  sorry

/-- **Calvez–Lam, Theorem 2.** Under (H1), (L1)–(L4), for `g` satisfying (G) and `I` of bounded
variation on `(0, T)`, the variational solution `V` is a locally Lipschitz viscosity solution of
`∂ₜu + H(I(t), x, dₓu) = 0`, `u(0, ·) = g` on `[0, T) × ℝᵈ`, and every non-negative locally
Lipschitz viscosity solution of this problem equals `V` there (non-negativity as in (1.1): "the
solution is nonnegative by definition", p. 5). -/
theorem thm2_v2 {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (I : ℝ → ℝ)
    (hH : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => H z.1 z.2.1 z.2.2))
    (hH1 : SatisfiesH1 H)
    (hL1 : SatisfiesL1 (lagrangian H)) (hL2 : SatisfiesL2 (lagrangian H))
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hg : SatisfiesG g)
    (hI : BoundedVariationOn I (Set.Ioo 0 T)) :
    (∃ v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Set.Ico 0 T, ∀ x, variationalSolution (lagrangian H) I g t x = v t x) ∧
      LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ)
        (fun z : ℝ × EuclideanSpace ℝ (Fin d) => v z.1 z.2) ∧
      IsTimeMeasurableHJSubsolution (fun t x p => H (I t) x p) T v ∧
      IsTimeMeasurableHJSupersolution (fun t x p => H (I t) x p) T v ∧
      ∀ x, v 0 x = g x) ∧
    ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Set.Ico 0 T, ∀ x, 0 ≤ u t x) →
      LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ)
        (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u z.1 z.2) →
      IsTimeMeasurableHJSubsolution (fun t x p => H (I t) x p) T u →
      IsTimeMeasurableHJSupersolution (fun t x p => H (I t) x p) T u →
      (∀ x, u 0 x = g x) →
      ∀ t ∈ Set.Ico 0 T, ∀ x, variationalSolution (lagrangian H) I g t x = u t x :=
  sorry

/-- **Calvez–Lam, Theorem 9 (pessimization principle).** Under (H1), (L1)–(L5) and (G), for every
solution pair `(u, I)` of (1.1), `I` coincides a.e. on `(0, T)` with a non-decreasing function. -/
theorem thm5 {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (I : ℝ → ℝ)
    (hH : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => H z.1 z.2.1 z.2.2))
    (hH1 : SatisfiesH1 H)
    (hL1 : SatisfiesL1 (lagrangian H)) (hL2 : SatisfiesL2 (lagrangian H))
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hL5 : SatisfiesL5 (lagrangian H))
    (hg : SatisfiesG g)
    (h : IsSolutionPair H g T u I) :
    ∃ J : ℝ → ℝ, MonotoneOn J (Set.Ioo 0 T) ∧ I =ᵐ[volume.restrict (Set.Ioo 0 T)] J :=
  sorry

end CalvezLamHJ

end
