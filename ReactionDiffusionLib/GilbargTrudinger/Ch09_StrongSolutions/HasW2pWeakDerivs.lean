/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# `W^{2,p}(Ω)` with its weak derivatives (Gilbarg–Trudinger §7.3, §7.5)

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed.

* §7.3, p. 149, (7.16): "Let `u` be locally integrable in `Ω` and `α` any multi-index. Then a
  locally integrable function `v` is called the `α`th weak derivative of `u` if it satisfies
  `∫_Ω φ v dx = (−1)^{|α|} ∫_Ω u D^α φ dx` for all `φ ∈ C₀^{|α|}(Ω)`."
* p. 150: "`k` times weakly differentiable if all its weak derivatives exist for orders up to and
  including `k`. Let us denote the linear space of `k` times weakly differentiable functions by
  `W^k(Ω)`."
* §7.5, p. 153: "For `p ≥ 1` and `k` a non-negative integer, we let
  `W^{k,p}(Ω) = {u ∈ W^k(Ω); D^α u ∈ L^p(Ω) for all |α| ≤ k}`."
* p. 10: "`C₀^k(Ω)`: the set of functions in `C^k(Ω)` with compact support in `Ω`."

Here `k = 2`. The weak derivatives are explicit witnesses: `Du i = Dᵢu` (`|α| = 1`) and
`D2u i j = Dᵢⱼu` (`|α| = 2`, `α = eᵢ + eⱼ`). A test function `φ ∈ C₀^k(Ω)` is a function
`φ : ℝⁿ → ℝ` of class `C^k` with compact support contained in `Ω` (the extension by zero of an
element of `C₀^k(Ω)`; conversely its restriction to `Ω` lies in `C₀^k(Ω)`). `Dᵢφ` is
`fderiv ℝ φ x eᵢ` and `Dᵢⱼφ` is `iteratedFDeriv ℝ 2 φ x ![eᵢ, eⱼ]`. Local integrability in `Ω`
follows from `L^p(Ω)`, `p ≥ 1`, and is not listed separately.

## Main definitions

* `ReactionDiffusionLib.GilbargTrudinger.HasW2pWeakDerivs`: `u ∈ W^{2,p}(Ω)` with weak
  derivatives `Du`, `D2u`.
-/

@[expose] public section

namespace ReactionDiffusionLib.GilbargTrudinger

open MeasureTheory
open scoped ENNReal

/-- `u ∈ W^{2,p}(Ω)` (Gilbarg–Trudinger §7.5, p. 153) with weak derivatives (7.16) (p. 149)
`Dᵢu = Du i` and `Dᵢⱼu = D2u i j`: `1 ≤ p`; `u`, every `Du i` and every `D2u i j` lie in
`L^p(Ω)`; for every `φ ∈ C₀¹(Ω)`, `∫_Ω φ Dᵢu = −∫_Ω u Dᵢφ`; and for every `φ ∈ C₀²(Ω)`,
`∫_Ω φ Dᵢⱼu = ∫_Ω u Dᵢⱼφ`. -/
def HasW2pWeakDerivs {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  1 ≤ p ∧ MemLp u p (volume.restrict Ω) ∧ (∀ i, MemLp (Du i) p (volume.restrict Ω)) ∧
    (∀ i j, MemLp (D2u i j) p (volume.restrict Ω)) ∧
    (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → ∀ i,
        ∫ x in Ω, φ x * Du i x =
          -∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → ∀ i j,
        ∫ x in Ω, φ x * D2u i j x =
          ∫ x in Ω, u x *
            iteratedFDeriv ℝ 2 φ x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

end ReactionDiffusionLib.GilbargTrudinger

end
