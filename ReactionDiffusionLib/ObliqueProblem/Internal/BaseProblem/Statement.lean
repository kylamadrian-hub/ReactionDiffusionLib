/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary

/-!
# Statements of the normal lift and of the base Neumann problem

* `NormalLiftStatement`: on a `C^{2,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), every `φ ∈ C^{1,α}(Ω̄)` has a
  lift `w ∈ C²(ℝⁿ)` with `Dw · ν = φ` on `∂Ω` (`ν = -inwardUnitNormal Ω`) and
  `|w|, ‖Dw‖, ‖D²w‖, [D²w]_α ≤ C |φ|_{1,α}` on `ℝⁿ`, `C` depending only on `Ω` and `α`.
* `BaseProblemOn Ω α`: for every large `μ` the Neumann problem `Δu - μu = f` in `Ω`,
  `Du · ν = φ` on `∂Ω` is uniquely solvable in the `C^{2,α}(Ω̄)` encoding of Gilbarg–Trudinger
  Theorem 6.31, with `|u|_{2,α} ≤ C (|f|_{0,α} + |φ|_{1,α})`. This is the base problem of the
  method of continuity in GT's proof of Theorem 6.31 (p. 129). The data are given in the form
  of the hypotheses of `exists_unique_of_large_shift` (`|f| ≤ M_f`, `[f]_α ≤ M_f`;
  `φ ∈ C(Ω̄) ∩ C¹(Ω)`, `|φ|, ‖Dφ‖, [Dφ]_α ≤ M_φ`), and `Δ - μ` is written as
  `nonDivergenceOp (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -μ)`.

## Main definitions

* `ReactionDiffusionLib.ObliqueProblem.BaseProblem.NormalLiftStatement`.
* `ReactionDiffusionLib.ObliqueProblem.BaseProblem.BaseProblemOn`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.BaseProblem

open Set TauCeti.PDE
open scoped NNReal

/-- **Normal lift.** On a `C^{2,α}` domain `Ω ⊆ ℝⁿ`, `n ≥ 2`, there is `C > 0` such that every
`φ ∈ C(Ω̄) ∩ C¹(Ω)` with `|φ|, ‖Dφ‖ ≤ M_φ` in `Ω` and `Dφ` `(M_φ, α)`-Hölder in `Ω` has a lift
`w ∈ C²(ℝⁿ)` with `|w|, ‖Dw‖, ‖D²w‖ ≤ C M_φ` on `ℝⁿ`, `D²w` `(C M_φ, α)`-Hölder on `ℝⁿ`, and
`Dw(z) · ν(z) = φ(z)` on `∂Ω`, `ν = -inwardUnitNormal Ω` the outward unit normal. -/
@[expose] def NormalLiftStatement : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) {α : ℝ≥0}, 2 ≤ n → 0 < α → α < 1 →
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsC2AlphaDomain hn Ω α →
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ : ℝ}, 0 ≤ Mφ →
      ContinuousOn φ (closure Ω) → ContDiffOn ℝ 1 φ Ω →
      (∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ) →
      HolderOnWith Mφ.toNNReal α (fderiv ℝ φ) Ω →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 w ∧
        (∀ x, |w x| ≤ C * Mφ ∧ ‖fderiv ℝ w x‖ ≤ C * Mφ ∧
          ‖iteratedFDeriv ℝ 2 w x‖ ≤ C * Mφ) ∧
        HolderWith (C * Mφ).toNNReal α (iteratedFDeriv ℝ 2 w) ∧
        ∀ z ∈ frontier Ω, fderiv ℝ w z (-inwardUnitNormal Ω z) = φ z

/-- **The base Neumann problem on `Ω`.** There is `μ₀ > 0` such that for every `μ ≥ μ₀` there is
`C > 0` with: for `f` bounded and `α`-Hölder in `Ω` (`|f| ≤ M_f`, `[f]_α ≤ M_f`) and
`φ ∈ C(Ω̄) ∩ C¹(Ω)` (`|φ|, ‖Dφ‖, [Dφ]_α ≤ M_φ` in `Ω`), the problem `Δu - μu = f` in `Ω`,
`Du · ν = φ` on `∂Ω` (`ν = -inwardUnitNormal Ω`) has a solution in the `C^{2,α}(Ω̄)` encoding of
Theorem 6.31 with `|u|, ‖Du‖, ‖D²u‖, [D²u]_α ≤ C (M_f + M_φ)` in `Ω`, and it is unique among
`v ∈ C(Ω̄) ∩ C²(Ω)` with a continuous gradient extension `Dv` to `Ω̄`. -/
@[expose] def BaseProblemOn {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ≥0) : Prop :=
  ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, μ₀ ≤ μ → ∃ C : ℝ, 0 < C ∧
    ∀ {f φ : EuclideanSpace ℝ (Fin n) → ℝ} {Mf Mφ : ℝ}, 0 ≤ Mf → 0 ≤ Mφ →
      (∀ x ∈ Ω, |f x| ≤ Mf) → HolderOnWith Mf.toNNReal α f Ω →
      ContinuousOn φ (closure Ω) → ContDiffOn ℝ 1 φ Ω →
      (∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ) →
      HolderOnWith Mφ.toNNReal α (fderiv ℝ φ) Ω →
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        (ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
          ContinuousOn Du (closure Ω) ∧ EqOn Du (fderiv ℝ u) Ω ∧
          (∀ x ∈ Ω, |u x| ≤ C * (Mf + Mφ) ∧ ‖fderiv ℝ u x‖ ≤ C * (Mf + Mφ) ∧
            ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (Mf + Mφ)) ∧
          HolderOnWith (C * (Mf + Mφ)).toNNReal α (iteratedFDeriv ℝ 2 u) Ω ∧
          (∀ x ∈ Ω, nonDivergenceOp (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -μ) u x = f x) ∧
          (∀ z ∈ frontier Ω, Du z (-inwardUnitNormal Ω z) = φ z)) ∧
        ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ)
          (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
          ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
          ContinuousOn Dv (closure Ω) → EqOn Dv (fderiv ℝ v) Ω →
          (∀ x ∈ Ω, nonDivergenceOp (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -μ) v x = f x) →
          (∀ z ∈ frontier Ω, Dv z (-inwardUnitNormal Ω z) = φ z) →
          EqOn v u (closure Ω)

end ReactionDiffusionLib.ObliqueProblem.BaseProblem

end
