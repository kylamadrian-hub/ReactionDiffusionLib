/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.RegularDomains

/-!
# `C^{2,α}` boundary portions (Gilbarg–Trudinger, p. 94)

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, §6.2, p. 94: a
boundary portion `T ⊆ ∂Ω` is of class `C^{k,α}` if at each point `x₀ ∈ T` there is a ball `B`
with `B ∩ ∂Ω ⊆ T` and a one-to-one `ψ` of `B` onto `D ⊆ ℝⁿ` flattening `B ∩ Ω` into `ℝⁿ₊` and
`B ∩ ∂Ω` into `∂ℝⁿ₊`, with `ψ ∈ C^{k,α}(B)`, `ψ⁻¹ ∈ C^{k,α}(D)`. This file records the case
`k = 2` with the chart clause of `TauCeti.PDE.IsC2AlphaDomain` (flattened side `{y | 0 < y₀}`).

## Main definitions

* `ReactionDiffusionLib.GilbargTrudinger.IsC2AlphaBoundaryPortion`: `T` is a `C^{2,α}` boundary
  portion of the open set `Ω`.

Recorded deviations: `n ≥ 1` (GT: `n ≥ 2`, p. 9); `Ω` need not be bounded, nonempty or connected;
an open neighbourhood `U` with a uniform Hölder constant replaces GT's ball `B`.
-/

@[expose] public section

namespace ReactionDiffusionLib.GilbargTrudinger

open Set
open scoped NNReal

/-- `T ⊆ frontier Ω` is a **`C^{2,α}` boundary portion** of the open set `Ω ⊆ ℝⁿ` (`n ≥ 1`)
(Gilbarg–Trudinger §6.2, p. 94): every `x₀ ∈ T` has an open neighbourhood `U` with
`U ∩ ∂Ω ⊆ T` and a `C^{2,α}` diffeomorphism `Φ : U → V` (inverse `Ψ`) flattening `Ω ∩ U` onto
`{y ∈ V | 0 < y₀}`. The chart clause is that of `TauCeti.PDE.IsC2AlphaDomain`.
Deviations from GT: `n ≥ 1` (GT `n ≥ 2`, p. 9); `Ω` need not be bounded, nonempty or connected;
an open set `U` with a uniform Hölder constant in place of GT's ball `B`. -/
def IsC2AlphaBoundaryPortion {n : ℕ} (hn : 0 < n) (Ω T : Set (EuclideanSpace ℝ (Fin n)))
    (α : ℝ≥0) : Prop :=
  IsOpen Ω ∧ T ⊆ frontier Ω ∧
    ∀ x₀ ∈ T,
      ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
        IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ U ∩ frontier Ω ⊆ T ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
        LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
        ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
        HolderOnWith K α (iteratedFDeriv ℝ 2 Φ) U ∧ HolderOnWith K α (iteratedFDeriv ℝ 2 Ψ) V ∧
        ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩

end ReactionDiffusionLib.GilbargTrudinger

end
