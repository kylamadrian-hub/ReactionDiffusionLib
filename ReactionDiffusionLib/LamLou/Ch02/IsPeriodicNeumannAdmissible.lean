/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsC21On

/-!
# The cone `𝕊_+` of §2.2.4 (Lam–Lou, p. 46)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §2.2.4 (p. 46):
the sets
`𝕊 = {ζ ∈ C^{2,1}(C) ∩ C^{1,1}(C̄) : ζ(x, 0) = ζ(x, 1) in Ω, ∇ζ · n = 0 on ∂Ω × [0, 1]}` and
`𝕊_+ = {ζ ∈ 𝕊 : ζ > 0 in C̄}`, where `C = Ω × [0, 1]`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsPeriodicNeumannAdmissible`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §2.2.4, p. 46.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE
open scoped NNReal

/-- **Lam–Lou, §2.2.4 (p. 46), `ζ ∈ 𝕊_+`.** With `C = Ω × [0, 1]`:
* `ζ ∈ C^{2,1}(C)`: `ζ` is of class `C^{2,1}` in the open set `Ω × (0, 1)` (`IsC21On`; the time
  endpoints have measure zero and are not used by any integral of §2.2.4);
* `ζ ∈ C^{1,1}(C̄)` (`∇ζ` Lipschitz, so `Δζ` is bounded): `ζ`, `ζ_t`
  and `D_x ζ` extend continuously to `C̄ = Ω̄ × [0, 1]` (fields `ζt`, `Dζ`, equal in
  `Ω × (0, 1)` to the time derivative and the spatial derivative of `ζ`), and `D_x ζ(·, t)` is
  Lipschitz on `Ω̄` with one constant `K` for all `t ∈ [0, 1]` (operator norm, which is the
  Euclidean norm of `∇ζ`). This is implied by every reading of `C^{1,1}(C̄)` with a Lipschitz
  gradient (jointly in `(x, t)`, or all first derivatives Lipschitz), so `𝕊_+` is at least as
  large as under those readings;
* `∇ζ · n = 0` on `∂Ω × [0, 1]` for the continuous extension `Dζ` (`n = −inwardUnitNormal Ω`,
  the unit outward normal);
* `ζ(x, 0) = ζ(x, 1)` for `x ∈ Ω`;
* `ζ > 0` in `C̄`. -/
def IsPeriodicNeumannAdmissible {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (ζ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  IsC21On (Ω ×ˢ Set.Ioo 0 1) ζ ∧ ContinuousOn ζ (closure Ω ×ˢ Set.Icc 0 1) ∧
    (∃ (ζt : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (Dζ : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ),
      ContinuousOn ζt (closure Ω ×ˢ Set.Icc 0 1) ∧
      ContinuousOn Dζ (closure Ω ×ˢ Set.Icc 0 1) ∧
      (∃ K : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) 1, LipschitzOnWith K (fun x => Dζ (x, t)) (closure Ω)) ∧
      (∀ X ∈ Ω ×ˢ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => ζ (X.1, s)) (ζt X) X.2 ∧
        HasFDerivAt (fun y => ζ (y, X.2)) (Dζ X) X.1) ∧
      ∀ X ∈ frontier Ω ×ˢ Set.Icc (0 : ℝ) 1, Dζ X (-inwardUnitNormal Ω X.1) = 0) ∧
    (∀ x ∈ Ω, ζ (x, 0) = ζ (x, 1)) ∧ ∀ X ∈ closure Ω ×ˢ Set.Icc (0 : ℝ) 1, 0 < ζ X

end ReactionDiffusionLib.LamLou

end
