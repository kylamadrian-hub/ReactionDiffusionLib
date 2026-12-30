/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Lagrangian
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesG
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesH1
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL1
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL2
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL3
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL4
public import ReactionDiffusionLib.Papers.CalvezLam.VariationalSolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import ReactionDiffusionLib.Viscosity.IsTimeMeasurableHJSubsolution
public import ReactionDiffusionLib.Viscosity.IsTimeMeasurableHJSupersolution
import ReactionDiffusionLib.Proof.CalvezLam_Thm2_v2

/-!
# Theorem 2: `V` is the unique non-negative locally Lipschitz viscosity solution

Calvez–Lam (arXiv:1809.05317v1), Theorem 2 (p. 5): "Under the assumptions (L1)-(L4), given a
function `I(t)` of bounded variation, the variational solution `V(t, x)` given by (1.4) is the
unique locally Lipschitz viscosity solution of (1.1) over `[0, T) × ℝᵈ`."

Readings:
* standing assumptions (pp. 3–4): `H ∈ 𝒞²`, (H1), and `g` satisfies (G);
* "(1.1)" here is the equation `∂ₜu + H(I(t), x, dₓu) = 0` with `u(0, ·) = g`, for solutions
  `u ≥ 0` ("the solution is nonnegative by definition", p. 5); for a given `I` the constraint
  `min u(t, ·) = 0` is not part of the problem (for an arbitrary `I` it fails);
* viscosity solution: supersolution in the sense of Definition 13 (p. 15) and subsolution in the
  sense of Lions–Perthame (1987), formulation (9), both localised in time (on every `(a, b)`),
  for the time-measurable Hamiltonian `(t, x, p) ↦ H(I(t), x, p)`;
* `I` of bounded variation: finite pointwise variation on `(0, T)`;
* existence part (as printed; the paper proves the comparison part): `V` is real-valued on
  `[0, T) × ℝᵈ` and, as a real function, locally Lipschitz on `[0, T) × ℝᵈ`, a viscosity
  solution, and equal to `g` at `t = 0` (`V ≥ 0` is not asserted: for an arbitrary `I` it
  fails); uniqueness part: every such `u` with `u ≥ 0` on `[0, T) × ℝᵈ` equals `V` there.

## Main statements

* `CalvezLam.thm2_v2`

## References

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1, 2018.
-/

@[expose] public section

namespace CalvezLam

open ReactionDiffusionLib.Viscosity

-- FROZEN_ANCHOR_PREFIX_BEGIN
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.CalvezLam.thm2_v2
      H g T I hH hH1 hL1 hL2 hL3 hL4 hg hI
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CalvezLam
-- FROZEN_ANCHOR_SUFFIX_END
