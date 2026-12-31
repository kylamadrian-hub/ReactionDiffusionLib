/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_1_3_13

/-!
# Nonnegative subsolutions bound the principal eigenvalue from above (Lam–Lou, Lemma 1.3.13)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022. On p. 19
the book assumes in addition, for simplicity, `a^{ij}, b^i, c ∈ C^α(Ω̄)` and
`p^i ∈ C^{1+α}(Ω̄)`. Lemma 1.3.13 (p. 20), in the book: assume the hypotheses of Theorem 1.3.6,
let `μ_1` be the principal eigenvalue of (1.23), and let `w ∈ C(Ω̄)`, nonnegative and
nontrivial, be a generalized subsolution of (1.23) for some constant `μ̄`, i.e. (1.36)
`L w ≤ μ̄ w` in `Ω`, `B w ≤ 0` on `∂Ω`, in the generalized sense. Then `μ_1 ≤ μ̄`, with equality
exactly when `w` is the corresponding eigenfunction, i.e. when equality holds in (1.36).

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_1_3_13`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma
  1.3.13, p. 20.
-/

public section

namespace ReactionDiffusionLib.LamLou

open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma 1.3.13** (p. 20). In the book: assume the hypotheses of Theorem 1.3.6, let
`μ_1` be the principal eigenvalue of (1.23), and let `w ∈ C(Ω̄)`, nonnegative and nontrivial, be
a generalized subsolution of (1.23) for some constant `μ̄`, i.e. (1.36) `L w ≤ μ̄ w` in `Ω`,
`B w ≤ 0` on `∂Ω`, in the generalized sense. Then `μ_1 ≤ μ̄`, with equality exactly when `w` is
the corresponding eigenfunction, i.e. when equality holds in (1.36).

Encoding.
* Assumptions as in `lamlou_lem_1_3_12` (standing setting, the additional Hölder assumptions of
  p. 19 with `0 < α < 1`, `μ_1` given by `IsObliquePrincipalEigenvalue`).
* `μ̄` is `μ`; `w ≥ 0` on `Ω̄` and `w ≢ 0` on `Ω̄`; (1.36) in the generalized sense of
  Definition 1.2.2 (`IsObliqueGenSubsolution` with `D = Ω`).
* "Equality holds in (1.36)": `w` is a classical solution of `L w = μ̄ w`, `B w = 0`
  (`IsObliqueClassicalSolution`). -/
theorem lamlou_lem_1_3_13 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (ha : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K α (fun x => a x i j) Ω)
    (hb : ∃ K : ℝ≥0, HolderOnWith K α b Ω) (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (hp : ContinuousOn p (closure Ω) ∧ ContDiffOn ℝ 1 p Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p) Ω)
    (hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p0 x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p0) Ω)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b c p p0 μ1)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {μ : ℝ} (hw_cont : ContinuousOn w (closure Ω))
    (hw_nonneg : ∀ x ∈ closure Ω, 0 ≤ w x) (hw_ne : ∃ x ∈ closure Ω, w x ≠ 0)
    (hw : IsObliqueGenSubsolution Ω Ω a b c p p0 μ w) :
    μ1 ≤ μ ∧ (μ1 = μ ↔ IsObliqueClassicalSolution Ω a b c p p0 μ w) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_1_3_13
      hset hα hα1 ha hb hc hp hp0 hμ1 hw_cont hw_nonneg hw_ne hw
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
