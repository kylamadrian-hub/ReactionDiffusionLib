/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_1_3_12

/-!
# Positive supersolutions bound the principal eigenvalue from below (Lam–Lou, Lemma 1.3.12)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, p. 19: for
simplicity the book additionally assumes `a^{ij}, b^i, c ∈ C^α(Ω̄)` and `p^i ∈ C^{1+α}(Ω̄)`, so
that by Schauder theory ([30, Chapter 2]) the principal eigenfunction lies in `C^{2+α}(Ω̄)`.
Lemma 1.3.12: under the hypotheses of Theorem 1.3.6, let `μ_1` be the principal eigenvalue of
(1.23), and let `w ∈ C(Ω̄)`, `w > 0` in `Ω̄`, and a constant `μ̲` be such that `w` is a
supersolution in the sense of (1.35): `L w ≥ μ̲ w` in `Ω` and `B w ≥ 0` on `∂Ω`, in the
generalized sense. Then `μ_1 ≥ μ̲`, with equality if and only if `w` is the corresponding
eigenfunction, i.e. (1.35) holds with equalities.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_1_3_12`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma
  1.3.12, pp. 19–20.
-/

public section

namespace ReactionDiffusionLib.LamLou

open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma 1.3.12** (p. 19). In the book: under the hypotheses of Theorem 1.3.6, let
`μ_1` be the principal eigenvalue of (1.23), and let `w ∈ C(Ω̄)`, `w > 0` in `Ω̄`, and a
constant `μ̲` be such that `w` is a supersolution in the sense of (1.35): `L w ≥ μ̲ w` in `Ω`
and `B w ≥ 0` on `∂Ω`, in the generalized sense. Then `μ_1 ≥ μ̲`, with equality if and only if
`w` is the corresponding eigenfunction, i.e. (1.35) holds with equalities.

Encoding.
* "The assumptions of Theorem 1.3.6": the standing setting `IsObliqueEllipticSetting`, with the
  additional assumptions of p. 19, `a^{ij}, b^i, c ∈ C^α(Ω̄)` (`α`-Hölder on `Ω`; continuity on
  `Ω̄` is in the setting) and `p^i ∈ C^{1+α}(Ω̄)`, read for `i = 0, …, N`: `p ∈ C^{1+α}(Ω̄)` and
  `p^0 ∈ C^{1+α}(Ω̄)` (each continuous on `Ω̄`, `C¹` in `Ω`, with bounded and `α`-Hölder
  derivative in `Ω`), `0 < α < 1`. The Lipschitz condition on `p`, `p_0` assumed in
  `lamlou_thm_1_3_6` is not assumed (`μ_1` is given).
* "`μ_1` is the principal eigenvalue of (1.23)": `IsObliquePrincipalEigenvalue … μ_1`.
* `μ̲` is `μ`; (1.35) in the generalized sense of Definition 1.2.2 (`IsObliqueGenSupersolution`
  with `D = Ω`).
* "Equalities hold in (1.35)": `w` is a classical solution of `L w = μ̲ w`, `B w = 0`
  (`IsObliqueClassicalSolution`; the proof, p. 20, shows "`w` satisfies (1.23) in the classical
  sense"). -/
theorem lamlou_lem_1_3_12 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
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
    (hw_pos : ∀ x ∈ closure Ω, 0 < w x) (hw : IsObliqueGenSupersolution Ω Ω a b c p p0 μ w) :
    μ ≤ μ1 ∧ (μ1 = μ ↔ IsObliqueClassicalSolution Ω a b c p p0 μ w) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_1_3_12
      hset hα hα1 ha hb hc hp hp0 hμ1 hw_cont hw_pos hw
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
