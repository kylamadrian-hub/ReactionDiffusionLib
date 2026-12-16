/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import ReactionDiffusionLib.Proof.Cor9_24

/-!
# Gilbarg–Trudinger Corollary 9.24: the interior Hölder estimate

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., §9.8,
Corollary 9.24, p. 250, under the standing setting (9.47) (`Condition947`). `Lu` is `strongOp`
evaluated with the weak derivatives of `u ∈ W^{2,n}(Ω)` (`HasW2pWeakDerivs`).

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_24`: the estimate (9.62).
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open MeasureTheory Metric
open scoped ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Gilbarg–Trudinger Corollary 9.24** (p. 250). "Let `u ∈ W^{2,n}(Ω)` satisfy the equation
`Lu = f` in `Ω`. Then, for any ball `B₀ = B_{R₀}(y) ⊂ Ω` and `R ≤ R₀`, we have
(9.62) `osc_{B_R(y)} u ≤ C (R/R₀)^α (osc_{B₀} u + k̄R₀)`,
where `C = C(n, γ, νR₀²)`, `α = α(n, γ, νR₀²)` are positive constants and
`k̄ = ‖f − cu‖_{n;B₀}`."

Encoding.
* `k̄` is read as `λ⁻¹‖f − cu‖_{n;B₀}`, with `λ` the strict-ellipticity constant `lam` of
  `Condition947`. This is the normalisation `λ ≡ 1` of the proof of Theorem 9.22 (p. 246:
  "replacing `L, f` by `L/λ, f/λ`") made explicit, as in `k = λ⁻¹(…)` of Theorem 8.22.
* `C` and `α` are chosen after `n`, `γ`, `K` and before all data; they serve every datum with
  `νR₀² ≤ K` (equivalent to functions of `(n, γ, νR₀²)`, as for Theorem 9.20).
* `Lu = f` almost everywhere in `Ω`. No integrability of `f` is assumed (none is printed); the
  norm `‖f − cu‖_{n;B₀}` is read in `[0, ∞]` as `eLpNorm`.
* `osc` is the essential oscillation `ess sup − ess inf`. `osc_{B₀} u` enters through every pair
  of a.e. bounds `m ≤ u ≤ M` on `B₀` (the infimum of `M − m` is `osc_{B₀} u`; if there is none,
  `osc_{B₀} u = ∞` and (9.62) is empty). `osc_{B_R(y)} u ≤ X` is stated as `u(x) − u(x') ≤ X`
  for almost every `x'` and then almost every `x` in `B_R(y)`, which is equivalent.
* The right-hand side is read in `[0, ∞]`. If `R ≤ 0` then `B_R(y) = ∅` and the claim is empty.

Recorded deviations: `n ≥ 1` (GT: `n ≥ 2`, p. 9); `Ω` is an open set, not necessarily connected
(GT's domain is connected, p. 9); `aⁱʲ = aʲⁱ` and measurability of the coefficients are not
assumed. -/
theorem gt_cor_9_24 {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R₀ R m M : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x = f x) →
        ball y R₀ ⊆ Ω → R ≤ R₀ → ν * R₀ ^ 2 ≤ K →
        (∀ᵐ x ∂(volume.restrict (ball y R₀)), m ≤ u x ∧ u x ≤ M) →
        ∀ᵐ x' ∂(volume.restrict (ball y R)), ∀ᵐ x ∂(volume.restrict (ball y R)),
          ENNReal.ofReal (u x - u x') ≤ ENNReal.ofReal (C * (R / R₀) ^ α) *
            (ENNReal.ofReal (M - m) + ENNReal.ofReal (R₀ / lam) *
              eLpNorm (fun z ↦ f z - c z * u z) n (volume.restrict (ball y R₀))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.gt_cor_9_24 hn γ K
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.GilbargTrudinger

end
-- FROZEN_ANCHOR_SUFFIX_END
