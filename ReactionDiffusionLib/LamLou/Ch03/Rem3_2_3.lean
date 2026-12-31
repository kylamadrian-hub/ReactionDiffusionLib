/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemPrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_3_2_3

/-!
# Theorem 3.2.2 under irreducibility (Lam–Lou, Remark 3.2.3, p. 63)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 3.2.3
(p. 63): the conclusion of Theorem 3.2.2 remains true when the hypothesis `inf_{Ω_T} c_{kℓ} > 0`
for `k ≠ ℓ` is replaced by `c_{kℓ} ≥ 0` for `k ≠ ℓ` together with irreducibility of the
cooperative matrix `(sup_{Ω_T} c_{kℓ})`. Irreducibility as defined in Theorem 3.2.6 (p. 65):
`(αI + C)^m` is componentwise positive for some `m ≥ 1` and `α > 0`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_3_2_3`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1, p. 59;
  §3.2.1, pp. 62–64.
-/

public section

namespace ReactionDiffusionLib.LamLou

open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 3.2.3** (p. 63). In the book: the conclusion of Theorem 3.2.2 remains true
when the hypothesis `inf_{Ω_T} c_{kℓ} > 0` for `k ≠ ℓ` is replaced by `c_{kℓ} ≥ 0` for `k ≠ ℓ`
together with irreducibility of the cooperative matrix `(sup_{Ω_T} c_{kℓ})`. Irreducibility as
defined in Theorem 3.2.6 (p. 65): `(αI + C)^m` is componentwise positive for some `m ≥ 1` and
`α > 0`.

Encoding.
* Hypotheses of `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_2` with `c_{kℓ} ≥ 0` in `Ω_T`
  (`k ≠ ℓ`, as in Theorem 3.2.1) in place of `inf_{Ω_T} c_{kℓ} > 0`.
* `M = (sup_{Ω_T} c_{kℓ})` is given through `IsLUB` (no `sSup`; it exists since `c_{kℓ}` is
  continuous on the compact `Ω̄_T`), and is irreducible in the sense of Theorem 3.2.6 (as in
  `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_6`).
* The conclusion is that of Theorem 3.2.2 (`IsPeriodicParabolicSystemPrincipalEigenvalue`). -/
theorem lamlou_rem_3_2_3 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ} (hK : 1 ≤ K)
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t))
    (hpper : ∀ k, ∀ x ∈ frontier Ω, ∀ t : ℝ,
      p k (x, t + T) = p k (x, t) ∧ p0 k (x, t + T) = p0 k (x, t))
    (hp : ∀ k, ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p k (x, t) - p k (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 k (x, t) - p0 k (y, s)| ≤ L * (dist x y + |t - s| ^ θ))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l)
    (hirr : ∃ M : Matrix (Fin K) (Fin K) ℝ,
      (∀ k l, IsLUB ((fun X => C X k l) '' (Ω ×ˢ Set.Ioc 0 T)) (M k l)) ∧
      ∃ m : ℕ, 1 ≤ m ∧ ∃ α : ℝ, 0 < α ∧
        ∀ k l, 0 < ((α • (1 : Matrix (Fin K) (Fin K) ℝ) + M) ^ m) k l) :
    ∃ lam1 : ℝ, IsPeriodicParabolicSystemPrincipalEigenvalue Ω T a b C p p0 lam1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_3_2_3 hK hset hC hper hpper hp hcoop hirr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
