/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
import ReactionDiffusionLib.Proof.LamLou_3_1_3

/-!
# Theorem 3.1.2 under irreducibility on each time slice (Lam–Lou, Remark 3.1.3)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Remark 3.1.3 (p. 60). In the book: the condition `inf_{Ω_T} c_{kℓ} > 0` for all `k ≠ ℓ` may be
replaced by `c_{kℓ} ≥ 0` in `Ω` for `k ≠ ℓ` together with irreducibility of the matrix
`(sup_{Ω_T} c_{kℓ})`; for autonomous coefficients the book refers to [9, Lemmas 4.1 and 4.3].
Irreducibility as defined in Theorem 3.2.6 (p. 65).

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_3_1_3`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1,
  pp. 59–62; Definition 1.1.1, pp. 4–5.
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 3.1.3** (p. 60). In the book: the condition `inf_{Ω_T} c_{kℓ} > 0` for all
`k ≠ ℓ` may be replaced by `c_{kℓ} ≥ 0` in `Ω` for `k ≠ ℓ` together with irreducibility of the
matrix `(sup_{Ω_T} c_{kℓ})`; for autonomous coefficients the book refers to [9, Lemmas 4.1 and 4.3].
Irreducibility as defined in Theorem 3.2.6 (p. 65).

Encoding.
* Hypotheses of `lamlou_thm_3_1_2_ii` with `inf_{Ω_T} c_{kℓ} > 0` replaced by: `c_{kℓ} ≥ 0` in
  `Ω_T` for `k ≠ ℓ`, and for every `t ∈ (0, T]` the matrix `(sup_{x ∈ Ω} c_{kℓ}(x, t))`, given
  through `IsLUB` (no `sSup`), is irreducible in the sense of Theorem 3.2.6 (as in
  `lamlou_thm_3_2_6`). The supremum is read over each time slice `Ω × {t}`; for autonomous
  `c_{kℓ}(x)` this is the supremum over `Ω_T`.
* Conclusion: `u_k = 0` on `Ω × (0, t_0]` for every `k`. -/
theorem lamlou_rem_3_1_3 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}
    (hset : ∀ k, IsParabolicSetting Ω T (a k) (b k) (fun _ => 0))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l)
    (hirr : ∀ t ∈ Set.Ioc 0 T, ∃ M : Matrix (Fin K) (Fin K) ℝ,
      (∀ k l, IsLUB ((fun x => C (x, t) k l) '' Ω) (M k l)) ∧
      ∃ m : ℕ, 1 ≤ m ∧ ∃ α : ℝ, 0 < α ∧
        ∀ k l, 0 < ((α • (1 : Matrix (Fin K) (Fin K) ℝ) + M) ^ m) k l)
    {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Set.Icc 0 T))
    (hu_nonpos : ∀ k, ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, u k X ≤ 0)
    (hu : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Set.Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => ∑ l, C X k l * u l X) (u k))
    {k0 : Fin K} {X0 : EuclideanSpace ℝ (Fin N) × ℝ}
    (hX0 : X0 ∈ Ω ×ˢ Set.Ioc 0 T) (hzero : u k0 X0 = 0) :
    ∀ k, ∀ X ∈ Ω ×ˢ Set.Ioc 0 X0.2, u k X = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_3_1_3
      hset hC hcoop hirr hu_cont hu_nonpos hu hX0 hzero
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
