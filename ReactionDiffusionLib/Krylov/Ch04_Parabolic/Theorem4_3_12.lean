/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch01_Elliptic.MemW2p
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.MemW12p
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ModelOperator
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ConstantOperator
import ReactionDiffusionLib.Proof.Krylov_4_3_12

/-!
# Krylov, Theorem 4.3.12 (p. 111)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 4, §3, Theorem 12 (p. 111):

"The following theorem says that the solution is independent of the space in which we solve the
equation.
**12. Theorem.** Let `p, q ∈ (1,∞)`, `λ > 0`, `T ∈ [−∞,∞)`.
(i) If `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` and `Lu + u_t − λu ∈ L_q(ℝ^{d+1}_T)`, then
`u ∈ W^{1,2}_q(ℝ^{d+1}_T)`.
(ii) Assume that the coefficients of `L` are independent of `t`, `u ∈ W^2_p`, and
`Lu − λu ∈ L_q`. Then `u ∈ W^2_q`."

`L = a^{ij} D_{ij}` with `a` as on p. 93 (`IsCh4Coeff`), `κ ∈ (0,1)`; `Lu + u_t − λu` and
`Lu − λu` are formed with the Sobolev derivatives of `u` in `W^{1,2}_p`, resp. `W^2_p`. The
statement is the conjunction of parts (i) and (ii) under the shared `p, q, λ`; `T` enters
only part (i), the constant coefficients `a(t) ≡ A` only part (ii).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped NNReal ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Theorem 4.3.12 (p. 111).** Let `p, q ∈ (1,∞)`, `λ > 0`, `κ ∈ (0,1)`.
(i) For `T ∈ [−∞,∞)` and every Chapter 4 coefficient `a`: if `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` (with
Sobolev derivatives `ut, ux, uxx`) and `Lu + u_t − λu ∈ L_q(ℝ^{d+1}_T)`, then
`u ∈ W^{1,2}_q(ℝ^{d+1}_T)`.
(ii) For constant coefficients `a(t) ≡ A`: if `u ∈ W^2_p(ℝ^d)` (with Sobolev derivatives
`ux, uxx`) and `Lu − λu ∈ L_q(ℝ^d)`, then `u ∈ W^2_q(ℝ^d)`. -/
theorem krylov_thm_4_3_12 (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p q : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (hq : 1 < q) (hq' : q < ∞) {lam : ℝ} (hlam : 0 < lam) :
    (∀ (T : WithBot ℝ) (a : ℝ → Matrix (Fin d) (Fin d) ℝ), IsCh4Coeff κ a →
      ∀ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
        (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
        IsW12pSobolev p (halfSpace d T) u ut ux uxx →
        MemLp (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) q
          (volume.restrict (halfSpace d T)) →
        MemW12p q (halfSpace d T) u) ∧
    (∀ A : Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ (u : (Fin d → ℝ) → ℂ) (ux : Fin d → (Fin d → ℝ) → ℂ)
        (uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ),
        IsW2pSobolev p u ux uxx →
        MemLp (fun x => constOp A uxx x - (lam : ℂ) * u x) q volume →
        MemW2p q u) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_thm_4_3_12 d hκ hp hp' hq hq' hlam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
