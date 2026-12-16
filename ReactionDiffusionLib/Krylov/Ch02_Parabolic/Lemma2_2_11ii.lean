/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.GreenOp
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ModelOperator
import ReactionDiffusionLib.Proof.Krylov_2_2_11_ii

/-!
# Krylov, Lemma 2.2.11 (ii) (p. 55)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §2, p. 55:
"**11. Lemma.** Let `λ > 0` and `p ∈ [1,∞)`. We assert the following. [...]
(ii) For any `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` we have `u = 𝒢_λ(λu − Lu − u_t)`. (8)"

`𝒢_λ` is `greenOp a λ` (Remark 2.1.3, (6)) and `Lu = a^{ij}(t) u_{x^i x^j}` (`modelOp a uxx`),
with the coefficients `a` of §2.1 (p. 45; `IsCh4Coeff κ a`, `0 < κ`). `T ∈ [−∞, ∞)` (p. 46).
`u ∈ W^{1,2}_p(ℝ^{d+1}_T)` is `IsW12pSobolev p (ℝ^{d+1}_T)` with Sobolev derivatives
`ut, ux, uxx`; functions are complex-valued (Preface, p. xv). The equality (8) is an equality of
elements of `𝓛_p(ℝ^{d+1}_T)`, i.e. almost everywhere in `ℝ^{d+1}_T` (Preface, p. xv; the proof
reads both sides as `𝓛_p(ℝ^{d+1}_T)`-valued functions).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Lemma 2.2.11 (ii) (p. 55).** Let `λ > 0`, `p ∈ [1,∞)`, `T ∈ [−∞,∞)`. For every
`u ∈ W^{1,2}_p(ℝ^{d+1}_T)`, `u = 𝒢_λ(λu − Lu − u_t)` almost everywhere in `ℝ^{d+1}_T`. -/
theorem krylov_lemma_2_2_11_ii (d : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p < ⊤) (T : WithBot ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx) :
    u =ᵐ[volume.restrict (halfSpace d T)]
      greenOp a lam (fun z => (lam : ℂ) * u z - modelOp a uxx z - ut z) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_lemma_2_2_11_ii d hκ ha hlam hp hp' T u ut ux uxx hu
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
