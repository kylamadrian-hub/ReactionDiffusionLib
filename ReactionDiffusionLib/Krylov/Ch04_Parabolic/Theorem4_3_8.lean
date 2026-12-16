/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch01_Elliptic.IsW2pSobolev
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ModelOperator
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ConstantOperator
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
import ReactionDiffusionLib.Proof.Krylov_4_3_8

/-!
# Krylov, Theorem 4.3.8 (p. 109)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 4, §3, Theorem 8 (p. 109):

"**8. Theorem.** Let `p ∈ (1,∞)`, `λ > 0`, `T ∈ [−∞,∞)`.
(i) Then for any `f ∈ L_p(ℝ^{d+1}_T)` there is a unique `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` such that
`Lu + u_t − λu = f`. (6)
Furthermore, for an `N = N(d,κ,p)` and any `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` we have
`‖u_t‖_{L_p(ℝ^{d+1}_T)} + ‖u_xx‖_{L_p(ℝ^{d+1}_T)} + λ‖u‖_{L_p(ℝ^{d+1}_T)}
  ≤ N‖Lu + u_t − λu‖_{L_p(ℝ^{d+1}_T)}`. (7)
(ii) Assume that the coefficients of `L` are independent of `t` (that is, they are constant).
Then for any `f ∈ L_p` there is a unique `u ∈ W^2_p` such that `Lu − λu = f`.
Furthermore, for an `N = N(d,κ,p)` and any `u ∈ W^2_p` we have
`‖u_xx‖_{L_p} + λ‖u‖_{L_p} ≤ N‖Lu − λu‖_{L_p}`. (8)"

`L = a^{ij} D_{ij}` with `a` as on p. 93 (`IsCh4Coeff`), `κ ∈ (0,1)`. Equations hold almost
everywhere (Preface, p. xv: "`f = g` in `D`" means a.e. in `D`), with the Sobolev derivatives of
`u`. The statement is the conjunction of parts (i) and (ii); each part has its own constant `N`
(each part says "for an `N = N(d,κ,p)`"), chosen after `d, κ, p` and before `a`, `λ`, `T` and
the data. Constant coefficients are encoded as `a(t) ≡ A`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped NNReal ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Theorem 4.3.8 (p. 109).** Let `p ∈ (1,∞)` and `κ ∈ (0,1)`.
(i) There is `N = N(d,κ,p)` such that for every Chapter 4 coefficient `a`, every `λ > 0` and
`T ∈ [−∞,∞)`: for every `f ∈ L_p(ℝ^{d+1}_T)` the equation `Lu + u_t − λu = f` has a unique
solution `u ∈ W^{1,2}_p(ℝ^{d+1}_T)`, and every `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` satisfies (7).
(ii) There is `N = N(d,κ,p)` such that for every constant coefficient `A` and every `λ > 0`:
for every `f ∈ L_p(ℝ^d)` the equation `Lu − λu = f` has a unique solution `u ∈ W^2_p(ℝ^d)`,
and every `u ∈ W^2_p(ℝ^d)` satisfies (8). -/
theorem krylov_thm_4_3_8 (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) :
    (∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ lam : ℝ, 0 < lam → ∀ T : WithBot ℝ,
        (∀ f : ℝ × (Fin d → ℝ) → ℂ, MemLp f p (volume.restrict (halfSpace d T)) →
          ∃ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx ∧
            (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
              modelOp a uxx z + ut z - (lam : ℂ) * u z = f z) ∧
            ∀ u' ut' ux' uxx', IsW12pSobolev p (halfSpace d T) u' ut' ux' uxx' →
              (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
                modelOp a uxx' z + ut' z - (lam : ℂ) * u' z = f z) →
              u' =ᵐ[volume.restrict (halfSpace d T)] u) ∧
        ∀ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx →
          eLpNorm ut p (volume.restrict (halfSpace d T)) +
              eLpNorm (hessNorm uxx) p (volume.restrict (halfSpace d T)) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict (halfSpace d T)) ≤
            (N : ℝ≥0∞) * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
              (volume.restrict (halfSpace d T))) ∧
    (∃ N : ℝ≥0, ∀ A : Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ lam : ℝ, 0 < lam →
        (∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
          ∃ u ux uxx, IsW2pSobolev p u ux uxx ∧
            (∀ᵐ x ∂volume, constOp A uxx x - (lam : ℂ) * u x = f x) ∧
            ∀ u' ux' uxx', IsW2pSobolev p u' ux' uxx' →
              (∀ᵐ x ∂volume, constOp A uxx' x - (lam : ℂ) * u' x = f x) →
              u' =ᵐ[volume] u) ∧
        ∀ u ux uxx, IsW2pSobolev p u ux uxx →
          eLpNorm (hessNorm uxx) p volume + ENNReal.ofReal lam * eLpNorm u p volume ≤
            (N : ℝ≥0∞) * eLpNorm (fun x => constOp A uxx x - (lam : ℂ) * u x) p volume) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_thm_4_3_8 d hκ hp hp'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
