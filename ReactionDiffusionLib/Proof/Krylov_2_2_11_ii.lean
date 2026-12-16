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
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11iiLimit
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11iiSmooth
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11Bound

/-!
# Provider of Krylov, Lemma 2.2.11 (ii)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_lemma_2_2_11_ii`; exports
`ReactionDiffusionLib.Proof.krylov_lemma_2_2_11_ii` with exactly the type of that statement.

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §2, p. 55: "(ii) For any `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` we have `u = 𝒢_λ(λu − Lu − u_t)`.
(8) [...] By (i) both parts of (8) are continuous `𝓛_p(ℝ^{d+1}_T)`-valued functions on
`W^{1,2}_p(ℝ^{d+1}_T)`. Therefore, (8) follows from the fact that it holds on
`C_0^{1,2}(ℝ^{d+1}_T)` by Remark 1.3 and `C_0^{1,2}(ℝ^{d+1}_T)` is dense in
`W^{1,2}_p(ℝ^{d+1}_T)`."

Proof as in the book: Remark 2.1.3 (5) for `C_0^{1,2}` functions is
`ReactionDiffusionLib.Krylov.Lemma2211.smooth_repr` (Fourier transform in `x`), and the passage
to the limit (density, p. 51, and part (i)) is
`ReactionDiffusionLib.Krylov.Lemma2211.lemma_2_2_11_ii_of_smooth`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Chapter 2, §1, Remark 2.1.3 and §2, Lemma 2.2.11.
-/

@[expose] public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory
open scoped ENNReal
open ReactionDiffusionLib.Krylov

/-- **Krylov, Lemma 2.2.11 (ii) (p. 55).** Let `λ > 0`, `p ∈ [1,∞)`, `T ∈ [−∞,∞)`. For every
`u ∈ W^{1,2}_p(ℝ^{d+1}_T)`, `u = 𝒢_λ(λu − Lu − u_t)` almost everywhere in `ℝ^{d+1}_T`. -/
theorem krylov_lemma_2_2_11_ii (d : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p < ⊤) (T : WithBot ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx) :
    u =ᵐ[volume.restrict (halfSpace d T)]
      greenOp a lam (fun z => (lam : ℂ) * u z - modelOp a uxx z - ut z) :=
  Krylov.Lemma2211.lemma_2_2_11_ii_of_smooth d hκ ha hlam hp hp' T
    (fun _ _ _ _ hv hR => (ae_restrict_iff' (Krylov.Lemma2211.measurableSet_halfSpace d T)).2
      (Filter.Eventually.of_forall (Krylov.Lemma2211.smooth_repr hκ ha hlam hv hR.choose_spec)))
    u ut ux uxx hu

end ReactionDiffusionLib.Proof

end
