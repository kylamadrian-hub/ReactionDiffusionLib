/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.GreenOp
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import ReactionDiffusionLib.Proof.Krylov_2_2_11_i

/-!
# Krylov, Lemma 2.2.11 (i) (p. 55)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §2, p. 55:
"**11. Lemma.** Let `λ > 0` and `p ∈ [1,∞)`. We assert the following.
(i) The operator `𝒢_λ` is a bounded operator acting from `𝓛_p(ℝ^{d+1}_T)` into
`𝓛_p(ℝ^{d+1}_T)` and its norm is not greater than `λ^{−1}`."

`𝒢_λ` is `greenOp a λ` (Remark 2.1.3, (6)), built from the coefficients `a` of the operator
`L = a^{ij}(t) D_{ij}` of §2.1 (p. 45: measurable, depending on `t` only, elliptic in the sense
of Definition 1.4.1 with constant `κ > 0`; encoded by `IsCh4Coeff κ a` with `0 < κ`).
`T ∈ [−∞, ∞)` (p. 46); `ℝ^{d+1}_T = halfSpace d T`. Functions are complex-valued
(Preface, p. xv).

Encoding. "`𝒢_λ` acts from `𝓛_p(ℝ^{d+1}_T)` into `𝓛_p(ℝ^{d+1}_T)` with norm `≤ λ^{−1}`": for
every `f ∈ 𝓛_p(ℝ^{d+1}_T)`, (a) for almost every `(t, x) ∈ ℝ^{d+1}_T` the integrand of (6),
`(r, y) ↦ e^{−λr} f(t + r, x − y) p(t, t + r, y)`, is integrable on `(0, ∞) × ℝ^d` (so `𝒢_λ f`
is given by absolutely convergent integrals, and is linear in `f`), (b) `𝒢_λ f ∈ 𝓛_p(ℝ^{d+1}_T)`
and (c) `‖𝒢_λ f‖_{𝓛_p(ℝ^{d+1}_T)} ≤ λ^{−1} ‖f‖_{𝓛_p(ℝ^{d+1}_T)}`. Only values of `f` on
`ℝ^{d+1}_T` enter (6) at points of `ℝ^{d+1}_T`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Lemma 2.2.11 (i) (p. 55).** Let `λ > 0`, `p ∈ [1,∞)`, `T ∈ [−∞,∞)`. For every
`f ∈ 𝓛_p(ℝ^{d+1}_T)` the integral (6) defining `𝒢_λ f` converges absolutely at almost every
point of `ℝ^{d+1}_T`, `𝒢_λ f ∈ 𝓛_p(ℝ^{d+1}_T)`, and
`‖𝒢_λ f‖_{𝓛_p(ℝ^{d+1}_T)} ≤ λ^{−1} ‖f‖_{𝓛_p(ℝ^{d+1}_T)}`. -/
theorem krylov_lemma_2_2_11_i (d : ℕ) {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p < ⊤)
    (T : WithBot ℝ) (f : ℝ × (Fin d → ℝ) → ℂ)
    (hf : MemLp f p (volume.restrict (halfSpace d T))) :
    (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
      Integrable (fun q : ℝ × (Fin d → ℝ) => (Real.exp (-(lam * q.1)) : ℂ) *
          (f (z.1 + q.1, z.2 - q.2) * (heatKernelP a z.1 (z.1 + q.1) q.2 : ℂ)))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ)))) ∧
    MemLp (greenOp a lam f) p (volume.restrict (halfSpace d T)) ∧
    eLpNorm (greenOp a lam f) p (volume.restrict (halfSpace d T)) ≤
      ENNReal.ofReal lam⁻¹ * eLpNorm f p (volume.restrict (halfSpace d T)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_lemma_2_2_11_i d hκ ha hlam hp hp' T f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
