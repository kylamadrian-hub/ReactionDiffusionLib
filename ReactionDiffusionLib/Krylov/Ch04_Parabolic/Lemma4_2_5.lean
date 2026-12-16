/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.ParabolicCylinder
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ModelOperator
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.NormSqDmUxx
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.NormSqDmUt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ReactionDiffusionLib.Proof.Krylov_4_2_5

/-!
# Krylov, Lemma 4.2.5 (p. 102)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 4, p. 102:
"**5. Lemma.** Let `m ∈ {0,1,2,...}` and let `u ∈ C_0^∞(ℝ^{d+1})` be such that `Lu + u_t`
vanishes in `Q_2`. Then `max_{Q_1}(|D^m u_xx|² + |D^m u_t|²) ≤ N ∫_{Q_2} |u_xx|² dxdt`, (9)
where `N = N(d, m, κ)`."

Chapter 4 setting (p. 93): `Lu(t,x) = a^{ij}(t) u_{x^i x^j}(t,x)` with `a` as in `IsCh4Coeff`,
`κ ∈ (0,1)`; `Q_r(t,x) = (t, t + r²) × B_r(x)`, `Q_r = Q_r(0,0)`.

Encoding. `u ∈ C_0^∞(ℝ^{d+1})`: `ContDiff ℝ ∞ u` and compact support (Preface, p. xv), complex
valued; `u_t`, `u_{x^i x^j}` are the classical derivatives `dTc`, `dXXc`. "`Lu + u_t` vanishes
in `Q_2`" is read almost everywhere in `Q_2` (Preface, p. xv; for smooth `u` the same as
everywhere in the open set `Q_2`). "`max_{Q_1}`" is a bound at every point of `Q_1`
(equivalent, by continuity). `|D^m u_xx|²`, `|D^m u_t|²` are `normSqDmUxx`, `normSqDmUt`;
`|u_xx|` is `hessNorm`. `N = N(d,m,κ)`: chosen after `d, m, κ` and before `a, u`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ContDiff

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Lemma 4.2.5 (p. 102).** Let `κ ∈ (0,1)` and `m ∈ {0,1,2,...}`. There is
`N = N(d,m,κ)` such that for every Chapter 4 coefficient `a` and every `u ∈ C_0^∞(ℝ^{d+1})` with
`Lu + u_t = 0` in `Q_2`: `|D^m u_xx|² + |D^m u_t|² ≤ N ∫_{Q_2} |u_xx|²` at every point of `Q_1`. -/
theorem krylov_lemma_4_2_5 (d m : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) :
    ∃ N : ℝ, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ u : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
        (∀ᵐ z ∂(volume.restrict (parabolicCylinder 2 0)), modelOp a (dXXc u) z + dTc u z = 0) →
        ∀ z ∈ parabolicCylinder 1 (0 : ℝ × (Fin d → ℝ)),
          normSqDmUxx m u z + normSqDmUt m u z ≤
            N * ∫ w in parabolicCylinder 2 0, hessNorm (dXXc u) w ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_lemma_4_2_5 d m hκ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
