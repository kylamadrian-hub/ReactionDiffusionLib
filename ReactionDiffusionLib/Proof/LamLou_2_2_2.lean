/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Rem222

/-!
# Provider of Lam–Lou, Remark 2.2.2

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_2`.
Exports `ReactionDiffusionLib.Proof.lamlou_rem_2_2_2` with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_2`. -/
theorem lamlou_rem_2_2_2 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicObliqueSetting Ω 1 a b c p 0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + 1) = a (x, t) ∧ b (x, t + 1) = b (x, t) ∧ c (x, t + 1) = c (x, t))
    (_hpper : ∀ x ∈ frontier Ω, ∀ t : ℝ, p (x, t + 1) = p (x, t)) {lam1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1 a b c p 0 lam1) :
    -(∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) ≤ lam1 ∧
      lam1 ≤ -(∫ t in (0 : ℝ)..1, sInf ((fun x => c (x, t)) '' Ω)) :=
  Internal.Ch02Qual.rem_2_2_2 hset hper hlam1

end ReactionDiffusionLib.Proof

end
