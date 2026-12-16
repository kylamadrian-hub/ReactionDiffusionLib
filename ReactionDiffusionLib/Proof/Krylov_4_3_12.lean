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
import ReactionDiffusionLib.Krylov.Internal.Ch04d.Ell

/-!
# Provider of Krylov, Theorem 4.3.12

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_thm_4_3_12`; it exports
`ReactionDiffusionLib.Proof.krylov_thm_4_3_12` with exactly the type of that statement (copied
verbatim from the statement file).

Part (i) is `ReactionDiffusionLib.Krylov.Ch04d.part_i` (`Internal/Ch04d/Chain.lean`), part (ii)
is `ReactionDiffusionLib.Krylov.Ch04d.part_ii` (`Internal/Ch04d/Ell.lean`). Following Krylov's
proof (pp. 111–113), solutions in `W^{1,2}_p` and `W^{1,2}_q` of the same equation coincide when
`(d + 1)|1/p − 1/q| < 1` (cut-offs `ζ(t/n, x/n)`, Hölder's inequality, the estimate (7) and
Fatou's lemma), and a finite chain of exponents connects `p` with `q`; part (ii) is reduced to
the parabolic uniqueness by lifting `u(x)` to `e^{−λt/2}u(x)`.
-/

public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory ReactionDiffusionLib.Krylov
open scoped NNReal ENNReal

/-- **Krylov, Theorem 4.3.12 (p. 111)** (provider). -/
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
  ⟨fun T a ha u ut ux uxx hu hF => Ch04d.part_i hκ hp hp' hq hq' hlam T a ha u ut ux uxx hu hF,
    fun A hA u ux uxx hu hF => Ch04d.part_ii hκ hp hp' hq hq' hlam A hA u ux uxx hu hF⟩

end ReactionDiffusionLib.Proof

end
