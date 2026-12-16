/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.ParabolicCylinder
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.NormSqDmUxx
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.NormSqDmUt
public import ReactionDiffusionLib.Krylov.Internal.Ch02.PartialDerivBridge
public import ReactionDiffusionLib.Krylov.Internal.Ch04.Lemma4_2_5

/-!
# Bridges between the public and the internal objects of Krylov, §4.2

* `parabolicCylinder r 0 = cylQ d r` (`Q_r = (0, r²) × B_r`).
* For `u ∈ C^∞`, the iterated line derivatives `dxsC β` are the internal `dxs β`, and
  `normSqDmUxx m u`, `normSqDmUt m u` are the internal `normSqDmUxxF m u`, `normSqDmUtF m u`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open scoped ContDiff

variable {d : ℕ}

theorem parabolicCylinder_zero_eq_cylQ (r : ℝ) :
    parabolicCylinder r (0 : ℝ × (Fin d → ℝ)) = cylQ d r := by
  ext z
  simp [parabolicCylinder, cylQ, euclBall, eBall]

theorem dxsC_eq_dxs {n : ℕ} (β : Fin n → Fin d) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ ∞ g) : dxsC β g = dxs β g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dxsC_succ_eq_fderiv_of_contDiff β hg, ih (Fin.tail β), dxs_succ]
    rfl

theorem normSqDmUxx_eq (m : ℕ) {u : ℝ × (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) :
    normSqDmUxx m u = normSqDmUxxF m u := by
  funext z
  simp only [normSqDmUxx, normSqDmUxxF, dXXc_eq_dXXcF hu]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [dxsC_eq_dxs β (contDiff_dXXcF i j hu)]

theorem normSqDmUt_eq (m : ℕ) {u : ℝ × (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) :
    normSqDmUt m u = normSqDmUtF m u := by
  funext z
  simp only [normSqDmUt, normSqDmUtF, dTc_eq_dTcF hu]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [dxsC_eq_dxs β (contDiff_dTcF hu)]

end ReactionDiffusionLib.Krylov

end
