/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.TimeDeriv
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.SpaceDeriv2
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.SpaceDerivs
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import ReactionDiffusionLib.Krylov.Internal.Ch02.SolvTest

/-!
# Bridge: coordinate-line partial derivatives and `fderiv` (internal)

The partial derivatives `dTc`, `dXc`, `dXXc`, `dxsC` are line derivatives along
coordinate lines (`lineDeriv`), so that they are the classical partial derivatives wherever
those exist. For differentiable functions they agree with the `fderiv` forms used by the
internal proofs (`DifferentiableAt.lineDeriv_eq_fderiv`); for `C^∞` functions all of them are
again `C^∞`, so the bridge applies at every order. For `C^∞` functions `dTc`,
`dXc`, `dXXc` are the internal `dTcF`, `dXcF`, `dXXcF`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open scoped ContDiff

variable {d : ℕ} {u : ℝ × (Fin d → ℝ) → ℂ} {z : ℝ × (Fin d → ℝ)}

/-! ### Pointwise bridges under differentiability -/

theorem dTc_eq_fderiv (hu : DifferentiableAt ℝ u z) : dTc u z = fderiv ℝ u z ((1 : ℝ), 0) :=
  hu.lineDeriv_eq_fderiv

theorem dXc_eq_fderiv (i : Fin d) (hu : DifferentiableAt ℝ u z) :
    dXc u i z = fderiv ℝ u z ((0 : ℝ), Pi.single i 1) :=
  hu.lineDeriv_eq_fderiv

theorem dXXc_eq_fderiv (i j : Fin d) (hu : DifferentiableAt ℝ (dXc u i) z) :
    dXXc u i j z = fderiv ℝ (dXc u i) z ((0 : ℝ), Pi.single j 1) :=
  hu.lineDeriv_eq_fderiv

theorem dxsC_succ_eq_fderiv {n : ℕ} (β : Fin (n + 1) → Fin d)
    (hu : DifferentiableAt ℝ (dxsC (Fin.tail β) u) z) :
    dxsC β u z = fderiv ℝ (dxsC (Fin.tail β) u) z ((0 : ℝ), Pi.single (β 0) 1) :=
  hu.lineDeriv_eq_fderiv

/-! ### Function-level bridges for differentiable functions -/

theorem dTc_eq_fderiv_fun (hu : Differentiable ℝ u) :
    dTc u = fun z => fderiv ℝ u z ((1 : ℝ), 0) :=
  funext fun z => dTc_eq_fderiv (hu z)

theorem dXc_eq_fderiv_fun (i : Fin d) (hu : Differentiable ℝ u) :
    dXc u i = fun z => fderiv ℝ u z ((0 : ℝ), Pi.single i 1) :=
  funext fun z => dXc_eq_fderiv i (hu z)

/-! ### Smoothness is preserved -/

/-- The derivative of a `C^∞` function in a fixed direction is `C^∞`. -/
theorem contDiff_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (v : E) : ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem contDiff_dTc (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (dTc u) := by
  rw [dTc_eq_fderiv_fun (hu.differentiable (by simp))]
  exact contDiff_fderiv_apply hu _

theorem contDiff_dXc (i : Fin d) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (dXc u i) := by
  rw [dXc_eq_fderiv_fun i (hu.differentiable (by simp))]
  exact contDiff_fderiv_apply hu _

theorem contDiff_dXXc (i j : Fin d) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (fun z => dXXc u i j z) :=
  contDiff_dXc j (contDiff_dXc i hu)

theorem contDiff_dxsC {n : ℕ} (β : Fin n → Fin d) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (dxsC β u) := by
  induction n with
  | zero => exact hu
  | succ n ih => exact contDiff_dXc (β 0) (ih (Fin.tail β))

/-! ### Bridges for `C^∞` functions (no differentiability side conditions) -/

theorem dXXc_eq_fderiv_of_contDiff (i j : Fin d) (hu : ContDiff ℝ ∞ u) :
    dXXc u i j z = fderiv ℝ (fun w => fderiv ℝ u w ((0 : ℝ), Pi.single i 1)) z
      ((0 : ℝ), Pi.single j 1) := by
  rw [dXXc_eq_fderiv i j ((contDiff_dXc i hu).differentiable (by simp) z),
    dXc_eq_fderiv_fun i (hu.differentiable (by simp))]

theorem dxsC_succ_eq_fderiv_of_contDiff {n : ℕ} (β : Fin (n + 1) → Fin d)
    (hu : ContDiff ℝ ∞ u) :
    dxsC β u = fun z => fderiv ℝ (dxsC (Fin.tail β) u) z ((0 : ℝ), Pi.single (β 0) 1) :=
  funext fun _ => dxsC_succ_eq_fderiv β
    ((contDiff_dxsC (Fin.tail β) hu).differentiable (by simp) _)

/-! ### The internal `fderiv` forms for `C^∞` functions -/

theorem dTc_eq_dTcF (hu : ContDiff ℝ ∞ u) : dTc u = dTcF u :=
  dTc_eq_fderiv_fun (hu.differentiable (by simp))

theorem dXc_eq_dXcF (i : Fin d) (hu : ContDiff ℝ ∞ u) : dXc u i = dXcF u i :=
  dXc_eq_fderiv_fun i (hu.differentiable (by simp))

theorem dXXc_eq_dXXcF (hu : ContDiff ℝ ∞ u) : dXXc u = dXXcF u := by
  funext i j z
  rw [dXXc_eq_fderiv_of_contDiff i j hu]
  rfl

theorem contDiff_dTcF (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (dTcF u) :=
  contDiff_fderiv_apply hu _

theorem contDiff_dXXcF (i j : Fin d) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (dXXcF u i j) :=
  contDiff_fderiv_apply (contDiff_fderiv_apply hu _) _

end ReactionDiffusionLib.Krylov

end
