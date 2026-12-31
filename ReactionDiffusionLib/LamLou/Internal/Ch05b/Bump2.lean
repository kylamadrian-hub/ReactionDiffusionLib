/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Bump
public import PaperLib.Analysis.EllipticPDE.NonDivergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The cubic bump `((r² − |x − y|²)⁺)³` as a `C²` function

Complements `SmallDiffusion.Bump`: the bump is `C²` on `ℝᴺ`, its Hessian is `bumpD2`, and the
operator `d Δ + c` of `A + K · bump` is computed.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.contDiff_bump`
* `ReactionDiffusionLib.LamLou.Internal.Ch05b.nonDivergenceOp_const_add_mul_bump`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.SmallDiffusion

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

theorem contDiff_posPart_cube : ContDiff ℝ 2 (fun t : ℝ => max t 0 ^ 3) := by
  have hd3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => max t 0 ^ 3) ((3 : ℕ) * max t 0 ^ (3 - 1)) t :=
    fun t => hasDerivAt_posPart_pow (by norm_num) t
  have hd2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => max t 0 ^ 2) ((2 : ℕ) * max t 0 ^ (2 - 1)) t :=
    fun t => hasDerivAt_posPart_pow le_rfl t
  have hderiv3 : deriv (fun t : ℝ => max t 0 ^ 3) = fun t => 3 * max t 0 ^ 2 := by
    funext t
    rw [(hd3 t).deriv]
    norm_num
  have hderiv2 : deriv (fun t : ℝ => 3 * max t 0 ^ 2) = fun t => 3 * (2 * max t 0) := by
    funext t
    rw [((hd2 t).const_mul 3).deriv]
    norm_num
  have h1 : ContDiff ℝ 1 (fun t : ℝ => 3 * max t 0 ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => ((hd2 t).const_mul 3).differentiableAt, ?_⟩
    rw [hderiv2]
    fun_prop
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun t => (hd3 t).differentiableAt, by simp, by rw [hderiv3]; exact h1⟩

theorem contDiff_bumpArg (r : ℝ) (y : E) : ContDiff ℝ 2 (bumpArg r y) :=
  contDiff_const.sub (ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const))

theorem contDiff_bump (r : ℝ) (y : E) : ContDiff ℝ 2 (bump r y) :=
  contDiff_posPart_cube.comp (contDiff_bumpArg r y)

theorem fderiv_fderiv_bump_apply (r : ℝ) (y x : E) (i j : Fin N) :
    fderiv ℝ (fderiv ℝ (bump r y)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      bumpD2 r y i j x := by
  have hd : Differentiable ℝ (fderiv ℝ (bump r y)) :=
    ((contDiff_bump r y).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h1 : (fun z => fderiv ℝ (bump r y) z (EuclideanSpace.single j 1)) = bumpD r y j :=
    funext fun z => fderiv_bump_apply_single r y z j
  have h2 := fderiv_clm_apply (hd x) (differentiableAt_const (EuclideanSpace.single j 1 : E))
  rw [h1] at h2
  rw [← fderiv_bumpD_apply_single r y x i j, h2]
  simp

/-- `d Δ(A + K W) + c (A + K W)` for the bump `W`. -/
theorem nonDivergenceOp_const_add_mul_bump (d A K r : ℝ) (y : E) (c : E → ℝ) (x : E) :
    nonDivergenceOp (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun z => A + K * bump r y z) x =
      d * K * ∑ i, bumpD2 r y i i x + c x * (A + K * bump r y x) := by
  have hb := contDiff_bump r y
  have hbd : Differentiable ℝ (bump r y) := hb.differentiable two_ne_zero
  have hd : Differentiable ℝ (fderiv ℝ (bump r y)) :=
    (hb.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have e1 : fderiv ℝ (fun z => A + K * bump r y z) = fun z => K • fderiv ℝ (bump r y) z := by
    funext z
    rw [fderiv_const_add, fderiv_const_mul (hbd z)]
  have e2 : fderiv ℝ (fderiv ℝ (fun z => A + K * bump r y z)) x =
      K • fderiv ℝ (fderiv ℝ (bump r y)) x := by
    rw [e1]
    exact ((hd x).hasFDerivAt.const_smul K).fderiv
  rw [nonDivergenceOp_def]
  dsimp only
  rw [e2]
  simp only [Pi.zero_apply, map_zero, add_zero, smul_apply, smul_eq_mul,
    fderiv_fderiv_bump_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, add_left_inj]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem fderiv_bump_eq_zero_of_lt {r : ℝ} (hr : 0 ≤ r) {y x : E} (hx : r < ‖x - y‖) :
    fderiv ℝ (bump r y) x = 0 := by
  have h : bump r y = fun x => max (bumpArg r y x) 0 ^ 3 := rfl
  rw [h, (hasFDerivAt_posPart_pow_bumpArg (k := 3) (by norm_num) r y x).fderiv,
    max_eq_right (bumpArg_neg_of_lt hr hx).le]
  simp

theorem bump_le (r : ℝ) (y x : E) : bump r y x ≤ r ^ 6 := by
  have h1 : max (bumpArg r y x) 0 ≤ r ^ 2 :=
    max_le (by simp only [bumpArg]; nlinarith [sq_nonneg ‖x - y‖]) (sq_nonneg r)
  have h2 : 0 ≤ max (bumpArg r y x) 0 := le_max_right _ _
  calc bump r y x = max (bumpArg r y x) 0 ^ 3 := rfl
    _ ≤ (r ^ 2) ^ 3 := pow_le_pow_left₀ h2 h1 3
    _ = r ^ 6 := by ring

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
