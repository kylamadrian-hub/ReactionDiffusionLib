/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Barrier
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A `C²` bump with a one-sided Laplacian bound

Test function for the upper bound (1.46) in the proof of Lam–Lou, Proposition 1.3.16 (p. 23):
with `s(x) = r² − |x − y|²`, the function `W = (s⁺)³` is `C²` on `ℝᴺ`, vanishes with its
gradient outside `B_r(y)`, is positive in `B_r(y)`, and satisfies
`ΔW ≥ −((N + 4)² / r²) W` everywhere. (The book uses the Dirichlet principal eigenfunction of
`B_r(x_0)`; any such test function serves.)

## Main statements

* `hasW2pWeakDerivs_bump`
* `neg_mul_bump_le_laplace`
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Asymptotics
open scoped ENNReal RealInnerProductSpace Topology

namespace ReactionDiffusionLib.LamLou.Internal.SmallDiffusion

open ReactionDiffusionLib.GilbargTrudinger

variable {n : ℕ}

/-- `t ↦ (t⁺)ᵏ` is differentiable with derivative `k (t⁺)ᵏ⁻¹` when `k ≥ 2`. -/
theorem hasDerivAt_posPart_pow {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    HasDerivAt (fun s : ℝ => max s 0 ^ k) (k * max t 0 ^ (k - 1)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h0 : (fun s : ℝ => max s 0 ^ k) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [max_eq_right (le_of_lt hs)]
      exact zero_pow (by omega)
    rw [max_eq_right ht.le, zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h0
  · rw [max_self, zero_pow (by omega), mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, zero_pow (show k ≠ 0 by omega), sub_zero, smul_zero]
    refine IsBigO.trans_isLittleO ?_ (isLittleO_pow_id (𝕜 := ℝ) (by omega : 1 < k))
    refine IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
    rw [one_mul, norm_pow, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rcases le_total h 0 with hh | hh
    · rw [max_eq_right hh]; simp
    · rw [max_eq_left hh]
  · have h0 : (fun s : ℝ => max s 0 ^ k) =ᶠ[𝓝 t] fun s => s ^ k := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [max_eq_left (le_of_lt hs)]
    rw [max_eq_left ht.le]
    exact (hasDerivAt_pow k t).congr_of_eventuallyEq h0

/-- `s(x) = r² − |x − y|²`. -/
@[expose] def bumpArg (r : ℝ) (y x : EuclideanSpace ℝ (Fin n)) : ℝ := r ^ 2 - ‖x - y‖ ^ 2

/-- The bump `W(x) = (s(x)⁺)³`. -/
@[expose] def bump (r : ℝ) (y x : EuclideanSpace ℝ (Fin n)) : ℝ := max (bumpArg r y x) 0 ^ 3

/-- `D_j W = −6 (x − y)_j (s⁺)²`. -/
@[expose] def bumpD (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -6 * (x - y) j * max (bumpArg r y x) 0 ^ 2

/-- `D_{ij} W = 24 (x − y)_i (x − y)_j s⁺ − 6 δ_{ij} (s⁺)²`. -/
@[expose] def bumpD2 (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  24 * (x - y) i * (x - y) j * max (bumpArg r y x) 0 -
    6 * (if i = j then 1 else 0) * max (bumpArg r y x) 0 ^ 2

theorem hasFDerivAt_bumpArg (r : ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (bumpArg r y) (-(2 • (innerSL ℝ (x - y)).comp
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) x :=
  ((hasFDerivAt_const _ x).sub ((hasFDerivAt_id x).sub_const y).norm_sq).congr_fderiv
    (by simp)

theorem fderiv_bumpArg_apply (r : ℝ) (y x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (bumpArg r y) x v = -2 * ⟪x - y, v⟫ := by
  rw [(hasFDerivAt_bumpArg r y x).fderiv]
  simp only [neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    nsmul_eq_mul]
  push_cast
  ring

theorem hasFDerivAt_posPart_pow_bumpArg {k : ℕ} (hk : 2 ≤ k) (r : ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x => max (bumpArg r y x) 0 ^ k)
      ((k * max (bumpArg r y x) 0 ^ (k - 1)) • fderiv ℝ (bumpArg r y) x) x := by
  rw [(hasFDerivAt_bumpArg r y x).fderiv]
  exact (hasDerivAt_posPart_pow hk _).comp_hasFDerivAt x (hasFDerivAt_bumpArg r y x)

theorem fderiv_bump_apply_single (r : ℝ) (y x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ (bump r y) x (EuclideanSpace.single i 1) = bumpD r y i x := by
  have h : bump r y = fun x => max (bumpArg r y x) 0 ^ 3 := rfl
  rw [h, (hasFDerivAt_posPart_pow_bumpArg (k := 3) (by norm_num) r y x).fderiv,
    smul_apply, fderiv_bumpArg_apply, EuclideanSpace.inner_single_right,
    bumpD]
  simp only [conj_trivial, one_mul, smul_eq_mul]
  push_cast
  ring

theorem differentiable_bump (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Differentiable ℝ (bump r y) := fun x =>
  (hasFDerivAt_posPart_pow_bumpArg (k := 3) (by norm_num) r y x).differentiableAt

theorem hasFDerivAt_bumpD (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (bumpD r y j)
      ((-6 * (x - y) j) • (((2 : ℕ) * max (bumpArg r y x) 0 ^ (2 - 1)) •
          fderiv ℝ (bumpArg r y) x) +
        max (bumpArg r y x) 0 ^ 2 •
          (-6 : ℝ) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x :=
  ((StrongMax.hasFDerivAt_sub_apply y j x).const_mul (-6 : ℝ)).mul
    (hasFDerivAt_posPart_pow_bumpArg (k := 2) le_rfl r y x)

theorem differentiable_bumpD (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    Differentiable ℝ (bumpD r y j) := fun x => (hasFDerivAt_bumpD r y j x).differentiableAt

theorem fderiv_bumpD_apply_single (r : ℝ) (y x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    fderiv ℝ (bumpD r y j) x (EuclideanSpace.single i 1) = bumpD2 r y i j x := by
  rw [(hasFDerivAt_bumpD r y j x).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    fderiv_bumpArg_apply, bumpD2, EuclideanSpace.inner_single_right]
  simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply]
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h, Ne.symm h]; ring

theorem continuous_bumpArg (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) : Continuous (bumpArg r y) :=
  continuous_const.sub ((continuous_id.sub continuous_const).norm.pow 2)

theorem continuous_bump (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) : Continuous (bump r y) :=
  (differentiable_bump r y).continuous

theorem continuous_bumpD (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    Continuous (bumpD r y j) := (differentiable_bumpD r y j).continuous

theorem continuous_bumpD2 (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    Continuous (bumpD2 r y i j) := by
  unfold bumpD2
  have hc : ∀ k : Fin n, Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ (x - y) k :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (continuous_id.sub continuous_const)
  have hs := continuous_bumpArg r y
  fun_prop

theorem bumpD2_symm (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : bumpD2 r y i j x = bumpD2 r y j i x := by
  simp only [bumpD2, eq_comm (a := i)]
  ring

/-- The bump lies in `W^{2,p}(Ω)` on every bounded `Ω`, with weak derivatives `bumpD`,
`bumpD2`. -/
theorem hasW2pWeakDerivs_bump {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    HasW2pWeakDerivs Ω p (bump r y) (bumpD r y) (bumpD2 r y) :=
  StrongMax.hasW2pWeakDerivs_of_fderiv hΩ hp (differentiable_bump r y)
    (fun i x ↦ fderiv_bump_apply_single r y x i) (differentiable_bumpD r y)
    (fun i j x ↦ fderiv_bumpD_apply_single r y x i j) (continuous_bumpD2 r y)
    (bumpD2_symm r y)

theorem bump_nonneg (r : ℝ) (y x : EuclideanSpace ℝ (Fin n)) : 0 ≤ bump r y x :=
  pow_nonneg (le_max_right _ _) _

theorem bump_self (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) : bump r y y = r ^ 6 := by
  have h : bumpArg r y y = r ^ 2 := by simp [bumpArg]
  rw [bump, h, max_eq_left (sq_nonneg r)]
  ring

theorem bumpArg_neg_of_lt {r : ℝ} (hr : 0 ≤ r) {y x : EuclideanSpace ℝ (Fin n)}
    (hx : r < ‖x - y‖) : bumpArg r y x < 0 := by
  simp only [bumpArg, sub_neg]
  exact pow_lt_pow_left₀ hx hr (by norm_num)

theorem bump_eq_zero_of_lt {r : ℝ} (hr : 0 ≤ r) {y x : EuclideanSpace ℝ (Fin n)}
    (hx : r < ‖x - y‖) : bump r y x = 0 := by
  simp [bump, max_eq_right (bumpArg_neg_of_lt hr hx).le]

theorem bumpD_eq_zero_of_lt {r : ℝ} (hr : 0 ≤ r) {y x : EuclideanSpace ℝ (Fin n)}
    (hx : r < ‖x - y‖) (j : Fin n) : bumpD r y j x = 0 := by
  simp [bumpD, max_eq_right (bumpArg_neg_of_lt hr hx).le]

theorem bump_eq_zero_of_le {r : ℝ} (hr : 0 ≤ r) {y x : EuclideanSpace ℝ (Fin n)}
    (hx : r ≤ ‖x - y‖) : bump r y x = 0 := by
  have h : bumpArg r y x ≤ 0 := by
    simp only [bumpArg, sub_nonpos]
    exact pow_le_pow_left₀ hr hx 2
  simp [bump, max_eq_right h]

/-- `Σᵢ vᵢ² = |v|²`. -/
theorem sum_sq_eq_norm_sq (v : EuclideanSpace ℝ (Fin n)) : ∑ i, v i * v i = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [sq]

/-- `ΔW = 24 s⁺ |x − y|² − 6 N (s⁺)²`. -/
theorem sum_bumpD2_diag (r : ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    ∑ i, bumpD2 r y i i x =
      24 * max (bumpArg r y x) 0 * ‖x - y‖ ^ 2 - 6 * n * max (bumpArg r y x) 0 ^ 2 := by
  have h : ∀ i, bumpD2 r y i i x =
      24 * max (bumpArg r y x) 0 * ((x - y) i * (x - y) i) -
        6 * max (bumpArg r y x) 0 ^ 2 := fun i => by
    simp only [bumpD2, ite_true]; ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sq_eq_norm_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **One-sided Laplacian bound**: `ΔW ≥ −((N + 4)² / r²) W` on `ℝᴺ`. -/
theorem neg_mul_bump_le_laplace {r : ℝ} (hr : 0 < r) (y x : EuclideanSpace ℝ (Fin n)) :
    -(((n : ℝ) + 4) ^ 2 / r ^ 2) * bump r y x ≤ ∑ i, bumpD2 r y i i x := by
  rw [sum_bumpD2_diag]
  have hnorm : ‖x - y‖ ^ 2 = r ^ 2 - bumpArg r y x := by rw [bumpArg]; ring
  rw [hnorm]
  simp only [bump]
  set s := bumpArg r y x with hs
  rcases le_total s 0 with h | h
  · simp [max_eq_right h]
  · simp only [max_eq_left h]
    have hr2 : 0 < r ^ 2 := by positivity
    have key : 0 ≤ (s * (((n : ℝ) + 4) * s - 3 * r ^ 2) ^ 2 + s * (15 * r ^ 4)) / r ^ 2 := by
      positivity
    have e : 24 * s * (r ^ 2 - s) - 6 * n * s ^ 2 - -(((n : ℝ) + 4) ^ 2 / r ^ 2) * s ^ 3 =
        (s * (((n : ℝ) + 4) * s - 3 * r ^ 2) ^ 2 + s * (15 * r ^ 4)) / r ^ 2 := by
      field_simp
      ring
    linarith

end ReactionDiffusionLib.LamLou.Internal.SmallDiffusion

end
