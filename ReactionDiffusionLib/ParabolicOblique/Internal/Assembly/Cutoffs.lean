/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Localisation
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Cover
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Witness

/-!
# Space-time cut-offs and their commutators

Time windows, products of time windows and a spatial partition, the commutators of the
cut-offs, and the cut-off family on `Q_T`.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Time windows of length `τ`
* Space-time cut-offs: products of time windows and a spatial partition
* Commutators of the cut-offs: overlap bound and absorption
* The cut-off family on `Q_T` and the absorption of its commutators

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

/-!
## Time windows of length `τ`

A countable family of smooth cut-offs in time, indexed by `j ∈ ℤ`:
`ϑ_j(t) = ψ(t/τ - j)`, where `ψ` is a fixed smooth bump on `ℝ` with `ψ = 1` on `[-1/2, 1/2]`,
`0 ≤ ψ ≤ 1` and `ψ = 0` outside `(-1, 1)` (`tWin τ j`). Properties:
* `tWin_round`: every `t` has a window with `ϑ_j(t) = 1` (`j = round (t/τ)`);
* `abs_lt_of_tWin_ne_zero`: `ϑ_j(t) ≠ 0 ⇒ |t/τ - j| < 1`;
* `hasDerivAt_tWin`, `exists_abs_deriv_tWin_le`: `|ϑ_j'| ≤ C/τ`, `C` independent of `τ, j`;
* `tsum_tWinInd_le`: at most three windows `{|t/τ - j| ≤ 1}` contain a given `t`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open Set Filter
open scoped ENNReal

/-- The fixed bump `ψ`: `1` on `[-1/2, 1/2]`, support `(-1, 1)`. -/
noncomputable def tBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The time window `ϑ_j(t) = ψ(t/τ - j)`. -/
noncomputable def tWin (τ : ℝ) (j : ℤ) (t : ℝ) : ℝ := tBump (t / τ - j)

theorem contDiff_tBump {n : ℕ∞} : ContDiff ℝ n (tBump : ℝ → ℝ) := tBump.contDiff

theorem contDiff_tWin {n : ℕ∞} (τ : ℝ) (j : ℤ) : ContDiff ℝ n (tWin τ j) :=
  contDiff_tBump.comp ((contDiff_id.div_const τ).sub contDiff_const)

theorem tWin_nonneg (τ : ℝ) (j : ℤ) (t : ℝ) : 0 ≤ tWin τ j t := tBump.nonneg

theorem tWin_le_one (τ : ℝ) (j : ℤ) (t : ℝ) : tWin τ j t ≤ 1 := tBump.le_one

theorem abs_lt_of_tWin_ne_zero {τ : ℝ} {j : ℤ} {t : ℝ} (h : tWin τ j t ≠ 0) :
    |t / τ - j| < 1 := by
  have hm : t / τ - j ∈ Function.support (tBump : ℝ → ℝ) := h
  rw [tBump.support_eq] at hm
  simpa [Metric.mem_ball, Real.dist_eq, tBump] using hm

theorem tWin_round (τ : ℝ) (t : ℝ) : tWin τ (round (t / τ)) t = 1 := by
  refine tBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact abs_sub_round (t / τ)

theorem hasDerivAt_tWin (τ : ℝ) (j : ℤ) (t : ℝ) :
    HasDerivAt (tWin τ j) (deriv (tBump : ℝ → ℝ) (t / τ - j) * τ⁻¹) t := by
  have h1 : HasDerivAt (fun t : ℝ => t / τ - j) τ⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).div_const τ).sub_const (j : ℝ)
  exact ((contDiff_tBump (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t h1

theorem exists_abs_deriv_tBump_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |deriv (tBump : ℝ → ℝ) s| ≤ C := by
  have hc : Continuous (deriv (tBump : ℝ → ℝ)) :=
    (contDiff_tBump (n := 1)).continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv (tBump : ℝ → ℝ)) := tBump.hasCompactSupport.deriv
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun s => (hC s).trans (le_max_left _ _)⟩

/-- **Uniform bound of the time derivative**: `|ϑ_j'(t)| ≤ C/τ`. -/
theorem exists_abs_deriv_tWin_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∀ (j : ℤ) (t : ℝ),
    |deriv (tWin τ j) t| ≤ C / τ := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_deriv_tBump_le
  refine ⟨C, hC0, fun τ hτ j t => ?_⟩
  rw [(hasDerivAt_tWin τ j t).deriv, abs_mul, abs_inv, abs_of_pos hτ, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hC _) (inv_nonneg.2 hτ.le)

/-- The windows containing `s` are among `⌊s⌋ - 1, ⌊s⌋, ⌊s⌋ + 1`. -/
theorem mem_Icc_floor_of_abs_le {s : ℝ} {j : ℤ} (h : |s - j| ≤ 1) :
    j ∈ Finset.Icc (⌊s⌋ - 1) (⌊s⌋ + 1) := by
  rw [abs_le] at h
  rw [Finset.mem_Icc]
  constructor
  · have : (⌊s⌋ : ℝ) - 1 ≤ j := by linarith [Int.floor_le s]
    exact_mod_cast this
  · have : (j : ℝ) < ⌊s⌋ + 2 := by linarith [Int.lt_floor_add_one s]
    have : j < ⌊s⌋ + 2 := by exact_mod_cast this
    omega

open Classical in
/-- **Bounded overlap in time**: `Σ_j 1_{|s - j| ≤ 1} ≤ 3`. -/
theorem tsum_tWinInd_le (s : ℝ) :
    ∑' j : ℤ, (if |s - j| ≤ 1 then (1 : ℝ≥0∞) else 0) ≤ 3 := by
  rw [tsum_eq_sum (s := Finset.Icc (⌊s⌋ - 1) (⌊s⌋ + 1)) fun j hj => by
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun h => hj (mem_Icc_floor_of_abs_le h)]
  calc ∑ j ∈ Finset.Icc (⌊s⌋ - 1) (⌊s⌋ + 1), (if |s - j| ≤ 1 then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _j ∈ Finset.Icc (⌊s⌋ - 1) (⌊s⌋ + 1), (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun j _ => by split_ifs <;> simp
    _ = 3 := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
        have : (⌊s⌋ + 1 + 1 - (⌊s⌋ - 1)).toNat = 3 := by omega
        rw [this]; norm_num

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Space-time cut-offs: products of time windows and a spatial partition

Let `η_o` (`o` in a finite type `κ`) be `C²` compactly supported functions of `x` with values
in `[0, 1]`, and `ϑ_j(t) = ψ(t/τ - j)` the time windows of `TimeWindow`. For a constant `c`,
`φ_{j,o}(t, x) = c ϑ_j(t) η_o(x)` (`stCut τ c η (j, o)`), with "support box"
`S_{j,o} = {|t/τ - j| ≤ 1} ∩ {x ∈ supp η_o}` (`stSupp`) and its indicator `χ_{j,o}` (`stInd`).

* `isC2Bdd_stCut`: each `φ_{j,o}` is `C²` with bounded derivatives (`IsC2Bdd`);
  `tsupport_stCut_subset`: `supp φ_{j,o} ⊆ S_{j,o}`.
* `exists_stCut_deriv_le`: there is `C`, independent of `τ, c, j, o`, with
  `|φ| ≤ |c| χ`, `|∂_t φ| ≤ |c| C τ^{-1} χ`, `|D_i φ| ≤ |c| C χ`, `|D_k D_i φ| ≤ |c| C χ`.
* `tsum_stInd_le`: `Σ_{j,o} χ_{j,o}^q ≤ 3 |κ|` (bounded overlap), and
  `tsum_stCut_le`: `Σ_{j,o} |φ_{j,o}|^q ≤ |c|^q 3 |κ|`.
* `one_le_tsum_stCut`: if `Σ_o η_o = 1` on `Ω̄` and `c = |κ|`, then `Σ_{j,o} |φ_{j,o}|^q ≥ 1`
  on `ℝ × Ω̄` (every point has a window with `ϑ_j = 1` and an `o` with `η_o ≥ 1/|κ|`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity; elliptic case).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 (partitions of unity subordinate to boundary charts).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ} {κ : Type*}

/-- The space-time cut-off `φ_{j,o}(t, x) = c ϑ_j(t) η_o(x)`. -/
noncomputable def stCut (τ c : ℝ) (η : κ → EuclideanSpace ℝ (Fin d) → ℝ) (jo : ℤ × κ)
    (z : ℝ × (Fin d → ℝ)) : ℝ :=
  c * tWin τ jo.1 z.1 * η jo.2 (WithLp.toLp 2 z.2)

/-- The support box `{|t/τ - j| ≤ 1} ∩ {x ∈ supp η_o}`. -/
def stSupp (τ : ℝ) (η : κ → EuclideanSpace ℝ (Fin d) → ℝ) (jo : ℤ × κ) :
    Set (ℝ × (Fin d → ℝ)) :=
  {z | |z.1 / τ - jo.1| ≤ 1} ∩ {z | WithLp.toLp 2 z.2 ∈ tsupport (η jo.2)}

/-- The indicator of the support box. -/
noncomputable def stInd (τ : ℝ) (η : κ → EuclideanSpace ℝ (Fin d) → ℝ) (jo : ℤ × κ) :
    ℝ × (Fin d → ℝ) → ℝ :=
  (stSupp τ η jo).indicator 1

theorem continuous_toLp_snd :
    Continuous fun z : ℝ × (Fin d → ℝ) => WithLp.toLp 2 z.2 :=
  (PiLp.continuous_toLp 2 _).comp continuous_snd

theorem isClosed_stSupp (τ : ℝ) (η : κ → EuclideanSpace ℝ (Fin d) → ℝ) (jo : ℤ × κ) :
    IsClosed (stSupp τ η jo) :=
  (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_tsupport _ |>.preimage continuous_toLp_snd)

theorem measurable_stInd (τ : ℝ) (η : κ → EuclideanSpace ℝ (Fin d) → ℝ) (jo : ℤ × κ) :
    Measurable (stInd τ η jo) :=
  measurable_const.indicator (isClosed_stSupp τ η jo).measurableSet

theorem stInd_nonneg (τ : ℝ) (η : κ → EuclideanSpace ℝ (Fin d) → ℝ) (jo : ℤ × κ) (z) :
    0 ≤ stInd τ η jo z :=
  indicator_nonneg (fun _ _ => zero_le_one) z

theorem stCut_eq_zero_of_notMem {τ c : ℝ} {η : κ → EuclideanSpace ℝ (Fin d) → ℝ}
    {jo : ℤ × κ} {z : ℝ × (Fin d → ℝ)} (hz : z ∉ stSupp τ η jo) : stCut τ c η jo z = 0 := by
  by_contra h
  refine hz ⟨?_, ?_⟩
  · exact (abs_lt_of_tWin_ne_zero fun h0 => h (by simp [stCut, h0])).le
  · exact subset_tsupport _ fun h0 => h (by simp [stCut, h0])

theorem tsupport_stCut_subset (τ c : ℝ) (η : κ → EuclideanSpace ℝ (Fin d) → ℝ) (jo : ℤ × κ) :
    tsupport (stCut τ c η jo) ⊆ stSupp τ η jo :=
  closure_minimal (fun _ hz => by_contra fun h => hz (stCut_eq_zero_of_notMem h))
    (isClosed_stSupp τ η jo)

/-! ### Derivatives of functions of `t` only and of `x` only, and of products -/

theorem fderiv_comp_fst {a : ℝ → ℝ} (ha : Differentiable ℝ a) (z : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (fun z : ℝ × (Fin d → ℝ) => a z.1) z =
      (fderiv ℝ a z.1).comp (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)) :=
  ((ha z.1).hasFDerivAt.comp z (hasFDerivAt_fst)).fderiv

theorem dT_comp_fst {a : ℝ → ℝ} (ha : Differentiable ℝ a) (z : ℝ × (Fin d → ℝ)) :
    dT (fun z : ℝ × (Fin d → ℝ) => a z.1) z = deriv a z.1 := by
  rw [dT, fderiv_comp_fst ha]; rfl

theorem dX_comp_fst {a : ℝ → ℝ} (ha : Differentiable ℝ a) (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    dX (fun z : ℝ × (Fin d → ℝ) => a z.1) i z = 0 := by
  rw [dX, fderiv_comp_fst ha]; simp [dirX]

/-- A function of `x` only has `∂_t = 0`. -/
theorem dT_eq_zero_of_snd {B : ℝ × (Fin d → ℝ) → ℝ} (hB : Differentiable ℝ B)
    (hind : ∀ z : ℝ × (Fin d → ℝ), B z = B (0, z.2)) (z : ℝ × (Fin d → ℝ)) : dT B z = 0 := by
  set P : ℝ × (Fin d → ℝ) →L[ℝ] ℝ × (Fin d → ℝ) :=
    (0 : ℝ × (Fin d → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))
  have hBP : B = B ∘ P := funext fun z => hind z
  have hD : fderiv ℝ B z = (fderiv ℝ B (P z)).comp P := by
    conv_lhs => rw [hBP]
    exact ((hB (P z)).hasFDerivAt.comp z P.hasFDerivAt).fderiv
  rw [dT, hD, ContinuousLinearMap.comp_apply]
  have : P dirT = 0 := by simp [P, dirT]
  rw [this, map_zero]

theorem dT_mul {A B : ℝ × (Fin d → ℝ) → ℝ} {z : ℝ × (Fin d → ℝ)} (hA : DifferentiableAt ℝ A z)
    (hB : DifferentiableAt ℝ B z) :
    dT (fun z => A z * B z) z = A z * dT B z + B z * dT A z := by
  rw [dT, show (fun z => A z * B z) = A * B from rfl, fderiv_mul hA hB]; rfl

theorem dX_mul {A B : ℝ × (Fin d → ℝ) → ℝ} {z : ℝ × (Fin d → ℝ)} (hA : DifferentiableAt ℝ A z)
    (hB : DifferentiableAt ℝ B z) (i : Fin d) :
    dX (fun z => A z * B z) i z = A z * dX B i z + B z * dX A i z := by
  rw [dX, show (fun z => A z * B z) = A * B from rfl, fderiv_mul hA hB]; rfl

/-! ### The derivatives of `φ_{j,o}` -/

section Formulas

variable {η : κ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The time factor `c ϑ_j(t)` as a function of `(t, x)`. -/
theorem differentiable_tFac (τ c : ℝ) (j : ℤ) :
    Differentiable ℝ fun t : ℝ => c * tWin τ j t :=
  (differentiable_const c).mul ((contDiff_tWin (n := 1) τ j).differentiable one_ne_zero)

theorem stCut_eq_mul' (τ c : ℝ) (jo : ℤ × κ) :
    stCut τ c η jo = fun z => c * tWin τ jo.1 z.1 * η jo.2 (WithLp.toLp 2 z.2) := rfl

variable (hη : ∀ o, ContDiff ℝ 2 (η o)) (hc : ∀ o, HasCompactSupport (η o))
include hη hc

theorem isC2Bdd_space (o : κ) :
    IsC2Bdd fun z : ℝ × (Fin d → ℝ) => η o (WithLp.toLp 2 z.2) :=
  Flatten.isC2Bdd_comp_toLp (hη o) (hc o)

theorem dT_stCut (τ c : ℝ) (jo : ℤ × κ) (z : ℝ × (Fin d → ℝ)) :
    dT (stCut τ c η jo) z = η jo.2 (WithLp.toLp 2 z.2) * (c * deriv (tWin τ jo.1) z.1) := by
  have hB := isC2Bdd_space hη hc jo.2
  have hBd : Differentiable ℝ fun z : ℝ × (Fin d → ℝ) => η jo.2 (WithLp.toLp 2 z.2) :=
    hB.1.differentiable two_ne_zero
  have hA := differentiable_tFac τ c jo.1
  have hA' : Differentiable ℝ fun z : ℝ × (Fin d → ℝ) => c * tWin τ jo.1 z.1 :=
    hA.comp differentiable_fst
  have e2 : dT (fun z : ℝ × (Fin d → ℝ) => c * tWin τ jo.1 z.1) z =
      deriv (fun t => c * tWin τ jo.1 t) z.1 := dT_comp_fst hA z
  have e3 : dT (fun z : ℝ × (Fin d → ℝ) => η jo.2 (WithLp.toLp 2 z.2)) z = 0 :=
    dT_eq_zero_of_snd hBd (fun _ => rfl) z
  rw [stCut_eq_mul', dT_mul (hA' z) (hBd z), e2, e3, deriv_const_mul _
      ((contDiff_tWin (n := 1) τ jo.1).differentiable one_ne_zero _)]
  ring

theorem dX_stCut (τ c : ℝ) (jo : ℤ × κ) (i : Fin d) :
    dX (stCut τ c η jo) i = fun z => c * tWin τ jo.1 z.1 *
      dX (fun z : ℝ × (Fin d → ℝ) => η jo.2 (WithLp.toLp 2 z.2)) i z := by
  have hB := isC2Bdd_space hη hc jo.2
  have hBd : Differentiable ℝ fun z : ℝ × (Fin d → ℝ) => η jo.2 (WithLp.toLp 2 z.2) :=
    hB.1.differentiable two_ne_zero
  have hA := differentiable_tFac τ c jo.1
  have hA' : Differentiable ℝ fun z : ℝ × (Fin d → ℝ) => c * tWin τ jo.1 z.1 :=
    hA.comp differentiable_fst
  funext z
  have e2 : dX (fun z : ℝ × (Fin d → ℝ) => c * tWin τ jo.1 z.1) i z = 0 := dX_comp_fst hA i z
  rw [stCut_eq_mul', dX_mul (hA' z) (hBd z), e2]
  ring

theorem dXX_stCut (τ c : ℝ) (jo : ℤ × κ) (i k : Fin d) (z : ℝ × (Fin d → ℝ)) :
    dXX (stCut τ c η jo) i k z = c * tWin τ jo.1 z.1 *
      dXX (fun z : ℝ × (Fin d → ℝ) => η jo.2 (WithLp.toLp 2 z.2)) i k z := by
  have hB := isC2Bdd_space hη hc jo.2
  have hBi : Differentiable ℝ (dX (fun z : ℝ × (Fin d → ℝ) => η jo.2 (WithLp.toLp 2 z.2)) i) :=
    (hB.differentiable_dX i).differentiable one_ne_zero
  have hA := differentiable_tFac τ c jo.1
  have hA' : Differentiable ℝ fun z : ℝ × (Fin d → ℝ) => c * tWin τ jo.1 z.1 :=
    hA.comp differentiable_fst
  have e2 : dX (fun z : ℝ × (Fin d → ℝ) => c * tWin τ jo.1 z.1) k z = 0 := dX_comp_fst hA k z
  rw [dXX, dX_stCut hη hc]
  change dX (fun z => c * tWin τ jo.1 z.1 *
    dX (fun z : ℝ × (Fin d → ℝ) => η jo.2 (WithLp.toLp 2 z.2)) i z) k z = _
  rw [dX_mul (hA' z) (hBi z), e2, mul_zero, add_zero]
  rfl

/-- **`φ_{j,o}` is a `C²` multiplier with bounded derivatives.** -/
theorem isC2Bdd_stCut (hη01 : ∀ o y, 0 ≤ η o y ∧ η o y ≤ 1) {τ : ℝ} (hτ : 0 < τ) (c : ℝ)
    (jo : ℤ × κ) : IsC2Bdd (stCut τ c η jo) := by
  have hB := isC2Bdd_space hη hc jo.2
  obtain ⟨Cψ, -, hCψ⟩ := exists_abs_deriv_tWin_le
  have hw : ∀ t, |tWin τ jo.1 t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (tWin_nonneg _ _ _)]; exact tWin_le_one _ _ _
  have hb : ∀ y, |η jo.2 y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (hη01 _ _).1]; exact (hη01 _ _).2
  refine ⟨?_, ⟨|c|, fun z => ?_⟩, ⟨|c| * (Cψ / τ), fun z => ?_⟩, fun i => ?_, fun i k => ?_⟩
  · exact (contDiff_const.mul ((contDiff_tWin τ jo.1).comp contDiff_fst)).mul hB.1
  · simp only [stCut, abs_mul]
    calc |c| * |tWin τ jo.1 z.1| * |η jo.2 (WithLp.toLp 2 z.2)| ≤ |c| * 1 * 1 := by
          gcongr
          · exact hw _
          · exact hb _
      _ = |c| := by ring
  · rw [dT_stCut hη hc, abs_mul, abs_mul]
    calc |η jo.2 (WithLp.toLp 2 z.2)| * (|c| * |deriv (tWin τ jo.1) z.1|)
        ≤ 1 * (|c| * (Cψ / τ)) := by
          gcongr
          · exact hb _
          · exact hCψ τ hτ _ _
      _ = _ := one_mul _
  · obtain ⟨C, hC⟩ := hB.2.2.2.1 i
    refine ⟨|c| * C, fun z => ?_⟩
    rw [dX_stCut hη hc, abs_mul, abs_mul]
    calc |c| * |tWin τ jo.1 z.1| * |dX (fun z : ℝ × (Fin d → ℝ) =>
          η jo.2 (WithLp.toLp 2 z.2)) i z| ≤ |c| * 1 * C := by
          gcongr
          · exact hw _
          · exact hC z
      _ = _ := by ring
  · obtain ⟨C, hC⟩ := hB.2.2.2.2 i k
    refine ⟨|c| * C, fun z => ?_⟩
    rw [dXX_stCut hη hc, abs_mul, abs_mul]
    calc |c| * |tWin τ jo.1 z.1| * |dXX (fun z : ℝ × (Fin d → ℝ) =>
          η jo.2 (WithLp.toLp 2 z.2)) i k z| ≤ |c| * 1 * C := by
          gcongr
          · exact hw _
          · exact hC z
      _ = _ := by ring

end Formulas

/-! ### Vanishing of the derivatives off the support box -/

theorem fderiv_eq_zero_of_isOpen {f : ℝ × (Fin d → ℝ) → ℝ} {U : Set (ℝ × (Fin d → ℝ))}
    (hU : IsOpen U) (hf : ∀ z ∈ U, f z = 0) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ U) :
    fderiv ℝ f z = 0 := by
  have h : f =ᶠ[𝓝 z] fun _ => 0 := Filter.eventually_of_mem (hU.mem_nhds hz) hf
  rw [h.fderiv_eq, fderiv_const_apply]

theorem stCut_derivs_eq_zero {τ c : ℝ} {η : κ → EuclideanSpace ℝ (Fin d) → ℝ} {jo : ℤ × κ}
    {z : ℝ × (Fin d → ℝ)} (hz : z ∉ stSupp τ η jo) :
    dT (stCut τ c η jo) z = 0 ∧ (∀ i, dX (stCut τ c η jo) i z = 0) ∧
      ∀ i k, dXX (stCut τ c η jo) i k z = 0 := by
  have hU : IsOpen (stSupp τ η jo)ᶜ := (isClosed_stSupp τ η jo).isOpen_compl
  have h0 : ∀ z' ∈ (stSupp τ η jo)ᶜ, stCut τ c η jo z' = 0 := fun z' hz' =>
    stCut_eq_zero_of_notMem hz'
  have h1 : ∀ z' ∈ (stSupp τ η jo)ᶜ, fderiv ℝ (stCut τ c η jo) z' = 0 := fun z' hz' =>
    fderiv_eq_zero_of_isOpen hU h0 hz'
  refine ⟨by simp [dT, h1 z hz], fun i => by simp [dX, h1 z hz], fun i k => ?_⟩
  have h2 : ∀ z' ∈ (stSupp τ η jo)ᶜ, dX (stCut τ c η jo) i z' = 0 := fun z' hz' => by
    simp [dX, h1 z' hz']
  simp [dXX, fderiv_eq_zero_of_isOpen hU h2 hz]

/-- **Uniform derivative bounds, localised to the support box.** -/
theorem exists_stCut_deriv_le [Finite κ] {η : κ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : ∀ o, ContDiff ℝ 2 (η o)) (hc : ∀ o, HasCompactSupport (η o))
    (hη01 : ∀ o y, 0 ≤ η o y ∧ η o y ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∀ (c : ℝ) (jo : ℤ × κ) (z : ℝ × (Fin d → ℝ)),
      |stCut τ c η jo z| ≤ |c| * stInd τ η jo z ∧
      |dT (stCut τ c η jo) z| ≤ |c| * C * τ⁻¹ * stInd τ η jo z ∧
      (∀ i, |dX (stCut τ c η jo) i z| ≤ |c| * C * stInd τ η jo z) ∧
      ∀ i k, |dXX (stCut τ c η jo) i k z| ≤ |c| * C * stInd τ η jo z := by
  obtain ⟨Cψ, hCψ0, hCψ⟩ := exists_abs_deriv_tWin_le
  have hB := fun o => isC2Bdd_space hη hc o
  choose C1 hC1 using fun oi : κ × Fin d => (hB oi.1).2.2.2.1 oi.2
  choose C2 hC2 using fun oik : κ × Fin d × Fin d => (hB oik.1).2.2.2.2 oik.2.1 oik.2.2
  obtain ⟨M1, hM1⟩ := Finite.exists_le C1
  obtain ⟨M2, hM2⟩ := Finite.exists_le C2
  set C := max (max Cψ (max M1 M2)) 0
  have hCψC : Cψ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hM1C : ∀ o i, C1 (o, i) ≤ C := fun o i => (hM1 _).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hM2C : ∀ o i k, C2 (o, i, k) ≤ C := fun o i k => (hM2 _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hC0 : 0 ≤ C := le_max_right _ _
  refine ⟨C, hC0, fun τ hτ c jo z => ?_⟩
  have hw : ∀ t, |tWin τ jo.1 t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (tWin_nonneg _ _ _)]; exact tWin_le_one _ _ _
  have hb : ∀ y, |η jo.2 y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (hη01 _ _).1]; exact (hη01 _ _).2
  by_cases hz : z ∈ stSupp τ η jo
  · have hi : stInd τ η jo z = 1 := by simp [stInd, hz]
    simp only [hi, mul_one]
    refine ⟨?_, ?_, fun i => ?_, fun i k => ?_⟩
    · simp only [stCut, abs_mul]
      calc |c| * |tWin τ jo.1 z.1| * |η jo.2 (WithLp.toLp 2 z.2)| ≤ |c| * 1 * 1 := by
            gcongr
            · exact hw _
            · exact hb _
        _ = |c| := by ring
    · rw [dT_stCut hη hc, abs_mul, abs_mul]
      calc |η jo.2 (WithLp.toLp 2 z.2)| * (|c| * |deriv (tWin τ jo.1) z.1|)
          ≤ 1 * (|c| * (C / τ)) := by
            gcongr
            · exact hb _
            · exact (hCψ τ hτ _ _).trans (div_le_div_of_nonneg_right hCψC hτ.le)
        _ = _ := by rw [one_mul, div_eq_mul_inv, mul_assoc]
    · rw [dX_stCut hη hc, abs_mul, abs_mul]
      calc |c| * |tWin τ jo.1 z.1| * |dX (fun z : ℝ × (Fin d → ℝ) =>
            η jo.2 (WithLp.toLp 2 z.2)) i z| ≤ |c| * 1 * C := by
            gcongr
            · exact hw _
            · exact (hC1 (jo.2, i) z).trans (hM1C _ _)
        _ = _ := by ring
    · rw [dXX_stCut hη hc, abs_mul, abs_mul]
      calc |c| * |tWin τ jo.1 z.1| * |dXX (fun z : ℝ × (Fin d → ℝ) =>
            η jo.2 (WithLp.toLp 2 z.2)) i k z| ≤ |c| * 1 * C := by
            gcongr
            · exact hw _
            · exact (hC2 (jo.2, i, k) z).trans (hM2C _ _ _)
        _ = _ := by ring
  · have hi : stInd τ η jo z = 0 := by simp [stInd, hz]
    obtain ⟨h1, h2, h3⟩ := stCut_derivs_eq_zero (c := c) hz
    simp [hi, stCut_eq_zero_of_notMem hz, h1, h2, h3]

/-! ### Overlap and covering -/

open Classical in
/-- **Bounded overlap**: `Σ_{j,o} χ_{j,o}^q ≤ 3 |κ|` for `q > 0`. -/
theorem tsum_stInd_le [Fintype κ] (τ : ℝ) (η : κ → EuclideanSpace ℝ (Fin d) → ℝ) {q : ℝ}
    (hq : 0 < q) (z : ℝ × (Fin d → ℝ)) :
    ∑' jo : ℤ × κ, ‖stInd τ η jo z‖ₑ ^ q ≤ 3 * Fintype.card κ := by
  have hpt : ∀ jo : ℤ × κ, ‖stInd τ η jo z‖ₑ ^ q ≤
      (if |z.1 / τ - jo.1| ≤ 1 then (1 : ℝ≥0∞) else 0) := fun jo => by
    by_cases hz : z ∈ stSupp τ η jo
    · simp [stInd, hz, show |z.1 / τ - jo.1| ≤ 1 from hz.1]
    · simp [stInd, hz, ENNReal.zero_rpow_of_pos hq]
  calc ∑' jo : ℤ × κ, ‖stInd τ η jo z‖ₑ ^ q
      ≤ ∑' jo : ℤ × κ, (if |z.1 / τ - jo.1| ≤ 1 then (1 : ℝ≥0∞) else 0) :=
        tsum_le_tsum hpt
    _ = ∑' j : ℤ, ∑' _o : κ, (if |z.1 / τ - j| ≤ 1 then (1 : ℝ≥0∞) else 0) :=
        tsum_prod (f := fun (j : ℤ) (_ : κ) => if |z.1 / τ - j| ≤ 1 then (1 : ℝ≥0∞) else 0)
    _ = (∑' j : ℤ, (if |z.1 / τ - j| ≤ 1 then (1 : ℝ≥0∞) else 0)) * Fintype.card κ := by
        rw [← ENNReal.tsum_mul_right]
        congr 1; funext j
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ 3 * Fintype.card κ := by gcongr; exact tsum_tWinInd_le _

theorem tsum_stCut_le [Fintype κ] {η : κ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : ∀ o, ContDiff ℝ 2 (η o)) (hc : ∀ o, HasCompactSupport (η o))
    (hη01 : ∀ o y, 0 ≤ η o y ∧ η o y ≤ 1) {τ : ℝ} (hτ : 0 < τ) (c : ℝ) {q : ℝ} (hq : 0 < q)
    (z : ℝ × (Fin d → ℝ)) :
    ∑' jo : ℤ × κ, ‖stCut τ c η jo z‖ₑ ^ q ≤ ‖c‖ₑ ^ q * (3 * Fintype.card κ) := by
  obtain ⟨C, -, hC⟩ := exists_stCut_deriv_le hη hc hη01
  calc ∑' jo : ℤ × κ, ‖stCut τ c η jo z‖ₑ ^ q
      ≤ ∑' jo : ℤ × κ, ‖c‖ₑ ^ q * ‖stInd τ η jo z‖ₑ ^ q := by
        refine tsum_le_tsum fun jo => ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← eNorm_mul]
        refine ENNReal.rpow_le_rpow ?_ hq.le
        rw [eNorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (stInd_nonneg τ η jo z)]
        exact (hC τ hτ c jo z).1
    _ = ‖c‖ₑ ^ q * ∑' jo : ℤ × κ, ‖stInd τ η jo z‖ₑ ^ q := ENNReal.tsum_mul_left
    _ ≤ _ := by gcongr; exact tsum_stInd_le τ η hq z

/-- **Covering**: with `Σ_o η_o = 1` on `Ω̄` and `c = |κ|`, `Σ_{j,o} |φ_{j,o}|^q ≥ 1` on
`ℝ × Ω̄`, for every `q ≥ 0`. -/
theorem one_le_tsum_stCut [Fintype κ] {η : κ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hsum : ∀ y ∈ closure Ω, ∑ o, η o y = 1) (τ : ℝ)
    {q : ℝ} (hq : 0 ≤ q)
    {z : ℝ × (Fin d → ℝ)} (hz : WithLp.toLp 2 z.2 ∈ closure Ω) :
    1 ≤ ∑' jo : ℤ × κ, ‖stCut τ (Fintype.card κ) η jo z‖ₑ ^ q := by
  set y := WithLp.toLp 2 z.2
  have hne : (Finset.univ : Finset κ).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [hsum y hz]; exact one_ne_zero)
  have hK : (0 : ℝ) < Fintype.card κ := by
    exact_mod_cast Finset.card_pos.2 hne
  obtain ⟨o, -, ho⟩ : ∃ o ∈ (Finset.univ : Finset κ), (Fintype.card κ : ℝ)⁻¹ ≤ η o y := by
    refine Finset.exists_le_of_sum_le hne ?_
    rw [hsum y hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hK.ne']
  have h1 : 1 ≤ stCut τ (Fintype.card κ) η (round (z.1 / τ), o) z := by
    simp only [stCut, tWin_round, mul_one]
    calc (1 : ℝ) = Fintype.card κ * (Fintype.card κ : ℝ)⁻¹ := (mul_inv_cancel₀ hK.ne').symm
      _ ≤ _ := by gcongr
  refine le_trans ?_ (le_tsum _ (round (z.1 / τ), o))
  rw [← ENNReal.one_rpow q]
  refine ENNReal.rpow_le_rpow ?_ hq
  rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (zero_lt_one.trans_le h1)]
  simpa using ENNReal.ofReal_le_ofReal h1

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Commutators of the cut-offs: overlap bound and absorption

Let `η_j` (`j` in a countable set) be cut-offs whose derivative functions satisfy
`|∂_t η_j|, |D_i η_j|, |D_i D_k η_j| ≤ Λ χ_j` with weights `χ_j ≥ 0` of bounded overlap,
`Σ_j |χ_j|^p ≤ N₀` a.e. (in the application `χ_j` is the indicator of the support of `η_j`).
Write `q = p.toReal` and `‖u‖_low = ‖u‖ + ‖|Du|‖ + √λ ‖u‖` (`lowNorm`).

* `locComm_le`: the commutator norm `locComm` of the localisation by `η_j` is at most
  `2Λ(d+1)² (‖χ_j u‖ + ‖χ_j |Du|‖ + √λ ‖χ_j u‖)`.
* `tsum_lower_rpow_le`: `Σ_j (‖χ_j u‖ + ‖χ_j |Du|‖ + √λ ‖χ_j u‖)^q ≤ 2^{q-1} 2^{q-1} 3 N₀
  ‖u‖_low^q` (this also bounds the lower-order terms of the local estimates).
* `tsum_locComm_rpow_le`: `Σ_j Comm_j^q ≤ (2Λ(d+1)²)^q 2^{q-1} 2^{q-1} 3 N₀ ‖u‖_low^q`.
* `lowNorm_le_wNormH`: for `λ > 0`, `‖u‖_low ≤ (λ^{-1} + 2λ^{-1/2}) ‖u‖_{W,λ}`, where
  `‖u‖_{W,λ} = ‖u_t‖ + ‖|D²u|‖ + √λ‖|Du|‖ + λ‖u‖` (`wNormH`).

These are the hypotheses `hL` and `hLo` of `le_of_sum_pieces_absorb` (with `Lo = ‖u‖_low`,
`μ = λ^{-1} + 2λ^{-1/2}`), so that for `λ` large the commutators are absorbed by the left side.
`tsum_add_rpow_le` combines two such families.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (partitions of unity, commutator terms, choice of `λ`; elliptic case).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, proof of Theorem 9.11 (the cut-off terms are lower order).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The lower-order norm `‖u‖ + ‖|Du|‖ + √λ ‖u‖` in `L_p(Ω)`. -/
noncomputable def lowNorm (p : ℝ≥0∞) (Ω : Set (ℝ × (Fin d → ℝ))) (lam : ℝ)
    (u : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) : ℝ≥0∞ :=
  eLpNorm u p (volume.restrict Ω) + eLpNorm (gradNorm ux) p (volume.restrict Ω) +
    ENNReal.ofReal (Real.sqrt lam) * eLpNorm u p (volume.restrict Ω)

/-- The local lower-order quantity `‖χ u‖ + ‖χ |Du|‖ + √λ ‖χ u‖` for a weight `χ`. -/
noncomputable def lowLoc (p : ℝ≥0∞) (Ω : Set (ℝ × (Fin d → ℝ))) (lam : ℝ)
    (χ : ℝ × (Fin d → ℝ) → ℝ) (u : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun z => χ z • u z) p (volume.restrict Ω) +
    eLpNorm (fun z => χ z • gradNorm ux z) p (volume.restrict Ω) +
    ENNReal.ofReal (Real.sqrt lam) * eLpNorm (fun z => χ z • u z) p (volume.restrict Ω)

/-! ### Pointwise bounds -/

theorem norm_mul_ofReal_le {a : ℂ} {b c A : ℝ} (hb : |b| ≤ c) (hA : ‖a‖ ≤ A) :
    ‖a * (b : ℂ)‖ ≤ c * A := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul hb hA (norm_nonneg _) ((abs_nonneg _).trans hb)

theorem hessNorm_comm_le {X : Type*} {Λ : ℝ} (u : X → ℂ) (ux : Fin d → X → ℂ)
    (χ : X → ℝ) (ηx : Fin d → X → ℝ) (ηxx : Fin d → Fin d → X → ℝ)
    (hx : ∀ i z, |ηx i z| ≤ Λ * χ z) (hxx : ∀ i k z, |ηxx i k z| ≤ Λ * χ z) (z : X) :
    hessNorm (fun i k z => ux i z * (ηx k z : ℂ) +
      (ux k z * (ηx i z : ℂ) + u z * (ηxx i k z : ℂ))) z ≤
      (d : ℝ) ^ 2 * Λ * (χ z * (2 * gradNorm ux z + ‖u z‖)) := by
  refine (hessNorm_le_sum _ z).trans ?_
  have hent : ∀ i k, ‖ux i z * (ηx k z : ℂ) + (ux k z * (ηx i z : ℂ) + u z * (ηxx i k z : ℂ))‖
      ≤ Λ * (χ z * (2 * gradNorm ux z + ‖u z‖)) := fun i k => by
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
    have h1 := norm_mul_ofReal_le (hx k z) (norm_le_gradNorm ux z i)
    have h2 := norm_mul_ofReal_le (hx i z) (norm_le_gradNorm ux z k)
    have h3 := norm_mul_ofReal_le (hxx i k z) (le_refl ‖u z‖)
    linarith
  calc ∑ i, ∑ k, _ ≤ ∑ _i : Fin d, ∑ _k : Fin d, Λ * (χ z * (2 * gradNorm ux z + ‖u z‖)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hent i k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem gradNorm_comm_le {X : Type*} {Λ : ℝ} (u : X → ℂ) (χ : X → ℝ) (ηx : Fin d → X → ℝ)
    (hx : ∀ i z, |ηx i z| ≤ Λ * χ z) (z : X) :
    gradNorm (fun i z => u z * (ηx i z : ℂ)) z ≤ (d : ℝ) * Λ * (χ z * ‖u z‖) := by
  refine (gradNorm_le_sum _ z).trans ?_
  calc ∑ i, ‖u z * (ηx i z : ℂ)‖ ≤ ∑ _i : Fin d, Λ * χ z * ‖u z‖ :=
        Finset.sum_le_sum fun i _ => norm_mul_ofReal_le (hx i z) le_rfl
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### The commutator norm -/

/-- **The commutator norm is lower order.** -/
theorem locComm_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))} (lam : ℝ) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) {u : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hux : ∀ i, AEStronglyMeasurable (ux i) (volume.restrict Ω))
    {χ ηt : ℝ × (Fin d → ℝ) → ℝ} {ηx : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {ηxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (hχm : AEStronglyMeasurable χ (volume.restrict Ω))
    (hηt : AEStronglyMeasurable ηt (volume.restrict Ω))
    (hηx : ∀ i, AEStronglyMeasurable (ηx i) (volume.restrict Ω))
    (hηxx : ∀ i k, AEStronglyMeasurable (ηxx i k) (volume.restrict Ω))
    (hχ : ∀ z, 0 ≤ χ z) (ht : ∀ z, |ηt z| ≤ Λ * χ z) (hx : ∀ i z, |ηx i z| ≤ Λ * χ z)
    (hxx : ∀ i k z, |ηxx i k z| ≤ Λ * χ z) :
    locComm p Ω lam u ux ηt ηx ηxx ≤
      ENNReal.ofReal (2 * Λ * ((d : ℝ) + 1) ^ 2) * lowLoc p Ω lam χ u ux := by
  set μ := volume.restrict Ω
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hG := aestronglyMeasurable_gradNorm hux
  set a := eLpNorm (fun z => χ z • u z) p μ
  set b := eLpNorm (fun z => χ z • gradNorm ux z) p μ
  have hcu : eLpNorm (fun z => χ z * ‖u z‖) p μ = a :=
    eLpNorm_congr_norm_ae (hχm.mul hu.norm) (hχm.smul hu) (Eventually.of_forall fun z => by
      simp [abs_of_nonneg (hχ z)])
  -- the time term
  have h1 : eLpNorm (fun z => u z * (ηt z : ℂ)) p μ ≤ ENNReal.ofReal Λ * a := by
    have hm : AEStronglyMeasurable (fun z => u z * (ηt z : ℂ)) μ :=
      hu.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hηt)
    refine (eLpNorm_mono hm (g := fun z => Λ • (χ z • u z)) fun z => ?_).trans ?_
    · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hΛ,
        abs_of_nonneg (hχ z), ← mul_assoc]
      exact norm_mul_ofReal_le (ht z) le_rfl
    · rw [show (fun z => Λ • (χ z • u z)) = Λ • fun z => χ z • u z from rfl,
        eLpNorm_const_smul, Real.eNorm_eq_ofReal hΛ]
  -- the second-order term
  have h2 : eLpNorm (hessNorm fun i k z => ux i z * (ηx k z : ℂ) +
      (ux k z * (ηx i z : ℂ) + u z * (ηxx i k z : ℂ))) p μ ≤
      ENNReal.ofReal ((d : ℝ) ^ 2 * Λ) * (2 * b + a) := by
    have hm : AEStronglyMeasurable (hessNorm fun i k z => ux i z * (ηx k z : ℂ) +
        (ux k z * (ηx i z : ℂ) + u z * (ηxx i k z : ℂ))) μ := by
      have hc := Complex.continuous_ofReal
      exact aestronglyMeasurable_hessNorm fun i k =>
        ((hux i).mul (hc.comp_aestronglyMeasurable (hηx k))).add
          (((hux k).mul (hc.comp_aestronglyMeasurable (hηx i))).add
            (hu.mul (hc.comp_aestronglyMeasurable (hηxx i k))))
    refine (eLpNorm_mono_real hm (g := fun z => ((d : ℝ) ^ 2 * Λ) •
      ((2 : ℝ) • (fun z => χ z • gradNorm ux z) + fun z => χ z * ‖u z‖) z) fun z => ?_).trans ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (hessNorm_nonneg _ _)]
      refine (hessNorm_comm_le u ux χ ηx ηxx hx hxx z).trans_eq ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · rw [show (fun z => ((d : ℝ) ^ 2 * Λ) • ((2 : ℝ) • (fun z => χ z • gradNorm ux z) +
          fun z => χ z * ‖u z‖) z) = ((d : ℝ) ^ 2 * Λ) • ((2 : ℝ) •
          (fun z => χ z • gradNorm ux z) + fun z => χ z * ‖u z‖) from rfl,
        eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
      gcongr
      refine (eLpNorm_add_le hp1).trans ?_
      rw [eLpNorm_const_smul, hcu, Real.eNorm_eq_ofReal zero_le_two, ENNReal.ofReal_ofNat]
  -- the first-order term
  have h3 : eLpNorm (gradNorm fun i z => u z * (ηx i z : ℂ)) p μ ≤
      ENNReal.ofReal ((d : ℝ) * Λ) * a := by
    have hm : AEStronglyMeasurable (gradNorm fun i z => u z * (ηx i z : ℂ)) μ :=
      aestronglyMeasurable_gradNorm fun i =>
        hu.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable (hηx i))
    refine (eLpNorm_mono_real hm (g := ((d : ℝ) * Λ) • fun z => χ z * ‖u z‖) fun z => ?_).trans
      ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (gradNorm_nonneg _ _)]
      exact (gradNorm_comm_le u χ ηx hx z).trans_eq (by simp)
    · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity), hcu]
  -- combine
  set K := ENNReal.ofReal (2 * Λ * ((d : ℝ) + 1) ^ 2)
  set s := ENNReal.ofReal (Real.sqrt lam)
  have k1 : ENNReal.ofReal Λ + ENNReal.ofReal ((d : ℝ) ^ 2 * Λ) ≤ K := by
    rw [← ENNReal.ofReal_add hΛ (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (by nlinarith [mul_nonneg hΛ hd, mul_nonneg (mul_nonneg hΛ hd) hd])
  have k2 : ENNReal.ofReal ((d : ℝ) ^ 2 * Λ) * 2 ≤ K := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (by nlinarith [mul_nonneg hΛ hd, mul_nonneg (mul_nonneg hΛ hd) hd])
  have k3 : ENNReal.ofReal ((d : ℝ) * Λ) ≤ K :=
    ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hΛ hd, mul_nonneg (mul_nonneg hΛ hd) hd])
  calc locComm p Ω lam u ux ηt ηx ηxx
      ≤ ENNReal.ofReal Λ * a + ENNReal.ofReal ((d : ℝ) ^ 2 * Λ) * (2 * b + a) +
          s * (ENNReal.ofReal ((d : ℝ) * Λ) * a) := by
        unfold locComm; gcongr
    _ = (ENNReal.ofReal Λ + ENNReal.ofReal ((d : ℝ) ^ 2 * Λ)) * a +
          ENNReal.ofReal ((d : ℝ) ^ 2 * Λ) * 2 * b + ENNReal.ofReal ((d : ℝ) * Λ) * (s * a) := by
        ring
    _ ≤ K * a + K * b + K * (s * a) := by gcongr
    _ = K * lowLoc p Ω lam χ u ux := by unfold lowLoc; ring

/-! ### Summation over a family of bounded overlap -/

/-- **Overlap bound for the lower-order terms.** -/
theorem tsum_lower_rpow_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {Ω : Set (ℝ × (Fin d → ℝ))}
    (lam : ℝ) {ι : Type*} [Countable ι] (χ : ι → ℝ × (Fin d → ℝ) → ℝ)
    (hχ : ∀ j, AEStronglyMeasurable (χ j) (volume.restrict Ω)) {N₀ : ℝ≥0∞}
    (hover : ∀ᵐ z ∂(volume.restrict Ω), ∑' j, ‖χ j z‖ₑ ^ p.toReal ≤ N₀)
    {u : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hux : ∀ i, AEStronglyMeasurable (ux i) (volume.restrict Ω)) :
    ∑' j, lowLoc p Ω lam (χ j) u ux ^ p.toReal ≤
      (2 : ℝ≥0∞) ^ (p.toReal - 1) * (2 : ℝ≥0∞) ^ (p.toReal - 1) * (3 * N₀) *
        lowNorm p Ω lam u ux ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp hp1
  have hq : 0 < p.toReal := zero_lt_one.trans_le hq1
  set q := p.toReal
  set μ := volume.restrict Ω
  set s := ENNReal.ofReal (Real.sqrt lam)
  set L := lowNorm p Ω lam u ux
  have hG := aestronglyMeasurable_gradNorm hux
  have hA := tsum_eLpNorm_rpow_le_of_le hp0 hp hu hχ hover
  have hB := tsum_eLpNorm_rpow_le_of_le hp0 hp hG hχ hover
  have hLu : eLpNorm u p μ ≤ L := le_add_right (le_add_right le_rfl)
  have hLG : eLpNorm (gradNorm ux) p μ ≤ L := le_add_right le_add_self
  have hLs : s * eLpNorm u p μ ≤ L := le_add_self
  calc ∑' j, lowLoc p Ω lam (χ j) u ux ^ q
      ≤ ∑' j, (2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1) *
          (eLpNorm (fun z => χ j z • u z) p μ ^ q +
            eLpNorm (fun z => χ j z • gradNorm ux z) p μ ^ q +
            (s * eLpNorm (fun z => χ j z • u z) p μ) ^ q) :=
        tsum_le_tsum fun j => rpow_add3_le hq1 _ _ _
    _ = (2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1) *
          (∑' j, eLpNorm (fun z => χ j z • u z) p μ ^ q +
            ∑' j, eLpNorm (fun z => χ j z • gradNorm ux z) p μ ^ q +
            s ^ q * ∑' j, eLpNorm (fun z => χ j z • u z) p μ ^ q) := by
        rw [ENNReal.tsum_mul_left, tsum_add, tsum_add, ← ENNReal.tsum_mul_left]
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    _ ≤ (2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1) *
          (N₀ * L ^ q + N₀ * L ^ q + N₀ * L ^ q) := by
        refine mul_le_mul_right (add_le_add (add_le_add ?_ ?_) ?_) _
        · exact hA.trans (by gcongr)
        · exact hB.trans (by gcongr)
        · calc s ^ q * ∑' j, eLpNorm (fun z => χ j z • u z) p μ ^ q
              ≤ s ^ q * (N₀ * eLpNorm u p μ ^ q) := by gcongr
            _ = N₀ * (s * eLpNorm u p μ) ^ q := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]; ring
            _ ≤ N₀ * L ^ q := by gcongr
    _ = _ := by ring

/-- **Overlap bound for the commutators.** With `|∂_t η_j|, |Dη_j|, |D²η_j| ≤ Λ χ_j` and
`Σ_j |χ_j|^p ≤ N₀`: `Σ_j Comm_j^q ≤ (2Λ(d+1)²)^q 2^{q-1} 2^{q-1} 3 N₀ ‖u‖_low^q`. -/
theorem tsum_locComm_rpow_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} (lam : ℝ) {ι : Type*} [Countable ι] {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (χ ηt : ι → ℝ × (Fin d → ℝ) → ℝ) (ηx : ι → Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (ηxx : ι → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (hχm : ∀ j, AEStronglyMeasurable (χ j) (volume.restrict Ω))
    (hηt : ∀ j, AEStronglyMeasurable (ηt j) (volume.restrict Ω))
    (hηx : ∀ j i, AEStronglyMeasurable (ηx j i) (volume.restrict Ω))
    (hηxx : ∀ j i k, AEStronglyMeasurable (ηxx j i k) (volume.restrict Ω))
    (hχ : ∀ j z, 0 ≤ χ j z) (ht : ∀ j z, |ηt j z| ≤ Λ * χ j z)
    (hx : ∀ j i z, |ηx j i z| ≤ Λ * χ j z) (hxx : ∀ j i k z, |ηxx j i k z| ≤ Λ * χ j z)
    {N₀ : ℝ≥0∞} (hover : ∀ᵐ z ∂(volume.restrict Ω), ∑' j, ‖χ j z‖ₑ ^ p.toReal ≤ N₀)
    {u : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hux : ∀ i, AEStronglyMeasurable (ux i) (volume.restrict Ω)) :
    ∑' j, locComm p Ω lam u ux (ηt j) (ηx j) (ηxx j) ^ p.toReal ≤
      ENNReal.ofReal (2 * Λ * ((d : ℝ) + 1) ^ 2) ^ p.toReal *
        ((2 : ℝ≥0∞) ^ (p.toReal - 1) * (2 : ℝ≥0∞) ^ (p.toReal - 1) * (3 * N₀)) *
        lowNorm p Ω lam u ux ^ p.toReal := by
  have hq : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  calc ∑' j, locComm p Ω lam u ux (ηt j) (ηx j) (ηxx j) ^ p.toReal
      ≤ ∑' j, (ENNReal.ofReal (2 * Λ * ((d : ℝ) + 1) ^ 2) *
          lowLoc p Ω lam (χ j) u ux) ^ p.toReal :=
        tsum_le_tsum fun j => ENNReal.rpow_le_rpow (locComm_le hp1 lam hΛ hu hux (hχm j)
          (hηt j) (hηx j) (hηxx j) (hχ j) (ht j) (hx j) (hxx j)) hq
    _ = ENNReal.ofReal (2 * Λ * ((d : ℝ) + 1) ^ 2) ^ p.toReal *
          ∑' j, lowLoc p Ω lam (χ j) u ux ^ p.toReal := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq]; rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (2 * Λ * ((d : ℝ) + 1) ^ 2) ^ p.toReal *
          ((2 : ℝ≥0∞) ^ (p.toReal - 1) * (2 : ℝ≥0∞) ^ (p.toReal - 1) * (3 * N₀) *
            lowNorm p Ω lam u ux ^ p.toReal) := by
        gcongr
        exact tsum_lower_rpow_le hp1 hp lam χ hχm hover hu hux
    _ = _ := by ring

/-! ### Absorption of the lower-order norm -/

/-- **`‖u‖_low ≤ (λ^{-1} + 2λ^{-1/2}) ‖u‖_{W,λ}`** for `λ > 0`. -/
theorem lowNorm_le_wNormH {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))} {lam : ℝ} (hlam : 0 < lam)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    lowNorm p Ω lam u ux ≤
      ENNReal.ofReal (lam⁻¹ + 2 * (Real.sqrt lam)⁻¹) * wNormH p Ω lam u ut ux uxx := by
  set μ := volume.restrict Ω
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  set s := Real.sqrt lam
  set Gn := eLpNorm (gradNorm ux) p μ
  set Un := eLpNorm u p μ
  set W := wNormH p Ω lam u ut ux uxx
  have hG : ENNReal.ofReal s * Gn ≤ W := le_add_right le_add_self
  have hU : ENNReal.ofReal lam * Un ≤ W := le_add_self
  have e1 : Un = ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal lam * Un) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hlam.ne',
      ENNReal.ofReal_one, one_mul]
  have e2 : Gn = ENNReal.ofReal s⁻¹ * (ENNReal.ofReal s * Gn) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hs.ne',
      ENNReal.ofReal_one, one_mul]
  have e3 : ENNReal.ofReal s * Un = ENNReal.ofReal s⁻¹ * (ENNReal.ofReal lam * Un) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← Real.sq_sqrt hlam.le]
    field_simp
    rfl
  have hsum : ENNReal.ofReal (lam⁻¹ + 2 * s⁻¹) =
      ENNReal.ofReal lam⁻¹ + ENNReal.ofReal s⁻¹ + ENNReal.ofReal s⁻¹ := by
    rw [two_mul, ← add_assoc, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  calc lowNorm p Ω lam u ux = Un + Gn + ENNReal.ofReal s * Un := rfl
    _ = ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal lam * Un) +
          ENNReal.ofReal s⁻¹ * (ENNReal.ofReal s * Gn) +
          ENNReal.ofReal s⁻¹ * (ENNReal.ofReal lam * Un) := by rw [← e1, ← e2, ← e3]
    _ ≤ ENNReal.ofReal lam⁻¹ * W + ENNReal.ofReal s⁻¹ * W + ENNReal.ofReal s⁻¹ * W := by
        gcongr
    _ = _ := by rw [hsum]; ring

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The cut-off family on `Q_T` and the absorption of its commutators

Let `Ω` be bounded and open, `η_o` (`o ∈ Option s`)
the spatial partition of unity of `Flatten.exists_flat_partition` (`Σ_o η_o = 1` on `Ω̄`),
`K = |Option s|`, and `φ_{j,o}(t, x) = K ϑ_j(t) η_o(x)` the space-time family
(`stCut τ K η`), `j ∈ ℤ`, time scale `τ > 0`. On every set `Q ⊆ ℝ × Ω̄`, in particular on
`Q_T = parabolicCyl Ω T` for every `T : WithBot ℝ` (`parabolicCyl_subset_closure`):

* `ae_one_le_tsum_stCut`: `Σ_{j,o} |φ_{j,o}|^p ≥ 1` a.e. on `Q` (the covering hypothesis of
  `wNormH_rpow_le_tsum`); `tsum_stCut_le`: `Σ_{j,o} |φ_{j,o}|^p ≤ K^p 3K`;
* `wNormH_rpow_le_tsum_stCut`: the localisation inequality
  `‖u‖_{W,λ}^p ≤ 4^p Σ_{j,o} (‖φ_{j,o} u‖_{W,λ} + Comm_{j,o})^p` for this family;
* `exists_tsum_locComm_stCut_le`: there is `C` (depending on the partition only) such that
  `Σ_{j,o} Comm_{j,o}^p ≤ (2Λ(d+1)²)^p 2^{p-1} 2^{p-1} 3 (3K) ‖u‖_low^p`, `Λ = K C (1 + τ^{-1})`;
* `exists_lam_absorb_cutoff`: for every finite `A` there is `λ₀ ≥ 1` with
  `A (λ^{-1} + 2λ^{-1/2}) ≤ 1/2` for `λ ≥ λ₀`; together with `lowNorm_le_wNormH` this gives the
  hypotheses `hLo`, `hμ` of `le_of_sum_pieces_absorb`;
* `exists_cutoff_family_ball`: non-vacuity, the unit ball.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (partitions of unity, commutators, choice of `λ`; elliptic case).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ} {κ : Type*}

theorem parabolicCyl_subset_closure (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : WithBot ℝ) :
    parabolicCyl Ω T ⊆ {z | WithLp.toLp 2 z.2 ∈ closure Ω} :=
  fun _ hz => subset_closure hz.2

/-- **Covering on `Q ⊆ ℝ × Ω̄`.** -/
theorem ae_one_le_tsum_stCut [Fintype κ] {η : κ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hsum : ∀ y ∈ closure Ω, ∑ o, η o y = 1) (τ : ℝ)
    (p : ℝ≥0∞) {Q : Set (ℝ × (Fin d → ℝ))} (hQ : Q ⊆ {z | WithLp.toLp 2 z.2 ∈ closure Ω}) :
    ∀ᵐ z ∂(volume.restrict Q),
      1 ≤ ∑' jo : ℤ × κ, ‖stCut τ (Fintype.card κ) η jo z‖ₑ ^ p.toReal := by
  have hS : MeasurableSet {z : ℝ × (Fin d → ℝ) | WithLp.toLp 2 z.2 ∈ closure Ω} :=
    (isClosed_closure.preimage continuous_toLp_snd).measurableSet
  exact ae_restrict_of_ae_restrict_of_subset hQ (ae_restrict_of_forall_mem hS fun z hz =>
    one_le_tsum_stCut hsum τ ENNReal.toReal_nonneg hz)

section Family

variable [Fintype κ] {η : κ → EuclideanSpace ℝ (Fin d) → ℝ}
  (hη : ∀ o, ContDiff ℝ 2 (η o)) (hc : ∀ o, HasCompactSupport (η o))
  (hη01 : ∀ o y, 0 ≤ η o y ∧ η o y ≤ 1)
include hη hc hη01

/-- **Localisation of the four-term norm by the space-time family.** -/
theorem wNormH_rpow_le_tsum_stCut {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hsum : ∀ y ∈ closure Ω, ∑ o, η o y = 1) {τ : ℝ} (hτ : 0 < τ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {Q : Set (ℝ × (Fin d → ℝ))} (hQ : Q ⊆ {z | WithLp.toLp 2 z.2 ∈ closure Ω})
    (lam : ℝ) {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : AEStronglyMeasurable u (volume.restrict Q))
    (hut : AEStronglyMeasurable ut (volume.restrict Q))
    (hux : ∀ i, AEStronglyMeasurable (ux i) (volume.restrict Q))
    (huxx : ∀ i k, AEStronglyMeasurable (uxx i k) (volume.restrict Q)) :
    wNormH p Q lam u ut ux uxx ^ p.toReal ≤ 4 ^ p.toReal * ∑' jo : ℤ × κ,
      (wNormH p Q lam (fun z => u z * (stCut τ (Fintype.card κ) η jo z : ℂ))
          (fun z => ut z * (stCut τ (Fintype.card κ) η jo z : ℂ) +
            u z * (dT (stCut τ (Fintype.card κ) η jo) z : ℂ))
          (fun i z => ux i z * (stCut τ (Fintype.card κ) η jo z : ℂ) +
            u z * (dX (stCut τ (Fintype.card κ) η jo) i z : ℂ))
          (fun i k z => uxx i k z * (stCut τ (Fintype.card κ) η jo z : ℂ) +
            ux i z * (dX (stCut τ (Fintype.card κ) η jo) k z : ℂ) +
            (ux k z * (dX (stCut τ (Fintype.card κ) η jo) i z : ℂ) +
              u z * (dXX (stCut τ (Fintype.card κ) η jo) i k z : ℂ))) +
        locComm p Q lam u ux (dT (stCut τ (Fintype.card κ) η jo))
          (fun i => dX (stCut τ (Fintype.card κ) η jo) i)
          (fun i k => dXX (stCut τ (Fintype.card κ) η jo) i k)) ^ p.toReal :=
  wNormH_rpow_le_tsum hp1 hp lam (stCut τ (Fintype.card κ) η)
    (fun jo => dT (stCut τ (Fintype.card κ) η jo))
    (fun jo i => dX (stCut τ (Fintype.card κ) η jo) i)
    (fun jo i k => dXX (stCut τ (Fintype.card κ) η jo) i k)
    (fun jo => (isC2Bdd_stCut hη hc hη01 hτ _ jo).1.continuous.aestronglyMeasurable)
    (ae_one_le_tsum_stCut hsum τ p hQ) hu hut hux huxx

/-- **Overlap bound for the commutators of the space-time family.** -/
theorem exists_tsum_locComm_stCut_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ →
    ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → ∀ (Q : Set (ℝ × (Fin d → ℝ))) (lam : ℝ)
      {u : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ},
      AEStronglyMeasurable u (volume.restrict Q) →
      (∀ i, AEStronglyMeasurable (ux i) (volume.restrict Q)) →
      ∑' jo : ℤ × κ, locComm p Q lam u ux (dT (stCut τ (Fintype.card κ) η jo))
          (fun i => dX (stCut τ (Fintype.card κ) η jo) i)
          (fun i k => dXX (stCut τ (Fintype.card κ) η jo) i k) ^ p.toReal ≤
        ENNReal.ofReal (2 * ((Fintype.card κ : ℝ) * C * (1 + τ⁻¹)) * ((d : ℝ) + 1) ^ 2) ^
            p.toReal *
          ((2 : ℝ≥0∞) ^ (p.toReal - 1) * (2 : ℝ≥0∞) ^ (p.toReal - 1) *
            (3 * (3 * Fintype.card κ))) *
          lowNorm p Q lam u ux ^ p.toReal := by
  obtain ⟨C, hC0, hC⟩ := exists_stCut_deriv_le hη hc hη01
  refine ⟨C, hC0, fun τ hτ p hp1 hp Q lam u ux hu hux => ?_⟩
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  set K : ℝ := (Fintype.card κ : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hB := fun jo => isC2Bdd_stCut hη hc hη01 hτ K jo
  set Λ := K * C * (1 + τ⁻¹)
  have hΛ : 0 ≤ Λ := by positivity
  have h1 : K * C * τ⁻¹ ≤ Λ :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK hC0)
  have h2 : K * C ≤ Λ := le_mul_of_one_le_right (mul_nonneg hK hC0)
    (by linarith [inv_nonneg.2 hτ.le])
  refine tsum_locComm_rpow_le hp1 hp lam hΛ (stInd τ η) (fun jo => dT (stCut τ K η jo))
    (fun jo i => dX (stCut τ K η jo) i) (fun jo i k => dXX (stCut τ K η jo) i k)
    (fun jo => (measurable_stInd τ η jo).aestronglyMeasurable)
    (fun jo => (hB jo).continuous_dT.aestronglyMeasurable)
    (fun jo i => ((hB jo).differentiable_dX i).continuous.aestronglyMeasurable)
    (fun jo i k => ((hB jo).continuous_dXX i k).aestronglyMeasurable)
    (fun jo z => stInd_nonneg τ η jo z) (fun jo z => ?_) (fun jo i z => ?_)
    (fun jo i k z => ?_) (Eventually.of_forall fun z => tsum_stInd_le τ η hq z) hu hux
  · refine ((hC τ hτ K jo z).2.1).trans ?_
    rw [abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_right h1 (stInd_nonneg τ η jo z)
  · refine ((hC τ hτ K jo z).2.2.1 i).trans ?_
    rw [abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_right h2 (stInd_nonneg τ η jo z)
  · refine ((hC τ hτ K jo z).2.2.2 i k).trans ?_
    rw [abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_right h2 (stInd_nonneg τ η jo z)

end Family

/-! ### Choice of `λ` -/

/-- **Choice of `λ₀`**: for finite `A`, `A (λ^{-1} + 2λ^{-1/2}) ≤ 1/2` for all `λ ≥ λ₀`. -/
theorem exists_lam_absorb_cutoff {A : ℝ≥0∞} (hA : A ≠ ∞) : ∃ lam₀ : ℝ, 1 ≤ lam₀ ∧ ∀ lam : ℝ,
    lam₀ ≤ lam → A * ENNReal.ofReal (lam⁻¹ + 2 * (Real.sqrt lam)⁻¹) ≤ 2⁻¹ := by
  set a := A.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  refine ⟨max 1 (36 * a ^ 2), le_max_left _ _, fun lam hlam => ?_⟩
  have h1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have h36 : 36 * a ^ 2 ≤ lam := (le_max_right _ _).trans hlam
  have hs1 : 1 ≤ Real.sqrt lam := Real.one_le_sqrt.2 h1
  have hs0 : 0 < Real.sqrt lam := zero_lt_one.trans_le hs1
  have hsl : Real.sqrt lam ≤ lam := by
    have := Real.sqrt_le_sqrt h1
    nlinarith [Real.sq_sqrt (zero_le_one.trans h1), Real.sqrt_nonneg lam]
  have h6a : 6 * a ≤ Real.sqrt lam := by
    rw [show 6 * a = Real.sqrt ((6 * a) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hinv : lam⁻¹ ≤ (Real.sqrt lam)⁻¹ := inv_anti₀ hs0 hsl
  have hreal : a * (lam⁻¹ + 2 * (Real.sqrt lam)⁻¹) ≤ 1 / 2 := by
    calc a * (lam⁻¹ + 2 * (Real.sqrt lam)⁻¹) ≤ a * (3 * (Real.sqrt lam)⁻¹) := by
          gcongr; linarith
      _ = 3 * a / Real.sqrt lam := by ring
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hs0]; linarith
  calc A * ENNReal.ofReal (lam⁻¹ + 2 * (Real.sqrt lam)⁻¹)
      = ENNReal.ofReal (a * (lam⁻¹ + 2 * (Real.sqrt lam)⁻¹)) := by
        rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal hA]
    _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hreal
    _ = 2⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-! ### Non-vacuity: the unit ball -/

/-- **Non-vacuity.** For the unit ball (`d ≥ 1`) the flattening cover and the spatial
partition exist, and for every `τ > 0` and `T` the space-time family covers `Q_T` with bounded
overlap and satisfies the uniform derivative bounds. -/
theorem exists_cutoff_family_ball (hd : 0 < d) :
    ∃ (s : Finset (EuclideanSpace ℝ (Fin d)))
      (η : Option s → EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ o, ContDiff ℝ 2 (η o)) ∧ (∀ o, HasCompactSupport (η o)) ∧
      (∀ o y, 0 ≤ η o y ∧ η o y ≤ 1) ∧
      ∀ τ : ℝ, 0 < τ → ∀ T : WithBot ℝ,
        (∀ᵐ z ∂(volume.restrict (parabolicCyl (Metric.ball 0 1) T)),
          1 ≤ ∑' jo : ℤ × Option s,
            ‖stCut τ (Fintype.card (Option s)) η jo z‖ₑ ^ (2 : ℝ)) ∧
        (∀ z, ∑' jo : ℤ × Option s, ‖stInd τ η jo z‖ₑ ^ (2 : ℝ) ≤
          3 * Fintype.card (Option s)) ∧
        ∀ jo z, |dT (stCut τ (Fintype.card (Option s)) η jo) z| ≤
          Fintype.card (Option s) * C * τ⁻¹ * stInd τ η jo z := by
  obtain ⟨s, W, hW, hcov⟩ := Flatten.exists_flat_cover_ball hd
  obtain ⟨η, hη, hc, hη01, -, -, hsum⟩ := Flatten.exists_flat_partition
    (Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) Metric.isOpen_ball
    Metric.isBounded_ball (fun x hx => (hW x hx).2.1) (fun x hx => (hW x hx).2.2.1) hcov
  obtain ⟨C, hC0, hC⟩ := exists_stCut_deriv_le hη hc hη01
  refine ⟨s, η, C, hC0, hη, hc, hη01, fun τ hτ T => ⟨?_, fun z => tsum_stInd_le τ η two_pos z,
    fun jo z => ?_⟩⟩
  · simpa using ae_one_le_tsum_stCut hsum τ 2 (parabolicCyl_subset_closure _ T)
  · have h := (hC τ hτ (Fintype.card (Option s)) jo z).2.1
    rwa [show |(Fintype.card (Option s) : ℝ)| = Fintype.card (Option s) from
      abs_of_nonneg (Nat.cast_nonneg _)] at h

end ReactionDiffusionLib.ParabolicOblique.Assembly
end
