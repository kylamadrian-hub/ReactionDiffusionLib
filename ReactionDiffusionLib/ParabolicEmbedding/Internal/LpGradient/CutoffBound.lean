/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.SmoothBound
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The `L^q` bounds for smooth functions with `L^p` derivatives (internal)

The bounds of `SmoothBound.lean` hold for compactly supported functions. This file removes the
compact support: for `w ∈ C³` (resp. `C²`) with `w, D_j w ∈ L^p`,
`‖D_i w‖_{L^q} ≤ C ‖w_t − Δw‖_{L^p}` (`eLpNorm_dirD_le_of_memLp`) and
`‖w‖_{L^q} ≤ C ‖w_t − Δw‖_{L^p}` (`eLpNorm_le_heatOp_of_memLp`), with the same constants.

The proof applies the compactly supported bounds to `χ(z/R) w(z)`, where `χ` is a smooth bump
equal to `1` near `0`: the product rule gives
`|heatOp (χ_R w)| ≤ |heatOp w| + (B/R) (|w| + Σ_j (2|D_j w| + |w|))` (`norm_heatOp_smul_le`), and
Fatou's lemma (`MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto`) passes to the limit `R → ∞`.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.LpGradient

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal Topology ContDiff

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### Derivatives of real functions and the product rule -/

/-- The derivative of a real function `χ` at `z` in the direction `a`. -/
def rD (a : 𝕏) (χ : 𝕏 → ℝ) (z : 𝕏) : ℝ := fderiv ℝ χ z a

theorem contDiff_rD {m : WithTop ℕ∞} {χ : 𝕏 → ℝ} (hχ : ContDiff ℝ (m + 1) χ) (a : 𝕏) :
    ContDiff ℝ m (rD a χ) :=
  (hχ.fderiv_right le_rfl).clm_apply contDiff_const

theorem dirD_smul {χ : 𝕏 → ℝ} {w : 𝕏 → ℂ} {z : 𝕏} (hχ : DifferentiableAt ℝ χ z)
    (hw : DifferentiableAt ℝ w z) (a : 𝕏) :
    dirD a (fun z => χ z • w z) z = χ z • dirD a w z + rD a χ z • w z := by
  simp only [dirD, rD]
  rw [fderiv_fun_smul hχ hw]
  simp

theorem dirD_add {f g : 𝕏 → ℂ} {z : 𝕏} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (a : 𝕏) :
    dirD a (fun z => f z + g z) z = dirD a f z + dirD a g z := by
  simp only [dirD]
  rw [fderiv_fun_add hf hg]
  rfl

/-- The second derivative of a product in one direction. -/
theorem dirD_dirD_smul {χ : 𝕏 → ℝ} {w : 𝕏 → ℂ} (hχ : ContDiff ℝ 2 χ) (hw : ContDiff ℝ 2 w)
    (a z : 𝕏) :
    dirD a (dirD a (fun z => χ z • w z)) z = χ z • dirD a (dirD a w) z +
      (rD a χ z • dirD a w z + rD a χ z • dirD a w z) + rD a (rD a χ) z • w z := by
  have dχ : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have dw : Differentiable ℝ w := hw.differentiable (by norm_num)
  have d1 : Differentiable ℝ (dirD a w) :=
    (contDiff_dirD (m := 1) hw a).differentiable one_ne_zero
  have d2 : Differentiable ℝ (rD a χ) := (contDiff_rD (m := 1) hχ a).differentiable one_ne_zero
  have h1 : dirD a (fun z => χ z • w z) = fun z => χ z • dirD a w z + rD a χ z • w z :=
    funext fun z => dirD_smul (dχ z) (dw z) a
  rw [h1, dirD_add (f := fun z => χ z • dirD a w z) (g := fun z => rD a χ z • w z)
      ((dχ z).smul (d1 z)) ((d2 z).smul (dw z)), dirD_smul (dχ z) (d1 z),
    dirD_smul (d2 z) (dw z)]
  abel

/-- The error function `|w| + Σ_j (2 |D_j w| + |w|)` of the cut-off. -/
def errG (w : 𝕏 → ℂ) (z : 𝕏) : ℝ := ‖w z‖ + ∑ j, (2 * ‖dirD (eX j) w z‖ + ‖w z‖)

theorem errG_nonneg (w : 𝕏 → ℂ) (z : 𝕏) : 0 ≤ errG w z := by
  unfold errG
  positivity

theorem norm_eX_le (j : Fin n) : ‖eX (n := n) j‖ ≤ 1 := by
  simp [eX, Prod.norm_def]

theorem norm_eT_le : ‖eT (n := n)‖ ≤ 1 := by
  simp [eT, Prod.norm_def]

/-- **The heat operator of a cut-off product.** If `|χ| ≤ 1` and the first and second
derivatives of `χ` in directions of norm at most one are bounded by `β`, then
`|heatOp (χ w)| ≤ |heatOp w| + β errG w`. -/
theorem norm_heatOp_smul_le {χ : 𝕏 → ℝ} (hχ : ContDiff ℝ 2 χ) {w : 𝕏 → ℂ}
    (hw : ContDiff ℝ 2 w) {β : ℝ} (hχ1 : ∀ z, |χ z| ≤ 1)
    (hd : ∀ a : 𝕏, ‖a‖ ≤ 1 → ∀ z, |rD a χ z| ≤ β ∧ |rD a (rD a χ) z| ≤ β) (z : 𝕏) :
    ‖heatOp (fun z => χ z • w z) z‖ ≤ ‖heatOp w z‖ + β * errG w z := by
  have dχ : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have dw : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hv : heatOp (fun z => χ z • w z) z = χ z • heatOp w z +
      (rD eT χ z • w z - ∑ j, ((rD (eX j) χ z • dirD (eX j) w z +
        rD (eX j) χ z • dirD (eX j) w z) + rD (eX j) (rD (eX j) χ) z • w z)) := by
    simp only [heatOp, lapX]
    rw [dirD_smul (dχ z) (dw z)]
    simp only [dirD_dirD_smul hχ hw, smul_sub, Finset.smul_sum, Finset.sum_add_distrib]
    abel
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hd eT norm_eT_le z).1
  rw [hv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 z)
  refine (norm_sub_le _ _).trans ?_
  have hs := norm_sum_le (Finset.univ : Finset (Fin n)) (fun j =>
    (rD (eX j) χ z • dirD (eX j) w z + rD (eX j) χ z • dirD (eX j) w z) +
      rD (eX j) (rD (eX j) χ) z • w z)
  refine (add_le_add le_rfl hs).trans ?_
  have hT : ‖rD eT χ z • w z‖ ≤ β * ‖w z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hd eT norm_eT_le z).1 (norm_nonneg _)
  have hj : ∀ j : Fin n, ‖(rD (eX j) χ z • dirD (eX j) w z + rD (eX j) χ z • dirD (eX j) w z) +
      rD (eX j) (rD (eX j) χ) z • w z‖ ≤ β * (2 * ‖dirD (eX j) w z‖ + ‖w z‖) := fun j => by
    obtain ⟨h1, h2⟩ := hd (eX j) (norm_eX_le j) z
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (dirD (eX j) w z))
    have := mul_le_mul_of_nonneg_right h2 (norm_nonneg (w z))
    linarith
  calc ‖rD eT χ z • w z‖ + ∑ j, ‖(rD (eX j) χ z • dirD (eX j) w z +
        rD (eX j) χ z • dirD (eX j) w z) + rD (eX j) (rD (eX j) χ) z • w z‖
      ≤ β * ‖w z‖ + ∑ j, β * (2 * ‖dirD (eX j) w z‖ + ‖w z‖) :=
        add_le_add hT (Finset.sum_le_sum fun j _ => hj j)
    _ = β * errG w z := by rw [errG, mul_add, Finset.mul_sum]

/-! ### The cut-off -/

/-- A smooth bump on `ℝⁿ × ℝ`, equal to `1` on the unit ball and `0` outside the ball of
radius `2`. -/
def cutBump : ContDiffBump (0 : 𝕏) := ⟨1, 2, one_pos, one_lt_two⟩

theorem rD_comp_smul {f : 𝕏 → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (a z : 𝕏) :
    rD a (fun z => f (c • z)) z = c * rD a f (c • z) := by
  have h : HasFDerivAt (fun z : 𝕏 => c • z) (c • ContinuousLinearMap.id ℝ 𝕏) z :=
    (hasFDerivAt_id z).const_smul c
  have h2 := ((hf (c • z)).hasFDerivAt.comp z h).fderiv
  simp only [Function.comp_def] at h2
  simp only [rD, h2]
  simp [smul_eq_mul]

theorem rD_const_mul {f : 𝕏 → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (a z : 𝕏) :
    rD a (fun z => c * f z) z = c * rD a f z := by
  simp only [rD]
  rw [fderiv_const_mul (hf z)]
  simp

/-- Bounds for the derivatives of the bump. -/
theorem exists_cutBump_bounds :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : 𝕏, ‖a‖ ≤ 1 → ∀ y,
      |rD a (cutBump (n := n)) y| ≤ B ∧ |rD a (rD a (cutBump (n := n))) y| ≤ B := by
  set χ : 𝕏 → ℝ := ⇑(cutBump (n := n))
  have hχ : ContDiff ℝ 2 χ := (cutBump (n := n)).contDiff
  have hc : HasCompactSupport χ := (cutBump (n := n)).hasCompactSupport
  obtain ⟨B₁, hB₁⟩ := (hχ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  have hχ' : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (m := 1) (by norm_num)
  obtain ⟨B₂, hB₂⟩ := (hχ'.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0)
  refine ⟨max B₁ B₂, le_max_of_le_left hB₁0, fun a ha y => ⟨?_, ?_⟩⟩
  · rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ χ y a‖ ≤ ‖fderiv ℝ χ y‖ * ‖a‖ := (fderiv ℝ χ y).le_opNorm a
      _ ≤ B₁ * 1 := mul_le_mul (hB₁ y) ha (norm_nonneg _) hB₁0
      _ ≤ max B₁ B₂ := by rw [mul_one]; exact le_max_left _ _
  · have hd : DifferentiableAt ℝ (fderiv ℝ χ) y := hχ'.differentiable one_ne_zero y
    have heq : rD a (rD a χ) y = fderiv ℝ (fderiv ℝ χ) y a a := by
      change fderiv ℝ (fun z => fderiv ℝ χ z a) y a = _
      rw [fderiv_clm_apply hd (differentiableAt_const a)]
      simp
    rw [heq, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fderiv ℝ χ) y a a‖ ≤ ‖fderiv ℝ (fderiv ℝ χ) y a‖ * ‖a‖ :=
          (fderiv ℝ (fderiv ℝ χ) y a).le_opNorm a
      _ ≤ ‖fderiv ℝ (fderiv ℝ χ) y‖ * ‖a‖ * ‖a‖ := by
          gcongr; exact (fderiv ℝ (fderiv ℝ χ) y).le_opNorm a
      _ ≤ B₂ * 1 * 1 := by gcongr; exact hB₂ y
      _ ≤ max B₁ B₂ := by rw [mul_one, mul_one]; exact le_max_right _ _

/-- The rescaled cut-off `χ(z/R)`. -/
def cutR (R : ℝ) (z : 𝕏) : ℝ := cutBump (n := n) (R⁻¹ • z)

theorem contDiff_cutR (R : ℝ) {m : ℕ∞} : ContDiff ℝ m (cutR (n := n) R) := by
  have h : ContDiff ℝ m (cutBump (n := n) : 𝕏 → ℝ) := (cutBump (n := n)).contDiff
  exact h.comp (contDiff_const_smul R⁻¹)

theorem abs_cutR_le (R : ℝ) (z : 𝕏) : |cutR (n := n) R z| ≤ 1 := by
  unfold cutR
  rw [abs_of_nonneg (cutBump (n := n)).nonneg]
  exact (cutBump (n := n)).le_one

/-- The derivatives of the rescaled cut-off are `O(1/R)` for `R ≥ 1`. -/
theorem exists_cutR_bounds :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R → ∀ a : 𝕏, ‖a‖ ≤ 1 → ∀ z,
      |rD a (cutR (n := n) R) z| ≤ B / R ∧ |rD a (rD a (cutR (n := n) R)) z| ≤ B / R := by
  obtain ⟨B, hB0, hB⟩ := exists_cutBump_bounds (n := n)
  refine ⟨B, hB0, fun R hR a ha z => ?_⟩
  have hR0 : 0 < R := by linarith
  have dχ : Differentiable ℝ (cutBump (n := n) : 𝕏 → ℝ) :=
    ((cutBump (n := n)).contDiff (n := 1)).differentiable (by norm_num)
  have dχ' : Differentiable ℝ (rD a (cutBump (n := n))) :=
    (contDiff_rD (m := 1) ((cutBump (n := n)).contDiff (n := 2)) a).differentiable one_ne_zero
  have h1 : rD a (cutR (n := n) R) = fun z => R⁻¹ * rD a (cutBump (n := n)) (R⁻¹ • z) :=
    funext fun z => rD_comp_smul dχ R⁻¹ a z
  obtain ⟨b1, b2⟩ := hB a ha (R⁻¹ • z)
  constructor
  · rw [h1, abs_mul, abs_of_pos (inv_pos.2 hR0), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left b1 (inv_nonneg.2 hR0.le)
  · rw [h1, rD_const_mul (f := fun z => rD a (cutBump (n := n)) (R⁻¹ • z))
      (dχ'.comp (by fun_prop : Differentiable ℝ fun z : 𝕏 => R⁻¹ • z)), rD_comp_smul dχ',
      abs_mul, abs_mul, abs_of_pos (inv_pos.2 hR0), div_eq_inv_mul]
    have hRi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    calc R⁻¹ * (R⁻¹ * |rD a (rD a (cutBump (n := n))) (R⁻¹ • z)|) ≤ R⁻¹ * (1 * B) := by
          gcongr
      _ = R⁻¹ * B := by ring

/-! ### Removing the compact support -/

theorem memLp_errG {p : ℝ≥0∞} {w : 𝕏 → ℂ} (hw : MemLp w p volume)
    (hDw : ∀ j, MemLp (dirD (eX j) w) p volume) : MemLp (errG w) p volume := by
  unfold errG
  exact hw.norm.add (memLp_finsetSum _ fun j _ => ((hDw j).norm.const_mul 2).add hw.norm)

/-- `‖heatOp (χ_R w)‖_p ≤ ‖heatOp w‖_p + (B/R) ‖errG w‖_p`. -/
theorem eLpNorm_heatOp_cutR_le {p : ℝ≥0∞} (hp : 1 ≤ p) {w : 𝕏 → ℂ} (hw : ContDiff ℝ 2 w)
    {B R : ℝ} (hBR : 0 ≤ B / R)
    (hd : ∀ a : 𝕏, ‖a‖ ≤ 1 → ∀ z,
      |rD a (cutR (n := n) R) z| ≤ B / R ∧ |rD a (rD a (cutR (n := n) R)) z| ≤ B / R) :
    eLpNorm (heatOp fun z => cutR R z • w z) p volume ≤
      eLpNorm (heatOp w) p volume + ENNReal.ofReal (B / R) * eLpNorm (errG w) p volume := by
  have hHm : AEStronglyMeasurable (heatOp w) volume :=
    (continuous_heatOp hw).aestronglyMeasurable
  calc eLpNorm (heatOp fun z => cutR R z • w z) p volume
      ≤ eLpNorm (fun z => ‖heatOp w z‖ + B / R * errG w z) p volume := by
        refine eLpNorm_mono (continuous_heatOp
          ((contDiff_cutR R).smul hw)).aestronglyMeasurable fun z => ?_
        rw [Real.norm_of_nonneg (by have := errG_nonneg w z; positivity)]
        exact norm_heatOp_smul_le (contDiff_cutR R) hw (abs_cutR_le R) hd z
    _ ≤ eLpNorm (fun z => ‖heatOp w z‖) p volume +
          eLpNorm (fun z => B / R * errG w z) p volume :=
        eLpNorm_add_le (f := fun z => ‖heatOp w z‖) (g := fun z => B / R * errG w z) hp
    _ = eLpNorm (heatOp w) p volume + ENNReal.ofReal (B / R) * eLpNorm (errG w) p volume := by
        rw [eLpNorm_norm _ hHm, show (fun z => B / R * errG w z) = (B / R) • errG w from rfl,
          eLpNorm_const_smul, Real.eNorm_eq_ofReal hBR]

/-- `χ(z/R) → 1` as `R → ∞`. -/
theorem tendsto_cutR (z : 𝕏) :
    Tendsto (fun m : ℕ => cutR (n := n) ((m : ℝ) + 1) z) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹ • z) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const z
    simpa [one_div] using this
  have hc := ((cutBump (n := n)).continuous.tendsto 0).comp h0
  rwa [Function.comp_def, (cutBump (n := n)).one_of_mem_closedBall
    (by simp [cutBump])] at hc

/-- Fatou's lemma for the cut-offs: a bound `‖f_R‖ ≤ C (H + (B/R) G)` with `G < ∞` passes to
the pointwise limit. -/
theorem eLpNorm_le_of_cutoff {q : ℝ≥0∞} {f : ℕ → 𝕏 → ℂ} {g : 𝕏 → ℂ}
    (hf : ∀ m, AEStronglyMeasurable (f m) volume) (hg : AEStronglyMeasurable g volume)
    (hlim : ∀ z, Tendsto (fun m => f m z) atTop (𝓝 (g z))) {C H G : ℝ≥0∞} {B : ℝ}
    (hC : C ≠ ⊤) (hG : G ≠ ⊤)
    (hbd : ∀ m : ℕ, eLpNorm (f m) q volume ≤ C * (H + ENNReal.ofReal (B / ((m : ℝ) + 1)) * G)) :
    eLpNorm g q volume ≤ C * H := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hE : Tendsto (fun m : ℕ => C * (ENNReal.ofReal (B / ((m : ℝ) + 1)) * G)) atTop
      (𝓝 (C * (0 * G))) := by
    refine ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const ?_ (Or.inr hG)) (Or.inr hC)
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B
  rw [zero_mul, mul_zero] at hE
  have hev := (tendsto_order.1 hE).2 ε (by exact_mod_cast hε)
  refine Lp.eLpNorm_le_of_ae_tendsto (hev.mono fun m hm => ?_) hf hg (ae_of_all _ hlim)
  calc eLpNorm (f m) q volume ≤ C * (H + ENNReal.ofReal (B / ((m : ℝ) + 1)) * G) := hbd m
    _ = C * H + C * (ENNReal.ofReal (B / ((m : ℝ) + 1)) * G) := mul_add _ _ _
    _ ≤ C * H + ε := by gcongr

/-- **The gradient bound without compact support.** -/
theorem eLpNorm_dirD_le_of_memLp (hn : 0 < n) {p q : ℝ≥0} (hp : 1 < p) (hq : q ≠ 0)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - 1 / (n + 2 : ℝ)) :
    ∃ C : ℝ≥0, ∀ w : 𝕏 → ℂ, ContDiff ℝ 3 w → MemLp w p volume →
      (∀ j, MemLp (dirD (eX j) w) p volume) → ∀ i : Fin n,
      eLpNorm (dirD (eX i) w) q volume ≤ C * eLpNorm (heatOp w) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_dirD_le hn hp hq hpq
  obtain ⟨B, hB0, hB⟩ := exists_cutR_bounds (n := n)
  refine ⟨C, fun w hw hwp hDp i => ?_⟩
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hG := memLp_errG hwp hDp
  set v : ℕ → 𝕏 → ℂ := fun m z => cutR ((m : ℝ) + 1) z • w z
  have hvc : ∀ m, ContDiff ℝ 3 (v m) := fun m => (contDiff_cutR _).smul hw
  have hDv : ∀ m, dirD (eX i) (v m) = fun z => cutR ((m : ℝ) + 1) z • dirD (eX i) w z +
      rD (eX i) (cutR ((m : ℝ) + 1)) z • w z := fun m => funext fun z =>
    dirD_smul ((contDiff_cutR (m := 1) _).differentiable one_ne_zero z)
      (hw.differentiable (by norm_num) z) _
  refine eLpNorm_le_of_cutoff (f := fun m => dirD (eX i) (v m))
    (fun m => (contDiff_dirD (m := 2) (hvc m) _).continuous.aestronglyMeasurable)
    (contDiff_dirD (m := 2) hw _).continuous.aestronglyMeasurable (fun z => ?_)
    ENNReal.coe_ne_top hG.eLpNorm_ne_top (B := B) (fun m => ?_)
  · simp only [hDv]
    have h1 := tendsto_cutR (n := n) z
    have h2 : Tendsto (fun m : ℕ => rD (eX i) (cutR ((m : ℝ) + 1)) z) atTop (𝓝 0) := by
      have hb : Tendsto (fun m : ℕ => B / ((m : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B
      refine squeeze_zero_norm (fun m => ?_) hb
      rw [Real.norm_eq_abs]
      exact (hB _ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]) _ (norm_eX_le i) z).1
    have := (h1.smul_const (dirD (eX i) w z)).add (h2.smul_const (w z))
    simpa using this
  · have hR : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    refine (hC (v m) (hvc m) (((cutBump (n := n)).hasCompactSupport.comp_smul
      (inv_ne_zero (by linarith))).smul_right) i).trans ?_
    gcongr
    exact eLpNorm_heatOp_cutR_le (by exact_mod_cast hp.le) hw2 (by positivity) (hB _ hR)

/-- **The `L^q` bound without compact support.** -/
theorem eLpNorm_le_heatOp_of_memLp (hn : 0 < n) {p q : ℝ≥0} (hp : 1 < p) (hq : q ≠ 0)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - 2 / (n + 2 : ℝ)) :
    ∃ C : ℝ≥0, ∀ w : 𝕏 → ℂ, ContDiff ℝ 2 w → MemLp w p volume →
      (∀ j, MemLp (dirD (eX j) w) p volume) →
      eLpNorm w q volume ≤ C * eLpNorm (heatOp w) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_heatOp hn hp hq hpq
  obtain ⟨B, hB0, hB⟩ := exists_cutR_bounds (n := n)
  refine ⟨C, fun w hw hwp hDp => ?_⟩
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp.le
  have hG := memLp_errG hwp hDp
  set v : ℕ → 𝕏 → ℂ := fun m z => cutR ((m : ℝ) + 1) z • w z
  refine eLpNorm_le_of_cutoff (f := v)
    (fun m => ((contDiff_cutR (m := 0) _).continuous.smul hw.continuous).aestronglyMeasurable)
    hw.continuous.aestronglyMeasurable (fun z => ?_)
    ENNReal.coe_ne_top hG.eLpNorm_ne_top (B := B) (fun m => ?_)
  · simp only [v]
    simpa using (tendsto_cutR (n := n) z).smul_const (w z)
  · have hR : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    refine (hC (v m) ((contDiff_cutR _).smul hw) (((cutBump (n := n)).hasCompactSupport.comp_smul
      (inv_ne_zero (by linarith))).smul_right)).trans ?_
    gcongr
    exact eLpNorm_heatOp_cutR_le hp1 hw (by positivity) (hB _ hR)

end ReactionDiffusionLib.ParabolicEmbedding.LpGradient

end

end
