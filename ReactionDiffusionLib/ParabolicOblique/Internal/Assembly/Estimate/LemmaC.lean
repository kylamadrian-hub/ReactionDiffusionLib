/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.Gauge
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.ChartNormalisation
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.RobinPiece
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.LemmaCRFiniteTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCCutoff

/-!
# Lemma C and the corrected Robin piece

Lemma C with a constant uniform in the boundary coefficient, translates of its cut-off, the
Robin piece with a `W^{1,2}_p` correction, and the chart-scale gauge.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Lemma C with a constant uniform in the boundary coefficient
* Translates of the Lemma C cut-off
* The Robin boundary piece with a `W^{1,2}_p` correction
* A fixed chart-scale Robin gauge, translated to the base point
* The Lemma C correction of the gauged Robin piece

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## Lemma C with a constant uniform in the boundary coefficient

`BoundaryStraightening.exists_extMul_bounds` and `lemmaC_lambda_neumannCyl` choose their constant
after the
coefficient `m`. The constants are formulas in `θ, K, L, H, ψ`, so the same proofs give a
constant chosen before `m`, valid for every `m ∈ M_θ(K, L, H)` (`exists_extMul_bounds_unif`,
`lemmaC_lambda_neumannCyl_unif`). This is needed when `m` depends on data that are fixed only
after the constant (for instance a boundary coefficient built from a cut-off function whose
`C²` bounds, but not its position, are known in advance).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Chapter 2, §2 (the spaces `W^{1,2}_p`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {n : ℕ} {θ K L H : ℝ}

/-- **Bounds for the Lemma C multiplier, uniform in `m ∈ M_θ(K, L, H)`**: the statement of
`BoundaryStraightening.exists_extMul_bounds` with the constant chosen before `m`. -/
theorem exists_extMul_bounds_unif (hθ : 1 / 2 < θ) (hK : 0 ≤ K) (hH : 0 ≤ H) (hL : 0 ≤ L)
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) (k : Fin (n + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℝ × (Fin n → ℝ) → ℝ}, IsBoundaryCoeff θ K L H m →
      ∀ (η : ℝ × (Fin (n + 1) → ℝ) → ℝ), ContDiff ℝ 1 η →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → (∀ z, δ ≤ |z.2 k| → η z = 0) →
      ∀ B₀ B_T B₁ L₀ L₁ : ℝ, 0 ≤ L₀ → 0 ≤ L₁ → (∀ z, |η z| ≤ B₀) →
      (∀ z, |dT η z| ≤ B_T) → (∀ i z, |dX η i z| ≤ B₁) →
      (∀ t (x y : Fin (n + 1) → ℝ), |η (t, x) - η (t, y)| ≤ L₀ * dist x y) →
      (∀ i t (x y : Fin (n + 1) → ℝ), |dX η i (t, x) - dX η i (t, y)| ≤ L₁ * dist x y) →
      (∀ z, |extMul ψ m η k z| ≤ C * (B₀ * δ)) ∧
      (∀ z, |dT (extMul ψ m η k) z| ≤ C * (B_T * δ + B₀)) ∧
      (∀ i z, |dX (extMul ψ m η k) i z| ≤ C * (B₁ * δ + B₀)) ∧
      ∀ i t (x y : Fin (n + 1) → ℝ),
        |dX (extMul ψ m η k) i (t, x) - dX (extMul ψ m η k) i (t, y)| ≤
          C * (L₁ * δ + B₁ + L₀ + B₀) * dist x y := by
  have hθ' : 1 / 2 ≤ θ := hθ.le
  have hθ0 : 0 < θ := by linarith
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  set KΨ := K * ∫ q : ℝ × (Fin n → ℝ), |ψ q|
  have hKΨ : 0 ≤ KΨ := mul_nonneg hK (integral_nonneg fun _ => abs_nonneg _)
  set Mt := H * ∫ q : ℝ × (Fin n → ℝ), |q.1| ^ θ * |timeKernel ψ q|
  have hMt : 0 ≤ Mt := mul_nonneg hH (integral_nonneg fun q =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
  obtain ⟨BF, AF, hBF, hAF, hBFm⟩ := extProd_split_bound_lip_unif hθ' hK hH hL hψ1' hψc k
  choose BC AC hBC hAC hCm using fun i => extMulCoef_bound_lip_unif hθ' hK hH hL hψ hψc k i
  set C := KΨ + AF + Mt + ∑ i, BC i + ∑ i, AC i
  have hsBC : 0 ≤ ∑ i, BC i := Finset.sum_nonneg fun i _ => hBC i
  have hsAC : 0 ≤ ∑ i, AC i := Finset.sum_nonneg fun i _ => hAC i
  have hC1 : KΨ ≤ C := by simp only [C]; linarith
  have hC2 : AF ≤ C := by simp only [C]; linarith
  have hC3 : Mt ≤ C := by simp only [C]; linarith
  have hC4 : ∀ i, BC i ≤ C := fun i => by
    have := Finset.single_le_sum (fun i _ => hBC i) (Finset.mem_univ i)
    simp only [C]; linarith
  have hC5 : ∀ i, AC i ≤ C := fun i => by
    have := Finset.single_le_sum (fun i _ => hAC i) (Finset.mem_univ i)
    simp only [C]; linarith
  refine ⟨C, by linarith, fun {m} hm η hη δ hδ0 hδ1 hηδ B₀ B_T B₁ L₀ L₁ hL₀ hL₁ hB₀ hBT hB₁ hηL
    hDL => ?_⟩
  have hFL := (hBFm hm).2
  have hCB : ∀ i t (x : Fin (n + 1) → ℝ), |x k| ≤ 1 → |extMulCoef ψ m k i (t, x)| ≤ BC i :=
    fun i => ((hCm i) hm).1
  have hCL := fun i => ((hCm i) hm).2
  have hdη := hη.differentiable one_ne_zero
  have hB₀0 : 0 ≤ B₀ := (abs_nonneg _).trans (hB₀ 0)
  have hBT0 : 0 ≤ B_T := (abs_nonneg _).trans (hBT 0)
  have hFz := abs_extProd_split_le hm hψ1' hψc k
  set U := {z : ℝ × (Fin (n + 1) → ℝ) | δ < |z.2 k|}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (continuous_abs.comp ((continuous_apply k).comp continuous_snd))
  have hηU : ∀ z ∈ U, η z = 0 := fun z hz => hηδ z (le_of_lt hz)
  have hDU : ∀ i z, z ∈ U → dX η i z = 0 := fun i z hz => dX_eq_zero_of_open hU hηU i hz
  have hTU : ∀ z, z ∈ U → dT η z = 0 := fun z hz => dT_eq_zero_of_open hU hηU hz
  refine ⟨fun z => ?_, fun z => ?_, fun i z => ?_, fun i t x y => ?_⟩
  · -- `|f|`
    rw [extMul, abs_mul]
    by_cases hz : δ ≤ |z.2 k|
    · rw [hηδ z hz, abs_zero, zero_mul]
      exact mul_nonneg (by linarith) (mul_nonneg hB₀0 hδ0)
    · rw [not_le] at hz
      have := mul_le_mul (hB₀ z) ((hFz z).trans (mul_le_mul_of_nonneg_left hz.le hKΨ))
        (abs_nonneg _) hB₀0
      calc _ ≤ B₀ * (KΨ * δ) := this
        _ = KΨ * (B₀ * δ) := by ring
        _ ≤ C * (B₀ * δ) := mul_le_mul_of_nonneg_right hC1
            (mul_nonneg hB₀0 hδ0)
  · -- `|∂_t f|`
    rw [dT_extMul hm hθ0 hψ1' hψc hψ1 hdη]
    by_cases hz : z ∈ U
    · rw [hTU z hz, hηU z hz, zero_mul, zero_mul, add_zero, abs_zero]
      exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg hBT0 hδ0) hB₀0)
    have hz' : |z.2 k| ≤ δ := not_lt.1 hz
    have h1 : |extProd ψ m (splitMap k z)| ≤ KΨ * δ :=
      (hFz z).trans (mul_le_mul_of_nonneg_left hz' hKΨ)
    have h2 : |extProdCt ψ m (splitMap k z)| ≤ Mt :=
      abs_extProdCt_le hm hθ' hH hψ1' hψc (by simpa [splitMap_apply] using hz'.trans hδ1)
    have h3 := mul_le_mul (hBT z) h1 (abs_nonneg _) hBT0
    have h4 := mul_le_mul (hB₀ z) h2 (abs_nonneg _) hB₀0
    have h5 := mul_le_mul_of_nonneg_left hC1 (mul_nonneg hBT0 hδ0)
    have h6 := mul_le_mul_of_nonneg_left hC3 hB₀0
    calc _ ≤ |dT η z| * |extProd ψ m (splitMap k z)| +
          |η z| * |extProdCt ψ m (splitMap k z)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ C * (B_T * δ + B₀) := by nlinarith
  · -- `|D_i f|`
    have hB₁0 : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ i 0)
    rw [dX_extMul hm hθ0 hψ1' hψc hψ1 hdη]
    by_cases hz : z ∈ U
    · rw [hDU i z hz, hηU z hz, zero_mul, zero_mul, add_zero, abs_zero]
      exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg hB₁0 hδ0) hB₀0)
    have hz' : |z.2 k| ≤ δ := not_lt.1 hz
    have h1 : |extProd ψ m (splitMap k z)| ≤ KΨ * δ :=
      (hFz z).trans (mul_le_mul_of_nonneg_left hz' hKΨ)
    have h2 : |extMulCoef ψ m k i z| ≤ BC i := hCB i z.1 z.2 (hz'.trans hδ1)
    have h3 := mul_le_mul (hB₁ i z) h1 (abs_nonneg _) hB₁0
    have h4 := mul_le_mul (hB₀ z) h2 (abs_nonneg _) hB₀0
    have h5 := mul_le_mul_of_nonneg_left hC1 (mul_nonneg hB₁0 hδ0)
    have h6 := mul_le_mul_of_nonneg_left (hC4 i) hB₀0
    calc _ ≤ |dX η i z| * |extProd ψ m (splitMap k z)| + |η z| * |extMulCoef ψ m k i z| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ C * (B₁ * δ + B₀) := by nlinarith
  · -- Lipschitz bound for `D_i f`
    have hB₁0 : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ i 0)
    rw [dX_extMul hm hθ0 hψ1' hψc hψ1 hdη, dX_extMul hm hθ0 hψ1' hψc hψ1 hdη]
    set S := {x : Fin (n + 1) → ℝ | |x k| ≤ δ}
    have e1 := lip_mul_of_vanish (S := S) (a := fun x => dX η i (t, x))
      (b := fun x => extProd ψ m (splitMap k (t, x))) hB₁0 (mul_nonneg hKΨ hδ0) hL₁ hAF
      (fun x hx => hDU i (t, x) (by
        simp only [U, S, mem_ofPred_eq] at hx ⊢; exact not_le.1 hx)) (fun x => hB₁ i (t, x))
      (fun x x' => hDL i t x x')
      (fun x hx => (hFz (t, x)).trans (mul_le_mul_of_nonneg_left hx hKΨ))
      (fun x hx x' hx' => hFL t x x' (le_trans hx hδ1) (le_trans hx' hδ1)) x y
    have e2 := lip_mul_of_vanish (S := S) (a := fun x => η (t, x))
      (b := fun x => extMulCoef ψ m k i (t, x)) hB₀0 (hBC i) hL₀ (hAC i)
      (fun x hx => hηδ (t, x) (by
        simp only [S, mem_ofPred_eq] at hx; exact le_of_lt (not_le.1 hx))) (fun x => hB₀ (t, x))
      (fun x x' => hηL t x x') (fun x hx => hCB i t x (le_trans hx hδ1))
      (fun x hx x' hx' => hCL i t x x' (le_trans hx hδ1) (le_trans hx' hδ1)) x y
    have hd := dist_nonneg (x := x) (y := y)
    have h1 := mul_le_mul_of_nonneg_left hC1 (mul_nonneg hL₁ hδ0)
    have h2 := mul_le_mul_of_nonneg_left hC2 hB₁0
    have h3 := mul_le_mul_of_nonneg_left (hC4 i) hL₀
    have h4 := mul_le_mul_of_nonneg_left (hC5 i) hB₀0
    calc _ ≤ |dX η i (t, x) * extProd ψ m (splitMap k (t, x)) -
            dX η i (t, y) * extProd ψ m (splitMap k (t, y))| +
          |η (t, x) * extMulCoef ψ m k i (t, x) - η (t, y) * extMulCoef ψ m k i (t, y)| := by
          rw [add_sub_add_comm]; exact abs_add_le _ _
      _ ≤ ((L₁ * (KΨ * δ) + B₁ * AF) + (L₀ * BC i + B₀ * AC i)) * dist x y := by
          rw [add_mul]; exact add_le_add e1 e2
      _ ≤ C * (L₁ * δ + B₁ + L₀ + B₀) * dist x y := by
          refine mul_le_mul_of_nonneg_right ?_ hd
          nlinarith

/-- **Lemma C (scaled form) on `Q_T`, uniform in `m ∈ M_θ(K, L, H)`**: the statement of
`lemmaC_lambda_neumannCyl` with the constant chosen before `m`. -/
theorem lemmaC_lambda_neumannCyl_unif (hθ : 1 / 2 < θ) (hK : 0 ≤ K) (hH : 0 ≤ H) (hL : 0 ≤ L)
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) (k : Fin (n + 1)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ {m : ℝ × (Fin n → ℝ) → ℝ}, IsBoundaryCoeff θ K L H m →
      ∀ T : WithBot ℝ, ∀ lam A : ℝ, 1 ≤ lam → 0 ≤ A →
      ∀ η : ℝ × (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ 2 η → ∀ R : ℝ,
      (∀ z, R < ‖z‖ → η z = 0) → (∀ z, 1 / Real.sqrt lam ≤ |z.2 k| → η z = 0) →
      (∀ z, |η z| ≤ A) → (∀ z, |dT η z| ≤ A) → (∀ i z, |dX η i z| ≤ A * Real.sqrt lam) →
      (∀ t (x y : Fin (n + 1) → ℝ), |η (t, x) - η (t, y)| ≤ A * Real.sqrt lam * dist x y) →
      (∀ i t (x y : Fin (n + 1) → ℝ),
        |dX η i (t, x) - dX η i (t, y)| ≤ A * lam * dist x y) →
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
      ∀ (u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ) (ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ)
        (uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ),
      IsW12pSobolev p (neumannCyl k T) u ut ux uxx →
      IsW12pSobolev p (neumannCyl k T) (fun z => u z * extMul ψ m η k z)
        (fun z => ut z * extMul ψ m η k z + u z * dT (extMul ψ m η k) z)
        (fun i z => ux i z * extMul ψ m η k z + u z * dX (extMul ψ m η k) i z)
        (fun i j z => uxx i j z * extMul ψ m η k z + ux i z * dX (extMul ψ m η k) j z +
          (ux j z * dX (extMul ψ m η k) i z +
            u z * sliceDeriv (dX (extMul ψ m η k) i) j z)) ∧
      IsW01pZero p (neumannCyl k T) (fun z =>
        (ux k z * extMul ψ m η k z + u z * dX (extMul ψ m η k) k z) -
          ((η z * m (z.1, fun j => z.2 (k.succAbove j)) : ℝ) : ℂ) * u z) ∧
      wNormLam p (neumannCyl k T) lam (fun z => u z * extMul ψ m η k z)
        (fun z => ut z * extMul ψ m η k z + u z * dT (extMul ψ m η k) z)
        (fun i z => ux i z * extMul ψ m η k z + u z * dX (extMul ψ m η k) i z)
        (fun i j z => uxx i j z * extMul ψ m η k z + ux i z * dX (extMul ψ m η k) j z +
          (ux j z * dX (extMul ψ m η k) i z +
            u z * sliceDeriv (dX (extMul ψ m η k) i) j z)) ≤
        ENNReal.ofReal (N * A / Real.sqrt lam) * wNormLam p (neumannCyl k T) lam u ut ux uxx := by
  have hθ0 : 0 < θ := by linarith
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  obtain ⟨C, hC, hbu⟩ := exists_extMul_bounds_unif hθ hK hH hL hψ hψc hψ1 k
  refine ⟨((((n + 1 : ℕ) : ℝ) + 1) ^ 2 + 1) * (4 * C), by positivity,
    fun {m} hm T lam A hlam hA η hη R hηR hηδ hB₀ hBT hB₁ hηL hDL p hp1 hpt u ut ux uxx hu => ?_⟩
  have hb := hbu hm
  have hs1 : 1 ≤ Real.sqrt lam := Real.one_le_sqrt.2 hlam
  have hs0 : 0 < Real.sqrt lam := by linarith
  have hss : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt (by linarith)
  have hδ0 : 0 ≤ 1 / Real.sqrt lam := by positivity
  have hδ1 : 1 / Real.sqrt lam ≤ 1 := by rw [div_le_one hs0]; exact hs1
  have hηk : ∀ z, 1 ≤ |z.2 k| → η z = 0 := fun z hz => hηδ z (hδ1.trans hz)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  obtain ⟨bf, bft, bfx, bfl⟩ := hb η hη1 (1 / Real.sqrt lam) hδ0 hδ1 hηδ A A
    (A * Real.sqrt lam) (A * Real.sqrt lam) (A * lam) (by positivity) (by positivity) hB₀ hBT
    hB₁ hηL hDL
  set f := extMul ψ m η k with hf_def
  have hf : ContDiff ℝ 1 f :=
    hη1.mul ((contDiff_extProd hm hθ hH hL hψ1' hψc hψ1).comp (splitMap k).contDiff)
  have hdXc : ∀ i, Continuous (dX f i) := fun i =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdTc : Continuous (dT f) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  set M := 4 * C * A
  have hM : 0 ≤ M := by positivity
  have e1 : Real.sqrt lam * (1 / Real.sqrt lam) = 1 := by field_simp
  have e2 : lam * (1 / Real.sqrt lam) = Real.sqrt lam := by
    rw [mul_one_div, div_eq_iff hs0.ne', hss]
  have hCA : 0 ≤ C * A := mul_nonneg hC hA
  refine ⟨isW12pSobolev_mul_extMul hm hθ hH hL hψ hψc hψ1 hη hηR k hηk hp1 hpt hu, ?_, ?_⟩
  · induction T using WithBot.recBotCoe with
    | bot =>
      rw [HalfSpaceOblique.neumannCyl_bot] at hu ⊢
      exact lemmaC_boundary hm hθ hH hL hψ hψc hψ1 hη hηR k hηk hp1 hpt hu
    | coe T => exact lemmaC_boundary_neumannCyl hm hθ hH hL hψ hψc hψ1 hη hηR k T hηk hp1 hpt hu
  have key := wNormLam_mul_le hp1 (Ω := neumannCyl k T) hlam hM (u := u) (ut := ut) (ux := ux)
    (uxx := uxx) (f := f) (ft := dT f) (fx := fun i => dX f i)
    (fxx := fun i j => sliceDeriv (dX f i) j) hf.continuous.measurable hdTc.measurable
    (fun i => (hdXc i).measurable)
    (fun i j => measurable_fderiv_apply_const_with_param ℝ (f := fun t x => dX f i (t, x))
      (hdXc i) (Pi.single j 1))
    (fun z => (bf z).trans (by
      rw [mul_one_div, mul_div_assoc', le_div_iff₀ hs0, div_mul_cancel₀ _ hs0.ne']
      simp only [M]; nlinarith))
    (fun z => (bft z).trans (by
      simp only [M]; nlinarith [mul_le_mul_of_nonneg_left hδ1 hCA]))
    (fun i z => (bfx i z).trans (by
      rw [mul_assoc, e1]; simp only [M]; nlinarith))
    (fun i j z => abs_sliceDeriv_le (by positivity)
      (fun t x y => by
        have := bfl i t x y
        rw [dist_eq_norm] at this
        refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [mul_assoc A lam, e2]
        simp only [M]
        nlinarith [mul_le_mul_of_nonneg_left hs1 hCA]) j z)
  have heq : (fun i j z => uxx i j z * (f z : ℂ) + ux i z * (dX f j z : ℂ) +
        (ux j z * (dX f i z : ℂ) + u z * (sliceDeriv (dX f i) j z : ℂ))) =
      (fun i j z => uxx i j z * (f z : ℂ) + ux i z * (dX f j z : ℂ) +
        ux j z * (dX f i z : ℂ) + u z * (sliceDeriv (dX f i) j z : ℂ)) := by
    funext i j z; ring
  rw [heq]
  refine key.trans_eq ?_
  congr 2
  simp only [M]
  ring

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Translates of the Lemma C cut-off

The cut-off `η` of Lemma C (`lemmaC_lambda_neumannCyl_unif`) enters only through eight bounds
with a common constant `A`. These bounds are invariant under translations `z ↦ z − a` with
`a_k = 0` in the normal direction (`translate_cut_bounds`), the radius of the support growing
to `R + ‖a‖`. Hence one cut-off at a fixed scale, moved to the base point of each boundary
piece, gives a Lemma C constant independent of the base point.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Chapter 2, §2 (the spaces `W^{1,2}_p`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `∂_t` commutes with translations. -/
theorem dT_comp_sub (η : ℝ × (Fin d → ℝ) → ℝ) (a z : ℝ × (Fin d → ℝ)) :
    dT (fun w => η (w - a)) z = dT η (z - a) := by
  simp only [dT, fderiv_comp_sub]

/-- `D_i` commutes with translations. -/
theorem dX_comp_sub (η : ℝ × (Fin d → ℝ) → ℝ) (a : ℝ × (Fin d → ℝ)) (i : Fin d) :
    dX (fun w => η (w - a)) i = fun z => dX η i (z - a) := by
  funext z
  simp only [dX, fderiv_comp_sub]

private theorem prod_mk_sub (t : ℝ) (x : Fin d → ℝ) (a : ℝ × (Fin d → ℝ)) :
    (t, x) - a = (t - a.1, x - a.2) := rfl

/-- **The Lemma C cut-off bounds are translation invariant** (translations tangential to
`{x_k = 0}`). -/
theorem translate_cut_bounds {k : Fin d} {lam A R : ℝ} {η : ℝ × (Fin d → ℝ) → ℝ}
    (hη : ContDiff ℝ 2 η) (hηR : ∀ z, R < ‖z‖ → η z = 0)
    (hηδ : ∀ z, 1 / Real.sqrt lam ≤ |z.2 k| → η z = 0) (hB₀ : ∀ z, |η z| ≤ A)
    (hBT : ∀ z, |dT η z| ≤ A) (hB₁ : ∀ i z, |dX η i z| ≤ A * Real.sqrt lam)
    (hηL : ∀ t (x y : Fin d → ℝ), |η (t, x) - η (t, y)| ≤ A * Real.sqrt lam * dist x y)
    (hDL : ∀ i t (x y : Fin d → ℝ), |dX η i (t, x) - dX η i (t, y)| ≤ A * lam * dist x y)
    (a : ℝ × (Fin d → ℝ)) (ha : a.2 k = 0) :
    let ηa := fun z => η (z - a)
    ContDiff ℝ 2 ηa ∧ (∀ z, R + ‖a‖ < ‖z‖ → ηa z = 0) ∧
      (∀ z, 1 / Real.sqrt lam ≤ |z.2 k| → ηa z = 0) ∧ (∀ z, |ηa z| ≤ A) ∧
      (∀ z, |dT ηa z| ≤ A) ∧ (∀ i z, |dX ηa i z| ≤ A * Real.sqrt lam) ∧
      (∀ t (x y : Fin d → ℝ), |ηa (t, x) - ηa (t, y)| ≤ A * Real.sqrt lam * dist x y) ∧
      ∀ i t (x y : Fin d → ℝ), |dX ηa i (t, x) - dX ηa i (t, y)| ≤ A * lam * dist x y := by
  intro ηa
  refine ⟨hη.comp (contDiff_id.sub contDiff_const), fun z hz => hηR _ ?_, fun z hz => hηδ _ ?_,
    fun z => hB₀ _, fun z => ?_, fun i z => ?_, fun t x y => ?_, fun i t x y => ?_⟩
  · have := norm_sub_norm_le z a
    linarith
  · simpa [Prod.snd_sub, Pi.sub_apply, ha] using hz
  · simp only [ηa]
    rw [dT_comp_sub]
    exact hBT _
  · simp only [ηa]
    rw [dX_comp_sub]
    exact hB₁ i _
  · simp only [ηa, prod_mk_sub]
    refine (hηL _ _ _).trans_eq ?_
    rw [dist_sub_right]
  · simp only [ηa]
    rw [dX_comp_sub]
    simp only [prod_mk_sub]
    refine (hDL i _ _ _).trans_eq ?_
    rw [dist_sub_right]

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The Robin boundary piece with a `W^{1,2}_p` correction

Boundary piece of the bounded-domain assembly, Robin step with an extra boundary datum. When
the function `v` (after flattening and straightening) satisfies the Robin condition
`D_0 v + m v − g − G_x ∈ W̊` with `g ∈ G` but an extra datum `G_x` that is not in `G`, the
gauge `f = η e^{x_0 E_ψ m}` turns it into `D_0 (f v) − ĝ − f G_x ∈ W̊`
(`robin_gauge_neumann_corr_of_bound`, Lemma R with datum `g + G_x`). A correction
`X ∈ W^{1,2}_p` with `D_0 X − f G_x ∈ W̊` (in the application, the multiplier of Lemma C)
removes the extra datum: `V = f v − X` satisfies the Neumann condition `D_0 V − ĝ ∈ W̊`, and the
model estimate applies to `V`. Since `‖L_0 X‖_p ≤ (1 + K_A) ‖X‖_{W,λ}`
(`eLpNorm_frozenOp_le_wNormLam`), the correction enters the final bound only through
`‖X‖_{W,λ}` (`model_corr_le`, `gauge_piece_corr_le`, `robin_piece_corr_le_of_bound`):
`‖u‖_{W,λ} ≤ 2C (C_f N C_f (C_op Lu + E′ + (n+3) B ‖g‖_{G,λ}) + C_f (N (1 + κ⁻¹) + 1) ‖X‖_{W,λ})`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

section Generic

variable {d : ℕ}

/-- **The frozen operator is bounded by the `W`-norm**: for a constant matrix with
`|A_ij| ≤ K_A` and `λ ≥ 0`, `‖X_t + Σ_ij A_ij D_ij X − λ X‖_p ≤ (1 + K_A) ‖X‖_{W,λ}`. -/
theorem eLpNorm_frozenOp_le_wNormLam {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))}
    {lam KA : ℝ} (hlam : 0 ≤ lam) (hKA : 0 ≤ KA) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, |A i j| ≤ KA) {X Xt : ℝ × (Fin d → ℝ) → ℂ} {Xx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {Xxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} :
    eLpNorm (fun z => Xt z + ∑ i, ∑ j, (A i j : ℂ) * Xxx i j z - (lam : ℂ) * X z) p
        (volume.restrict Ω) ≤
      ENNReal.ofReal (1 + KA) * wNormLam p Ω lam X Xt Xx Xxx := by
  set μ := volume.restrict Ω
  have e : (fun z => Xt z + ∑ i, ∑ j, (A i j : ℂ) * Xxx i j z - (lam : ℂ) * X z) =
      (fun z => Xt z + ∑ i, ∑ j, (fun z => Xxx i j z * ((A i j : ℝ) : ℂ)) z) +
        (fun z => X z * ((-lam : ℝ) : ℂ)) := by
    funext z
    simp only [Pi.add_apply]
    push_cast
    simp only [mul_comm (Xxx _ _ z)]
    ring
  have hS : eLpNorm (fun z => ∑ i, ∑ j, (fun z => Xxx i j z * ((A i j : ℝ) : ℂ)) z) p μ ≤
      ENNReal.ofReal KA * ∑ i, ∑ j, eLpNorm (Xxx i j) p μ := by
    have e2 : (fun z => ∑ i, ∑ j, (fun z => Xxx i j z * ((A i j : ℝ) : ℂ)) z) =
        ∑ i, ∑ j, fun z => Xxx i j z * ((A i j : ℝ) : ℂ) := by
      funext z
      simp only [Finset.sum_apply]
    rw [e2, Finset.mul_sum]
    refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun j _ => ?_)
    exact eLpNorm_mul_ofReal_le hKA measurable_const fun _ => hA i j
  have hX : eLpNorm (fun z => X z * ((-lam : ℝ) : ℂ)) p μ ≤ ENNReal.ofReal lam * eLpNorm X p μ :=
    eLpNorm_mul_ofReal_le hlam measurable_const fun _ => by rw [abs_neg, abs_of_nonneg hlam]
  rw [e]
  refine (eLpNorm_add_le hp).trans ?_
  refine (add_le_add ((eLpNorm_add_le hp).trans (add_le_add le_rfl hS)) hX).trans ?_
  rw [ENNReal.ofReal_add zero_le_one hKA, ENNReal.ofReal_one, add_mul, one_mul]
  unfold wNormLam
  set a := eLpNorm Xt p μ
  set b := ∑ i, ∑ j, eLpNorm (Xxx i j) p μ
  set c := ENNReal.ofReal (Real.sqrt lam) * ∑ i, eLpNorm (Xx i) p μ
  set e' := ENNReal.ofReal lam * eLpNorm X p μ
  have hae : a + e' ≤ a + b + c + e' := by
    gcongr
    exact le_self_add.trans le_self_add
  have hb : b ≤ a + b + c + e' := le_add_self.trans (le_self_add.trans le_self_add)
  calc a + ENNReal.ofReal KA * b + e' = (a + e') + ENNReal.ofReal KA * b := by ring
    _ ≤ (a + b + c + e') + ENNReal.ofReal KA * (a + b + c + e') := by gcongr

/-- **The model estimate with a `W^{1,2}_p` correction.** If the model estimate holds for every
`W^{1,2}_p` function with Neumann data in `G`, and `D_k (V − X) − g ∈ W̊` with `X ∈ W^{1,2}_p`, then
`‖V‖_{W,λ} ≤ N (‖L_0 V‖_p + ‖g‖_{G,λ}) + (N (1 + K_A) + 1) ‖X‖_{W,λ}`. -/
theorem model_corr_le {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} {lam : ℝ} {k : Fin d}
    {A : Matrix (Fin d) (Fin d) ℝ} {N : ℝ≥0}
    (hN : ∀ v vt vx vxx, IsW12pSobolev p Q v vt vx vxx → ∀ g gt gx,
      IsLiftClassG p Q g gt gx → IsW01pZero p Q (fun z => vx k z - g z) →
      wNormLam p Q lam v vt vx vxx ≤ (N : ℝ≥0∞) * (eLpNorm (fun z => vt z +
        ∑ i, ∑ j, (A i j : ℂ) * vxx i j z - (lam : ℂ) * v z) p (volume.restrict Q) +
        gNormH p Q lam g gt gx))
    (hp : 1 ≤ p) {V Vt X Xt : ℝ × (Fin d → ℝ) → ℂ} {Vx Xx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {Vxx Xxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hV : IsW12pSobolev p Q V Vt Vx Vxx) (hX : IsW12pSobolev p Q X Xt Xx Xxx)
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p Q g gt gx) (hB : IsW01pZero p Q (fun z => Vx k z - Xx k z - g z))
    {KA : ℝ} (hA : ∀ i j, |A i j| ≤ KA) (hKA : 0 ≤ KA) (hlam : 0 ≤ lam) :
    wNormLam p Q lam V Vt Vx Vxx ≤
      (N : ℝ≥0∞) * (eLpNorm (fun z => Vt z + ∑ i, ∑ j, (A i j : ℂ) * Vxx i j z -
        (lam : ℂ) * V z) p (volume.restrict Q) + gNormH p Q lam g gt gx) +
      ((N : ℝ≥0∞) * ENNReal.ofReal (1 + KA) + 1) * wNormLam p Q lam X Xt Xx Xxx := by
  set μ := volume.restrict Q
  have h1 := hN _ _ _ _ (hV.sub hX) g gt gx hg hB
  have h2 := wNormLam_add_le hp (Ω := Q) (lam := lam) (u := V - X) (ut := Vt - Xt)
    (ux := Vx - Xx) (uxx := Vxx - Xxx) (u' := X) (ut' := Xt) (ux' := Xx) (uxx' := Xxx)
  simp only [Pi.sub_apply, sub_add_cancel] at h2
  have h3 : eLpNorm (fun z => (Vt - Xt) z + ∑ i, ∑ j, (A i j : ℂ) * (Vxx - Xxx) i j z -
      (lam : ℂ) * (V - X) z) p μ ≤
      eLpNorm (fun z => Vt z + ∑ i, ∑ j, (A i j : ℂ) * Vxx i j z - (lam : ℂ) * V z) p μ +
        eLpNorm (fun z => Xt z + ∑ i, ∑ j, (A i j : ℂ) * Xxx i j z - (lam : ℂ) * X z) p μ := by
    have e : (fun z => (Vt - Xt) z + ∑ i, ∑ j, (A i j : ℂ) * (Vxx - Xxx) i j z -
        (lam : ℂ) * (V - X) z) =
        (fun z => Vt z + ∑ i, ∑ j, (A i j : ℂ) * Vxx i j z - (lam : ℂ) * V z) +
          -(fun z => Xt z + ∑ i, ∑ j, (A i j : ℂ) * Xxx i j z - (lam : ℂ) * X z) := by
      funext z
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine (eLpNorm_add_le hp).trans ?_
    rw [eLpNorm_neg]
  have h4 := eLpNorm_frozenOp_le_wNormLam hp (Ω := Q) hlam hKA A hA (X := X) (Xt := Xt)
    (Xx := Xx) (Xxx := Xxx)
  set LV := eLpNorm (fun z => Vt z + ∑ i, ∑ j, (A i j : ℂ) * Vxx i j z - (lam : ℂ) * V z) p μ
  set WX := wNormLam p Q lam X Xt Xx Xxx
  set G := gNormH p Q lam g gt gx
  calc wNormLam p Q lam V Vt Vx Vxx
      ≤ wNormLam p Q lam (V - X) (Vt - Xt) (Vx - Xx) (Vxx - Xxx) + WX := h2
    _ ≤ (N : ℝ≥0∞) * (LV + ENNReal.ofReal (1 + KA) * WX + G) + WX := by
        gcongr
        exact h1.trans (by gcongr; exact h3.trans (by gcongr))
    _ = (N : ℝ≥0∞) * (LV + G) + ((N : ℝ≥0∞) * ENNReal.ofReal (1 + KA) + 1) * WX := by ring

/-- **The gauged boundary piece with a correction, abstract form**: `gauge_piece_le` with the
model bound `WV ≤ N (LV + Gh) + EX`. -/
theorem gauge_piece_corr_le {W Wv WV Lv LV Gh Lu Gg E' EX : ℝ≥0∞} {C Cf N Cop ε δ : ℝ≥0∞}
    (hback : W ≤ C * Wv) (hinv : Wv ≤ Cf * WV) (hmodel : WV ≤ N * (LV + Gh) + EX)
    (hLV : LV ≤ Cf * Lv + δ * Wv) (hGh : Gh ≤ Cf * Gg + δ * Wv)
    (hLv : Lv ≤ Cop * Lu + E' + ε * Wv) (hfin : Wv ≠ ∞)
    (hsmall : Cf * N * (Cf * ε + 2 * δ) ≤ 2⁻¹) :
    W ≤ 2 * C * (Cf * N * Cf * (Cop * Lu + E' + Gg) + Cf * EX) := by
  have h : Wv ≤ (Cf * N * Cf * (Cop * Lu + E' + Gg) + Cf * EX) +
      Cf * N * (Cf * ε + 2 * δ) * Wv := by
    calc Wv ≤ Cf * WV := hinv
      _ ≤ Cf * (N * (LV + Gh) + EX) := by gcongr
      _ ≤ Cf * (N * (Cf * (Cop * Lu + E' + ε * Wv) + δ * Wv + (Cf * Gg + δ * Wv)) + EX) := by
          gcongr
          exact hLV.trans (by gcongr)
      _ = (Cf * N * Cf * (Cop * Lu + E' + Gg) + Cf * EX) +
          Cf * N * (Cf * ε + 2 * δ) * Wv := by ring
  have h' := absorb_le hfin hsmall h
  calc W ≤ C * Wv := hback
    _ ≤ C * (2 * (Cf * N * Cf * (Cop * Lu + E' + Gg) + Cf * EX)) := by gcongr
    _ = 2 * C * (Cf * N * Cf * (Cop * Lu + E' + Gg) + Cf * EX) := by ring

end Generic

variable {n : ℕ}

/-- **The Robin gauge with an extra datum.** As `robin_gauge_neumann_of_bound`, for the boundary
condition `D_0 v + m v − g − G_x ∈ W̊` with `g ∈ G` and `G_x` arbitrary: the gauged function
`f v` satisfies `D_0 (f v) − (f g + h v) − f G_x ∈ W̊`. -/
theorem robin_gauge_neumann_corr_of_bound {θ K L H : ℝ} {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (hηk : ∀ z, 1 ≤ |z.2 0| → η z = 0) {B : ℝ}
    (hBd : IsRobinGaugeBound ψ m η B) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (T : WithBot ℝ)
    {lam : ℝ} (hlam : 1 ≤ lam)
    {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hv : IsW12pSobolev p (neumannCyl 0 (T : WithBot ℝ)) v vt vx vxx)
    {g gt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {gx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hg : IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) g gt gx)
    {Gx : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hB : IsW01pZero p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) (fun z =>
        vx 0 z + (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * v z - g z - Gx z)) :
    let f := robinMul ψ m η
    let h := robinMul ψ m (dX η 0)
    IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ))
        (fun z => (f z : ℂ) * g z + (h z : ℂ) * v z)
        (fun z => ((dT f z : ℂ) * g z + (f z : ℂ) * gt z) +
          ((dT h z : ℂ) * v z + (h z : ℂ) * vt z))
        (fun i z => ((dX f i z : ℂ) * g z + (f z : ℂ) * gx i z) +
          ((dX h i z : ℂ) * v z + (h z : ℂ) * vx i z)) ∧
      IsW01pZero p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) (fun z =>
        (vx 0 z * f z + v z * dX f 0 z) - ((f z : ℂ) * g z + (h z : ℂ) * v z) -
          (f z : ℂ) * Gx z) ∧
      gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam
        (fun z => (f z : ℂ) * g z + (h z : ℂ) * v z)
        (fun z => ((dT f z : ℂ) * g z + (f z : ℂ) * gt z) +
          ((dT h z : ℂ) * v z + (h z : ℂ) * vt z))
        (fun i z => ((dX f i z : ℂ) * g z + (f z : ℂ) * gx i z) +
          ((dX h i z : ℂ) * v z + (h z : ℂ) * vx i z)) ≤
        ENNReal.ofReal ((n + 3) * B) * gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam g gt gx +
          ENNReal.ofReal ((n + 3) * B) * ENNReal.ofReal (Real.sqrt lam)⁻¹ *
            wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam v vt vx vxx := by
  intro f h
  set m' : ℝ × (Fin n → ℝ) → ℝ := fun q => m (q.1, WithLp.toLp 2 q.2) with hm'_def
  have hm' := isBoundaryCoeff_comp_toLp hm hL
  have hL' : 0 ≤ L * Flatten.eucC n := mul_nonneg hL (Flatten.eucC n).coe_nonneg
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hFc : ContDiff ℝ 1 fun z => extProd ψ m' (splitMap 0 z) :=
    (contDiff_extProd hm' hθ hH hL' hψ1' hψc hψ1).comp (splitMap 0).contDiff
  have hE : ContDiff ℝ 1 fun z => Real.exp (extProd ψ m' (splitMap 0 z)) :=
    Real.contDiff_exp.comp hFc
  have hf : ContDiff ℝ 1 f := hη1.mul hE
  have hDηc : ContDiff ℝ 1 (dX η 0) :=
    (hη.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hh : ContDiff ℝ 1 h := hDηc.mul hE
  have hR := lemmaR_boundary_neumannCyl_all hm' hθ hH hL' hψ hψc hψ1 hη hηR 0 T hηk hp1 hp hv
    (g := fun z => g z + Gx z) (by
      refine hB.congr_ae (Eventually.of_forall fun z => ?_)
      simp only [toLp_succAbove_zero]
      ring)
  have hGD := gaugeData_isLiftClassG_le_neumannCyl hp1 hp (k := 0) (T : WithBot ℝ) hlam hg hv
    hf hh (B := B) hBd.abs_le hBd.absT_le hBd.absX_le hBd.h_abs_le hBd.h_absT_le
    hBd.h_absX_le
  refine ⟨hGD.1, ?_, ?_⟩
  · refine hR.congr_ae (Eventually.of_forall fun z => ?_)
    simp only [f, h, robinMul, extExpMul]
    push_cast
    ring
  · refine hGD.2.trans_eq ?_
    have e : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by push_cast; ring
    rw [e]

/-- **The Robin boundary piece with a `W^{1,2}_p` correction** (every `T ∈ ℝ ∪ {−∞}`): as
`robin_piece_le_of_bound` (stated there for `T ∈ ℝ`), for the boundary condition
`D_0 v + m v − g − G_x ∈ W̊` with an extra datum `G_x`, given `X ∈ W^{1,2}_p` with
`D_0 X − f G_x ∈ W̊` (`f = robinMul ψ_g m η`). The constants `r, τ, C, N` are those of
`robin_piece_le_of_bound`; the correction adds `2C C_f (N (1 + κ⁻¹) + 1) ‖X‖_{W,λ}`. -/
theorem robin_piece_corr_le_of_bound {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j))
    (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∫ q, ψ q = 1) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞}
    (hp : 1 < p) (hp' : p < ∞) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧ ∃ C N : ℝ≥0,
      ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)) {Km Lm Hm : ℝ}
        {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ Km Lm Hm m → 0 ≤ Hm →
        0 ≤ Lm → ∀ {ψg : ℝ × (Fin n → ℝ) → ℝ}, ContDiff ℝ 2 ψg → HasCompactSupport ψg →
        ∫ q, ψg q = 1 → ∀ {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 2 η → ∀ {R : ℝ},
        (∀ z, R < ‖z‖ → η z = 0) → (∀ z, 1 ≤ |z.2 0| → η z = 0) →
      ∀ {B : ℝ}, IsRobinGaugeBound ψg m η B → ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam →
      ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 (T : WithBot ℝ)) u ut ux uxx →
      ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        v = (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z)) →
        vt = chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) →
        vx = chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
        vxx = chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
      ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), IsCh4Coeff κ (fun _ => A) →
      ∀ (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (cc : ℝ × (Fin (n + 1) → ℝ) → ℝ)
        {ε Kb : ℝ}, 0 ≤ ε → 0 ≤ Kb →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 (T : WithBot ℝ))), ∀ i j, |A i j - a z i j| ≤ ε) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 (T : WithBot ℝ))), ∀ i, |b i z| ≤ Kb) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 (T : WithBot ℝ))), |cc z| ≤ Kb) →
        AEStronglyMeasurable (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z)
          (volume.restrict (neumannCyl 0 (T : WithBot ℝ))) →
      ∀ {g gt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {gx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) g gt gx →
      ∀ {Gx : ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW01pZero p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) (fun z =>
          vx 0 z + (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * v z - g z - Gx z) →
      ∀ {X Xt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {Xx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {Xxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 (T : WithBot ℝ)) X Xt Xx Xxx →
        IsW01pZero p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) (fun z =>
          Xx 0 z - (robinMul ψg m η z : ℂ) * Gx z) →
      ∀ {Lu Cop E' Cf : ℝ≥0∞}, 1 ≤ Cf → ENNReal.ofReal B ≤ Cf →
        wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam v vt vx vxx ≤
          Cf * wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam
            (fun z => v z * robinMul ψg m η z)
            (fun z => vt z * robinMul ψg m η z + v z * dT (robinMul ψg m η) z)
            (fun i z => vx i z * robinMul ψg m η z + v z * dX (robinMul ψg m η) i z)
            (fun i j z => vxx i j z * robinMul ψg m η z + vx i z * dX (robinMul ψg m η) j z +
              (vx j z * dX (robinMul ψg m η) i z +
                v z * sliceDeriv (dX (robinMul ψg m η) i) j z)) →
        eLpNorm (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z) p
          (volume.restrict (neumannCyl 0 (T : WithBot ℝ))) ≤ Cop * Lu + E' →
        Cf * N * (Cf * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2 * ε +
          ((n + 1 : ℕ) : ℝ) * Kb * (Real.sqrt lam)⁻¹ + Kb * lam⁻¹) +
          2 * ENNReal.ofReal (robinDeltaConst n κ * B * (Real.sqrt lam)⁻¹)) ≤ 2⁻¹ →
        wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam u ut ux uxx ≤
          2 * C * (Cf * N * Cf * (Cop * Lu + E' +
            ENNReal.ofReal ((n + 3) * B) *
              gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam g gt gx) +
            Cf * ((N * ENNReal.ofReal (1 + κ⁻¹) + 1) *
              wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam X Xt Xx Xxx)) := by
  obtain ⟨r, τ, hr0, hr3, hτ0, C, hC⟩ :=
    exists_straightenGlob_wNormLam_equiv_sob hV hV' hθ.le hH hL hψ hψc hψ0 hψ1 hc0 hc hp.le
      hp'.ne
  obtain ⟨N, hN⟩ := model_wNormLam_le (n := n) hκ hp hp'
  refine ⟨r, τ, hr0, hr3, hτ0, C, N, fun t₀ y₀ Km Lm Hm m hm hHm hLm ψg hψg hψgc hψg1 η hη R
    hηR hηk B hBd T lam hlam u ut ux uxx hu v vt vx vxx ev evt evx evxx A hA a b cc ε Kb
    hε hKb hosc hb hcc hLmeas g gt gx hg Gx hBdry X Xt Xx Xxx hX hXB Lu Cop E' Cf hCf1 hCfB hinv
    hop hsmall => ?_⟩
  have hm' := isBoundaryCoeff_comp_toLp hm hLm
  have hLm' : 0 ≤ Lm * Flatten.eucC n := mul_nonneg hLm (Flatten.eucC n).coe_nonneg
  have hB0 : 0 ≤ B := hBd.nonneg
  have hκ0 := hκ.1
  have hκi : 0 ≤ κ⁻¹ := (inv_pos.2 hκ0).le
  have hs : 0 ≤ (Real.sqrt lam)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  obtain ⟨hv, hback⟩ := hC t₀ y₀ T lam hlam hu
  rw [← ev, ← evt, ← evx, ← evxx] at hv hback
  have hVs := isW12pSobolev_mul_extExpMul hm' hθ hHm hLm' hψg hψgc hψg1 hη hηR 0 hηk hp.le
    hp'.ne hv
  obtain ⟨hgG, hVB, hGh⟩ :=
    robin_gauge_neumann_corr_of_bound hm hθ hHm hLm hψg hψgc hψg1 hη hηR hηk hBd hp.le hp'.ne T
      hlam hv hg hBdry
  have hAK0 : ∀ i j, |A i j| ≤ κ⁻¹ := by
    obtain ⟨-, hsymm, hell⟩ := hA
    exact abs_entry_le_of_ell hκ.1 (hsymm 0) (hell 0)
  have hmodel := model_corr_le (hN A hA lam hlam T) hp.le hVs hX hgG
    (by
      refine (hVB.sub hXB).congr_ae (Eventually.of_forall fun z => ?_)
      simp only [Pi.sub_apply]
      ring)
    hAK0 (inv_nonneg.2 hκ.1.le) (zero_le_one.trans hlam)
  have hfreeze := eLpNorm_frozenOp_le_wNormH hp.le A a b cc hε hKb hosc hb hcc hlam0 hv hLmeas
  have hWH := wNormH_le_wNormLam (lam := lam) hp.le v vt
    (fun i => (hv.2.2.1 i).aestronglyMeasurable) (fun i j => (hv.2.2.2.1 i j).aestronglyMeasurable)
  obtain ⟨-, hsymm, hell⟩ := hA
  have hAK : ∀ i j, |A i j| ≤ κ⁻¹ := abs_entry_le_of_ell hκ0 (hsymm 0) (hell 0)
  set a₁ : ℝ := ((n + 1 : ℕ) : ℝ) with ha₁
  have hLV : eLpNorm (fun z => (vt z * robinMul ψg m η z + v z * dT (robinMul ψg m η) z) +
      ∑ i, ∑ j, (A i j : ℂ) * (vxx i j z * robinMul ψg m η z +
        vx i z * dX (robinMul ψg m η) j z +
        (vx j z * dX (robinMul ψg m η) i z +
          v z * sliceDeriv (dX (robinMul ψg m η) i) j z)) -
      (lam : ℂ) * (v z * robinMul ψg m η z)) p (volume.restrict (neumannCyl 0 (T : WithBot ℝ)))
      ≤ ENNReal.ofReal B * eLpNorm (fun z => vt z + ∑ i, ∑ j, (A i j : ℂ) * vxx i j z -
          (lam : ℂ) * v z) p (volume.restrict (neumannCyl 0 (T : WithBot ℝ))) +
        ENNReal.ofReal ((B + a₁ * a₁ * κ⁻¹ * B + 2 * a₁ * κ⁻¹ * B) * (Real.sqrt lam)⁻¹) *
          wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam v vt vx vxx := by
    have h := eLpNorm_frozenOp_mul_le hp.le (Ω := neumannCyl 0 (T : WithBot ℝ)) hlam hκi hB0
      hB0 A hAK (v := v) (vt := vt) (vx := vx) (vxx := vxx) hBd.meas hBd.measT hBd.measX
      hBd.measXX hBd.abs_le hBd.absT_le hBd.absX_le hBd.absXX_le
    rw [ha₁]
    push_cast at h ⊢
    simp only [add_assoc] at h ⊢
    exact h
  have hn3 : (0 : ℝ) ≤ n + 3 := by positivity
  have hk : 0 ≤ 1 + a₁ * a₁ * κ⁻¹ + 2 * a₁ * κ⁻¹ := by positivity
  have hc1 : B + a₁ * a₁ * κ⁻¹ * B + 2 * a₁ * κ⁻¹ * B ≤ robinDeltaConst n κ * B := by
    unfold robinDeltaConst
    rw [← ha₁]
    nlinarith
  have hc2 : (n + 3) * B ≤ robinDeltaConst n κ * B := by
    unfold robinDeltaConst
    rw [← ha₁]
    nlinarith
  set δ := ENNReal.ofReal (robinDeltaConst n κ * B * (Real.sqrt lam)⁻¹) with hδ
  have hδ1 : ENNReal.ofReal ((B + a₁ * a₁ * κ⁻¹ * B + 2 * a₁ * κ⁻¹ * B) *
      (Real.sqrt lam)⁻¹) ≤ δ :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc1 hs)
  have hδ2 : ENNReal.ofReal ((n + 3) * B) * ENNReal.ofReal (Real.sqrt lam)⁻¹ ≤ δ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc2 hs)
  have mr : ∀ {x y : ℝ≥0∞} (w : ℝ≥0∞), x ≤ y → x * w ≤ y * w := fun w h => by gcongr
  have hLV' := hLV.trans (add_le_add (mr _ hCfB) (mr _ hδ1))
  set G := gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam g gt gx with hG
  have hGg : ENNReal.ofReal ((n + 3) * B) * G ≤ Cf * (ENNReal.ofReal ((n + 3) * B) * G) := by
    calc _ = 1 * _ := (one_mul _).symm
      _ ≤ _ := mr _ hCf1
  have hGh' := hGh.trans (add_le_add hGg (mr _ hδ2))
  refine gauge_piece_corr_le hback hinv hmodel hLV' hGh' ?_ (wNormLam_lt_top hv).ne hsmall
  refine hfreeze.trans ?_
  gcongr


end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## A fixed chart-scale Robin gauge, translated to the base point

Boundary piece of the bounded-domain assembly, Robin step. The flat piece estimate
(`flat_piece_corr_le`) uses a Robin gauge `f = η e^{x_0 E_ψ m}` and the inverse-gauge bound
`‖v‖_{W,λ} ≤ C_f ‖v f‖_{W,λ}` (its hypothesis `hinv`). Here `η` is one fixed cut-off
`gaugeCut₀ = χ(x_0) ζ(t, x)` (`χ`, `ζ` bumps with radii `1/4`, `1/2`) translated to the base
point `a` (`a_0 = 0`): `η_a = 1` on the open sup-norm ball `B_{1/4}(a)`, and the inverse gauge
uses `η′ = η_a` itself (`η_a η_a = 1` there). The bound `B` of the gauge and of the inverse gauge
depends only on `θ, K_m, L_m, H_m, ψ` (`exists_isRobinGaugeBound_unif`), not on the base point
or the coefficient `m ∈ M_θ(K_m, L_m, H_m)` (`exists_chartGauge`). With
`C_f = max(1, ((n + 2)² + 1) B)` the inverse-gauge hypothesis holds for every `v` vanishing with
its derivatives off `B_{1/4}(a)` (`chartGauge_hinv`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The one-dimensional bump of the gauge: `1` on `[-1/4, 1/4]`, `0` off `(-1/2, 1/2)`. -/
noncomputable def gaugeBump1 : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The space-time bump of the gauge (sup norm): `1` on `B̄_{1/4}(0)`, `0` off `B_{1/2}(0)`. -/
noncomputable def gaugeBumpST (n : ℕ) : ContDiffBump (0 : ℝ × (Fin (n + 1) → ℝ)) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The fixed gauge cut-off `χ(x_0) ζ(t, x)` at the origin. -/
noncomputable def gaugeCut₀ (n : ℕ) : ℝ × (Fin (n + 1) → ℝ) → ℝ :=
  cutLam (gaugeBump1 : ℝ → ℝ) (gaugeBumpST n : ℝ × (Fin (n + 1) → ℝ) → ℝ) 0 1

/-- The gauge cut-off translated to the base point `a`. -/
noncomputable def chartGauge (n : ℕ) (a : ℝ × (Fin (n + 1) → ℝ)) :
    ℝ × (Fin (n + 1) → ℝ) → ℝ :=
  fun z => gaugeCut₀ n (z - a)

theorem gaugeCut₀_eq_one {z : ℝ × (Fin (n + 1) → ℝ)} (hz : ‖z‖ ≤ 1 / 4) :
    gaugeCut₀ n z = 1 := by
  have h1 : (gaugeBump1 : ℝ → ℝ) (Real.sqrt 1 * z.2 0) = 1 := by
    refine gaugeBump1.one_of_mem_closedBall ?_
    rw [Real.sqrt_one, one_mul, mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact ((norm_le_pi_norm z.2 0).trans (norm_snd_le z)).trans hz
  have h2 : (gaugeBumpST n : ℝ × (Fin (n + 1) → ℝ) → ℝ) z = 1 := by
    refine (gaugeBumpST n).one_of_mem_closedBall ?_
    rw [mem_closedBall, dist_zero_right]
    exact hz
  simp only [gaugeCut₀, cutLam, h1, h2, mul_one]

/-- `η_a = 1` on the open sup-norm ball `B_{1/4}(a)`. -/
theorem chartGauge_eq_one (a : ℝ × (Fin (n + 1) → ℝ)) {z : ℝ × (Fin (n + 1) → ℝ)}
    (hz : z ∈ ball a (1 / 4)) : chartGauge n a z = 1 := by
  rw [mem_ball, dist_eq_norm] at hz
  exact gaugeCut₀_eq_one hz.le

/-- A `C¹` function with compact support has a bounded derivative. -/
theorem exists_norm_fderiv_le_of_hasCompactSupport {d : ℕ} {F : ℝ × (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ F z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hF.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- The second-order bounds of the fixed gauge cut-off: `∂_t D_0` and `D_i D_0`. -/
theorem exists_gaugeCut₀_second :
    ∃ B₂ : ℝ, 0 ≤ B₂ ∧ (∀ z, |dT (dX (gaugeCut₀ n) 0) z| ≤ B₂) ∧
      ∀ i z, |dX (dX (gaugeCut₀ n) 0) i z| ≤ B₂ := by
  have hs : ContDiff ℝ 2 (gaugeCut₀ n) := by
    rw [gaugeCut₀, cutLam_eq]
    exact (gaugeBump1.contDiff.comp (coordMap 0 _).contDiff).mul (gaugeBumpST n).contDiff
  have hc : HasCompactSupport (gaugeCut₀ n) := by
    refine hasCompactSupport_of_far (R := 1 / 2) fun z hz => ?_
    simp only [gaugeCut₀, cutLam]
    rw [(gaugeBumpST n).zero_of_le_dist (by rw [dist_zero_right]; exact hz.le), mul_zero]
  have hg : ContDiff ℝ 1 (dX (gaugeCut₀ n) 0) :=
    (hs.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgs : HasCompactSupport (dX (gaugeCut₀ n) 0) := by
    refine hc.fderiv (𝕜 := ℝ) |>.mono' fun x hx => ?_
    by_contra h
    exact hx (by simp [dX, image_eq_zero_of_notMem_tsupport h])
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_le_of_hasCompactSupport hg hgs
  refine ⟨C, hC0, fun z => ?_, fun i z => ?_⟩
  · rw [dT, ← Real.norm_eq_abs]
    refine ((fderiv ℝ _ z).le_opNorm _).trans ?_
    have : ‖(dirT : ℝ × (Fin (n + 1) → ℝ))‖ ≤ 1 := by simp [dirT, Prod.norm_def]
    nlinarith [hC z, norm_nonneg (fderiv ℝ (dX (gaugeCut₀ n) 0) z)]
  · rw [dX, ← Real.norm_eq_abs]
    refine ((fderiv ℝ _ z).le_opNorm _).trans ?_
    have : ‖(dirX i : ℝ × (Fin (n + 1) → ℝ))‖ ≤ 1 := by
      simp only [dirX, Prod.norm_def, norm_zero]
      refine max_le zero_le_one ?_
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    nlinarith [hC z, norm_nonneg (fderiv ℝ (dX (gaugeCut₀ n) 0) z)]

/-- **The fixed chart-scale gauge.** One bound `B` (depending on `θ, K_m, L_m, H_m, ψ` only)
works for every base point `a` with `a_0 = 0` and every `m ∈ M_θ(K_m, L_m, H_m)`: `η_a` is `C²`,
vanishes for `‖z‖ > 1/2 + ‖a‖` and for `|x_0| ≥ 1`, equals `1` on `B_{1/4}(a)`, and `B` bounds
the gauge of `m` and the gauge of `−m` (the inverse gauge, with the same cut-off). -/
theorem exists_chartGauge {θ Km Lm Hm : ℝ} (hθ : 1 / 2 < θ) (hKm : 0 ≤ Km) (hHm : 0 ≤ Hm)
    (hLm : 0 ≤ Lm) {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ × (Fin (n + 1) → ℝ), a.2 0 = 0 →
      ContDiff ℝ 2 (chartGauge n a) ∧ (∀ z, 1 / 2 + ‖a‖ < ‖z‖ → chartGauge n a z = 0) ∧
      (∀ z, 1 ≤ |z.2 0| → chartGauge n a z = 0) ∧ (∀ z ∈ ball a (1 / 4), chartGauge n a z = 1) ∧
      ∀ {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ Km Lm Hm m →
        IsRobinGaugeBound ψ m (chartGauge n a) B ∧
        IsRobinGaugeBound ψ (fun q => -m q) (chartGauge n a) B := by
  obtain ⟨A, hA0, hAb⟩ := exists_cutLam_bounds (gaugeBump1.contDiff (n := 2))
    (fun s hs => gaugeBump1.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]; exact le_trans (by norm_num [gaugeBump1]) hs))
    ((gaugeBumpST n).contDiff (n := 2)) (R := 1 / 2)
    (fun z hz => (gaugeBumpST n).zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)) 0
  obtain ⟨hs, hR, h0, hB, hT, hX, hL, hDL⟩ := hAb 1 le_rfl
  obtain ⟨B₂, hB₂0, hB₂T, hB₂X⟩ := exists_gaugeCut₀_second (n := n)
  obtain ⟨C₀, hC₀, hG⟩ := exists_isRobinGaugeBound_unif hθ hKm hHm hLm hψ hψc hψ1
  refine ⟨C₀ * (A + A + A + A + A + B₂), by positivity, fun a ha => ?_⟩
  simp only [Real.sqrt_one, mul_one, div_one] at h0 hX hL hDL
  obtain ⟨hsa, hRa, h0a, hBa, hTa, hXa, hLa, hDLa⟩ :=
    translate_cut_bounds (lam := 1) hs hR (by simpa using h0) hB hT (by simpa using hX)
      (by simpa using hL) (by simpa using hDL) a ha
  simp only [Real.sqrt_one, mul_one, div_one] at h0a hXa hLa hDLa
  have e : chartGauge n a = fun z => gaugeCut₀ n (z - a) := rfl
  have hD0 : dX (chartGauge n a) 0 = fun z => dX (gaugeCut₀ n) 0 (z - a) := by
    rw [e, dX_comp_sub]
  have hT2 : ∀ z, |dT (dX (chartGauge n a) 0) z| ≤ B₂ := fun z => by
    rw [hD0, dT_comp_sub]; exact hB₂T _
  have hX2 : ∀ i z, |dX (dX (chartGauge n a) 0) i z| ≤ B₂ := fun i z => by
    rw [hD0, dX_comp_sub]; exact hB₂X i _
  refine ⟨hsa, hRa, h0a, fun z hz => chartGauge_eq_one a hz, fun {m} hm => ⟨?_, ?_⟩⟩
  · exact hG hm hsa h0a hA0 hA0 hBa hTa hXa hLa hDLa hT2 hX2
  · exact hG (isBoundaryCoeff_neg hm) hsa h0a hA0 hA0 hBa hTa hXa hLa hDLa hT2 hX2

/-- **The inverse-gauge hypothesis `hinv` of `flat_piece_corr_le`** for the chart gauge: with
`C_f = max(1, ((n + 2)² + 1) B)` (`C_f ≥ 1`, `C_f ≥ B`), every `v` vanishing with its
derivatives off `B_{1/4}(a)` satisfies `‖v‖_{W,λ} ≤ C_f ‖v f‖_{W,λ}`, `f` the gauge of `m`. -/
theorem chartGauge_hinv {θ K L H : ℝ} {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) (a : ℝ × (Fin (n + 1) → ℝ)) (hs : ContDiff ℝ 2 (chartGauge n a))
    (hR : ∀ z, 1 / 2 + ‖a‖ < ‖z‖ → chartGauge n a z = 0)
    (h0 : ∀ z, 1 ≤ |z.2 0| → chartGauge n a z = 0) {B : ℝ}
    (hBn : IsRobinGaugeBound ψ (fun q => -m q) (chartGauge n a) B) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (Ω : Set (ℝ × (Fin (n + 1) → ℝ))) {lam : ℝ} (hlam : 1 ≤ lam)
    {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hv : ∀ z ∉ ball a (1 / 4),
      v z = 0 ∧ vt z = 0 ∧ (∀ i, vx i z = 0) ∧ ∀ i j, vxx i j z = 0) :
    wNormLam p Ω lam v vt vx vxx ≤
      max 1 (ENNReal.ofReal (((n + 1 + 1) ^ 2 + 1) * B)) * wNormLam p Ω lam
        (fun z => v z * robinMul ψ m (chartGauge n a) z)
        (fun z => vt z * robinMul ψ m (chartGauge n a) z +
          v z * dT (robinMul ψ m (chartGauge n a)) z)
        (fun i z => vx i z * robinMul ψ m (chartGauge n a) z +
          v z * dX (robinMul ψ m (chartGauge n a)) i z)
        (fun i j z => vxx i j z * robinMul ψ m (chartGauge n a) z +
          vx i z * dX (robinMul ψ m (chartGauge n a)) j z +
          (vx j z * dX (robinMul ψ m (chartGauge n a)) i z +
            v z * sliceDeriv (dX (robinMul ψ m (chartGauge n a)) i) j z)) := by
  refine (robin_inv_gauge_le_of_bound hm hθ hH hL hψ hψc hψ1 hs hR h0 hs hR h0 hBn hp Ω hlam
    isOpen_ball (fun z hz => by rw [chartGauge_eq_one a hz, mul_one]) hv).trans ?_
  gcongr
  exact le_max_right _ _

/-- The constant `C_f = max(1, ((n + 2)² + 1) B)` dominates `B` (as `flat_piece_corr_le`
requires), for `B ≥ 0`. -/
theorem ofReal_le_chartGauge_Cf {B : ℝ} (hB : 0 ≤ B) :
    ENNReal.ofReal B ≤ max 1 (ENNReal.ofReal ((((n : ℝ) + 1 + 1) ^ 2 + 1) * B)) := by
  refine le_max_of_le_right (ENNReal.ofReal_le_ofReal ?_)
  have : (1 : ℝ) ≤ ((n : ℝ) + 1 + 1) ^ 2 + 1 := by nlinarith
  nlinarith

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The Lemma C correction of the gauged Robin piece

In the boundary piece estimate the localised function `w = φ u` satisfies, after flattening,
normalising and straightening, a Robin condition
`D_0 v + m v − g − c₂ w̃ ∈ W̊^{0,1}_p` whose last term `c₂ w̃` (the commutator `(β·Dφ) χ u`,
transported) has no time derivative. `robin_piece_corr_le_of_bound` accepts such a datum
`G_x = c₂ w̃` provided a correction `X ∈ W^{1,2}_p` with `D_0 X − f G_x ∈ W̊^{0,1}_p` is given,
`f = robinMul ψ_g m η` the gauge factor. This section produces `X` from Lemma C
(`lemmaC_lambda_neumannCyl_unif`) applied to `Y = f w̃`:

* `exists_lemmaC_corr`: one constant `N_C` for a whole class `M_θ(K_M, L_M, H_M)` of boundary
  coefficients `M`; for every such `M`, every Lemma C cut-off `η_C` (bounds `A`), every gauge
  factor with bound `B` and every `w̃ ∈ W^{1,2}_p(Q_T)`, if the boundary values of `η_C M̂` and of
  `c₂` agree on the support of `Y = f w̃`, there is `X ∈ W^{1,2}_p(Q_T)` with
  `D_0 X − f (c₂ w̃) ∈ W̊^{0,1}_p(Q_T)` and
  `‖X‖_{W,λ} ≤ (N_C A / √λ)·(((n + 2)² + 1) B)·‖w̃‖_{W,λ}`.

Every `T : WithBot ℝ` is allowed.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Chapter 2, §2 (the spaces `W^{1,2}_p`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The tangential variables `x ↦ (x_{succAbove 0 j})_j` are `1`-Lipschitz (sup norm). -/
theorem norm_succAbove_sub_le (x y : Fin (n + 1) → ℝ) :
    ‖(fun j : Fin n => x (Fin.succAbove 0 j)) - fun j => y (Fin.succAbove 0 j)‖ ≤ ‖x - y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
    simpa using norm_le_pi_norm (x - y) (Fin.succAbove 0 j)

/-- **The Lemma C correction of the gauged Robin piece.** See the section docstring. -/
theorem exists_lemmaC_corr {θ KM LM HM : ℝ} (hθ : 1 / 2 < θ) (hKM : 0 ≤ KM) (hHM : 0 ≤ HM)
    (hLM : 0 ≤ LM) {ψC : ℝ × (Fin n → ℝ) → ℝ} (hψC : ContDiff ℝ 2 ψC)
    (hψCc : HasCompactSupport ψC) (hψC1 : ∫ q, ψC q = 1) :
    ∃ NC : ℝ, 0 ≤ NC ∧ ∀ {M : ℝ × (Fin n → ℝ) → ℝ}, IsBoundaryCoeff θ KM LM HM M →
      ∀ (T : WithBot ℝ) (lam A : ℝ), 1 ≤ lam → 0 ≤ A →
      ∀ {ηC : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 2 ηC → ∀ {RC : ℝ},
      (∀ z, RC < ‖z‖ → ηC z = 0) → (∀ z, 1 / Real.sqrt lam ≤ |z.2 0| → ηC z = 0) →
      (∀ z, |ηC z| ≤ A) → (∀ z, |dT ηC z| ≤ A) → (∀ i z, |dX ηC i z| ≤ A * Real.sqrt lam) →
      (∀ t (x y : Fin (n + 1) → ℝ), |ηC (t, x) - ηC (t, y)| ≤ A * Real.sqrt lam * dist x y) →
      (∀ i t (x y : Fin (n + 1) → ℝ),
        |dX ηC i (t, x) - dX ηC i (t, y)| ≤ A * lam * dist x y) →
      ∀ {Km Lm Hm : ℝ} {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ Km Lm Hm m →
        0 ≤ Hm → 0 ≤ Lm → ∀ {ψg : ℝ × (Fin n → ℝ) → ℝ}, ContDiff ℝ 2 ψg →
        HasCompactSupport ψg → ∫ q, ψg q = 1 → ∀ {η : ℝ × (Fin (n + 1) → ℝ) → ℝ},
        ContDiff ℝ 2 η → ∀ {R : ℝ}, (∀ z, R < ‖z‖ → η z = 0) → (∀ z, 1 ≤ |z.2 0| → η z = 0) →
      ∀ {B : ℝ}, IsRobinGaugeBound ψg m η B →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ →
      ∀ {w wt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {wx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {wxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 T) w wt wx wxx →
      ∀ {c₂ : ℝ × (Fin (n + 1) → ℝ) → ℝ} {Kc Lc : ℝ}, Continuous c₂ → (∀ z, |c₂ z| ≤ Kc) →
        0 ≤ Lc → (∀ t (x y : Fin (n + 1) → ℝ), |c₂ (t, x) - c₂ (t, y)| ≤ Lc * ‖x - y‖) →
        (∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
          (Flatten.bdryVal 0 (fun z => ηC z * M (z.1, fun j => z.2 (Fin.succAbove 0 j))) z -
            Flatten.bdryVal 0 c₂ z) * (w z * (robinMul ψg m η z : ℂ)) = 0) →
      ∃ (X Xt : ℝ × (Fin (n + 1) → ℝ) → ℂ) (Xx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ)
        (Xxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ),
        IsW12pSobolev p (neumannCyl 0 T) X Xt Xx Xxx ∧
        IsW01pZero p (neumannCyl (0 : Fin (n + 1)) T) (fun z =>
          Xx 0 z - (robinMul ψg m η z : ℂ) * ((c₂ z : ℂ) * w z)) ∧
        wNormLam p (neumannCyl 0 T) lam X Xt Xx Xxx ≤
          ENNReal.ofReal (NC * A / Real.sqrt lam) *
            (ENNReal.ofReal (((((n + 1 : ℕ) : ℝ) + 1) ^ 2 + 1) * B) *
              wNormLam p (neumannCyl 0 T) lam w wt wx wxx) := by
  obtain ⟨NC, hNC0, hNC⟩ := lemmaC_lambda_neumannCyl_unif hθ hKM hHM hLM hψC hψCc hψC1 0
  refine ⟨NC, hNC0, fun {M} hM T lam A hlam hA ηC hηC RC hηCR hηCδ hB₀ hBT hB₁ hηL hDL
    Km Lm Hm m hm hHm hLm ψg hψg hψgc hψg1 η hη R hηR hηk B hBd p hp1 hpt w wt wx wxx hw
    c₂ Kc Lc hc₂ hKc hLc0 hLc hagree => ?_⟩
  have hm' := isBoundaryCoeff_comp_toLp hm hLm
  have hLm' : 0 ≤ Lm * Flatten.eucC n := mul_nonneg hLm (Flatten.eucC n).coe_nonneg
  set f := robinMul ψg m η with hf_def
  -- `Y = f w` and its Sobolev regularity
  have hY := isW12pSobolev_mul_extExpMul hm' hθ hHm hLm' hψg hψgc hψg1 hη hηR 0 hηk hp1 hpt hw
  obtain ⟨hX, hXB, hXn⟩ := hNC hM T lam A hlam hA ηC hηC RC hηCR hηCδ hB₀ hBT hB₁ hηL hDL p hp1
    hpt _ _ _ _ hY
  refine ⟨_, _, _, _, hX, ?_, hXn.trans ?_⟩
  · -- the boundary condition: replace `η_C M̂` by `c₂` on the support of `Y`
    set c₁ : ℝ × (Fin (n + 1) → ℝ) → ℝ :=
      fun z => ηC z * M (z.1, fun j => z.2 (Fin.succAbove 0 j)) with hc₁_def
    have hθ0 : 0 < θ := by linarith
    have hMc : Continuous fun z : ℝ × (Fin (n + 1) → ℝ) =>
        M (z.1, fun j => z.2 (Fin.succAbove 0 j)) :=
      (hM.continuous hθ0).comp (continuous_fst.prodMk
        (continuous_pi fun j => (continuous_apply _).comp continuous_snd))
    have hc₁ : Continuous c₁ := hηC.continuous.mul hMc
    have hs0 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
    set K₀ : ℝ := max (A * KM) Kc
    set L₀ : ℝ := max (A * LM + KM * (A * Real.sqrt lam)) Lc
    have hK₁ : ∀ z, |c₁ z| ≤ K₀ := fun z => by
      rw [hc₁_def, abs_mul]
      exact (mul_le_mul (hB₀ z) (hM.abs_le _) (abs_nonneg _) hA).trans (le_max_left _ _)
    have hK₂ : ∀ z, |c₂ z| ≤ K₀ := fun z => (hKc z).trans (le_max_right _ _)
    have hL0 : 0 ≤ L₀ := hLc0.trans (le_max_right _ _)
    have hL₁ : ∀ t (x y : Fin (n + 1) → ℝ), |c₁ (t, x) - c₁ (t, y)| ≤ L₀ * ‖x - y‖ := by
      intro t x y
      have h1 : |M (t, fun j => x (Fin.succAbove 0 j)) - M (t, fun j => y (Fin.succAbove 0 j))|
          ≤ LM * ‖x - y‖ :=
        (hM.lip t _ _).trans (mul_le_mul_of_nonneg_left (norm_succAbove_sub_le x y) hLM)
      have h2 : |ηC (t, x) - ηC (t, y)| ≤ A * Real.sqrt lam * ‖x - y‖ := by
        simpa [dist_eq_norm] using hηL t x y
      have e : c₁ (t, x) - c₁ (t, y) =
          ηC (t, x) * (M (t, fun j => x (Fin.succAbove 0 j)) -
            M (t, fun j => y (Fin.succAbove 0 j))) +
          (ηC (t, x) - ηC (t, y)) * M (t, fun j => y (Fin.succAbove 0 j)) := by
        simp only [hc₁_def]; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h3 := mul_le_mul (hB₀ (t, x)) h1 (abs_nonneg _) hA
      have h4 := mul_le_mul h2 (hM.abs_le (t, fun j => y (Fin.succAbove 0 j))) (abs_nonneg _)
        (by positivity)
      have h5 : A * LM + KM * (A * Real.sqrt lam) ≤ L₀ := le_max_left _ _
      have hn := norm_nonneg (x - y)
      nlinarith [mul_le_mul_of_nonneg_right h5 hn]
    have hL₂ : ∀ t (x y : Fin (n + 1) → ℝ), |c₂ (t, x) - c₂ (t, y)| ≤ L₀ * ‖x - y‖ :=
      fun t x y => (hLc t x y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have H := isW01pZero_corr_congr_all hp1 hpt 0 T hY hc₁ hc₂ hK₁ hK₂ hL0 hL₁ hL₂ hagree hXB
    refine H.congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    ring
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    have h := wNormLam_mul_le_const hp1 (Ω := neumannCyl 0 T) hlam hBd.nonneg
      (u := w) (ut := wt) (ux := wx) (uxx := wxx) hBd.meas hBd.measT hBd.measX hBd.measXX
      hBd.abs_le hBd.absT_le hBd.absX_le hBd.absXX_le
    refine le_of_eq_of_le ?_ h
    congr 1
    funext i j z
    ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
