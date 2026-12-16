/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ExtMul

/-!
# Lemma C: pointwise bounds for the multiplier, explicit in the cut-off

Boundary-straightening argument, Lemma C. For `f = η · (x_k E_ψ m)(t, |x_k|, x′)` (`extMul`,
`θ > ½`) with a cut-off `η` vanishing on `{|x_k| ≥ δ}` (`0 < δ ≤ 1`) and with bounds `|η| ≤ B₀`,
`|∂_t η| ≤ B_T`, `|D_i η| ≤ B₁`, `η` and `D_i η` Lipschitz in `x` with constants `L₀`, `L₁`, there
is a constant `C` depending only on `ψ, m` (not on `η, δ`) such that
`|f| ≤ C B₀ δ`, `|∂_t f| ≤ C (B_T δ + B₀)`, `|D_i f| ≤ C (B₁ δ + B₀)`, and `D_i f` is Lipschitz
in `x` with constant `C (L₁ δ + B₁ + L₀ + B₀)` (`exists_extMul_bounds`). For the cut-off
`η = χ(√λ x_k) ζ` (`δ ∼ λ^{−1/2}`, `B₁, L₀ ∼ √λ`, `L₁ ∼ λ`) this gives the bounds
`|f| ≲ λ^{−1/2}`, `|∂_t f|, |D f| ≲ 1`, `|D² f| ≲ √λ` used in Lemma C.

Lemma C is one step of the boundary-straightening argument for the oblique-derivative problem:
after the boundary is flattened to `{x_k = 0}`, the multiplier produces the boundary term
`η m u` in `D_k v` while `v` itself is of order `λ^{−1/2}` in the `λ`-weighted norm.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Chapter 2, §2 (the spaces `W^{1,2}_p`).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2 (local straightening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {n : ℕ} {θ K L H : ℝ} {m ψ : ℝ × (Fin n → ℝ) → ℝ}

/-- Leibniz rule for `∂_t` of the multiplier `f = η · F ∘ splitMap k`. -/
theorem dT_extMul (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hη : Differentiable ℝ η) (k : Fin (n + 1)) (z : ℝ × (Fin (n + 1) → ℝ)) :
    dT (extMul ψ m η k) z =
      dT η z * extProd ψ m (splitMap k z) + η z * extProdCt ψ m (splitMap k z) := by
  have hF := (hasFDerivAt_extProd hm hθ hψ hψc hψ1 (splitMap k z)).comp z
    (splitMap k).hasFDerivAt
  have hprod := (hη z).hasFDerivAt.mul hF
  rw [dT, show extMul ψ m η k = η * (extProd ψ m ∘ splitMap k) from rfl,
    hprod.fderiv]
  have h0 : (fun _ : Fin n => (0 : ℝ)) = 0 := rfl
  simp [extProdDeriv, splitMap_apply, dT, dirT, h0]
  ring

/-- `|∂_t F| ≤ H M_t` on the slab `|r| ≤ 1` (`θ ≥ ½`). -/
theorem abs_extProdCt_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {w : ℝ × ℝ × (Fin n → ℝ)}
    (hw1 : |w.2.1| ≤ 1) :
    |extProdCt ψ m w| ≤ H * ∫ q : ℝ × (Fin n → ℝ), |q.1| ^ θ * |timeKernel ψ q| := by
  have hθ0 : 0 < θ := by linarith
  set M := ∫ q : ℝ × (Fin n → ℝ), |q.1| ^ θ * |timeKernel ψ q|
  have hM : 0 ≤ M := integral_nonneg fun q =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)
  rcases eq_or_ne w.2.1 0 with hw | hw
  · rw [extProdCt, hw, inv_zero, zero_mul, abs_zero]
    exact mul_nonneg hH hM
  · have h := abs_mul_timeDeriv_scaleMollify_le hm hθ0 hψ hψc (abs_pos.2 hw) w.1 w.2.2
    have heq : |extProdCt ψ m w| = |(|w.2.1|) * ((|w.2.1| ^ 2)⁻¹ *
        scaleMollify (timeKernel ψ) m w.1 |w.2.1| w.2.2)| := by
      have : |w.2.1| ≠ 0 := abs_ne_zero.2 hw
      simp only [extProdCt, abs_mul, abs_inv, abs_abs, abs_pow]
      field_simp
    rw [heq]
    refine h.trans ?_
    have hr : |w.2.1| ^ (2 * θ - 1) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) hw1 (by linarith)
    calc H * |w.2.1| ^ (2 * θ - 1) * M ≤ H * 1 * M := by gcongr
      _ = H * M := by ring

/-- `|F(t, |x_k|, x′)| ≤ (K ∫|ψ|) |x_k|`. -/
theorem abs_extProd_split_le (hm : IsBoundaryCoeff θ K L H m) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (k : Fin (n + 1)) (z : ℝ × (Fin (n + 1) → ℝ)) :
    |extProd ψ m (splitMap k z)| ≤ (K * ∫ q : ℝ × (Fin n → ℝ), |ψ q|) * |z.2 k| := by
  rw [splitMap_apply, extProd, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_scaleMollify_le hm hψ.continuous hψc _ _ _)
    (abs_nonneg _)

/-- A function vanishing on an open set has zero derivative there. -/
private theorem fderiv_eq_zero_of_open {d : ℕ} {g : ℝ × (Fin d → ℝ) → ℝ} {U : Set (ℝ × (Fin d → ℝ))}
    (hU : IsOpen U) (hg : ∀ z ∈ U, g z = 0) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ U) :
    fderiv ℝ g z = 0 := by
  have : g =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hz] with y hy using hg y hy
  rw [this.fderiv_eq]
  simp

/-- **Pointwise bounds for the Lemma C multiplier**, explicit in the cut-off `η`. -/
theorem exists_extMul_bounds (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    (k : Fin (n + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : ℝ × (Fin (n + 1) → ℝ) → ℝ), ContDiff ℝ 1 η →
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
  have hK : 0 ≤ K := hm.nonneg_K
  set KΨ := K * ∫ q : ℝ × (Fin n → ℝ), |ψ q|
  have hKΨ : 0 ≤ KΨ := mul_nonneg hK (integral_nonneg fun _ => abs_nonneg _)
  set Mt := H * ∫ q : ℝ × (Fin n → ℝ), |q.1| ^ θ * |timeKernel ψ q|
  have hMt : 0 ≤ Mt := mul_nonneg hH (integral_nonneg fun q =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
  obtain ⟨BF, AF, hBF, hAF, -, hFL⟩ := extProd_split_bound_lip hm hθ' hH hL hψ1' hψc k
  choose BC AC hBC hAC hCB hCL using fun i => extMulCoef_bound_lip hm hθ' hH hL hψ hψc k i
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
  refine ⟨C, by linarith, fun η hη δ hδ0 hδ1 hηδ B₀ B_T B₁ L₀ L₁ hL₀ hL₁ hB₀ hBT hB₁ hηL hDL => ?_⟩
  have hdη := hη.differentiable one_ne_zero
  have hB₀0 : 0 ≤ B₀ := (abs_nonneg _).trans (hB₀ 0)
  have hBT0 : 0 ≤ B_T := (abs_nonneg _).trans (hBT 0)
  have hFz := abs_extProd_split_le hm hψ1' hψc k
  set U := {z : ℝ × (Fin (n + 1) → ℝ) | δ < |z.2 k|}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (continuous_abs.comp ((continuous_apply k).comp continuous_snd))
  have hηU : ∀ z ∈ U, η z = 0 := fun z hz => hηδ z (le_of_lt hz)
  have hDU : ∀ i z, z ∈ U → dX η i z = 0 := fun i z hz => dX_eq_zero_of_open hU hηU i hz
  have hTU : ∀ z, z ∈ U → dT η z = 0 := fun z hz => by
    rw [dT, fderiv_eq_zero_of_open hU hηU hz]; rfl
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

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
