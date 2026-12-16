/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.W01pZeroMul
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ExtExpMul

/-!
# Lemma R: the boundary condition after the gauge (localised)

Boundary-straightening argument, Lemma R. On `Q = {x_k > 0}` let `w ∈ W^{1,2}_p(Q)` satisfy the
Robin condition `D_k w + γ̂ w − g ∈ W̊^{0,1}_p(Q)` (`γ̂(t, x) = γ(t, x′)`), and let `f = η e^{φ}`,
`φ = x_k E_ψ γ(t, |x_k|, x′)` (`extExpMul`, `θ > ½`, `η` a `C²` cut-off with compact support
vanishing on `{|x_k| ≥ 1}`). Then (`lemmaR_boundary`)
`D_k(f w) − f g − (D_k η) e^{φ} w ∈ W̊^{0,1}_p(Q)`:
the gauge turns the Robin condition into a Neumann condition up to the cut-off commutator
`(D_k η) e^{φ} w`. Proof: the difference is
`f (D_k w + γ̂ w − g) + (D_k f − (D_k η) e^{φ} − f γ̂) w`;
the first term is in `W̊` by `IsW01pZero.mul_C1`; the second factor vanishes on
`{x_k = 0}`
(`extMulCoef_boundary`) and is Lipschitz in `x`, so Lemma W applies.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {n : ℕ} {θ K L H : ℝ} {m ψ : ℝ × (Fin n → ℝ) → ℝ}

theorem extMulCoef_boundary (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) (k : Fin (n + 1)) (t : ℝ) {x : Fin (n + 1) → ℝ} (hx : x k = 0) :
    extMulCoef ψ m k k (t, x) = m (t, fun j => x (k.succAbove j)) := by
  have h0 : scaleMollify (scaleKernel ψ) m t 0 (fun j => x (k.succAbove j)) = 0 := by
    rw [scaleMollify_zero_scale, integral_scaleKernel hψ hψc, mul_zero]
  have h2 : (fun _ : Fin n => (0 : ℝ)) = 0 := rfl
  simp [extMulCoef, extProdCr, splitMap_apply, hx, h0, h2, scaleMollify_zero_scale, hψ1]

theorem extProd_split_boundary (k : Fin (n + 1)) (t : ℝ) {x : Fin (n + 1) → ℝ}
    (hx : x k = 0) : extProd ψ m (splitMap k (t, x)) = 0 := by
  simp [extProd, splitMap_apply, hx]

/-- **Lemma R, boundary condition (localised).** -/
theorem lemmaR_boundary (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (k : Fin (n + 1)) (hηk : ∀ z, 1 ≤ |z.2 k| → η z = 0)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞)
    {w wt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {wx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {wxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hw : IsW12pSobolev p (halfCyl k) w wt wx wxx) {g : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hB : IsW01pZero p (halfCyl k) fun z =>
      wx k z + (m (z.1, fun j => z.2 (k.succAbove j)) : ℂ) * w z - g z) :
    IsW01pZero p (halfCyl k) fun z =>
      (wx k z * extExpMul ψ m η k z + w z * dX (extExpMul ψ m η k) k z) -
        (extExpMul ψ m η k z : ℂ) * g z -
        ((dX η k z * Real.exp (extProd ψ m (splitMap k z)) : ℝ) : ℂ) * w z := by
  have hθ0 : 0 < θ := by linarith
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hK : 0 ≤ K := hm.nonneg_K
  set f := extExpMul ψ m η k with hf_def
  have hFc : ContDiff ℝ 1 fun z => extProd ψ m (splitMap k z) :=
    (contDiff_extProd hm hθ hH hL hψ1' hψc hψ1).comp (splitMap k).contDiff
  have hf : ContDiff ℝ 1 f := hη1.mul (Real.contDiff_exp.comp hFc)
  have hfR : ∀ z, R < ‖z‖ → f z = 0 := fun z hz => by simp [hf_def, extExpMul, hηR z hz]
  obtain ⟨Bf, Lf, hBf, hLf, hfB, hfL⟩ :=
    exists_bound_lip_of_contDiff hf (hasCompactSupport_of_far hfR)
  -- `γ̂`
  set mh : ℝ × (Fin (n + 1) → ℝ) → ℝ := fun z => m (z.1, fun j => z.2 (k.succAbove j))
  have hmhc : Continuous mh := (hm.continuous hθ0).comp (by fun_prop)
  have hmhL : ∀ t (x y : Fin (n + 1) → ℝ), |mh (t, x) - mh (t, y)| ≤ L * dist x y := by
    intro t x y
    rw [dist_eq_norm]
    exact (hm.lip t _ _).trans (mul_le_mul_of_nonneg_left (norm_comp_succAbove_le k (x - y)) hL)
  -- pieces of the factor
  set E1 : ℝ × (Fin (n + 1) → ℝ) → ℝ := fun z => Real.exp (extProd ψ m (splitMap k z))
  have hE1c : Continuous E1 := Real.continuous_exp.comp hFc.continuous
  have hDηc : ContDiff ℝ 1 (dX η k) :=
    (hη.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hopen : IsOpen {z : ℝ × (Fin (n + 1) → ℝ) | 1 < |z.2 k|} :=
    isOpen_lt continuous_const (continuous_abs.comp ((continuous_apply k).comp continuous_snd))
  have hfar : IsOpen {z : ℝ × (Fin (n + 1) → ℝ) | R < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  have hDηR : ∀ z, R < ‖z‖ → dX η k z = 0 := fun z hz =>
    dX_eq_zero_of_open hfar (fun y hy => hηR y hy) k hz
  have hDηk : ∀ z, 1 < |z.2 k| → dX η k z = 0 := fun z hz =>
    dX_eq_zero_of_open hopen (fun y hy => hηk y (le_of_lt hy)) k hz
  obtain ⟨BD, LD, hBD, hLD, hDB, hDL⟩ :=
    exists_bound_lip_of_contDiff hDηc (hasCompactSupport_of_far hDηR)
  obtain ⟨BF, AF, hBF, hAF, hFB, hFL⟩ := extProd_split_bound_lip hm hθ.le hH hL hψ1' hψc k
  set eF : ℝ := Real.exp BF
  have heF : 0 ≤ eF := (Real.exp_pos _).le
  set slab : Set (Fin (n + 1) → ℝ) := {x | |x k| ≤ 1}
  have hEB : ∀ t, ∀ x ∈ slab, |E1 (t, x)| ≤ eF := by
    intro t x hx
    simp only [E1]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hFB t x hx))
  have hEL : ∀ t, ∀ x ∈ slab, ∀ y ∈ slab, |E1 (t, x) - E1 (t, y)| ≤ (eF * AF) * dist x y := by
    intro t x hx y hy
    refine (abs_exp_sub_exp_le ((le_abs_self _).trans (hFB t x hx))
      ((le_abs_self _).trans (hFB t y hy))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hFL t x y hx hy) heF
  -- the factor `m₂ = D_k f − (D_k η) e^{φ} − f γ̂`
  set m2 : ℝ × (Fin (n + 1) → ℝ) → ℝ := fun z => dX f k z - dX η k z * E1 z - f z * mh z
    with hm2_def
  have hdXfc : Continuous (dX f k) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hm2c : Continuous m2 :=
    (hdXfc.sub (hDηc.continuous.mul hE1c)).sub (hf.continuous.mul hmhc)
  have hdXfR : ∀ z, R < ‖z‖ → dX f k z = 0 := fun z hz =>
    dX_eq_zero_of_open hfar (fun y hy => hfR y hy) k hz
  obtain ⟨BX, hBX⟩ := hdXfc.bounded_above_of_compact_support (hasCompactSupport_of_far hdXfR)
  obtain ⟨LX, hLX0, hLX⟩ := exists_lip_dX_extExpMul hm hθ hH hL hψ hψc hψ1 hη hηR k hηk
  have hDE_B : ∀ z, |dX η k z * E1 z| ≤ BD * eF := by
    intro z
    by_cases hz : |z.2 k| ≤ 1
    · rw [abs_mul]
      exact mul_le_mul (hDB z) (hEB z.1 z.2 hz) (abs_nonneg _) hBD
    · rw [hDηk z (lt_of_not_ge hz), zero_mul, abs_zero]; positivity
  have hm2B : ∀ z, |m2 z| ≤ BX + BD * eF + Bf * K := by
    intro z
    simp only [hm2_def]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ (hDE_B z))) ?_)
    · simpa [Real.norm_eq_abs] using hBX z
    · rw [abs_mul]; exact mul_le_mul (hfB z) (hm.abs_le _) (abs_nonneg _) hBf
  have hm2L : ∀ t (x y : Fin (n + 1) → ℝ), |m2 (t, x) - m2 (t, y)| ≤
      (LX + (LD * eF + BD * (eF * AF)) + (Lf * K + Bf * L)) * ‖x - y‖ := by
    intro t x y
    have e1 := hLX k t x y
    have e2 := lip_mul_of_vanish (S := slab) (a := fun x => dX η k (t, x))
      (b := fun x => E1 (t, x)) hBD heF hLD (mul_nonneg heF hAF)
      (fun x hx => hDηk (t, x) (by simpa [slab] using hx)) (fun x => hDB (t, x))
      (fun x x' => hDL t x x') (hEB t) (hEL t) x y
    have e3 := (lip_mul_on (S := univ) (a := fun x => f (t, x)) (b := fun x => mh (t, x))
      hBf hK (fun x _ => hfB (t, x)) (fun x _ y _ => hfL t x y)
      (fun x _ => hm.abs_le _) (fun x _ y _ => hmhL t x y)).2 x trivial y trivial
    rw [dist_eq_norm] at e2 e3
    simp only [hm2_def]
    calc |dX f k (t, x) - dX η k (t, x) * E1 (t, x) - f (t, x) * mh (t, x) -
          (dX f k (t, y) - dX η k (t, y) * E1 (t, y) - f (t, y) * mh (t, y))|
        ≤ |dX f k (t, x) - dX f k (t, y)| +
          |dX η k (t, x) * E1 (t, x) - dX η k (t, y) * E1 (t, y)| +
          |f (t, x) * mh (t, x) - f (t, y) * mh (t, y)| := by
          have := abs_sub (dX f k (t, x) - dX f k (t, y) -
            (dX η k (t, x) * E1 (t, x) - dX η k (t, y) * E1 (t, y)))
            (f (t, x) * mh (t, x) - f (t, y) * mh (t, y))
          have h2 := abs_sub (dX f k (t, x) - dX f k (t, y))
            (dX η k (t, x) * E1 (t, x) - dX η k (t, y) * E1 (t, y))
          calc _ = |dX f k (t, x) - dX f k (t, y) -
                (dX η k (t, x) * E1 (t, x) - dX η k (t, y) * E1 (t, y)) -
                (f (t, x) * mh (t, x) - f (t, y) * mh (t, y))| := by ring_nf
            _ ≤ _ := by linarith
      _ ≤ LX * ‖x - y‖ + (LD * eF + BD * (eF * AF)) * ‖x - y‖ + (Lf * K + Bf * L) * ‖x - y‖ :=
          add_le_add (add_le_add e1 e2) e3
      _ = _ := by ring
  have hm20 : ∀ t (x : Fin (n + 1) → ℝ), x k = 0 → m2 (t, x) = 0 := by
    intro t x hx
    simp only [hm2_def, E1, mh, hf_def]
    rw [dX_extExpMul hm hθ0 hψ1' hψc hψ1 (hη1.differentiable one_ne_zero),
      extProd_split_boundary k t hx, extMulCoef_boundary hψ1' hψc hψ1 k t hx]
    simp [extExpMul, extProd_split_boundary k t hx]
  have hLm2 : 0 ≤ LX + (LD * eF + BD * (eF * AF)) + (Lf * K + Bf * L) := by positivity
  obtain ⟨φ₁, hφ₁, hφ₁u, hφ₁x⟩ := IsW12pSobolev.exists_smooth_seq hp1 hpt hw
  have h1 := IsW01pZero.mul_C1 hp1 hpt hB hf hfR
  have h2 := isW01pZero_lipschitz_mul k hp1 hpt hw.1 hw.2.2.1 (fun n => (hφ₁ n).1)
    (fun n => (hφ₁ n).2) hφ₁u hφ₁x hm2c hm2B hLm2 hm2L hm20
  convert IsW01pZero.add h1 h2 using 1
  funext z
  simp only [Pi.add_apply, hm2_def, E1, mh]
  push_cast
  ring

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
