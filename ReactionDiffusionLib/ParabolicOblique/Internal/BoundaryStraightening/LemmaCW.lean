/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCBoundary
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.DensityW1

/-!
# Lemma C: the boundary condition (localised)

Boundary-straightening argument, Lemma C. On `Q = {x_k > 0}` let `u ∈ W^{1,2}_p(Q)` (`1 ≤ p < ∞`)
and `f = η · (x_k E_ψ m)(t, |x_k|, x′)` (`extMul`, `θ > ½`, `η` a `C²` cut-off with compact support
vanishing on `{|x_k| ≥ 1}`). Then `v = f u ∈ W^{1,2}_p(Q)` (`isW12pSobolev_mul_extMul`), the
multiplier `f` vanishes on `{x_k = 0}` (`extMul_boundary`), and
`D_k v − η m(t, x′) u ∈ W̊^{0,1}_p(Q)` (`lemmaC_boundary`),
where `D_k v = (D_k u) f + u D_k f` is its Leibniz derivative. Proof: `D_k v − η m u =
(D_k f − η m) u + f D_k u`; both factors vanish on `{x_k = 0}` (`dX_extMul_boundary`,
`extMul_boundary`) and are Lipschitz in `x`, and `u`, `D_k u` have `C_c^∞` approximants
(`IsW12pSobolev.exists_smooth_seq`, `…_dx`), so Lemma W (`isW01pZero_lipschitz_mul`) applies to
each term (`IsW01pZero.add`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {n : ℕ} {θ K L H : ℝ} {m ψ : ℝ × (Fin n → ℝ) → ℝ}

/-- **Lemma C, boundary condition (localised).** -/
theorem lemmaC_boundary (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (k : Fin (n + 1)) (hηk : ∀ z, 1 ≤ |z.2 k| → η z = 0)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞)
    {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfCyl k) u ut ux uxx) :
    IsW01pZero p (halfCyl k) fun z =>
      (ux k z * extMul ψ m η k z + u z * dX (extMul ψ m η k) k z) -
        ((η z * m (z.1, fun j => z.2 (k.succAbove j)) : ℝ) : ℂ) * u z := by
  have hθ0 : 0 < θ := by linarith
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  set f := extMul ψ m η k with hf_def
  have hf : ContDiff ℝ 1 f :=
    hη1.mul ((contDiff_extProd hm hθ hH hL hψ1' hψc hψ1).comp (splitMap k).contDiff)
  have hfR : ∀ z, R < ‖z‖ → f z = 0 := fun z hz => by simp [hf_def, extMul, hηR z hz]
  obtain ⟨Bf, Lf, hBf, hLf, hfB, hfL⟩ :=
    exists_bound_lip_of_contDiff hf (hasCompactSupport_of_far hfR)
  -- the factor `D_k f − η m̂`
  set mh : ℝ × (Fin (n + 1) → ℝ) → ℝ := fun z => m (z.1, fun j => z.2 (k.succAbove j))
  have hmhc : Continuous mh := (hm.continuous hθ0).comp (by fun_prop)
  have hmhL : ∀ t (x y : Fin (n + 1) → ℝ), |mh (t, x) - mh (t, y)| ≤ L * ‖x - y‖ := by
    intro t x y
    refine (hm.lip t _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    exact norm_comp_succAbove_le k (x - y)
  have hK : 0 ≤ K := hm.nonneg_K
  obtain ⟨Bη, Lη, hBη, hLη, hηB, hηL⟩ :=
    exists_bound_lip_of_contDiff hη1 (hasCompactSupport_of_far hηR)
  set g : ℝ × (Fin (n + 1) → ℝ) → ℝ := fun z => dX f k z - η z * mh z with hg_def
  have hdXc : Continuous (dX f k) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdXR : ∀ z, R < ‖z‖ → dX f k z = 0 := fun z hz =>
    dX_eq_zero_of_open (isOpen_lt continuous_const continuous_norm) (fun y hy => hfR y hy) k hz
  obtain ⟨BD, hBD⟩ := hdXc.bounded_above_of_compact_support (hasCompactSupport_of_far hdXR)
  obtain ⟨LD, hLD0, hLD⟩ := exists_lip_dX_extMul hm hθ hH hL hψ hψc hψ1 hη hηR k hηk
  have hgc : Continuous g := hdXc.sub (hη.continuous.mul hmhc)
  have hgB : ∀ z, |g z| ≤ BD + Bη * K := by
    intro z
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · simpa [Real.norm_eq_abs] using hBD z
    · rw [abs_mul]; exact mul_le_mul (hηB z) (hm.abs_le _) (abs_nonneg _) hBη
  have hgL : ∀ t (x y : Fin (n + 1) → ℝ), |g (t, x) - g (t, y)| ≤
      (LD + (Bη * L + K * Lη)) * ‖x - y‖ := by
    intro t x y
    have e1 := hLD k t x y
    have e2 : |η (t, x) * mh (t, x) - η (t, y) * mh (t, y)| ≤ (Bη * L + K * Lη) * ‖x - y‖ := by
      have h1 : η (t, x) * mh (t, x) - η (t, y) * mh (t, y) =
          η (t, x) * (mh (t, x) - mh (t, y)) + mh (t, y) * (η (t, x) - η (t, y)) := by ring
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have a1 := mul_le_mul (hηB (t, x)) (hmhL t x y) (abs_nonneg _) hBη
      have a2 := mul_le_mul (hm.abs_le (t, fun j => y (k.succAbove j))) (hηL t x y)
        (abs_nonneg _) hK
      rw [dist_eq_norm] at a2
      nlinarith [norm_nonneg (x - y)]
    simp only [hg_def]
    calc |dX f k (t, x) - η (t, x) * mh (t, x) - (dX f k (t, y) - η (t, y) * mh (t, y))|
        ≤ |dX f k (t, x) - dX f k (t, y)| +
          |η (t, x) * mh (t, x) - η (t, y) * mh (t, y)| := by
          rw [show dX f k (t, x) - η (t, x) * mh (t, x) - (dX f k (t, y) - η (t, y) * mh (t, y))
            = (dX f k (t, x) - dX f k (t, y)) -
              (η (t, x) * mh (t, x) - η (t, y) * mh (t, y)) by ring]
          exact abs_sub _ _
      _ ≤ LD * ‖x - y‖ + (Bη * L + K * Lη) * ‖x - y‖ := add_le_add e1 e2
      _ = _ := by ring
  have hg0 : ∀ t (x : Fin (n + 1) → ℝ), x k = 0 → g (t, x) = 0 := by
    intro t x hx
    simp only [hg_def, mh, hf_def]
    rw [dX_extMul_boundary hm hθ0 hψ1' hψc hψ1 (hη1.differentiable one_ne_zero) k t hx, sub_self]
  have hLg : 0 ≤ LD + (Bη * L + K * Lη) := by positivity
  -- the two terms
  obtain ⟨φ₁, hφ₁, hφ₁u, hφ₁x⟩ := IsW12pSobolev.exists_smooth_seq hp1 hpt hu
  obtain ⟨φ₂, hφ₂, hφ₂u, hφ₂x⟩ := IsW12pSobolev.exists_smooth_seq_dx hp1 hpt hu k
  have h1 := isW01pZero_lipschitz_mul k hp1 hpt hu.1 hu.2.2.1 (fun n => (hφ₁ n).1)
    (fun n => (hφ₁ n).2) hφ₁u hφ₁x hgc hgB hLg hgL hg0
  have h2 := isW01pZero_lipschitz_mul k hp1 hpt (hu.2.2.1 k) (fun i => hu.2.2.2.1 k i)
    (fun n => (hφ₂ n).1) (fun n => (hφ₂ n).2) hφ₂u hφ₂x hf.continuous hfB hLf
    (fun t x y => by simpa [dist_eq_norm] using hfL t x y)
    (fun t x hx => extMul_boundary η k t hx)
  convert IsW01pZero.add h1 h2 using 1
  funext z
  simp only [Pi.add_apply, hg_def]
  push_cast
  ring

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
