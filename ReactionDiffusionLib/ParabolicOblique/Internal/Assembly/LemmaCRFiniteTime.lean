/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FiniteTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCCut
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaRW

/-!
# Lemmas C and R for finite initial time

Lemmas C and R on `Q_T = {t > T, x_k > 0}` for finite `T`.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Lemmas C and R on `Q_T = {t > T, x_k > 0}` for finite `T`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

/-!
## Lemmas C and R on `Q_T = {t > T, x_k > 0}` for finite `T`

The statements `BoundaryStraightening.lemmaC_boundary`, `BoundaryStraightening.lemmaC_lambda`,
`BoundaryStraightening.lemmaC_cutLam` and
`BoundaryStraightening.lemmaR_boundary` with `{x_k > 0}` replaced by `Q_T`, `T ∈ ℝ`
(`lemmaC_boundary_neumannCyl`, `lemmaC_lambda_neumannCyl`, `lemmaC_cutLam_neumannCyl`,
`lemmaR_boundary_neumannCyl`). In the two forms of Lemma C the constant is chosen before `T`,
which ranges over `WithBot ℝ` (for `T = ⊥` the boundary part is the half-cylinder original).
The proofs are those of the half-cylinder versions, with the two
ingredients specific to `{x_k > 0}` replaced by their `Q_T` analogues: the first-order smooth
approximation (`IsW12pSobolev.exists_smooth_seq_neumannCyl`, `…_dx_neumannCyl`) and Lemma W for
Lipschitz factors (`isW01pZero_lipschitz_mul_neumannCyl`). The multiplier statement
(`BoundaryStraightening.isW12pSobolev_mul_extMul`) and the norm bound
(`BoundaryStraightening.wNormLam_mul_le`) hold on every
set and are used as they are.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Chapter 2, §2 (the spaces `W^{1,2}_p`).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2 (local straightening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {n : ℕ} {θ K L H : ℝ} {m ψ : ℝ × (Fin n → ℝ) → ℝ}

/-- **Lemma C, boundary part, on `Q_T`.** -/
theorem lemmaC_boundary_neumannCyl (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (k : Fin (n + 1)) (T : ℝ) (hηk : ∀ z, 1 ≤ |z.2 k| → η z = 0)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞)
    {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl k T) u ut ux uxx) :
    IsW01pZero p (neumannCyl k T) fun z =>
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
  obtain ⟨φ₁, hφ₁, hφ₁u, hφ₁x⟩ := IsW12pSobolev.exists_smooth_seq_neumannCyl hp1 hpt T hu
  obtain ⟨φ₂, hφ₂, hφ₂u, hφ₂x⟩ := IsW12pSobolev.exists_smooth_seq_dx_neumannCyl hp1 hpt T hu k
  have h1 := isW01pZero_lipschitz_mul_neumannCyl k T hp1 hpt hu.1 hu.2.2.1 (fun n => (hφ₁ n).1)
    (fun n => (hφ₁ n).2) hφ₁u hφ₁x hgc hgB hLg hgL hg0
  have h2 := isW01pZero_lipschitz_mul_neumannCyl k T hp1 hpt (hu.2.2.1 k) (fun i => hu.2.2.2.1 k i)
    (fun n => (hφ₂ n).1) (fun n => (hφ₂ n).2) hφ₂u hφ₂x hf.continuous hfB hLf
    (fun t x y => by simpa [dist_eq_norm] using hfL t x y)
    (fun t x hx => extMul_boundary η k t hx)
  convert IsW01pZero.add h1 h2 using 1
  funext z
  simp only [Pi.add_apply, hg_def]
  push_cast
  ring

/-- **Lemma C on `Q_T`.** The constant `N` does not depend on `T ∈ ℝ ∪ {-∞}`. -/
theorem lemmaC_lambda_neumannCyl (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    (k : Fin (n + 1)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ T : WithBot ℝ, ∀ lam A : ℝ, 1 ≤ lam → 0 ≤ A →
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
  obtain ⟨C, hC, hb⟩ := exists_extMul_bounds hm hθ hH hL hψ hψc hψ1 k
  refine ⟨((((n + 1 : ℕ) : ℝ) + 1) ^ 2 + 1) * (4 * C), by positivity,
    fun T lam A hlam hA η hη R hηR hηδ hB₀ hBT hB₁ hηL hDL p hp1 hpt u ut ux uxx hu => ?_⟩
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

/-- **Lemma C (cut-off form) on `Q_T`.** The constant `N` does not depend on
`T ∈ ℝ ∪ {-∞}`. -/
theorem lemmaC_cutLam_neumannCyl (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχ1 : ∀ s, 1 ≤ |s| → χ s = 0)
    {ζ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hζ : ContDiff ℝ 2 ζ) {R : ℝ}
    (hζR : ∀ z, R < ‖z‖ → ζ z = 0) (k : Fin (n + 1)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ T : WithBot ℝ, ∀ lam : ℝ, 1 ≤ lam → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
      ∀ (u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ) (ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ)
        (uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ),
      IsW12pSobolev p (neumannCyl k T) u ut ux uxx →
      let f := extMul ψ m (cutLam χ ζ k lam) k
      IsW12pSobolev p (neumannCyl k T) (fun z => u z * f z)
        (fun z => ut z * f z + u z * dT f z)
        (fun i z => ux i z * f z + u z * dX f i z)
        (fun i j z => uxx i j z * f z + ux i z * dX f j z +
          (ux j z * dX f i z + u z * sliceDeriv (dX f i) j z)) ∧
      IsW01pZero p (neumannCyl k T) (fun z =>
        (ux k z * f z + u z * dX f k z) -
          ((cutLam χ ζ k lam z * m (z.1, fun j => z.2 (k.succAbove j)) : ℝ) : ℂ) * u z) ∧
      wNormLam p (neumannCyl k T) lam (fun z => u z * f z)
        (fun z => ut z * f z + u z * dT f z)
        (fun i z => ux i z * f z + u z * dX f i z)
        (fun i j z => uxx i j z * f z + ux i z * dX f j z +
          (ux j z * dX f i z + u z * sliceDeriv (dX f i) j z)) ≤
        ENNReal.ofReal (N / Real.sqrt lam) * wNormLam p (neumannCyl k T) lam u ut ux uxx := by
  obtain ⟨A, hA0, hcut⟩ := exists_cutLam_bounds hχ hχ1 hζ hζR k
  obtain ⟨N, hN, hC⟩ := lemmaC_lambda_neumannCyl hm hθ hH hL hψ hψc hψ1 k
  refine ⟨N * A, mul_nonneg hN hA0, fun T lam hlam p hp1 hpt u ut ux uxx hu => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcut lam hlam
  exact hC T lam A hlam hA0 _ h1 R h2 h3 h4 h5 h6 h7 h8 p hp1 hpt u ut ux uxx hu

/-- **Lemma R on `Q_T`.** -/
theorem lemmaR_boundary_neumannCyl (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (k : Fin (n + 1)) (T : ℝ) (hηk : ∀ z, 1 ≤ |z.2 k| → η z = 0)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞)
    {w wt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {wx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {wxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hw : IsW12pSobolev p (neumannCyl k T) w wt wx wxx) {g : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hB : IsW01pZero p (neumannCyl k T) fun z =>
      wx k z + (m (z.1, fun j => z.2 (k.succAbove j)) : ℂ) * w z - g z) :
    IsW01pZero p (neumannCyl k T) fun z =>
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
  obtain ⟨φ₁, hφ₁, hφ₁u, hφ₁x⟩ := IsW12pSobolev.exists_smooth_seq_neumannCyl hp1 hpt T hw
  have h1 := IsW01pZero.mul_C1 hp1 hpt hB hf hfR
  have h2 := isW01pZero_lipschitz_mul_neumannCyl k T hp1 hpt hw.1 hw.2.2.1 (fun n => (hφ₁ n).1)
    (fun n => (hφ₁ n).2) hφ₁u hφ₁x hm2c hm2B hLm2 hm2L hm20
  convert IsW01pZero.add h1 h2 using 1
  funext z
  simp only [Pi.add_apply, hm2_def, E1, mh]
  push_cast
  ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
