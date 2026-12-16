/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ExtProdLip
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.W2InftyMul

/-!
# Multipliers `η · x_k E m` on `W^{1,2}_p` (the `W^{1,2}_p` part of Lemmas C and R)

Boundary-straightening argument. In the coordinates `(t, x) ∈ ℝ × ℝ^{n+1}` of `W^{1,2}_p`, split
`x = (x_k, x′)` (`splitMap k`, `x′ = (x_{k.succAbove j})_j`) and let
`F(t, r, y) = r · E_ψ m(t, |r|, y)` (`extProd`). For a `C²` cut-off `η` with compact support,
vanishing on `{|x_k| ≥ 1}`, the multiplier `f = η · F ∘ split` (`extMul`) satisfies the hypotheses
of the `W^{2,∞}`-multiplier lemma: it is `C¹` (`contDiff_extMul`, `θ > ½`), compactly supported, and
its spatial derivatives are Lipschitz in `x` uniformly in `t` (`exists_lip_dX_extMul`, `θ > ½`).
Hence `u f ∈ W^{1,2}_p(Ω)` for every `u ∈ W^{1,2}_p(Ω)`, `1 ≤ p < ∞` (`isW12pSobolev_mul_extMul`).
With `η = χ(√λ x_k) ζ` this is the `W^{1,2}_p` statement of Lemma C (`v = x_k χ(√λ x_k) E m · u`,
localised by `ζ`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

/-- If `a` vanishes off `S`, is bounded and Lipschitz, and `b` is bounded and Lipschitz on `S`,
then `a b` is Lipschitz. -/
theorem lip_mul_of_vanish {X : Type*} [PseudoMetricSpace X] {a b : X → ℝ} {S : Set X}
    {Ba La Bb Lb : ℝ} (hBa : 0 ≤ Ba) (hBb : 0 ≤ Bb) (hLa : 0 ≤ La) (hLb : 0 ≤ Lb)
    (ha0 : ∀ x, x ∉ S → a x = 0) (haB : ∀ x, |a x| ≤ Ba)
    (haL : ∀ x y, |a x - a y| ≤ La * dist x y) (hbB : ∀ x ∈ S, |b x| ≤ Bb)
    (hbL : ∀ x ∈ S, ∀ y ∈ S, |b x - b y| ≤ Lb * dist x y) (x y : X) :
    |a x * b x - a y * b y| ≤ (La * Bb + Ba * Lb) * dist x y := by
  have hd := dist_nonneg (x := x) (y := y)
  have hp : 0 ≤ Ba * Lb * dist x y := mul_nonneg (mul_nonneg hBa hLb) hd
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · have h1 : a x * b x - a y * b y = a x * (b x - b y) + b y * (a x - a y) := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e1 := mul_le_mul (haB x) (hbL x hx y hy) (abs_nonneg _) hBa
    have e2 := mul_le_mul (hbB y hy) (haL x y) (abs_nonneg _) hBb
    nlinarith
  · rw [ha0 y hy, zero_mul, sub_zero, abs_mul]
    have h1 : |a x| ≤ La * dist x y := by simpa [ha0 y hy] using haL x y
    have e := mul_le_mul h1 (hbB x hx) (abs_nonneg _) (mul_nonneg hLa hd)
    nlinarith
  · rw [ha0 x hx, zero_mul, zero_sub, abs_neg, abs_mul]
    have h1 : |a y| ≤ La * dist x y := by
      have := haL x y
      rwa [ha0 x hx, zero_sub, abs_neg] at this
    have e := mul_le_mul h1 (hbB y hy) (abs_nonneg _) (mul_nonneg hLa hd)
    nlinarith
  · rw [ha0 x hx, ha0 y hy, zero_mul, zero_mul, sub_zero, abs_zero]
    exact mul_nonneg (add_nonneg (mul_nonneg hLa hBb) (mul_nonneg hBa hLb)) hd

/-- A `C¹` function with compact support on `ℝ × ℝ^d` is bounded and Lipschitz in `x`
uniformly in `t`. -/
theorem exists_bound_lip_of_contDiff {d : ℕ} {g : ℝ × (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 1 g)
    (hcs : HasCompactSupport g) :
    ∃ B Lg : ℝ, 0 ≤ B ∧ 0 ≤ Lg ∧ (∀ z, |g z| ≤ B) ∧
      ∀ t (x x' : Fin d → ℝ), |g (t, x) - g (t, x')| ≤ Lg * dist x x' := by
  obtain ⟨B₁, hB₁⟩ := hg.continuous.bounded_above_of_compact_support hcs
  obtain ⟨B₂, hB₂⟩ := (hg.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hcs.fderiv (𝕜 := ℝ))
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0)
  have hlip : LipschitzWith (Real.toNNReal B₂) g := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable one_ne_zero) fun z => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hB₂0]
    exact hB₂ z
  refine ⟨B₁, B₂, hB₁0, hB₂0, fun z => by simpa [Real.norm_eq_abs] using hB₁ z,
    fun t x x' => ?_⟩
  have := hlip.dist_le_mul (t, x) (t, x')
  rwa [Real.dist_eq, Real.coe_toNNReal _ hB₂0, Prod.dist_eq, dist_self,
    max_eq_right dist_nonneg] at this

variable {n : ℕ}

/-- The split `(t, x) ↦ (t, x_k, (x_{k.succAbove j})_j)`. -/
noncomputable def splitMap (k : Fin (n + 1)) :
    (ℝ × (Fin (n + 1) → ℝ)) →L[ℝ] ℝ × ℝ × (Fin n → ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod
    (((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod
      ((ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (k.succAbove j)).comp
        (ContinuousLinearMap.snd ℝ ℝ _)))

theorem splitMap_apply (k : Fin (n + 1)) (z : ℝ × (Fin (n + 1) → ℝ)) :
    splitMap k z = (z.1, z.2 k, fun j => z.2 (k.succAbove j)) := rfl

theorem norm_comp_succAbove_le (k : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    ‖(fun j => x (k.succAbove j))‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm x _

/-- The multiplier `f = η · F ∘ split`. -/
noncomputable def extMul (ψ m : ℝ × (Fin n → ℝ) → ℝ) (η : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (k : Fin (n + 1)) (z : ℝ × (Fin (n + 1) → ℝ)) : ℝ :=
  η z * extProd ψ m (splitMap k z)

variable {θ K L H : ℝ} {m ψ : ℝ × (Fin n → ℝ) → ℝ}

/-- The coefficient of `D_i (F ∘ split)`. -/
noncomputable def extMulCoef (ψ m : ℝ × (Fin n → ℝ) → ℝ) (k i : Fin (n + 1))
    (z : ℝ × (Fin (n + 1) → ℝ)) : ℝ :=
  extProdCr ψ m (splitMap k z) * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k +
    extProdCy ψ m (splitMap k z) (fun j => (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) (k.succAbove j))

theorem dX_extMul (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hη : Differentiable ℝ η) (k i : Fin (n + 1)) (z : ℝ × (Fin (n + 1) → ℝ)) :
    dX (extMul ψ m η k) i z =
      dX η i z * extProd ψ m (splitMap k z) + η z * extMulCoef ψ m k i z := by
  have hF := (hasFDerivAt_extProd hm hθ hψ hψc hψ1 (splitMap k z)).comp z
    (splitMap k).hasFDerivAt
  have hprod := (hη z).hasFDerivAt.mul hF
  rw [dX, show extMul ψ m η k = η * (extProd ψ m ∘ splitMap k) from rfl,
    hprod.fderiv]
  simp [extProdDeriv, extMulCoef, splitMap_apply, dX, dirX]
  ring

theorem abs_sub_split_le (k : Fin (n + 1)) (x x' : Fin (n + 1) → ℝ) :
    |x k - x' k| ≤ dist x x' ∧
      ‖(fun j => x (k.succAbove j)) - fun j => x' (k.succAbove j)‖ ≤ dist x x' := by
  refine ⟨by rw [← Real.dist_eq]; exact dist_le_pi_dist x x' k, ?_⟩
  rw [dist_eq_norm]
  exact norm_comp_succAbove_le k (x - x')

/-- `F ∘ split` is bounded and Lipschitz in `x` on the slab `{|x_k| ≤ 1}`. -/
theorem extProd_split_bound_lip (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 ≤ θ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (k : Fin (n + 1)) :
    ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧
      (∀ t (x : Fin (n + 1) → ℝ), |x k| ≤ 1 → |extProd ψ m (splitMap k (t, x))| ≤ B) ∧
      ∀ t (x x' : Fin (n + 1) → ℝ), |x k| ≤ 1 → |x' k| ≤ 1 →
        |extProd ψ m (splitMap k (t, x)) - extProd ψ m (splitMap k (t, x'))| ≤
          A * dist x x' := by
  have hθ0 : 0 < θ := by linarith
  have hK : 0 ≤ K := hm.nonneg_K
  set KΨ := K * ∫ q : ℝ × (Fin n → ℝ), |ψ q|
  have hKΨ : 0 ≤ KΨ := mul_nonneg hK (integral_nonneg fun _ => abs_nonneg _)
  set CR := scaleLipConst ψ θ L H
  have hCR := scaleLipConst_nonneg ψ (θ := θ) hH hL
  set CY := L * ∫ q : ℝ × (Fin n → ℝ), |ψ q|
  have hCY := yLipConst_nonneg ψ hL
  refine ⟨KΨ, KΨ + CR + CY, hKΨ, by positivity, fun t x hx => ?_, fun t x x' hx hx' => ?_⟩
  · rw [splitMap_apply, extProd, abs_mul]
    dsimp only
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans
      (abs_scaleMollify_le hm hψ.continuous hψc _ _ _) |>.trans' (le_refl _)
  · rw [splitMap_apply, splitMap_apply, extProd, extProd]
    dsimp only
    obtain ⟨h1, h2⟩ := abs_sub_split_le k x x'
    have hE := abs_scaleMollify_le hm hψ.continuous hψc t |x k| (fun j => x (k.succAbove j))
    have hlip := abs_scaleMollify_sub_le_lip hm hθ hH hψ hψc (abs_nonneg (x k)) hx
      (abs_nonneg (x' k)) hx' t (fun j => x (k.succAbove j)) (fun j => x' (k.succAbove j))
    have habs : abs (|x k| - |x' k|) ≤ |x k - x' k| := abs_abs_sub_abs_le_abs_sub _ _
    have hd := dist_nonneg (x := x) (y := x')
    set e := scaleMollify ψ m t |x k| fun j => x (k.succAbove j)
    set e' := scaleMollify ψ m t |x' k| fun j => x' (k.succAbove j)
    have heq : x k * e - x' k * e' = (x k - x' k) * e + x' k * (e - e') := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 : |x k - x' k| * |e| ≤ dist x x' * KΨ := mul_le_mul h1 hE (abs_nonneg _) hd
    have t2 : |x' k| * |e - e'| ≤ 1 * (CR * dist x x' + CY * dist x x') := by
      refine mul_le_mul hx' (hlip.trans ?_) (abs_nonneg _) zero_le_one
      exact add_le_add (mul_le_mul_of_nonneg_left (habs.trans h1) hCR)
        (mul_le_mul_of_nonneg_left h2 hCY)
    nlinarith

/-- The coefficient of `D_i (F ∘ split)` is bounded and Lipschitz in `x` on the slab. -/
theorem extMulCoef_bound_lip (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 ≤ θ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (k i : Fin (n + 1)) :
    ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧
      (∀ t (x : Fin (n + 1) → ℝ), |x k| ≤ 1 → |extMulCoef ψ m k i (t, x)| ≤ B) ∧
      ∀ t (x x' : Fin (n + 1) → ℝ), |x k| ≤ 1 → |x' k| ≤ 1 →
        |extMulCoef ψ m k i (t, x) - extMulCoef ψ m k i (t, x')| ≤ A * dist x x' := by
  have hθ0 : 0 < θ := by linarith
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hK : 0 ≤ K := hm.nonneg_K
  set e : ℝ := (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k
  have he : |e| ≤ 1 := by
    simp only [e, Pi.single_apply]
    split_ifs <;> simp
  set e' : Fin n → ℝ := fun j => (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) (k.succAbove j)
  set χ := scaleKernel ψ
  have hχ := contDiff_scaleKernel hψ
  have hχc := hasCompactSupport_scaleKernel hψ1 hψc
  set B1 := K * (∫ q : ℝ × (Fin n → ℝ), |ψ q|) + K * ∫ q : ℝ × (Fin n → ℝ), |χ q|
  set B2 := K * ∫ q : ℝ × (Fin n → ℝ), |spaceKernel ψ e' q|
  have hB1 : 0 ≤ B1 := add_nonneg (mul_nonneg hK (integral_nonneg fun _ => abs_nonneg _))
    (mul_nonneg hK (integral_nonneg fun _ => abs_nonneg _))
  have hB2 : 0 ≤ B2 := mul_nonneg hK (integral_nonneg fun _ => abs_nonneg _)
  set Ar := scaleLipConst ψ θ L H + scaleLipConst χ θ L H
  set Br := L * (∫ q : ℝ × (Fin n → ℝ), |ψ q|) + L * ∫ q : ℝ × (Fin n → ℝ), |χ q|
  set Ay := scaleLipConst (spaceKernel ψ e') θ L H
  set By := L * ∫ q : ℝ × (Fin n → ℝ), |spaceKernel ψ e' q|
  have hAr : 0 ≤ Ar := add_nonneg (scaleLipConst_nonneg _ hH hL) (scaleLipConst_nonneg _ hH hL)
  have hBr : 0 ≤ Br := add_nonneg (yLipConst_nonneg _ hL) (yLipConst_nonneg _ hL)
  have hAy : 0 ≤ Ay := scaleLipConst_nonneg _ hH hL
  have hBy : 0 ≤ By := yLipConst_nonneg _ hL
  have hcy : ∀ v : ℝ × ℝ × (Fin n → ℝ), extProdCy ψ m v e' =
      v.2.1 * |v.2.1|⁻¹ * scaleMollify (spaceKernel ψ e') m v.1 |v.2.1| v.2.2 := by
    intro v
    simp only [extProdCy, smul_apply, smul_eq_mul]
    rw [scaleMollifySpaceDeriv_apply hm hθ0 hψ1 hψc]
    ring
  have hsgn : ∀ r : ℝ, |r * |r|⁻¹| ≤ 1 := by
    intro r
    rcases eq_or_ne r 0 with h | h
    · simp [h]
    · rw [abs_mul, abs_inv, abs_abs, mul_inv_cancel₀ (abs_ne_zero.2 h)]
  refine ⟨B1 + B2, (Ar + Br) + (Ay + By), add_nonneg hB1 hB2, by positivity,
    fun t x hx => ?_, fun t x x' hx hx' => ?_⟩
  · rw [extMulCoef, splitMap_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) he).trans ?_
      simp only [extProdCr]
      exact (abs_add_le _ _).trans (add_le_add
        (abs_scaleMollify_le hm hψ.continuous hψc _ _ _)
        (abs_scaleMollify_le hm (continuous_scaleKernel hψ1) hχc _ _ _))
    · rw [hcy, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hsgn _)).trans
        (abs_scaleMollify_le hm ((hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
          (hasCompactSupport_spaceKernel hψc e') _ _ _)
  · rw [extMulCoef, extMulCoef, splitMap_apply, splitMap_apply]
    dsimp only
    obtain ⟨h1, h2⟩ := abs_sub_split_le k x x'
    have hd := dist_nonneg (x := x) (y := x')
    have hr := abs_extProdCr_sub_le hm hθ hH hL hψ hψc t hx hx' (fun j => x (k.succAbove j))
      (fun j => x' (k.succAbove j))
    have hy := abs_extProdCy_apply_sub_le hm hθ hH hL hψ hψc t e' hx hx'
      (fun j => x (k.succAbove j)) (fun j => x' (k.succAbove j))
    set cr := extProdCr ψ m (t, x k, fun j => x (k.succAbove j))
    set cr' := extProdCr ψ m (t, x' k, fun j => x' (k.succAbove j))
    set cy := extProdCy ψ m (t, x k, fun j => x (k.succAbove j)) e'
    set cy' := extProdCy ψ m (t, x' k, fun j => x' (k.succAbove j)) e'
    have heq : cr * e + cy - (cr' * e + cy') = (cr - cr') * e + (cy - cy') := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have t1 : |cr - cr'| * |e| ≤ (Ar + Br) * dist x x' := by
      refine (mul_le_of_le_one_right (abs_nonneg _) he).trans (hr.trans ?_)
      nlinarith [mul_le_mul_of_nonneg_left h1 hAr, mul_le_mul_of_nonneg_left h2 hBr]
    have t2 : |cy - cy'| ≤ (Ay + By) * dist x x' := by
      refine hy.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left h1 hAy, mul_le_mul_of_nonneg_left h2 hBy]
    nlinarith

theorem hasCompactSupport_of_far {d : ℕ} {g : ℝ × (Fin d → ℝ) → ℝ} {R : ℝ}
    (hg : ∀ z, R < ‖z‖ → g z = 0) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall 0 R)
    fun z hz => hg z (by rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz)

theorem dX_eq_zero_of_open {d : ℕ} {g : ℝ × (Fin d → ℝ) → ℝ} {U : Set (ℝ × (Fin d → ℝ))}
    (hU : IsOpen U) (hg : ∀ z ∈ U, g z = 0) (i : Fin d) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ U) :
    dX g i z = 0 := by
  have : g =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hz] with y hy using hg y hy
  rw [dX, this.fderiv_eq]
  simp

/-- The spatial derivatives of `f = η · F ∘ split` are Lipschitz in `x`, uniformly in `t`. -/
theorem exists_lip_dX_extMul (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (k : Fin (n + 1)) (hηk : ∀ z, 1 ≤ |z.2 k| → η z = 0) :
    ∃ Lf : ℝ, 0 ≤ Lf ∧ ∀ i t (x y : Fin (n + 1) → ℝ),
      |dX (extMul ψ m η k) i (t, x) - dX (extMul ψ m η k) i (t, y)| ≤ Lf * ‖x - y‖ := by
  have hθ' : 1 / 2 ≤ θ := hθ.le
  have hθ0 : 0 < θ := by linarith
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  set slab : Set (Fin (n + 1) → ℝ) := {x | |x k| ≤ 1}
  have hopen : IsOpen {z : ℝ × (Fin (n + 1) → ℝ) | 1 < |z.2 k|} :=
    isOpen_lt continuous_const (continuous_abs.comp ((continuous_apply k).comp continuous_snd))
  have hfar : IsOpen {z : ℝ × (Fin (n + 1) → ℝ) | R < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  -- bounds for `η` and `D_i η`
  obtain ⟨Bη, Lη, hBη, hLη, hηB, hηL⟩ :=
    exists_bound_lip_of_contDiff hη1 (hasCompactSupport_of_far hηR)
  have hDη : ∀ i, ContDiff ℝ 1 (dX η i) := fun i =>
    (hη.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hDηR : ∀ i z, R < ‖z‖ → dX η i z = 0 := fun i z hz =>
    dX_eq_zero_of_open hfar (fun y hy => hηR y hy) i hz
  have hDηk : ∀ i z, 1 < |z.2 k| → dX η i z = 0 := fun i z hz =>
    dX_eq_zero_of_open hopen (fun y hy => hηk y (le_of_lt hy)) i hz
  choose BD LD hBD hLD hDB hDL using fun i =>
    exists_bound_lip_of_contDiff (hDη i) (hasCompactSupport_of_far (hDηR i))
  obtain ⟨BF, AF, hBF, hAF, hFB, hFL⟩ := extProd_split_bound_lip hm hθ' hH hL hψ1' hψc k
  choose BC AC hBC hAC hCB hCL using fun i => extMulCoef_bound_lip hm hθ' hH hL hψ hψc k i
  set c : Fin (n + 1) → ℝ := fun i => (LD i * BF + BD i * AF) + (Lη * BC i + Bη * AC i)
  have hc : ∀ i, 0 ≤ c i := fun i => by
    have := hLD i; have := hBD i; have := hBC i; have := hAC i
    positivity
  refine ⟨∑ i, c i, Finset.sum_nonneg fun i _ => hc i, fun i t x y => ?_⟩
  have hci : c i ≤ ∑ i, c i := Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ i)
  rw [dX_extMul hm hθ0 hψ1' hψc hψ1 (hη1.differentiable one_ne_zero),
    dX_extMul hm hθ0 hψ1' hψc hψ1 (hη1.differentiable one_ne_zero)]
  have e1 := lip_mul_of_vanish (S := slab) (a := fun x => dX η i (t, x))
    (b := fun x => extProd ψ m (splitMap k (t, x))) (hBD i) hBF (hLD i) hAF
    (fun x hx => hDηk i (t, x) (by simpa [slab] using hx)) (fun x => hDB i (t, x))
    (fun x x' => hDL i t x x') (fun x hx => hFB t x hx) (fun x hx x' hx' => hFL t x x' hx hx')
    x y
  have e2 := lip_mul_of_vanish (S := slab) (a := fun x => η (t, x))
    (b := fun x => extMulCoef ψ m k i (t, x)) hBη (hBC i) hLη (hAC i)
    (fun x hx => hηk (t, x) (by simp only [slab, mem_ofPred_eq, not_le] at hx; exact hx.le))
    (fun x => hηB (t, x)) (fun x x' => hηL t x x') (fun x hx => hCB i t x hx)
    (fun x hx x' hx' => hCL i t x x' hx hx') x y
  rw [← dist_eq_norm]
  have hd := dist_nonneg (x := x) (y := y)
  calc |dX η i (t, x) * extProd ψ m (splitMap k (t, x)) + η (t, x) * extMulCoef ψ m k i (t, x) -
        (dX η i (t, y) * extProd ψ m (splitMap k (t, y)) + η (t, y) * extMulCoef ψ m k i (t, y))|
      ≤ |dX η i (t, x) * extProd ψ m (splitMap k (t, x)) -
          dX η i (t, y) * extProd ψ m (splitMap k (t, y))| +
        |η (t, x) * extMulCoef ψ m k i (t, x) - η (t, y) * extMulCoef ψ m k i (t, y)| := by
        rw [add_sub_add_comm]; exact abs_add_le _ _
    _ ≤ c i * dist x y := by simp only [c]; nlinarith
    _ ≤ (∑ i, c i) * dist x y := mul_le_mul_of_nonneg_right hci hd

/-- **The `W^{1,2}_p` part of Lemma C (localised).** For `u ∈ W^{1,2}_p(Ω)`, `1 ≤ p < ∞`, and
`f = η · (x_k E_ψ m)(t, |x_k|, x′)` with `η` a `C²` cut-off of compact support vanishing on
`{|x_k| ≥ 1}` (`θ > ½`), `u f ∈ W^{1,2}_p(Ω)` with the Leibniz derivatives. -/
theorem isW12pSobolev_mul_extMul (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (k : Fin (n + 1)) (hηk : ∀ z, 1 ≤ |z.2 k| → η z = 0)
    {Ω : Set (ℝ × (Fin (n + 1) → ℝ))} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞)
    {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) :
    IsW12pSobolev p Ω (fun z => u z * extMul ψ m η k z)
      (fun z => ut z * extMul ψ m η k z + u z * dT (extMul ψ m η k) z)
      (fun i z => ux i z * extMul ψ m η k z + u z * dX (extMul ψ m η k) i z)
      (fun i j z => uxx i j z * extMul ψ m η k z + ux i z * dX (extMul ψ m η k) j z +
        (ux j z * dX (extMul ψ m η k) i z + u z * sliceDeriv (dX (extMul ψ m η k) i) j z)) := by
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hf : ContDiff ℝ 1 (extMul ψ m η k) :=
    (hη.of_le (by norm_num)).mul
      ((contDiff_extProd hm hθ hH hL hψ1' hψc hψ1).comp (splitMap k).contDiff)
  obtain ⟨Lf, hLf, hlip⟩ := exists_lip_dX_extMul hm hθ hH hL hψ hψc hψ1 hη hηR k hηk
  exact isW12pSobolev_mul_w2inf hp1 hpt hu hf (R := R)
    (fun z hz => by simp [extMul, hηR z hz]) hLf hlip

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
