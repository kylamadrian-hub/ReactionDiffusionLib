/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ExtMul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The gauge multiplier `η e^{x_k E γ}` on `W^{1,2}_p` (the `W^{1,2}_p` part of Lemma R)

Boundary-straightening argument, Lemma R (exponential gauge `v = e^{φ} w`, `φ = x_k E γ`), localised
by a cut-off `η` as in `ExtMul`: for `θ > ½`, `f = η · exp(F ∘ split)` with
`F(t, r, y) = r E_ψ γ(t, |r|, y)` is `C¹`, compactly supported, with spatial derivatives Lipschitz
in `x` uniformly in `t` (`exists_lip_dX_extExpMul`), so `u f ∈ W^{1,2}_p(Ω)` for every
`u ∈ W^{1,2}_p(Ω)` (`isW12pSobolev_mul_extExpMul`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

/-- `exp` is `e^B`-Lipschitz on `(-∞, B]`. -/
theorem abs_exp_sub_exp_le {a b B : ℝ} (ha : a ≤ B) (hb : b ≤ B) :
    |Real.exp a - Real.exp b| ≤ Real.exp B * |a - b| := by
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp h
      Real.continuous_exp.continuousOn fun x _ => Real.hasDerivAt_exp x
    rw [eq_div_iff (sub_pos.2 h).ne'] at hslope
    rw [abs_sub_comm, ← hslope, abs_mul, abs_of_pos (Real.exp_pos c), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hc.2.le.trans hb)) (abs_nonneg _)
  · subst h; simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp h
      Real.continuous_exp.continuousOn fun x _ => Real.hasDerivAt_exp x
    rw [eq_div_iff (sub_pos.2 h).ne'] at hslope
    rw [← hslope, abs_mul, abs_of_pos (Real.exp_pos c)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hc.2.le.trans ha)) (abs_nonneg _)

/-- Products of bounded Lipschitz functions on a set are bounded and Lipschitz there. -/
theorem lip_mul_on {X : Type*} [PseudoMetricSpace X] {a b : X → ℝ} {S : Set X}
    {Ba La Bb Lb : ℝ} (hBa : 0 ≤ Ba) (hBb : 0 ≤ Bb)
    (haB : ∀ x ∈ S, |a x| ≤ Ba) (haL : ∀ x ∈ S, ∀ y ∈ S, |a x - a y| ≤ La * dist x y)
    (hbB : ∀ x ∈ S, |b x| ≤ Bb) (hbL : ∀ x ∈ S, ∀ y ∈ S, |b x - b y| ≤ Lb * dist x y) :
    (∀ x ∈ S, |a x * b x| ≤ Ba * Bb) ∧
      ∀ x ∈ S, ∀ y ∈ S, |a x * b x - a y * b y| ≤ (La * Bb + Ba * Lb) * dist x y := by
  refine ⟨fun x hx => by
    rw [abs_mul]; exact mul_le_mul (haB x hx) (hbB x hx) (abs_nonneg _) hBa, fun x hx y hy => ?_⟩
  have h1 : a x * b x - a y * b y = a x * (b x - b y) + b y * (a x - a y) := by ring
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have e1 := mul_le_mul (haB x hx) (hbL x hx y hy) (abs_nonneg _) hBa
  have e2 := mul_le_mul (hbB y hy) (haL x hx y hy) (abs_nonneg _) hBb
  nlinarith

variable {n : ℕ} {θ K L H : ℝ} {m ψ : ℝ × (Fin n → ℝ) → ℝ}

/-- The gauge multiplier `η · exp(F ∘ split)`. -/
noncomputable def extExpMul (ψ m : ℝ × (Fin n → ℝ) → ℝ) (η : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (k : Fin (n + 1)) (z : ℝ × (Fin (n + 1) → ℝ)) : ℝ :=
  η z * Real.exp (extProd ψ m (splitMap k z))

theorem dX_extExpMul (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hη : Differentiable ℝ η) (k i : Fin (n + 1)) (z : ℝ × (Fin (n + 1) → ℝ)) :
    dX (extExpMul ψ m η k) i z =
      dX η i z * Real.exp (extProd ψ m (splitMap k z)) +
        η z * (Real.exp (extProd ψ m (splitMap k z)) * extMulCoef ψ m k i z) := by
  have hF := (hasFDerivAt_extProd hm hθ hψ hψc hψ1 (splitMap k z)).comp z
    (splitMap k).hasFDerivAt
  have hE := (Real.hasDerivAt_exp _).comp_hasFDerivAt z hF
  have hprod := (hη z).hasFDerivAt.mul hE
  rw [dX, show extExpMul ψ m η k = η * (Real.exp ∘ (extProd ψ m ∘ splitMap k)) from rfl,
    hprod.fderiv]
  simp [extProdDeriv, extMulCoef, splitMap_apply, dX, dirX]
  ring

/-- The spatial derivatives of `η · exp(F ∘ split)` are Lipschitz in `x`, uniformly in `t`. -/
theorem exists_lip_dX_extExpMul (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (k : Fin (n + 1)) (hηk : ∀ z, 1 ≤ |z.2 k| → η z = 0) :
    ∃ Lf : ℝ, 0 ≤ Lf ∧ ∀ i t (x y : Fin (n + 1) → ℝ),
      |dX (extExpMul ψ m η k) i (t, x) - dX (extExpMul ψ m η k) i (t, y)| ≤ Lf * ‖x - y‖ := by
  have hθ' : 1 / 2 ≤ θ := hθ.le
  have hθ0 : 0 < θ := by linarith
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  set slab : Set (Fin (n + 1) → ℝ) := {x | |x k| ≤ 1}
  have hopen : IsOpen {z : ℝ × (Fin (n + 1) → ℝ) | 1 < |z.2 k|} :=
    isOpen_lt continuous_const (continuous_abs.comp ((continuous_apply k).comp continuous_snd))
  have hfar : IsOpen {z : ℝ × (Fin (n + 1) → ℝ) | R < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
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
  -- `exp ∘ F` on the slab
  set eF : ℝ := Real.exp BF
  have heF : 0 ≤ eF := (Real.exp_pos _).le
  have hEB : ∀ t, ∀ x ∈ slab, |Real.exp (extProd ψ m (splitMap k (t, x)))| ≤ eF := by
    intro t x hx
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hFB t x hx))
  have hEL : ∀ t, ∀ x ∈ slab, ∀ y ∈ slab, |Real.exp (extProd ψ m (splitMap k (t, x))) -
      Real.exp (extProd ψ m (splitMap k (t, y)))| ≤ (eF * AF) * dist x y := by
    intro t x hx y hy
    refine (abs_exp_sub_exp_le ((le_abs_self _).trans (hFB t x hx))
      ((le_abs_self _).trans (hFB t y hy))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hFL t x y hx hy) heF
  set c : Fin (n + 1) → ℝ := fun i =>
    (LD i * eF + BD i * (eF * AF)) + (Lη * (eF * BC i) + Bη * (eF * AF * BC i + eF * AC i))
  have hc : ∀ i, 0 ≤ c i := fun i => by
    have := hLD i; have := hBD i; have := hBC i; have := hAC i
    positivity
  refine ⟨∑ i, c i, Finset.sum_nonneg fun i _ => hc i, fun i t x y => ?_⟩
  have hci : c i ≤ ∑ i, c i := Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ i)
  rw [dX_extExpMul hm hθ0 hψ1' hψc hψ1 (hη1.differentiable one_ne_zero),
    dX_extExpMul hm hθ0 hψ1' hψc hψ1 (hη1.differentiable one_ne_zero)]
  have hprodEC := lip_mul_on (S := slab)
    (a := fun x => Real.exp (extProd ψ m (splitMap k (t, x))))
    (b := fun x => extMulCoef ψ m k i (t, x)) heF (hBC i) (hEB t) (hEL t)
    (fun x hx => hCB i t x hx) (fun x hx x' hx' => hCL i t x x' hx hx')
  have e1 := lip_mul_of_vanish (S := slab) (a := fun x => dX η i (t, x))
    (b := fun x => Real.exp (extProd ψ m (splitMap k (t, x)))) (hBD i) heF (hLD i)
    (mul_nonneg heF hAF) (fun x hx => hDηk i (t, x) (by simpa [slab] using hx))
    (fun x => hDB i (t, x)) (fun x x' => hDL i t x x') (hEB t) (hEL t) x y
  have e2 := lip_mul_of_vanish (S := slab) (a := fun x => η (t, x))
    (b := fun x => Real.exp (extProd ψ m (splitMap k (t, x))) * extMulCoef ψ m k i (t, x))
    hBη (mul_nonneg heF (hBC i)) hLη
    (add_nonneg (mul_nonneg (mul_nonneg heF hAF) (hBC i)) (mul_nonneg heF (hAC i)))
    (fun x hx => hηk (t, x) (by simp only [slab, mem_ofPred_eq, not_le] at hx; exact hx.le))
    (fun x => hηB (t, x)) (fun x x' => hηL t x x') hprodEC.1 hprodEC.2 x y
  rw [← dist_eq_norm]
  have hd := dist_nonneg (x := x) (y := y)
  calc |dX η i (t, x) * Real.exp (extProd ψ m (splitMap k (t, x))) +
        η (t, x) * (Real.exp (extProd ψ m (splitMap k (t, x))) * extMulCoef ψ m k i (t, x)) -
        (dX η i (t, y) * Real.exp (extProd ψ m (splitMap k (t, y))) +
          η (t, y) * (Real.exp (extProd ψ m (splitMap k (t, y))) * extMulCoef ψ m k i (t, y)))|
      ≤ |dX η i (t, x) * Real.exp (extProd ψ m (splitMap k (t, x))) -
          dX η i (t, y) * Real.exp (extProd ψ m (splitMap k (t, y)))| +
        |η (t, x) * (Real.exp (extProd ψ m (splitMap k (t, x))) * extMulCoef ψ m k i (t, x)) -
          η (t, y) * (Real.exp (extProd ψ m (splitMap k (t, y))) *
            extMulCoef ψ m k i (t, y))| := by
        rw [add_sub_add_comm]; exact abs_add_le _ _
    _ ≤ c i * dist x y := by simp only [c]; nlinarith
    _ ≤ (∑ i, c i) * dist x y := mul_le_mul_of_nonneg_right hci hd

/-- **The `W^{1,2}_p` part of Lemma R (localised).** For `u ∈ W^{1,2}_p(Ω)`, `1 ≤ p < ∞`, and
the gauge multiplier `f = η · exp((x_k E_ψ γ)(t, |x_k|, x′))` (`θ > ½`, `η` a `C²` cut-off of
compact support vanishing on `{|x_k| ≥ 1}`), `u f ∈ W^{1,2}_p(Ω)` with the Leibniz derivatives. -/
theorem isW12pSobolev_mul_extExpMul (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (k : Fin (n + 1)) (hηk : ∀ z, 1 ≤ |z.2 k| → η z = 0)
    {Ω : Set (ℝ × (Fin (n + 1) → ℝ))} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞)
    {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) :
    IsW12pSobolev p Ω (fun z => u z * extExpMul ψ m η k z)
      (fun z => ut z * extExpMul ψ m η k z + u z * dT (extExpMul ψ m η k) z)
      (fun i z => ux i z * extExpMul ψ m η k z + u z * dX (extExpMul ψ m η k) i z)
      (fun i j z => uxx i j z * extExpMul ψ m η k z + ux i z * dX (extExpMul ψ m η k) j z +
        (ux j z * dX (extExpMul ψ m η k) i z +
          u z * sliceDeriv (dX (extExpMul ψ m η k) i) j z)) := by
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hf : ContDiff ℝ 1 (extExpMul ψ m η k) :=
    (hη.of_le (by norm_num)).mul (Real.contDiff_exp.comp
      ((contDiff_extProd hm hθ hH hL hψ1' hψc hψ1).comp (splitMap k).contDiff))
  obtain ⟨Lf, hLf, hlip⟩ := exists_lip_dX_extExpMul hm hθ hH hL hψ hψc hψ1 hη hηR k hηk
  exact isW12pSobolev_mul_w2inf hp1 hpt hu hf (R := R)
    (fun z hz => by simp [extExpMul, hηR z hz]) hLf hlip

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
