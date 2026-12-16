/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The Tau Ceti contributors
(TauCeti/Analysis/PDE/Regularity/KrylovSafonov/MeasureEstimate.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.ClassicalCutoff
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.MeasureEstimate
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Topology.Frontier

/-!
# The basic measure estimate of Krylov and Safonov with lower-order terms

Tau Ceti's `TauCeti.PDE.exists_mul_volume_ball_le_volume_setOf_lt_inter_ball` (operators
`aⁱʲ ∂ᵢ∂ⱼ`) for classical supersolutions of `aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c₀ u ≤ f` with small lower-order
terms, `‖b‖ R ≤ ε₁ λ`, `|c₀| R² ≤ ε₁ λ`, and `u ≥ 0`. This is the step of Gilbarg–Trudinger,
Theorem 9.22 (the weak Harnack inequality) where the lower-order terms enter.

The Aleksandrov estimate is used only on the part of the upper contact set of the comparison
function `v` where `‖∇v‖ < 1 / (2R)`
(`TauCeti.PDE.addHaar_ball_le_lintegral_inter_preimage_abs_det_hessianOperator`). There
`‖∇u‖ ≤ A ‖∇g‖ + 1/(2R)` for the barrier `g` and `0 ≤ u ≤ A g`, so the lower-order terms are at
most a constant `ε₁ λ R⁻² K₂` and are absorbed like a small right-hand side. The proof is otherwise
Tau Ceti's.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.exists_mul_volume_ball_le_lot`
-/

public section

noncomputable section

open InnerProductSpace Matrix Metric MeasureTheory Set TauCeti TauCeti.PDE
open scoped ENNReal Gradient RealInnerProductSpace

namespace ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pointwise bound behind the Aleksandrov–Bakelman–Pucci integrand. -/
theorem div_pow_div_le {n : ℕ} {lam d F p q : ℝ} (hn : 0 < n) (hlam : 0 < lam)
    (hd : lam ^ n ≤ d) (hF : F⁻ ≤ p + q) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (F⁻ / n) ^ n / d ≤ (2 / (n * lam)) ^ n * p ^ n + (2 / (n * lam)) ^ n * q ^ n := by
  calc (F⁻ / n) ^ n / d ≤ (F⁻ / n) ^ n / lam ^ n :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hd
    _ = (F⁻ / (n * lam)) ^ n := by rw [← div_pow]; congr 1; field_simp
    _ ≤ (2 / (n * lam) * max p q) ^ n := by
        refine pow_le_pow_left₀ (by positivity) ?_ n
        rw [div_le_iff₀ (by positivity)]
        calc F⁻ ≤ p + q := hF
          _ ≤ 2 * max p q := by linarith [le_max_left p q, le_max_right p q]
          _ = _ := by field_simp
    _ ≤ _ := by
        rw [mul_pow, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total p q with hpq | hpq
        · rw [max_eq_right hpq]; exact le_add_of_nonneg_left (by positivity)
        · rw [max_eq_left hpq]; exact le_add_of_nonneg_right (by positivity)

/-- The operator `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ` applied to `r g - u - C` is
`r (∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ g) - ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ u`. -/
theorem sum_mul_fderiv_fderiv_mul_sub_sub_const (A : Matrix ι ι ℝ)
    {u g : EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι} (hu : ContDiffAt ℝ 2 u y)
    (hg : ContDiffAt ℝ 2 g y) (r C : ℝ) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun z ↦ r * g z - u z - C) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      r * ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) -
        ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) := by
  have hv : (fun z ↦ r * g z - u z - C) = fun z ↦ (-u + r • g) z - C := by
    ext z
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hlin := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := A) (f := -u) hu.neg hg r 0
  rw [sum_mul_fderiv_fderiv_add_fderiv_neg] at hlin
  simp only [map_zero, add_zero] at hlin
  have hD : (fderiv ℝ fun z ↦ (-u + r • g) z - C) = fderiv ℝ (-u + r • g) :=
    funext fun z ↦ fderiv_sub_const C
  rw [hv, hD, hlin]
  ring

omit [DecidableEq ι] in
/-- The Krylov–Safonov barrier `(R⁻² ‖· - c‖² + θ²)^(-β)` is smooth. -/
theorem contDiff_barrier {R θ β : ℝ} (hθ : 0 < θ) (c : EuclideanSpace ℝ ι)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k fun z : EuclideanSpace ℝ ι ↦ ((R ^ 2)⁻¹ * ‖z - c‖ ^ 2 + θ ^ 2) ^ (-β) :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    contDiffAt_rpow_mul_norm_sq_sub_add (by positivity) (by positivity) _

/-- **The Aleksandrov–Bakelman–Pucci estimate on the part of the contact set with small
gradient.** -/
theorem volume_ball_le_setLIntegral_contact_grad {Ω : Set (EuclideanSpace ℝ ι)}
    {v F : EuclideanSpace ℝ ι → ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {m r : ℝ}
    {x : EuclideanSpace ℝ ι} (hΩb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω)
    (hcont : ContinuousOn v (closure Ω)) (hv : ContDiffOn ℝ 2 v Ω)
    (hm : ∀ z ∈ frontier Ω, v z ≤ m) (hx : x ∈ Ω) (hr : r ≤ (v x - m) / diam Ω)
    (ha : ∀ y ∈ upperContactSet v Ω, (a y).PosDef)
    (hF : ∀ y ∈ upperContactSet v Ω, ‖∇ v y‖ < r → F y ≤ ∑ i, ∑ j, a y i j *
      fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :
    volume (ball (0 : EuclideanSpace ℝ ι) r) ≤
      ∫⁻ y in upperContactSet v Ω ∩ ∇ v ⁻¹' ball 0 r,
        ENNReal.ofReal (((F y)⁻ / Fintype.card ι) ^ Fintype.card ι / (a y).det) := by
  have hs : MeasurableSet (upperContactSet v Ω ∩ ∇ v ⁻¹' ball 0 r) :=
    (measurableSet_upperContactSet hΩ (hv.of_le (by norm_num))).inter
      (measurable_gradient v measurableSet_ball)
  refine (addHaar_ball_le_lintegral_inter_preimage_abs_det_hessianOperator volume hΩb hΩ hcont hv
    hm hx hr).trans (setLIntegral_mono' hs fun y hy => ENNReal.ofReal_le_ofReal ?_)
  refine abs_det_le_negPart_div_card_pow_div_det
    (isPositive_neg_hessianOperator_of_mem_upperContactSet hΩ hv hy.1).toLinearMap (ha y hy.1) ?_
  simpa only [ContinuousLinearMap.coe_coe, hessianOperator_single_apply
    (hv.contDiffAt (hΩ.mem_nhds (upperContactSet_subset hy.1)))] using
      hF y hy.1 (mem_ball_zero_iff.1 hy.2)

omit [DecidableEq ι] in
/-- The gradient of the barrier `(σ ‖· - c‖² + ε)^(-β)` is at most `2 σ β ε^(-β-1) ‖x - c‖`. -/
theorem norm_fderiv_barrier_le {σ ε β : ℝ} (hσ : 0 ≤ σ) (hε : 0 < ε) (hβ : 0 ≤ β)
    (c x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ (σ * ‖z - c‖ ^ 2 + ε) ^ (-β)) x‖ ≤
      2 * σ * β * ε ^ (-β - 1) * ‖x - c‖ := by
  set s := σ * ‖x - c‖ ^ 2 + ε
  have hs : ε ≤ s := le_add_of_nonneg_left (by positivity)
  have hs0 : 0 < s := hε.trans_le hs
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ σ * ‖z - c‖ ^ 2 + ε)
      ((2 * σ) • innerSL ℝ (x - c)) x := by
    have h := ((hasStrictFDerivAt_id x).sub_const c).hasFDerivAt.norm_sq
    simp only [id] at h
    refine (h.const_mul σ).add_const ε |>.congr_fderiv ?_
    ext v
    simp
    ring
  have h2 := h1.rpow_const (p := -β) (Or.inl hs0.ne')
  rw [h2.fderiv, norm_smul, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * σ), abs_mul, abs_neg, abs_of_nonneg hβ,
    abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
  have hpow : s ^ (-β - 1) ≤ ε ^ (-β - 1) :=
    Real.rpow_le_rpow_of_nonpos hε hs (by linarith)
  have := norm_nonneg (x - c)
  calc β * s ^ (-β - 1) * (2 * σ * ‖x - c‖)
      ≤ β * ε ^ (-β - 1) * (2 * σ * ‖x - c‖) := by gcongr
    _ = 2 * σ * β * ε ^ (-β - 1) * ‖x - c‖ := by ring

omit [DecidableEq ι] in
/-- `∫_Γ (f⁺)ⁿ ≤ ‖f⁺‖ₙⁿ` over a subset `Γ` of a ball, in `[0, ∞]`. -/
theorem setLIntegral_posPart_pow_le [Nonempty ι] {Γ : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ}
    {c : EuclideanSpace ℝ ι} {R X : ℝ} (hΓ : Γ ⊆ ball c R)
    (hf : eLpNorm (fun x ↦ (f x)⁺) (Fintype.card ι) (volume.restrict (ball c R)) ≤
      ENNReal.ofReal X) (hX : 0 ≤ X) :
    ∫⁻ y in Γ, ENNReal.ofReal ((f y)⁺ ^ Fintype.card ι) ≤ ENNReal.ofReal (X ^ Fintype.card ι) := by
  set N := Fintype.card ι
  refine (lintegral_mono_set hΓ).trans ?_
  have h := lintegral_rpow_enorm_le_rpow_eLpNorm (p := (N : NNReal))
    (by simp [N, Fintype.card_ne_zero]) (μ := volume.restrict (ball c R)) fun x ↦ (f x)⁺
  simp only [NNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.rpow_natCast] at h
  calc ∫⁻ y in ball c R, ENNReal.ofReal ((f y)⁺ ^ N)
      = ∫⁻ y in ball c R, ‖(f y)⁺‖ₑ ^ N := lintegral_congr fun y ↦ by
        rw [Real.eNorm_eq_ofReal (posPart_nonneg _), ENNReal.ofReal_pow (posPart_nonneg _)]
    _ ≤ ENNReal.ofReal X ^ N := h.trans (by gcongr)
    _ = ENNReal.ofReal (X ^ N) := (ENNReal.ofReal_pow hX N).symm

variable [Nonempty ι]

/-- **The barrier inequality inside and outside the small ball.** For `y ∈ B(c, R)`, the barrier
`g = (R⁻² ‖· - c‖² + θ²)^(-β)` with `β = n κ` satisfies `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼg ≥ 0` outside `B(c, θ R)`,
and `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼg ≥ -K₀` inside it, for the explicit constant `K₀` below. -/
theorem neg_indicator_le_mul_sum_mul_fderiv_fderiv_barrier {lam Lam κ R θ A : ℝ}
    {c : EuclideanSpace ℝ ι} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : UniformlyEllipticOn (ball c R) a lam Lam) (hLam : Lam ≤ κ * lam) (hκ : 0 < κ)
    (hR : 0 < R) (hθ : 0 < θ) (hA : 0 ≤ A) {y : EuclideanSpace ℝ ι} (hy : y ∈ ball c R) :
    -(ball c (θ * R)).indicator (fun _ ↦ A * (2 * (R ^ 2)⁻¹ * (Fintype.card ι * κ) *
        (θ ^ 2) ^ (-(Fintype.card ι * κ) - 1) * (Fintype.card ι * κ * lam))) y ≤
      A * ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ fun z : EuclideanSpace ℝ ι ↦
        ((R ^ 2)⁻¹ * ‖z - c‖ ^ 2 + θ ^ 2) ^ (-(Fintype.card ι * κ))) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hlam := ha.pos
  have htr : (a y).trace ≤ n * κ * lam := by
    calc (a y).trace ≤ n * Lam := ha.trace_le hy
      _ ≤ n * (κ * lam) := mul_le_mul_of_nonneg_left hLam hn.le
      _ = n * κ * lam := by ring
  by_cases hyθ : y ∈ ball c (θ * R)
  · rw [indicator_of_mem hyθ, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_mul_le_sum_mul_fderiv_fderiv_rpow_mul_norm_sq_sub_add
      (by positivity) (by positivity) (by positivity) (ha.quadraticForm_nonneg hy) htr
      (by positivity)) hA
  · rw [indicator_of_notMem hyθ, neg_zero]
    refine mul_nonneg hA (sum_mul_fderiv_fderiv_rpow_mul_norm_sq_sub_add_nonneg (by positivity)
      (by positivity) (by positivity) hlam.le (ha.lower_bound hy) (by nlinarith) ?_)
    have hd : θ * R ≤ ‖y - c‖ := by simpa [mem_ball, dist_eq_norm] using hyθ
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul hd hd (by positivity) (norm_nonneg _)]

/-- **The Aleksandrov–Bakelman–Pucci estimate with a split right-hand side.** Let `Ω ⊆ B(c, R)` be
open, let `v x₀ ≥ 1` at some `x₀ ∈ Ω`, and suppose that `v` satisfies the Aleksandrov–Bakelman–Pucci
estimate `|B(0, v x₀ / diam Ω)| ≤ ∫_{Γ⁺} (F⁻ / n)ⁿ / det a` over its upper contact set `Γ⁺`. If on
`Ω` the matrices `a` have `det a ≥ λⁿ` and `F⁻ ≤ p + q 1_B` with `p ≥ 0` and `q ≥ 0`, then
`|B(0, 1 / (2 R))| ≤ (2 / (n λ))ⁿ (∫_{Γ⁺} pⁿ + qⁿ |B ∩ Γ⁺|)`. -/
theorem volume_ball_le_of_contactPart {Ω Γ B : Set (EuclideanSpace ℝ ι)}
    {F p : EuclideanSpace ℝ ι → ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam q R : ℝ}
    (hΩ : IsOpen Ω) (hΓΩ : Γ ⊆ Ω) (hlam : 0 < lam)
    (ha : ∀ y ∈ Ω, lam ^ Fintype.card ι ≤ (a y).det)
    (hFp : ∀ y ∈ Ω, (F y)⁻ ≤ p y + B.indicator (fun _ ↦ q) y)
    (hp : ∀ y, 0 ≤ p y) (hq : 0 ≤ q) (hB : MeasurableSet B)
    (hABP : volume (ball (0 : EuclideanSpace ℝ ι) (1 / (2 * R))) ≤
      ∫⁻ y in Γ,
        ENNReal.ofReal (((F y)⁻ / Fintype.card ι) ^ Fintype.card ι / (a y).det)) :
    volume (ball (0 : EuclideanSpace ℝ ι) (1 / (2 * R))) ≤
      ENNReal.ofReal ((2 / (Fintype.card ι * lam)) ^ Fintype.card ι) *
          (∫⁻ y in Γ, ENNReal.ofReal (p y ^ Fintype.card ι)) +
        ENNReal.ofReal ((2 / (Fintype.card ι * lam)) ^ Fintype.card ι * q ^ Fintype.card ι) *
          volume (B ∩ Γ) := by
  set N := Fintype.card ι
  set c₁ : ℝ := (2 / (N * lam)) ^ N
  -- Split the integrand into the `p` part and the part carried by `B`, at almost every point of
  -- the contact set, all of which lie in `Ω`.
  have hpt : ∀ᵐ y ∂volume.restrict Γ,
      ENNReal.ofReal (((F y)⁻ / N) ^ N / (a y).det) ≤
        ENNReal.ofReal c₁ * ENNReal.ofReal (p y ^ N) +
          B.indicator (fun _ ↦ ENNReal.ofReal (c₁ * q ^ N)) y := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hΓΩ
      (ae_restrict_mem hΩ.measurableSet)] with y hy
    have h := div_pow_div_le Fintype.card_pos hlam (ha y hy) (hFp y hy) (hp y)
      (indicator_nonneg (fun _ _ ↦ hq) y)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans
      (add_le_add_right ?_ _))
    by_cases hyB : y ∈ B
    · simp only [indicator_of_mem hyB]
      exact le_rfl
    · simp [indicator_of_notMem hyB, Fintype.card_ne_zero]
  refine hABP.trans ((lintegral_mono_ae hpt).trans_eq ?_)
  rw [lintegral_add_right _ (measurable_const.indicator hB), lintegral_indicator_const hB,
    Measure.restrict_apply hB, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

omit [DecidableEq ι] in
/-- **The conclusion of the measure estimate.** If `|B(0, 1 / (2 R))|` is bounded by
`c₁ ∫_Γ (f⁺)ⁿ + c₁ qⁿ |S|` with `Γ ⊆ B(c, R)`, `c₁ = (2 / (n λ))ⁿ`, `2 q / (n λ) = K₁ / R²` and
`R ‖f⁺‖_{Lⁿ(B(c, R))} ≤ ε₀ λ` for the threshold `ε₀ = n (ω / 2)^{1/n} / 4`, `ω = |B(0, 1)|`, then
`|S|` is at least the fraction `1 / (2ⁿ⁺¹ K₁ⁿ θⁿ)` of `|B(c, θ R)|`. -/
theorem ofReal_mul_volume_ball_le_of_volume_ball_le {Γ S : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} {c : EuclideanSpace ℝ ι} {lam q R θ K₁ : ℝ} (hlam : 0 < lam)
    (hR : 0 < R) (hθ : 0 < θ) (hK₁ : 0 < K₁) (hS : volume S ≠ ∞)
    (hq0 : 0 ≤ q) (hq : 2 / (Fintype.card ι * lam) * q = K₁ * (R ^ 2)⁻¹)
    (h1 : ∫⁻ y in Γ, ENNReal.ofReal ((f y)⁺ ^ Fintype.card ι) ≤
      ENNReal.ofReal ((Fintype.card ι *
        ((volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal / 2) ^ (Fintype.card ι : ℝ)⁻¹ / 4 *
          lam / R) ^ Fintype.card ι))
    (h : volume (ball (0 : EuclideanSpace ℝ ι) (1 / (2 * R))) ≤
      ENNReal.ofReal ((2 / (Fintype.card ι * lam)) ^ Fintype.card ι) *
          (∫⁻ y in Γ, ENNReal.ofReal ((f y)⁺ ^ Fintype.card ι)) +
        ENNReal.ofReal ((2 / (Fintype.card ι * lam)) ^ Fintype.card ι * q ^ Fintype.card ι) *
          volume S) :
    ENNReal.ofReal (1 / (2 ^ (Fintype.card ι + 1) * K₁ ^ Fintype.card ι * θ ^ Fintype.card ι)) *
      volume (ball c (θ * R)) ≤ volume S := by
  set N := Fintype.card ι
  set n : ℝ := (N : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set ω := (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set B := n * (ω / 2) ^ n⁻¹ / 4 * lam / R
  have hvol (z : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
      volume (ball z r) = ENNReal.ofReal (r ^ N * ω) := by
    rw [Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hkey : volume (ball (0 : EuclideanSpace ℝ ι) (1 / (2 * R))) ≤
      ENNReal.ofReal ((2 / (n * lam)) ^ N) * ENNReal.ofReal (B ^ N) +
        ENNReal.ofReal ((2 / (n * lam)) ^ N * q ^ N) * volume S :=
    h.trans (by gcongr)
  rw [hvol _ (by positivity)] at hkey
  -- Pass to real numbers.
  have hreal := ENNReal.toReal_mono (by finiteness) hkey
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
  rw [hvol _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have e1 : (2 / (n * lam)) ^ N * B ^ N = (1 / (2 * R)) ^ N * ω / 2 := by
    have : 2 / (n * lam) * B = (ω / 2) ^ n⁻¹ * (1 / (2 * R)) := by
      simp only [B]
      field_simp
      ring
    rw [← mul_pow, this, mul_pow, Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero]
    ring
  have e3 : 1 / (2 ^ (N + 1) * K₁ ^ N * θ ^ N) * ((θ * R) ^ N * ω) * (K₁ * (R ^ 2)⁻¹) ^ N =
      (1 / (2 * R)) ^ N * ω / 2 := by
    simp only [one_div, mul_pow, inv_pow, ← pow_mul, pow_succ]
    field_simp
    ring
  rw [e1, ← mul_pow, hq] at hreal
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (K₁ * (R ^ 2)⁻¹) ^ N)
  rw [e3]
  linarith


/-- Real arithmetic behind the absorption of the lower-order terms. -/
theorem le_posPart_add_of_lot {S d cu f β D K' R ε lam γ₀ Mg : ℝ} (hR : 0 < R)
    (hs : S + d + cu ≤ f) (hd : |d| ≤ β * D) (hD : D ≤ K' / R) (hβ : 0 ≤ β)
    (hβR : β * R ≤ ε * lam) (hcu : |cu| ≤ γ₀ * Mg) (hMg : 0 ≤ Mg) (hγR : γ₀ * R ^ 2 ≤ ε * lam)
    (hK' : 0 ≤ K') :
    S ≤ f⁺ + ε * lam * (R ^ 2)⁻¹ * (K' + Mg) := by
  have h1 : β * D ≤ ε * lam * (R ^ 2)⁻¹ * K' := by
    calc β * D ≤ β * (K' / R) := mul_le_mul_of_nonneg_left hD hβ
      _ = (β * R) * (K' * (R ^ 2)⁻¹) := by field_simp
      _ ≤ (ε * lam) * (K' * (R ^ 2)⁻¹) := by gcongr
      _ = ε * lam * (R ^ 2)⁻¹ * K' := by ring
  have h2 : γ₀ * Mg ≤ ε * lam * (R ^ 2)⁻¹ * Mg := by
    calc γ₀ * Mg = (γ₀ * R ^ 2) * ((R ^ 2)⁻¹ * Mg) := by field_simp
      _ ≤ (ε * lam) * ((R ^ 2)⁻¹ * Mg) := by gcongr
      _ = ε * lam * (R ^ 2)⁻¹ * Mg := by ring
  linarith [neg_le_abs d, neg_le_abs cu, le_posPart f]

omit [DecidableEq ι] [Nonempty ι] in
/-- The `Lⁿ` part of the right-hand side with the lower-order constant `L` added. -/
theorem setLIntegral_posPart_add_pow_le {Γ : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} {L X V : ℝ} (hL : 0 ≤ L) (hX : 0 ≤ X) (hV : 0 ≤ V)
    (hf : ∫⁻ y in Γ, ENNReal.ofReal ((f y)⁺ ^ Fintype.card ι) ≤
      ENNReal.ofReal (X ^ Fintype.card ι))
    (hΓ : volume Γ ≤ ENNReal.ofReal V) :
    ∫⁻ y in Γ, ENNReal.ofReal (((f y)⁺ + L)⁺ ^ Fintype.card ι) ≤
      ENNReal.ofReal (2 ^ Fintype.card ι * X ^ Fintype.card ι +
        2 ^ Fintype.card ι * L ^ Fintype.card ι * V) := by
  set N := Fintype.card ι
  have hpt : ∀ y, ENNReal.ofReal (((f y)⁺ + L)⁺ ^ N) ≤
      ENNReal.ofReal (2 ^ N) * ENNReal.ofReal ((f y)⁺ ^ N) + ENNReal.ofReal (2 ^ N * L ^ N) := by
    intro y
    set P := (f y)⁺ with hP
    have hp0 : 0 ≤ P := posPart_nonneg (f y)
    rw [posPart_eq_self.2 (add_nonneg hp0 hL), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (P + L) ^ N ≤ (2 * max P L) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [le_max_left P L, le_max_right P L]) N
      _ = 2 ^ N * max P L ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (P ^ N + L ^ N) := by
          gcongr
          rcases le_total P L with h' | h'
          · rw [max_eq_right h']; linarith [pow_nonneg hp0 N]
          · rw [max_eq_left h']; linarith [pow_nonneg hL N]
      _ = 2 ^ N * P ^ N + 2 ^ N * L ^ N := by ring
  have hc : Measurable fun _ : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (2 ^ N * L ^ N) :=
    measurable_const
  calc ∫⁻ y in Γ, ENNReal.ofReal (((f y)⁺ + L)⁺ ^ N)
      ≤ ∫⁻ y in Γ, (ENNReal.ofReal (2 ^ N) * ENNReal.ofReal ((f y)⁺ ^ N) +
          ENNReal.ofReal (2 ^ N * L ^ N)) := lintegral_mono fun y ↦ hpt y
    _ = ENNReal.ofReal (2 ^ N) * (∫⁻ y in Γ, ENNReal.ofReal ((f y)⁺ ^ N)) +
          ENNReal.ofReal (2 ^ N * L ^ N) * volume Γ := by
        rw [lintegral_add_right _ hc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_const]
    _ ≤ ENNReal.ofReal (2 ^ N) * ENNReal.ofReal (X ^ N) +
          ENNReal.ofReal (2 ^ N * L ^ N) * ENNReal.ofReal V := by gcongr
    _ = ENNReal.ofReal (2 ^ N * X ^ N + 2 ^ N * L ^ N * V) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The choice of the thresholds: `2ⁿ (Y/8)ⁿ + 2ⁿ Lⁿ Rⁿ ω ≤ Yⁿ` when `L R = Y / (8 (ω + 1))`. -/
theorem two_pow_mul_add_le {N : ℕ} (hN : N ≠ 0) {Y L R ω : ℝ} (hY : 0 < Y) (hω : 0 < ω)
    (hLR : L * R = Y / (8 * (ω + 1))) :
    2 ^ N * (Y / 8) ^ N + 2 ^ N * L ^ N * (R ^ N * ω) ≤ Y ^ N := by
  have e1 : 2 ^ N * (Y / 8) ^ N = (Y / 4) ^ N := by rw [← mul_pow]; congr 1; ring
  have hω1 : ω ≤ (ω + 1) ^ N := by
    calc ω ≤ ω + 1 := by linarith
      _ ≤ (ω + 1) ^ N := le_self_pow₀ (by linarith) hN
  have e3 : 2 ^ N * L ^ N * (R ^ N * ω) ≤ (Y / 4) ^ N := by
    have : 2 ^ N * L ^ N * (R ^ N * ω) = (Y / 4) ^ N * (ω / (ω + 1) ^ N) := by
      rw [show 2 ^ N * L ^ N * (R ^ N * ω) = (2 * (L * R)) ^ N * ω by ring, hLR,
        show 2 * (Y / (8 * (ω + 1))) = Y / 4 / (ω + 1) by field_simp; ring, div_pow]
      ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hω1)
  have h4 : (2 : ℝ) ≤ 4 ^ N := by
    calc (2 : ℝ) ≤ 4 := by norm_num
      _ ≤ 4 ^ N := le_self_pow₀ (by norm_num) hN
  have e4 : 2 * (Y / 4) ^ N ≤ Y ^ N := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc 2 * Y ^ N ≤ 4 ^ N * Y ^ N := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Y ^ N * 4 ^ N := mul_comm _ _
  linarith

omit [DecidableEq ι] [Nonempty ι] in
/-- The gradient of `u = A g - v - C` is at most `A ‖Dg‖ + ‖Dv‖`. -/
theorem norm_fderiv_le_of_sub {u g v : EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι}
    {A C r G : ℝ} (hA : 0 ≤ A) (hv : v = fun z ↦ A * g z - u z - C)
    (hud : DifferentiableAt ℝ u y) (hgd : DifferentiableAt ℝ g y)
    (hnv : ‖∇ v y‖ < r) (hng : ‖fderiv ℝ g y‖ ≤ G) :
    ‖fderiv ℝ u y‖ ≤ A * G + r := by
  have hvfd : fderiv ℝ v y = A • fderiv ℝ g y - fderiv ℝ u y := by
    rw [hv, fderiv_sub_const, fderiv_fun_sub (hgd.const_mul A) hud, fderiv_const_mul hgd]
  have hnv' : ‖fderiv ℝ v y‖ < r := by
    have : ‖∇ v y‖ = ‖fderiv ℝ v y‖ := by
      rw [gradient]
      exact LinearIsometryEquiv.norm_map _ _
    rwa [← this]
  have e1 : fderiv ℝ u y = A • fderiv ℝ g y - fderiv ℝ v y := by rw [hvfd]; abel
  rw [e1]
  calc ‖A • fderiv ℝ g y - fderiv ℝ v y‖ ≤ ‖A • fderiv ℝ g y‖ + ‖fderiv ℝ v y‖ := norm_sub_le _ _
    _ ≤ A * G + r := by
        rw [norm_smul, Real.norm_of_nonneg hA]
        gcongr

omit [DecidableEq ι] [Nonempty ι] in
/-- On `B(c, R)`, the gradient of the barrier `(R⁻² ‖· - c‖² + θ²)^(-e)` is at most
`2 e (θ²)^(-e-1) / R`. -/
theorem norm_fderiv_barrier_le_div {R θ e : ℝ} (hR : 0 < R) (hθ : 0 < θ) (he : 0 ≤ e)
    {c y : EuclideanSpace ℝ ι} (hy : y ∈ ball c R) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ ((R ^ 2)⁻¹ * ‖z - c‖ ^ 2 + θ ^ 2) ^ (-e)) y‖ ≤
      2 * e * (θ ^ 2) ^ (-e - 1) / R := by
  have h := norm_fderiv_barrier_le (σ := (R ^ 2)⁻¹) (ε := θ ^ 2) (β := e) (by positivity)
    (by positivity) he c y
  have hyc : ‖y - c‖ ≤ R := (mem_ball_iff_norm.1 hy).le
  refine h.trans ?_
  calc 2 * (R ^ 2)⁻¹ * e * (θ ^ 2) ^ (-e - 1) * ‖y - c‖
      ≤ 2 * (R ^ 2)⁻¹ * e * (θ ^ 2) ^ (-e - 1) * R := by gcongr
    _ = 2 * e * (θ ^ 2) ^ (-e - 1) / R := by field_simp

/-- **The basic measure estimate of Krylov and Safonov with lower-order terms.** Let `θ > 0`,
`0 < τ < 1` and `κ > 0`. There are constants `M, μ, ε₀, ε₁ > 0`, depending only on the dimension,
`κ`, `θ` and `τ`, with the following property. Let `R > 0`, let `a` be symmetric and uniformly
elliptic on `B(c, R)` with `λ ≤ Λ ≤ κ λ`, `‖b‖ ≤ β`, `|c₀| ≤ γ₀` there with `β R ≤ ε₁ λ`,
`γ₀ R² ≤ ε₁ λ`, and let `u ≥ 0` be continuous on `closedBall c R`, `C²` in `B(c, R)`, with
`aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c₀ u ≤ f` there and `R ‖f⁺‖_{Lⁿ(B(c, R))} ≤ ε₀ λ`. If `u ≤ 1` somewhere in
`B(c, τ R)`, then `μ |B(c, θ R)| ≤ |{u < M} ∩ B(c, θ R)|`. -/
theorem exists_mul_volume_ball_le_lot {κ θ τ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hτ₀ : 0 < τ)
    (hτ : τ < 1) :
    ∃ M μ ε₀ ε₁ : ℝ, 0 < M ∧ 0 < μ ∧ 0 < ε₀ ∧ 0 < ε₁ ∧
      ∀ ⦃lam Lam R β γ₀ : ℝ⦄ ⦃c : EuclideanSpace ℝ ι⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
        ⦃b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄ ⦃c₀ u f : EuclideanSpace ℝ ι → ℝ⦄,
        0 < R → UniformlyEllipticOn (ball c R) a lam Lam → Lam ≤ κ * lam →
        (∀ x ∈ ball c R, (a x).IsSymm) →
        (∀ x ∈ ball c R, ‖b x‖ ≤ β) → (∀ x ∈ ball c R, |c₀ x| ≤ γ₀) →
        β * R ≤ ε₁ * lam → γ₀ * R ^ 2 ≤ ε₁ * lam →
        ContinuousOn u (closedBall c R) → ContDiffOn ℝ 2 u (ball c R) →
        (∀ x ∈ closedBall c R, 0 ≤ u x) →
        (∀ x ∈ ball c R, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) + c₀ x * u x ≤ f x) →
        ENNReal.ofReal R * eLpNorm (fun x ↦ (f x)⁺) (Fintype.card ι)
          (volume.restrict (ball c R)) ≤ ENNReal.ofReal (ε₀ * lam) →
        (∃ x ∈ ball c (τ * R), u x ≤ 1) →
        ENNReal.ofReal μ * volume (ball c (θ * R)) ≤
          volume ({x | u x < M} ∩ ball c (θ * R)) := by
  set N := Fintype.card ι
  set n : ℝ := (N : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set e : ℝ := n * κ
  have he : 0 < e := by positivity
  have hG : (1 ^ 2 + θ ^ 2) ^ (-e) < (τ ^ 2 + θ ^ 2) ^ (-e) :=
    Real.rpow_lt_rpow_of_neg (by positivity) (by nlinarith) (by nlinarith)
  set A := 2 / ((τ ^ 2 + θ ^ 2) ^ (-e) - (1 ^ 2 + θ ^ 2) ^ (-e))
  have hA : 0 < A := div_pos two_pos (sub_pos.2 hG)
  have hAG : A * ((τ ^ 2 + θ ^ 2) ^ (-e) - (1 ^ 2 + θ ^ 2) ^ (-e)) = 2 :=
    div_mul_cancel₀ _ (sub_pos.2 hG).ne'
  set ω := (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set Mg : ℝ := A * (θ ^ 2) ^ (-e)
  have hMg : 0 < Mg := by positivity
  set Cg : ℝ := 2 * e * (θ ^ 2) ^ (-e - 1)
  have hCg : 0 < Cg := by positivity
  set K₂ : ℝ := A * Cg + 1 / 2 + Mg
  have hK₂ : 0 < K₂ := by positivity
  set ε₀' : ℝ := n * (ω / 2) ^ n⁻¹ / 4
  have hε₀' : 0 < ε₀' := by positivity
  refine ⟨Mg, 1 / (2 ^ (N + 1) * (4 * A * e * κ * (θ ^ 2) ^ (-e - 1)) ^ N * θ ^ N), ε₀' / 8,
    ε₀' / (8 * K₂ * (ω + 1)), hMg, by positivity, by positivity, by positivity, ?_⟩
  intro lam Lam R β γ₀ c a b c₀ u f hR ha hLam hsymm hb hc₀ hbR hcR hcont hu hnonneg hsuper hf
    ⟨x₀, hx₀, hux₀⟩
  have hlam := ha.pos
  set ε₁ := ε₀' / (8 * K₂ * (ω + 1))
  set g : EuclideanSpace ℝ ι → ℝ := fun y ↦ ((R ^ 2)⁻¹ * ‖y - c‖ ^ 2 + θ ^ 2) ^ (-e)
  set g₁ : ℝ := (1 ^ 2 + θ ^ 2) ^ (-e)
  have hg₁ : 0 < g₁ := by positivity
  set v : EuclideanSpace ℝ ι → ℝ := fun y ↦ A * g y - u y - A * g₁ with hvdef
  have hgG (y : EuclideanSpace ℝ ι) : g y = ((‖y - c‖ / R) ^ 2 + θ ^ 2) ^ (-e) := by
    simp only [g, div_pow, inv_mul_eq_div]
  have hgc : ContDiff ℝ 2 g := contDiff_barrier hθ c
  have hvc : ContinuousOn v (closedBall c R) :=
    ((continuous_const.mul hgc.continuous).continuousOn.sub hcont).sub continuousOn_const
  have hvs (z : EuclideanSpace ℝ ι) (hz : z ∈ sphere c R) : v z ≤ 0 := by
    simp only [v]
    rw [hgG, mem_sphere_iff_norm.1 hz, div_self hR.ne']
    linarith [hnonneg z (sphere_subset_closedBall hz)]
  set Ω' := ball c R ∩ v ⁻¹' Ioi 0
  have hΩ' : IsOpen Ω' :=
    (hvc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have hvcl : ContinuousOn v (closure Ω') :=
    hvc.mono ((closure_mono inter_subset_left).trans closure_ball_subset_closedBall)
  have hfront (z : EuclideanSpace ℝ ι) (hz : z ∈ frontier Ω') : v z ≤ 0 :=
    le_of_mem_frontier_inter_preimage_Ioi isOpen_ball (hvc.mono ball_subset_closedBall)
      (fun y hy ↦ hvs y (frontier_ball_subset_sphere hy)) hz
  have hgx₀ : (τ ^ 2 + θ ^ 2) ^ (-e) ≤ g x₀ := by
    have : ‖x₀ - c‖ / R ≤ τ := (div_le_iff₀ hR).2 (mem_ball_iff_norm.1 hx₀).le
    exact hgG x₀ ▸ Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by nlinarith)
  have hvx₀ : 1 ≤ v x₀ := by
    simp only [v]
    nlinarith [mul_le_mul_of_nonneg_left hgx₀ hA.le]
  have hx₀Ω' : x₀ ∈ Ω' :=
    ⟨ball_subset_ball (by nlinarith) hx₀, mem_preimage.2 (mem_Ioi.2 (zero_lt_one.trans_le hvx₀))⟩
  have hdiam0 : 0 < diam Ω' := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ' x₀ hx₀Ω'
    calc 0 < 2 * ε := by positivity
      _ = diam (ball x₀ ε) := (Metric.diam_ball_eq x₀ hε.le).symm
      _ ≤ diam Ω' := diam_mono hball (isBounded_ball.subset inter_subset_left)
  have hdiam : diam Ω' ≤ 2 * R :=
    (diam_mono inter_subset_left isBounded_ball).trans (diam_ball hR.le)
  have hrad : 1 / (2 * R) ≤ (v x₀ - 0) / diam Ω' := by
    rw [sub_zero, div_le_div_iff₀ (by positivity) hdiam0]
    nlinarith
  set Γ := upperContactSet v Ω' ∩ ∇ v ⁻¹' ball 0 (1 / (2 * R))
  have hΓΩ : Γ ⊆ Ω' := inter_subset_left.trans upperContactSet_subset
  set L : ℝ := ε₁ * lam * (R ^ 2)⁻¹ * K₂
  have hL : 0 ≤ L := by positivity
  have hgle (y : EuclideanSpace ℝ ι) : A * g y ≤ Mg := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left (by positivity))
      (by linarith)) hA.le
  -- On `Γ`, the operator applied to `v` is at least `A aⁱʲ ∂ᵢ∂ⱼg - f⁺ - L`.
  have hF : ∀ y ∈ upperContactSet v Ω', ‖∇ v y‖ < 1 / (2 * R) →
      A * ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) - ((f y)⁺ + L) ≤ ∑ i, ∑ j, a y i j *
          fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro y hy hgrad
    have hyΩ := upperContactSet_subset hy
    have hyB : y ∈ ball c R := hyΩ.1
    have hvy : 0 < v y := hyΩ.2
    have hu' : ContDiffAt ℝ 2 u y := hu.contDiffAt (isOpen_ball.mem_nhds hyB)
    have hg' : ContDiffAt ℝ 2 g y := hgc.contDiffAt
    rw [sum_mul_fderiv_fderiv_mul_sub_sub_const (a y) hu' hg' A (A * g₁)]
    have hnu := norm_fderiv_le_of_sub hA.le hvdef (hu'.differentiableAt (by norm_num))
      (hg'.differentiableAt (by norm_num)) hgrad
      (norm_fderiv_barrier_le_div hR hθ he.le hyB)
    have hnu' : ‖fderiv ℝ u y‖ ≤ (A * Cg + 1 / 2) / R := by
      refine hnu.trans_eq ?_
      simp only [Cg]
      field_simp
    have hdrift := (abs_sum_mul_fderiv_single_le (b y) (fderiv ℝ u y)).trans
      (mul_le_mul_of_nonneg_right (hb y hyB) (norm_nonneg _))
    have huy0 : 0 ≤ u y := hnonneg y (ball_subset_closedBall hyB)
    have huyM : u y ≤ Mg := by
      have : u y < A * g y - A * g₁ := by simp only [v] at hvy; linarith
      linarith [hgle y, mul_pos hA hg₁]
    have hcu : |c₀ y * u y| ≤ γ₀ * Mg := by
      rw [abs_mul, abs_of_nonneg huy0]
      exact mul_le_mul (hc₀ y hyB) huyM huy0 ((abs_nonneg _).trans (hc₀ y hyB))
    have hfin := le_posPart_add_of_lot hR (hsuper y hyB) hdrift hnu'
      ((norm_nonneg _).trans (hb y hyB)) hbR hcu hMg.le hcR (by positivity)
    have hLeq : L = ε₁ * lam * (R ^ 2)⁻¹ * (A * Cg + 1 / 2 + Mg) := rfl
    linarith
  have hABP := volume_ball_le_setLIntegral_contact_grad (a := a)
    (isBounded_ball.subset inter_subset_left) hΩ' hvcl
    (((contDiff_const.mul hgc).contDiffOn.sub (hu.mono inter_subset_left)).sub contDiffOn_const)
    hfront hx₀Ω' hrad
    (fun y hy ↦ ha.posDef (upperContactSet_subset hy).1 (hsymm _ (upperContactSet_subset hy).1))
    hF
  set K := A * (2 * (R ^ 2)⁻¹ * e * (θ ^ 2) ^ (-e - 1) * (n * κ * lam))
  have hK : 0 ≤ K := by positivity
  have h := volume_ball_le_of_contactPart (Ω := Ω') (Γ := Γ) (B := ball c (θ * R))
    (p := fun y ↦ (f y)⁺ + L) (a := a) (q := K) hΩ' hΓΩ hlam
    (fun y hy ↦ ha.pow_card_le_det hy.1 (hsymm _ hy.1))
    (fun y hy ↦ sup_le (by linarith [le_posPart (f y),
      neg_indicator_le_mul_sum_mul_fderiv_fderiv_barrier ha hLam hκ hR hθ hA.le hy.1])
      (add_nonneg (add_nonneg (posPart_nonneg _) hL) (indicator_nonneg (fun _ _ ↦ hK) _)))
    (fun y ↦ add_nonneg (posPart_nonneg _) hL) hK measurableSet_ball hABP
  -- On the contact set `v > 0`, so `u < A g ≤ M`.
  have hS : ball c (θ * R) ∩ Γ ⊆ {x | u x < Mg} ∩ ball c (θ * R) := by
    rintro y ⟨hyθ, hy⟩
    have hv : 0 < v y := (hΓΩ hy).2
    simp only [v] at hv
    exact ⟨(by nlinarith [hgle y, mul_pos hA hg₁] : u y < _), hyθ⟩
  -- The `Lⁿ` bound for `f⁺ + L` on `Γ`.
  set Y : ℝ := ε₀' * lam / R
  have hY : 0 < Y := by positivity
  have hfY : eLpNorm (fun x ↦ (f x)⁺) N (volume.restrict (ball c R)) ≤
      ENNReal.ofReal (Y / 8) := by
    rw [show Y / 8 = ε₀' / 8 * lam / R by simp only [Y]; ring, ENNReal.ofReal_div_of_pos hR,
      ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hR)) (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact hf
  have hΓB : Γ ⊆ ball c R := hΓΩ.trans inter_subset_left
  have hf1 := setLIntegral_posPart_pow_le hΓB hfY (by positivity)
  have hvolΓ : volume Γ ≤ ENNReal.ofReal (R ^ N * ω) := by
    refine (measure_mono hΓB).trans_eq ?_
    rw [Measure.addHaar_ball_of_pos _ _ hR, finrank_euclideanSpace,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hLR : L * R = Y / (8 * (ω + 1)) := by
    simp only [L, Y, ε₁]; field_simp
  have h1 : ∫⁻ y in Γ, ENNReal.ofReal (((f y)⁺ + L)⁺ ^ N) ≤ ENNReal.ofReal (Y ^ N) :=
    (setLIntegral_posPart_add_pow_le hL (by positivity) (by positivity) hf1 hvolΓ).trans
      (ENNReal.ofReal_le_ofReal (two_pow_mul_add_le Fintype.card_ne_zero hY hω hLR))
  have h' : volume (ball (0 : EuclideanSpace ℝ ι) (1 / (2 * R))) ≤
      ENNReal.ofReal ((2 / (N * lam)) ^ N) *
          (∫⁻ y in Γ, ENNReal.ofReal (((f y)⁺ + L)⁺ ^ N)) +
        ENNReal.ofReal ((2 / (N * lam)) ^ N * K ^ N) *
          volume ({x | u x < Mg} ∩ ball c (θ * R)) := by
    refine h.trans (add_le_add (le_of_eq ?_) (by gcongr))
    congr 1
    refine lintegral_congr fun y ↦ ?_
    rw [posPart_eq_self.2 (add_nonneg (posPart_nonneg _) hL)]
  refine ofReal_mul_volume_ball_le_of_volume_ball_le (Γ := Γ) (f := fun y ↦ (f y)⁺ + L)
    hlam hR hθ (by positivity) ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    hK ?_ ?_ h'
  · simp only [K, e, n, N]
    field_simp
    ring
  · simpa only [Y] using h1

end ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

end
