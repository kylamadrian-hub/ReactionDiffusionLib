/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The Tau Ceti contributors
(TauCeti/Analysis/PDE/Regularity/KrylovSafonov/LocalMaximumPrinciple.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.ClassicalCutoff
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The local maximum principle for classical subsolutions with lower-order terms

Gilbarg–Trudinger, Theorem 9.20, for `C²` functions: if `aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c₀ u ≥ f` in
`B = B(c, R)` with `λ ‖ξ‖² ≤ ξᵀ a ξ`, `|ηᵀ a ξ| ≤ Λ ‖η‖ ‖ξ‖`, `‖b‖ ≤ β`, `|c₀| ≤ γ₀` and
`Λ + β R + γ₀ R² ≤ κ λ`, then for every `p > 0`, with `C = C(n, κ, p)`,

`u x ≤ C (R^(-n/p) ‖u⁺‖_{Lᵖ(B)} + R ‖f⁻‖_{Lⁿ(B)} / λ)` for `x ∈ B(c, R / 2)`.

This is Tau Ceti's `TauCeti.PDE.exists_le_mul_rpow_mul_eLpNorm_posPart_add` (the case
`b = c₀ = 0`), with the lower-order terms absorbed on the contact set
(`ReactionDiffusionLib.GilbargTrudinger.abs_det_hessianOperator_cutoff_mul_le_lot`); no sign
condition on `c₀` is needed. The proof is otherwise Tau Ceti's.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.exists_le_mul_rpow_mul_eLpNorm_posPart_add_lot`
-/

public section

noncomputable section

open InnerProductSpace Matrix Metric MeasureTheory Set TauCeti TauCeti.PDE
open scoped ENNReal Gradient RealInnerProductSpace

namespace ReactionDiffusionLib.GilbargTrudinger

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable [Nonempty ι]

/-- **The Aleksandrov–Bakelman–Pucci step for the localized function.** Let `u` be continuous on
`closedBall c R`, `C²` in `B = B(c, R)`, with `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu ≥ f` there, and let
`v = (1 - ‖· - c‖² / R²)^(m + 2) u` be at most `M = v x₀ > 0` on `B`. With `θ = m / (m + 2)` and
`q = 2 n / (m + 2)`,
`M ≤ 2 R / (n ωₙ^(1/n) λ) (‖f⁻‖_{Lⁿ(B)} + K Λ R⁻² M^θ ‖u⁺‖_{L^q(B)}^(1 - θ))`,
`K = 2 (m + 2) (4 m + 12 + n)`. -/
theorem le_mul_add_of_cutoff_mul_le_lot {lam Lam R M β γ₀ Λ' : ℝ} {c x₀ : EuclideanSpace ℝ ι}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c₀ u f : EuclideanSpace ℝ ι → ℝ} (m : ℕ)
    (ha : UniformlyEllipticOn (ball c R) a lam Lam)
    (hb : ∀ x ∈ ball c R, ‖b x‖ ≤ β) (hc₀ : ∀ x ∈ ball c R, |c₀ x| ≤ γ₀)
    (hΛ : Lam + β * R + γ₀ * R ^ 2 ≤ Λ') (hΛ0 : 0 ≤ Λ')
    (hcont : ContinuousOn u (closedBall c R))
    (hu : ContDiffOn ℝ 2 u (ball c R))
    (hsub : ∀ x ∈ ball c R, f x ≤ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) + c₀ x * u x)
    (hf : MemLp (fun x ↦ (f x)⁻) (Fintype.card ι) (volume.restrict (ball c R)))
    (hx₀ : x₀ ∈ ball c R) (hmax : ∀ y ∈ ball c R, (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ (m + 2) * u y ≤ M)
    (hM : (1 - ‖x₀ - c‖ ^ 2 / R ^ 2) ^ (m + 2) * u x₀ = M) (hM0 : 0 ≤ M) :
    M ≤ 2 * R / (Fintype.card ι * (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^
        (Fintype.card ι : ℝ)⁻¹) / lam *
      ((eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι) (volume.restrict (ball c R))).toReal +
        2 * (m + 2) * (4 * m + 12 + Fintype.card ι) * Λ' / R ^ 2 * M ^ ((m : ℝ) / (m + 2)) *
          (eLpNorm (fun y ↦ (u y)⁺) (ENNReal.ofReal (2 * Fintype.card ι / (m + 2)))
            (volume.restrict (ball c R))).toReal ^ ((2 : ℝ) / (m + 2))) := by
  set N := Fintype.card ι
  set n : ℝ := (N : ℝ)
  set η : EuclideanSpace ℝ ι → ℝ := fun z ↦ (1 - ‖z - c‖ ^ 2 / R ^ 2) ^ (m + 2)
  set v := η * u
  set B := ball c R
  set q : ℝ := (2 : ℝ) / (m + 2)
  set K' : ℝ := 2 * (m + 2) * (4 * m + 12 + n) * Λ' / R ^ 2 * M ^ ((m : ℝ) / (m + 2))
  have hq : 0 < q := by positivity
  have hR : 0 < R := pos_of_mem_ball hx₀
  have hlam := ha.pos
  have hK' : 0 ≤ K' := by positivity
  have hηc : ContDiff ℝ 2 η := (contDiff_one_sub_norm_sq_sub_div c R).pow _
  have hvcont : ContinuousOn v (closure B) := by
    rw [closure_ball c hR.ne']
    exact hηc.continuous.continuousOn.mul hcont
  have hv2 : ContDiffOn ℝ 2 v B := hηc.contDiffOn.mul hu
  have hfront : ∀ z ∈ frontier B, v z ≤ 0 := by
    intro z hz
    rw [frontier_ball c hR.ne', mem_sphere_iff_norm] at hz
    simp [v, η, hz, hR.ne']
  have hdiam : diam B = 2 * R := Metric.diam_ball_eq c hR.le
  -- The Aleksandrov–Bakelman–Pucci estimate, on the part `Γ` of the upper contact set where
  -- `‖∇v‖ < M / diam B`, with `λ I` in place of the coefficients and `G = f⁻ + K' (u⁺)^q`.
  set G : EuclideanSpace ℝ ι → ℝ := fun y ↦ (f y)⁻ + K' * (u y)⁺ ^ q
  have hG0 (y : EuclideanSpace ℝ ι) : 0 ≤ G y := by positivity
  set Γ := upperContactSet v B ∩ ∇ v ⁻¹' ball 0 ((v x₀ - 0) / diam B)
  have hΓB : Γ ⊆ B := inter_subset_left.trans upperContactSet_subset
  have hΓm : MeasurableSet Γ :=
    (measurableSet_upperContactSet isOpen_ball (hv2.of_le (by norm_num))).inter
      (measurable_gradient v measurableSet_ball)
  have hpt (y : EuclideanSpace ℝ ι) (hy : y ∈ Γ) : ENNReal.ofReal |(hessianOperator v y).det| ≤
      ENNReal.ofReal (((-G y)⁻ / N) ^ N / (lam • (1 : Matrix ι ι ℝ)).det) := by
    have hyM : ‖∇ v y‖ * diam B ≤ M := by
      have h : ‖∇ v y‖ < (v x₀ - 0) / diam B := mem_ball_zero_iff.1 hy.2
      rw [lt_div_iff₀ (by rw [hdiam]; positivity), sub_zero] at h
      exact hM ▸ h.le
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Matrix.det_smul, det_one, mul_one, negPart_neg, posPart_eq_self.2 (hG0 y)]
    exact abs_det_hessianOperator_cutoff_mul_le_lot m ha hb hc₀ hΛ hΛ0 hu hsub hx₀ hmax hM hy.1 hyM
  have hkey : volume (ball (0 : EuclideanSpace ℝ ι) ((v x₀ - 0) / diam B)) ≤
      ∫⁻ y in B, ENNReal.ofReal (((-G y)⁻ / N) ^ N / (lam • (1 : Matrix ι ι ℝ)).det) :=
    (addHaar_ball_le_lintegral_inter_preimage_abs_det_hessianOperator volume isBounded_ball
      isOpen_ball hvcont hv2 hfront hx₀ le_rfl).trans
      ((setLIntegral_mono' hΓm hpt).trans (lintegral_mono_set hΓB))
  -- `G ∈ Lⁿ(B)`: `u⁺` and `(u⁺)^q` are continuous on the compact `closedBall c R ⊇ B`.
  have hposc : ContinuousOn (fun y ↦ (u y)⁺) (closedBall c R) :=
    continuous_posPart.comp_continuousOn hcont
  have hupos : AEStronglyMeasurable (fun y ↦ (u y)⁺) (volume.restrict B) :=
    (hposc.memLp_restrict_of_subset_isCompact (isCompact_closedBall c R) measurableSet_ball
      ball_subset_closedBall ⊤).aestronglyMeasurable
  have hupq : MemLp (fun y ↦ (u y)⁺ ^ q) N (volume.restrict B) :=
    (hposc.rpow_const fun _ _ ↦ Or.inr hq.le).memLp_restrict_of_subset_isCompact
      (isCompact_closedBall c R) measurableSet_ball ball_subset_closedBall N
  have hfun : (fun y ↦ (-G y)⁻ / (lam • (1 : Matrix ι ι ℝ)).det ^ (N : ℝ)⁻¹) =
      fun y ↦ lam⁻¹ * G y := by
    funext y
    rw [Matrix.det_smul, det_one, mul_one, negPart_neg, posPart_eq_self.2 (hG0 y),
      Real.pow_rpow_inv_natCast hlam.le Fintype.card_ne_zero, div_eq_inv_mul]
  have habp := le_add_mul_eLpNorm_negPart_div_det_rpow_of_volume_ball_le isBounded_ball
    isOpen_ball hx₀ (Γ := B) (a := fun _ ↦ lam • (1 : Matrix ι ι ℝ)) (f := fun y ↦ -G y)
    (ae_of_all _ fun _ ↦ PosDef.one.smul hlam)
    (by rw [hfun]; exact (hf.add (hupq.const_mul K')).const_mul _) hkey
  have hvx₀ : v x₀ = M := hM
  rw [hfun, hvx₀, zero_add, hdiam] at habp
  -- The `Lⁿ` norm of `G / λ`, by Minkowski's inequality and `‖(u⁺)^q‖ₙ = ‖u⁺‖_{n q}^q`.
  have hq' : (N : ℝ≥0∞) * ENNReal.ofReal q = ENNReal.ofReal (2 * n / (m + 2)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    simp only [q, n]
    ring
  have hGfun : (fun y ↦ lam⁻¹ * G y) =
      lam⁻¹ • ((fun y ↦ (f y)⁻) + fun y ↦ K' * (u y)⁺ ^ q) := by
    funext y
    simp only [G, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hKu : (fun y ↦ K' * (u y)⁺ ^ q) = K' • fun y ↦ ‖(u y)⁺‖ ^ q := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (posPart_nonneg _)]
  have hfin := (hupq.const_mul K').eLpNorm_ne_top
  have hadd := eLpNorm_add_le (μ := volume.restrict B) (f := fun y ↦ (f y)⁻)
    (g := fun y ↦ K' * (u y)⁺ ^ q)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero : (1 : ℝ≥0∞) ≤ N)
  have hnorm : (eLpNorm (fun y ↦ lam⁻¹ * G y) N (volume.restrict B)).toReal ≤
      lam⁻¹ * ((eLpNorm (fun y ↦ (f y)⁻) N (volume.restrict B)).toReal +
        K' * (eLpNorm (fun y ↦ (u y)⁺) (ENNReal.ofReal (2 * n / (m + 2)))
          (volume.restrict B)).toReal ^ q) := by
    rw [hGfun, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
      Real.norm_of_nonneg (inv_nonneg.2 hlam.le), ← hq']
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hlam.le)
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hfin⟩) hadd).trans_eq ?_
    rw [ENNReal.toReal_add hf.eLpNorm_ne_top hfin, hKu, eLpNorm_const_smul, ENNReal.toReal_mul,
      toReal_eNorm, Real.norm_of_nonneg hK', eLpNorm_norm_rpow _ hupos hq, ENNReal.toReal_rpow]
  calc M ≤ 2 * R / (n * (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (n : ℝ)⁻¹) *
        (eLpNorm (fun y ↦ lam⁻¹ * G y) N (volume.restrict B)).toReal := habp
    _ ≤ _ := by
        rw [div_eq_mul_inv _ lam, mul_assoc]
        gcongr

/-- **The local maximum principle at the exponents `q = 2 n / (m + 2)`.** With
`C₀ = 2 / (n ωₙ^(1/n))` and `K = 2 (m + 2) (4 m + 12 + n)`, for `x ∈ B(c, R / 2)`,
`u x ≤ (4 / 3)^(m + 2) ((m + 2) / 2 C₀ R ‖f⁻‖_{Lⁿ(B)} / λ +
(C₀ K κ)^((m + 2) / 2) R^(-(m + 2) / 2) ‖u⁺‖_{L^q(B)})`. -/
theorem le_mul_add_mul_of_two_mul_card_div_lot {κ lam Lam R β γ₀ : ℝ}
    {c x : EuclideanSpace ℝ ι} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c₀ u f : EuclideanSpace ℝ ι → ℝ} (m : ℕ)
    (ha : UniformlyEllipticOn (ball c R) a lam Lam)
    (hb : ∀ x ∈ ball c R, ‖b x‖ ≤ β) (hc₀ : ∀ x ∈ ball c R, |c₀ x| ≤ γ₀)
    (hLam : Lam + β * R + γ₀ * R ^ 2 ≤ κ * lam) (hcont : ContinuousOn u (closedBall c R))
    (hu : ContDiffOn ℝ 2 u (ball c R))
    (hsub : ∀ x ∈ ball c R, f x ≤ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) + c₀ x * u x)
    (hf : MemLp (fun x ↦ (f x)⁻) (Fintype.card ι) (volume.restrict (ball c R)))
    (hx : x ∈ ball c (R / 2)) :
    u x ≤ (4 / 3) ^ (m + 2) * ((m + 2) / 2 * (2 / (Fintype.card ι *
        (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^ (Fintype.card ι : ℝ)⁻¹)) *
          (R / lam * (eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι)
            (volume.restrict (ball c R))).toReal) +
        (2 / (Fintype.card ι * (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal ^
          (Fintype.card ι : ℝ)⁻¹) * (2 * (m + 2) * (4 * m + 12 + Fintype.card ι)) * κ) ^
            (((m : ℝ) + 2) / 2) *
          (R ^ (-(((m : ℝ) + 2) / 2)) * (eLpNorm (fun y ↦ (u y)⁺)
            (ENNReal.ofReal (2 * Fintype.card ι / (m + 2)))
              (volume.restrict (ball c R))).toReal)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set ω := (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set C₀ := 2 / (n * ω ^ n⁻¹)
  set K : ℝ := 2 * (m + 2) * (4 * m + 12 + n)
  set F := (eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι) (volume.restrict (ball c R))).toReal
  set Nq := (eLpNorm (fun y ↦ (u y)⁺) (ENNReal.ofReal (2 * n / (m + 2)))
    (volume.restrict (ball c R))).toReal
  set η : EuclideanSpace ℝ ι → ℝ := fun z ↦ (1 - ‖z - c‖ ^ 2 / R ^ 2) ^ (m + 2)
  have hR : 0 < R := by linarith [pos_of_mem_ball hx]
  have hlam := ha.pos
  have hxR : x ∈ ball c R := ball_subset_ball (by linarith) hx
  have hβ : 0 ≤ β := (norm_nonneg _).trans (hb x hxR)
  have hγ : 0 ≤ γ₀ := (abs_nonneg _).trans (hc₀ x hxR)
  have hκ : 0 < κ := by
    have h1 : lam ≤ κ * lam := by
      have := ha.le
      nlinarith [mul_nonneg hβ hR.le, mul_nonneg hγ (sq_nonneg R)]
    by_contra h
    nlinarith
  have hNq : 0 ≤ Nq := ENNReal.toReal_nonneg
  have hvc : ContinuousOn (fun y ↦ η y * u y) (closedBall c R) :=
    ((contDiff_one_sub_norm_sq_sub_div c R (k := 0)).pow _).continuous.continuousOn.mul hcont
  obtain ⟨x₀, hx₀, hmax⟩ :=
    (isCompact_closedBall c R).exists_isMaxOn (nonempty_closedBall.2 hR.le) hvc
  set M := η x₀ * u x₀
  have hvx : η x * u x ≤ M := hmax (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
  -- On `B(c, R / 2)` the cutoff is at least `(3 / 4)^(m + 2)`.
  have hηx : (3 / 4 : ℝ) ^ (m + 2) ≤ η x := by
    refine pow_le_pow_left₀ (by norm_num) ?_ _
    have hxc : ‖x - c‖ < R / 2 := mem_ball_iff_norm.1 hx
    have : ‖x - c‖ ^ 2 / R ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (x - c)]
    linarith
  have hη0 : 0 < η x := (by positivity : (0 : ℝ) < (3 / 4) ^ (m + 2)).trans_le hηx
  rcases le_or_gt M 0 with hM | hM
  · -- If `v ≤ 0`, then `u ≤ 0` on `B(c, R / 2)`.
    have hux : u x ≤ 0 := nonpos_of_mul_nonpos_right (hvx.trans hM) hη0
    exact hux.trans (by positivity)
  -- Otherwise `v` attains its positive maximum `M` inside the ball.
  have hx₀b : x₀ ∈ ball c R := by
    refine mem_ball_iff_norm.2 (lt_of_le_of_ne (mem_closedBall_iff_norm.1 hx₀) fun h => ?_)
    simp [M, η, h, hR.ne'] at hM
  have habp := le_mul_add_of_cutoff_mul_le_lot m ha hb hc₀ hLam (by positivity) hcont hu hsub hf
    hx₀b (fun y hy => hmax (ball_subset_closedBall hy)) rfl hM.le
  have hθ : (2 : ℝ) / (m + 2) = 1 - m / (m + 2) := by field_simp; ring
  rw [hθ] at habp
  have hcoef : 2 * R / (n * ω ^ n⁻¹) / lam * (K * (κ * lam) / R ^ 2) ≤ C₀ * K * κ / R :=
    calc 2 * R / (n * ω ^ n⁻¹) / lam * (K * (κ * lam) / R ^ 2) =
        C₀ * K / R * (κ * lam / lam) := by
          simp only [C₀]; field_simp
      _ ≤ C₀ * K / R * κ := by
          gcongr
          rw [div_le_iff₀ hlam]
      _ = C₀ * K * κ / R := by ring
  have hstep : M ≤ C₀ * R / lam * F + C₀ * K * κ / R * M ^ ((m : ℝ) / (m + 2)) *
      Nq ^ (1 - (m : ℝ) / (m + 2)) :=
    calc M ≤ _ := habp
      _ = C₀ * R / lam * F + 2 * R / (n * ω ^ n⁻¹) / lam * (K * (κ * lam) / R ^ 2) *
          M ^ ((m : ℝ) / (m + 2)) * Nq ^ (1 - (m : ℝ) / (m + 2)) := by simp only [C₀]; ring
      _ ≤ _ := by gcongr
  have habs := Real.le_div_add_rpow_mul_of_le_add_mul_rpow_mul_rpow (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith) hM.le (by positivity) hNq hstep
  have he : 1 / (1 - (m : ℝ) / (m + 2)) = ((m : ℝ) + 2) / 2 := by field_simp; ring
  rw [he, div_eq_mul_one_div (C₀ * R / lam * F), he, Real.div_rpow (by positivity) hR.le] at habs
  -- Back from `v = η u` to `u` on `B(c, R / 2)`.
  have hux : u x ≤ (4 / 3) ^ (m + 2) * M := by
    rcases le_or_gt (u x) 0 with h | h
    · exact h.trans (by positivity)
    have h1 : (3 / 4 : ℝ) ^ (m + 2) * u x ≤ M := (mul_le_mul_of_nonneg_right hηx h.le).trans hvx
    have h2 : (4 / 3 : ℝ) ^ (m + 2) * (3 / 4) ^ (m + 2) = 1 := by
      rw [← mul_pow]
      norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4 / 3) (m + 2)]
  refine hux.trans (mul_le_mul_of_nonneg_left (habs.trans_eq ?_) (by positivity))
  rw [Real.rpow_neg hR.le]
  ring

/-- **The local maximum principle** (Gilbarg–Trudinger, Theorem 9.20, for classical
subsolutions, with lower-order terms). Let `p > 0` and `κ` be given. There is a constant `C`,
depending only on the dimension `n`, on `κ` and on `p`, with the following property. Let the
coefficient matrix `a` be uniformly elliptic on `B = B(c, R)` with constants `λ`, `Λ`, let
`‖b‖ ≤ β` and `|c₀| ≤ γ₀` on `B`, with `Λ + β R + γ₀ R² ≤ κ λ`, and let `u` be continuous on
`closedBall c R` and `C²` in `B`, with `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c₀ u ≥ f` in `B` and
`f⁻ ∈ Lⁿ(B)`. Then for every `x ∈ B(c, R / 2)`,

`u x ≤ C (R^(-n/p) ‖u⁺‖_{Lᵖ(B)} + R ‖f⁻‖_{Lⁿ(B)} / λ)`. -/
theorem exists_le_mul_rpow_mul_eLpNorm_posPart_add_lot {κ p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃lam Lam R β γ₀ : ℝ⦄ ⦃c : EuclideanSpace ℝ ι⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
        ⦃b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄ ⦃c₀ u f : EuclideanSpace ℝ ι → ℝ⦄,
        UniformlyEllipticOn (ball c R) a lam Lam →
        (∀ x ∈ ball c R, ‖b x‖ ≤ β) → (∀ x ∈ ball c R, |c₀ x| ≤ γ₀) →
        Lam + β * R + γ₀ * R ^ 2 ≤ κ * lam →
        ContinuousOn u (closedBall c R) → ContDiffOn ℝ 2 u (ball c R) →
        (∀ x ∈ ball c R, f x ≤ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) + c₀ x * u x) →
        MemLp (fun x ↦ (f x)⁻) (Fintype.card ι) (volume.restrict (ball c R)) →
        ∀ x ∈ ball c (R / 2), u x ≤ C * (R ^ (-(Fintype.card ι : ℝ) / p) *
          (eLpNorm (fun y ↦ (u y)⁺) (ENNReal.ofReal p) (volume.restrict (ball c R))).toReal +
          R / lam * (eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι)
            (volume.restrict (ball c R))).toReal) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set ω := (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  -- Work at the exponent `q = 2 n / (m + 2) < p`, then compare with `p` by Hölder's inequality.
  set m := ⌈2 * n / p⌉₊
  set q : ℝ := 2 * n / (m + 2)
  have hq : 0 < q := by positivity
  have hqp : q < p := by
    rw [div_lt_iff₀ (by positivity)]
    have := Nat.le_ceil (2 * n / p)
    rw [div_le_iff₀ hp] at this
    nlinarith
  set C₀ := 2 / (n * ω ^ n⁻¹)
  set K : ℝ := 2 * (m + 2) * (4 * m + 12 + n)
  set e : ℝ := ((m : ℝ) + 2) / 2
  set D := (C₀ * K * max κ 0) ^ e * ω ^ (1 / q - 1 / p)
  refine ⟨(4 / 3) ^ (m + 2) * ((m + 2) / 2 * C₀ + D), by positivity, ?_⟩
  intro lam Lam R β γ₀ c a b c₀ u f ha hb hc₀ hLam hcont hu hsub hf x hx
  have hR : 0 < R := by linarith [pos_of_mem_ball hx]
  have hlam := ha.pos
  have hxR : x ∈ ball c R := ball_subset_ball (by linarith) hx
  have hβ : 0 ≤ β := (norm_nonneg _).trans (hb x hxR)
  have hγ : 0 ≤ γ₀ := (abs_nonneg _).trans (hc₀ x hxR)
  have hκ0 : 0 < κ := by
    have h1 : lam ≤ κ * lam := by
      have := ha.le
      nlinarith [mul_nonneg hβ hR.le, mul_nonneg hγ (sq_nonneg R)]
    by_contra h
    nlinarith
  have hκ : max κ 0 = κ := max_eq_left hκ0.le
  have hD : D = (C₀ * K * κ) ^ e * ω ^ (1 / q - 1 / p) := by simp only [D, hκ]
  set F := (eLpNorm (fun y ↦ (f y)⁻) (Fintype.card ι) (volume.restrict (ball c R))).toReal
  set Np := (eLpNorm (fun y ↦ (u y)⁺) (ENNReal.ofReal p) (volume.restrict (ball c R))).toReal
  set Nq := (eLpNorm (fun y ↦ (u y)⁺) (ENNReal.ofReal q) (volume.restrict (ball c R))).toReal
  have hcore : u x ≤ (4 / 3) ^ (m + 2) * ((m + 2) / 2 * C₀ * (R / lam * F) +
      (C₀ * K * κ) ^ e * (R ^ (-e) * Nq)) :=
    le_mul_add_mul_of_two_mul_card_div_lot m ha hb hc₀ hLam hcont hu hsub hf hx
  -- Hölder's inequality, with `e = n / q`.
  have he : e = n / q := by
    simp only [e, q]
    field_simp
  have hX : (C₀ * K * κ) ^ e * (R ^ (-e) * Nq) ≤ D * (R ^ (-n / p) * Np) := by
    have hNp : MemLp (fun y ↦ (u y)⁺) (ENNReal.ofReal p) (volume.restrict (ball c R)) :=
      (continuous_posPart.comp_continuousOn hcont).memLp_restrict_of_subset_isCompact
        (isCompact_closedBall c R) measurableSet_ball ball_subset_closedBall _
    have h := Measure.rpow_neg_mul_toReal_eLpNorm_ball_le volume hR hq hqp.le hNp
    rw [finrank_euclideanSpace, measureReal_def] at h
    rw [hD, he, neg_div]
    calc (C₀ * K * κ) ^ (n / q) * (R ^ (-(n / q)) * Nq)
        ≤ (C₀ * K * κ) ^ (n / q) * (ω ^ (1 / q - 1 / p) * (R ^ (-(n / p)) * Np)) := by gcongr
      _ = _ := by ring
  refine hcore.trans ?_
  rw [mul_assoc ((4 / 3 : ℝ) ^ (m + 2))]
  gcongr (4 / 3 : ℝ) ^ (m + 2) * ?_
  have h1 : 0 ≤ (m + 2) / 2 * C₀ * (R ^ (-n / p) * Np) := by positivity
  have h2 : 0 ≤ D * (R / lam * F) := by positivity
  calc (m + 2) / 2 * C₀ * (R / lam * F) + (C₀ * K * κ) ^ e * (R ^ (-e) * Nq)
      ≤ (m + 2) / 2 * C₀ * (R / lam * F) + D * (R ^ (-n / p) * Np) := by gcongr
    _ ≤ _ := by linarith


end ReactionDiffusionLib.GilbargTrudinger
