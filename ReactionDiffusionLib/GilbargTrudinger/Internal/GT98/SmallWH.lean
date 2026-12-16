/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Lemma923
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# The weak Harnack inequality at small scales from the measure estimate (GT (9.56)–(9.61))

Abstract form of the last part of the proof of Gilbarg–Trudinger Theorem 9.22 (p. 248–249): a
nonnegative continuous `ū` satisfying the Krylov–Safonov measure estimate on all balls inside
`Ω₀ ⊇ B̄(z₀, 9√n r₀)` satisfies (9.57) with `C = log_M (2M)` for `w = −log_M max(ū, s₀)` on the cube
`K₀ = K_{r₀}(z₀)`. Lemma 9.23 then gives the distribution bound (9.60), and the layer-cake formula
gives (9.61): `∫_{B_{r₀}(z₀)} ūᵖ ≤ C |B_{r₀}| (ū(x') + s₀)ᵖ` for almost every `x' ∈ B_{r₀}(z₀)`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.small_weak_harnack`
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

variable {n : ℕ}

theorem abs_sub_apply_le_norm (x z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i - z i| ≤ ‖x - z‖ := by
  have h := PiLp.norm_apply_le (x - z) i
  simpa [Real.norm_eq_abs] using h

theorem mem_cube_of_mem_ball {x z : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hx : x ∈ ball z r) :
    ∀ i, |x i - z i| < r := fun i =>
  (abs_sub_apply_le_norm x z i).trans_lt (by rwa [mem_ball, dist_eq_norm] at hx)

theorem norm_le_of_mem_cube {x z : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i, |x i - z i| ≤ r) : ‖x - z‖ ≤ √n * r := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖(x - z) i‖ ^ 2 ≤ n * r ^ 2 := by
    calc ∑ i, ‖(x - z) i‖ ^ 2 ≤ ∑ _i : Fin n, r ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have := hx i
          nlinarith [abs_nonneg (x i - z i), sq_abs (x i - z i)]
      _ = n * r ^ 2 := by simp
  calc √(∑ i, ‖(x - z) i‖ ^ 2) ≤ √(n * r ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √n * r := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hr]

theorem measurableSet_cube' (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < r} := by
  have : {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < r} =
      ⋂ i, {x : EuclideanSpace ℝ (Fin n) | |x i - z i| < r} := by
    ext x; simp
  rw [this]
  refine MeasurableSet.iInter fun i => measurableSet_lt ?_ measurable_const
  exact ((EuclideanSpace.proj i).continuous.sub continuous_const).abs.measurable

/-- A subcube `K_ρ(z) ⊆ K_{r₀}(z₀)` has `ρ ≤ r₀` (for `n ≥ 1`). -/
theorem le_of_cube_subset (hn : 0 < n) {z z₀ : EuclideanSpace ℝ (Fin n)} {ρ r₀ : ℝ}
    (hρ : 0 < ρ)
    (h : {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < ρ} ⊆
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀}) : ρ ≤ r₀ := by
  by_contra hlt
  push Not at hlt
  set i : Fin n := ⟨0, hn⟩
  have hz : ∀ j, |z j - z₀ j| < r₀ := h (a := z) (fun j => by simp [hρ])
  have hr₀ : 0 < r₀ := (abs_nonneg _).trans_lt (hz i)
  have hp : ∀ j, |(z + EuclideanSpace.single i r₀) j - z₀ j| < r₀ :=
    h (a := z + EuclideanSpace.single i r₀) (fun j => by
    by_cases hj : j = i
    · subst hj; simp [abs_of_pos hr₀, hlt]
    · simp [hj, hρ])
  have hm : ∀ j, |(z - EuclideanSpace.single i r₀) j - z₀ j| < r₀ :=
    h (a := z - EuclideanSpace.single i r₀) (fun j => by
    by_cases hj : j = i
    · subst hj; simp [abs_of_pos hr₀, hlt]
    · simp [hj, hρ])
  have h1 := hp i
  have h2 := hm i
  simp only [PiLp.add_apply, PiLp.sub_apply] at h1 h2
  have hs : (EuclideanSpace.single i r₀ : EuclideanSpace ℝ (Fin n)) i = r₀ := by simp
  rw [hs, abs_lt] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]


/-- `|K_ρ(z)| ≤ (√n)ⁿ |B_ρ(z)|`. -/
theorem volume_cube_le (hn : 0 < n) (z : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < ρ} ≤
      ENNReal.ofReal (√n ^ n) * volume (ball z ρ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  calc volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < ρ}
      ≤ volume (closedBall z (√n * ρ)) := measure_mono fun x hx => by
        rw [mem_closedBall, dist_eq_norm]
        exact norm_le_of_mem_cube hρ fun i => (hx i).le
    _ = ENNReal.ofReal (√n ^ n) * volume (ball z ρ) := by
        rw [Measure.addHaar_closedBall _ _ (by positivity), Measure.addHaar_ball _ _ hρ,
          finrank_euclideanSpace_fin, mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]


/-- **(9.56)–(9.57) from the measure estimate.** With `W = max(ū, s₀)`, `w = −log_M W` and
`δ = 1 − μ / (2 (√n)ⁿ)`, the hypothesis (9.57) of Lemma 9.23 holds on `K₀ = K_{r₀}(z₀)` with
constant `log_M (2M)`. -/
theorem h957_of_measureEstimate (hn : 0 < n) {M μ : ℝ} (hM : 1 < M) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {ū : EuclideanSpace ℝ (Fin n) → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {r₀ s₀ : ℝ}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hs₀ : 0 < s₀)
    (hΩ₀ : closedBall z₀ (9 * √n * r₀) ⊆ Ω₀) (hcont : ContinuousOn ū Ω₀)
    (hME : ∀ (z : EuclideanSpace ℝ (Fin n)) (r s : ℝ), 0 < r → closedBall z r ⊆ Ω₀ → s₀ ≤ s →
      (∃ x ∈ ball z (r / 2), ū x ≤ s / 2) →
      ENNReal.ofReal μ * volume (ball z (r / (8 * √n))) ≤
        volume ({x | ū x < M * s} ∩ ball z (r / (8 * √n))))
    (k : ℝ) (z : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (hρ : 0 < ρ)
    (hsub : {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < ρ} ⊆
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀})
    (hmeas : ENNReal.ofReal (1 - μ / (2 * √n ^ n)) *
        volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < ρ} ≤
      volume ({x : EuclideanSpace ℝ (Fin n) |
          (∀ i, |x i - z₀ i| < r₀) ∧ -Real.logb M (max (ū x) s₀) ≤ k} ∩
        {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < ρ})) :
    ∀ᵐ x ∂(volume.restrict
        ({x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀} ∩
          {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < 3 * ρ})),
      -Real.logb M (max (ū x) s₀) - k ≤ Real.logb M (2 * M) := by
  have hM0 : 0 < M := one_pos.trans hM
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hsn1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn)
  set t : ℝ := M ^ (-k) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hM0 _
  have hW : ∀ x, 0 < max (ū x) s₀ := fun x => lt_max_of_lt_right hs₀
  have hwk : ∀ x, -Real.logb M (max (ū x) s₀) - k = Real.logb M (t / max (ū x) s₀) := by
    intro x
    rw [Real.logb_div ht0.ne' (hW x).ne', ht, Real.logb_rpow hM0 hM.ne']
    ring
  -- It suffices that `t / W ≤ 2 M` on `K₀ ∩ K_{3ρ}(z)`.
  suffices hsuff : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀} ∩
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < 3 * ρ}, t / max (ū x) s₀ ≤ 2 * M by
    refine ae_restrict_of_forall_mem ((measurableSet_cube' z₀ r₀).inter
      (measurableSet_cube' z (3 * ρ))) fun x hx => ?_
    rw [hwk]
    exact Real.logb_le_logb_of_le hM (div_pos ht0 (hW x)) (hsuff x hx)
  intro x hx
  rcases le_or_gt t (2 * M * s₀) with htA | htB
  · rw [div_le_iff₀ (hW x)]
    nlinarith [le_max_right (ū x) s₀]
  -- The measure estimate on `B(z, 8√n ρ)` at level `s = t / M`.
  have hzK : ∀ i, |z i - z₀ i| < r₀ := hsub (a := z) (fun i => by simp [hρ])
  have hρr : ρ ≤ r₀ := le_of_cube_subset hn hρ hsub
  have hzn : ‖z - z₀‖ ≤ √n * r₀ := norm_le_of_mem_cube (hρ.le.trans hρr) fun i => (hzK i).le
  have hball : ∀ y ∈ ball z (8 * √n * ρ / 2), t / (2 * M) < ū y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, huy⟩ := hcon
    have hr : 0 < 8 * √n * ρ := by positivity
    have hcl : closedBall z (8 * √n * ρ) ⊆ Ω₀ := by
      refine (closedBall_subset_closedBall' ?_).trans hΩ₀
      rw [dist_eq_norm]
      nlinarith
    have hs : s₀ ≤ t / M := by
      rw [le_div_iff₀ hM0]; nlinarith
    have h := hME z (8 * √n * ρ) (t / M) hr hcl hs ⟨y, hy, by rwa [div_div, mul_comm M 2]⟩
    have e1 : 8 * √n * ρ / (8 * √n) = ρ := by field_simp
    have e2 : M * (t / M) = t := by field_simp
    rw [e1, e2] at h
    -- `{ū < t} ∩ B(z, ρ)` and `Γ_k ∩ K_ρ(z)` are disjoint parts of `K_ρ(z)`.
    set Q := {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < ρ}
    set Γ := {x : EuclideanSpace ℝ (Fin n) |
      (∀ i, |x i - z₀ i| < r₀) ∧ -Real.logb M (max (ū x) s₀) ≤ k}
    set A := {x | ū x < t} ∩ ball z ρ
    have hballΩ : ball z ρ ⊆ Ω₀ := (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by nlinarith [hsn1, hρ]))).trans hcl
    have hAm : MeasurableSet A := by
      have := (hcont.mono hballΩ).isOpen_inter_preimage isOpen_ball (isOpen_Iio (a := t))
      rw [inter_comm] at this
      exact this.measurableSet
    have hdisj : Disjoint (Γ ∩ Q) A := by
      rw [disjoint_left]
      rintro x ⟨⟨-, hxk⟩, -⟩ ⟨hxt, -⟩
      have hxt' : max (ū x) s₀ < t := max_lt hxt (by nlinarith)
      have := Real.logb_lt_logb hM (hW x) hxt'
      rw [ht, Real.logb_rpow hM0 hM.ne'] at this
      linarith
    have hAQ : A ⊆ Q := fun x hx => mem_cube_of_mem_ball hx.2
    have hsum : volume (Γ ∩ Q) + volume A ≤ volume Q := by
      rw [← measure_union hdisj hAm]
      exact measure_mono (union_subset inter_subset_right hAQ)
    have hQ := volume_cube_le hn z hρ.le
    set V := volume (ball z ρ)
    have hV0 : V ≠ 0 := (measure_ball_pos volume z hρ).ne'
    have hVt : V ≠ ∞ := measure_ball_lt_top.ne
    have hQt : volume Q ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt) hQ
    set X : ℝ := √n ^ n
    have hX : 1 ≤ X := one_le_pow₀ (Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn))
    -- Pass to real numbers.
    have r1 := ENNReal.toReal_mono hQt ((add_le_add hmeas h).trans hsum)
    have r2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt) hQ
    have hδ0 : 0 ≤ 1 - μ / (2 * X) := by
      have : μ / (2 * X) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQt)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hδ0, ENNReal.toReal_ofReal hμ.le] at r1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at r2
    have hv : 0 < V.toReal := ENNReal.toReal_pos hV0 hVt
    have e3 : μ / (2 * X) * X = μ / 2 := by field_simp
    have h4 : μ * V.toReal ≤ μ / (2 * X) * (volume Q).toReal := by linarith
    have h5 : μ * V.toReal ≤ μ / 2 * V.toReal := by
      calc μ * V.toReal ≤ μ / (2 * X) * (volume Q).toReal := h4
        _ ≤ μ / (2 * X) * (X * V.toReal) := by gcongr
        _ = μ / 2 * V.toReal := by rw [← mul_assoc, e3]
    nlinarith
  -- Conclusion on `K₀ ∩ K_{3ρ}(z) ⊆ B(z, 4√n ρ)`.
  have hxb : x ∈ ball z (8 * √n * ρ / 2) := by
    rw [mem_ball, dist_eq_norm]
    have := norm_le_of_mem_cube (by positivity : (0 : ℝ) ≤ 3 * ρ) fun i => (hx.2 i).le
    nlinarith
  have hux := hball x hxb
  rw [div_le_iff₀ (hW x)]
  have h2M : 0 < 2 * M := by positivity
  rw [div_lt_iff₀ h2M] at hux
  nlinarith [le_max_left (ū x) s₀]


/-- `w = −log_M max(ū, s₀)` is integrable on `K₀`. -/
theorem integrableOn_neg_logb_max {M : ℝ} {ū : EuclideanSpace ℝ (Fin n) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n)} {r₀ s₀ : ℝ} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hr₀ : 0 ≤ r₀) (hs₀ : 0 < s₀) (hΩ₀ : closedBall z₀ (√n * r₀) ⊆ Ω₀)
    (hcont : ContinuousOn ū Ω₀) :
    IntegrableOn (fun x ↦ -Real.logb M (max (ū x) s₀))
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀} := by
  have hc : ContinuousOn (fun x ↦ -Real.logb M (max (ū x) s₀)) (closedBall z₀ (√n * r₀)) := by
    have h1 : ContinuousOn (fun x ↦ max (ū x) s₀) (closedBall z₀ (√n * r₀)) :=
      (hcont.mono hΩ₀).sup continuousOn_const
    have h2 := ((h1.log fun x _ => (lt_max_of_lt_right hs₀).ne').div_const (Real.log M)).neg
    refine h2.congr fun x _ => ?_
    simp only [Pi.neg_apply, Real.log_div_log]
  refine (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set fun x hx => ?_
  rw [mem_closedBall, dist_eq_norm]
  exact norm_le_of_mem_cube hr₀ fun i => (hx i).le

/-- **(9.60), the distribution bound.** Almost every `x' ∈ K₀` satisfies, for every rational
`q > 0`, `|{x ∈ K₀ | W x ≥ q}| ≤ δ⁻¹ (W(x')/q)^κ |K₀|`, `W = max(ū, s₀)`. -/
theorem ae_volume_superlevel_le (hn : 0 < n) {M μ : ℝ} (hM : 1 < M) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) {ū : EuclideanSpace ℝ (Fin n) → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {r₀ s₀ : ℝ} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hr₀ : 0 < r₀) (hs₀ : 0 < s₀)
    (hΩ₀ : closedBall z₀ (9 * √n * r₀) ⊆ Ω₀) (hcont : ContinuousOn ū Ω₀)
    (hME : ∀ (z : EuclideanSpace ℝ (Fin n)) (r s : ℝ), 0 < r → closedBall z r ⊆ Ω₀ → s₀ ≤ s →
      (∃ x ∈ ball z (r / 2), ū x ≤ s / 2) →
      ENNReal.ofReal μ * volume (ball z (r / (8 * √n))) ≤
        volume ({x | ū x < M * s} ∩ ball z (r / (8 * √n)))) :
    ∀ᵐ x' ∂(volume.restrict {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀}),
      ∀ q : ℚ, 0 < (q : ℝ) →
        volume {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ (q : ℝ) ≤ max (ū x) s₀}
          ≤ ENNReal.ofReal ((1 - μ / (2 * √n ^ n))⁻¹ * (max (ū x') s₀ / q) ^
              (-Real.log (1 - μ / (2 * √n ^ n)) / (Real.logb M (2 * M) * Real.log M))) *
            volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀} := by
  set X : ℝ := √n ^ n
  have hX : 1 ≤ X := one_le_pow₀ (Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn))
  set δ : ℝ := 1 - μ / (2 * X)
  have hδ0 : 0 < δ := by
    have : μ / (2 * X) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    simp only [δ]; linarith
  have hδ1 : δ < 1 := by simp only [δ]; have : 0 < μ / (2 * X) := by positivity
                         linarith
  have hM0 : 0 < M := one_pos.trans hM
  set C₉ : ℝ := Real.logb M (2 * M)
  have hC₉ : 0 < C₉ := Real.logb_pos hM (by linarith)
  have hlogM : 0 < Real.log M := Real.log_pos hM
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  set κ : ℝ := -Real.log δ / (C₉ * Real.log M)
  set K₀ := {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀}
  have hsn : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hw := integrableOn_neg_logb_max (M := M) hr₀.le hs₀
    ((closedBall_subset_closedBall (by nlinarith)).trans hΩ₀) hcont
  have hW : ∀ x, 0 < max (ū x) s₀ := fun x => lt_max_of_lt_right hs₀
  -- `|K₀|` is finite.
  have hKfin : volume K₀ ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := z₀) (r := √n * r₀)).ne
      (measure_mono fun x hx => ?_)
    rw [mem_closedBall, dist_eq_norm]
    exact norm_le_of_mem_cube hr₀.le fun i => (hx i).le
  refine ae_all_iff.2 fun q => ?_
  by_cases hq : (0 : ℝ) < q
  swap
  · exact ae_of_all _ fun x h => (hq h).elim
  set k : ℝ := -Real.logb M q
  have hΓ : {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧
      -Real.logb M (max (ū x) s₀) ≤ k} =
      {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ (q : ℝ) ≤ max (ū x) s₀} := by
    ext x
    simp only [Set.mem_ofPred_eq, k, neg_le_neg_iff]
    rw [Real.logb_le_logb hM hq (hW x)]
  by_cases hk : volume {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧
      (q : ℝ) ≤ max (ū x) s₀} = 0
  · exact ae_of_all _ fun x _ => by rw [hk]; exact zero_le
  have hk' : 0 < volume {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧
      -Real.logb M (max (ū x) s₀) ≤ k} := by rw [hΓ]; exact pos_iff_ne_zero.2 hk
  have h923 := gt_lemma_9_23_proof (w := fun x ↦ -Real.logb M (max (ū x) s₀)) hr₀ hw hδ0 hδ1 hC₉
    (fun k z ρ hρ hsub hmeas => h957_of_measureEstimate hn hM hμ hμ1 hs₀ hΩ₀ hcont hME k z ρ hρ
      hsub hmeas) k hk'
  rw [hΓ] at h923
  filter_upwards [h923] with x' hx'
  set Γ := {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ (q : ℝ) ≤ max (ū x) s₀}
  have hΓK : Γ ⊆ K₀ := fun x hx => hx.1
  have hΓfin : volume Γ ≠ ∞ := ne_top_of_le_ne_top hKfin (measure_mono hΓK)
  have hKpos : 0 < (volume K₀).toReal :=
    ENNReal.toReal_pos (pos_iff_ne_zero.1 (hk'.trans_le (measure_mono fun x hx => hx.1))) hKfin
  have hΓpos : 0 < (volume Γ).toReal := ENNReal.toReal_pos hk hΓfin
  set ρ := (volume Γ).toReal / (volume K₀).toReal
  have hρ : 0 < ρ := div_pos hΓpos hKpos
  set Wx := max (ū x') s₀
  have hWx := hW x'
  have hℓ : -Real.logb M Wx - k = Real.log (q / Wx) / Real.log M := by
    simp only [k]
    rw [← Real.log_div_log, ← Real.log_div_log, Real.log_div hq.ne' hWx.ne']
    ring
  rw [hℓ] at hx'
  -- `log ρ ≤ κ log (W/q) − log δ`.
  have hlog : Real.log ρ ≤ κ * Real.log (Wx / q) - Real.log δ := by
    have h1 : Real.log (q / Wx) / Real.log M / C₉ - 1 ≤ Real.log ρ / Real.log δ := by
      rw [div_sub_one hC₉.ne', div_le_iff₀ hC₉]
      linarith
    have h2 : Real.log ρ ≤ Real.log δ * (Real.log (q / Wx) / Real.log M / C₉ - 1) := by
      rw [le_div_iff_of_neg hlogδ] at h1
      linarith
    have e : Real.log (Wx / q) = -Real.log (q / Wx) := by
      rw [← Real.log_inv, inv_div]
    rw [e]
    calc Real.log ρ ≤ Real.log δ * (Real.log (q / Wx) / Real.log M / C₉ - 1) := h2
      _ = κ * -Real.log (q / Wx) - Real.log δ := by
          simp only [κ]; field_simp
  have hρle : ρ ≤ δ⁻¹ * (Wx / q) ^ κ := by
    rw [← Real.exp_log hρ]
    calc Real.exp (Real.log ρ) ≤ Real.exp (κ * Real.log (Wx / q) - Real.log δ) :=
          Real.exp_le_exp.2 hlog
      _ = δ⁻¹ * (Wx / q) ^ κ := by
          rw [Real.exp_sub, Real.exp_log hδ0, Real.rpow_def_of_pos (div_pos hWx hq), mul_comm κ,
            div_eq_inv_mul]
  intro _
  calc volume Γ = ENNReal.ofReal (ρ * (volume K₀).toReal) := by
        rw [div_mul_cancel₀ _ hKpos.ne', ENNReal.ofReal_toReal hΓfin]
    _ ≤ ENNReal.ofReal (δ⁻¹ * (Wx / q) ^ κ * (volume K₀).toReal) := by gcongr
    _ = ENNReal.ofReal (δ⁻¹ * (Wx / q) ^ κ) * volume K₀ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hKfin]


/-- **(9.61): the weak Harnack inequality at small scales.** Constants depend only on `n`, `M`,
`μ`. -/
theorem small_weak_harnack (hn : 0 < n) {M μ : ℝ} (hM : 1 < M) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ ⦃ū : EuclideanSpace ℝ (Fin n) → ℝ⦄
      ⦃z₀ : EuclideanSpace ℝ (Fin n)⦄ ⦃r₀ s₀ : ℝ⦄ ⦃Ω₀ : Set (EuclideanSpace ℝ (Fin n))⦄,
      0 < r₀ → 0 < s₀ → closedBall z₀ (9 * √n * r₀) ⊆ Ω₀ → ContinuousOn ū Ω₀ →
      (∀ x ∈ Ω₀, 0 ≤ ū x) →
      (∀ (z : EuclideanSpace ℝ (Fin n)) (r s : ℝ), 0 < r → closedBall z r ⊆ Ω₀ → s₀ ≤ s →
        (∃ x ∈ ball z (r / 2), ū x ≤ s / 2) →
        ENNReal.ofReal μ * volume (ball z (r / (8 * √n))) ≤
          volume ({x | ū x < M * s} ∩ ball z (r / (8 * √n)))) →
      ∀ᵐ x' ∂(volume.restrict (ball z₀ r₀)),
        ∫⁻ x in ball z₀ r₀, ENNReal.ofReal (ū x) ^ p ≤
          ENNReal.ofReal C * volume (ball z₀ r₀) * ENNReal.ofReal (ū x' + s₀) ^ p := by
  set X : ℝ := √n ^ n
  have hX : 1 ≤ X := one_le_pow₀ (Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn))
  set δ : ℝ := 1 - μ / (2 * X)
  have hδ0 : 0 < δ := by
    have : μ / (2 * X) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    simp only [δ]; linarith
  have hδ1 : δ < 1 := by
    have : 0 < μ / (2 * X) := by positivity
    simp only [δ]; linarith
  have hM0 : 0 < M := one_pos.trans hM
  set C₉ : ℝ := Real.logb M (2 * M)
  have hC₉ : 0 < C₉ := Real.logb_pos hM (by linarith)
  have hlogM : 0 < Real.log M := Real.log_pos hM
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  set κ : ℝ := -Real.log δ / (C₉ * Real.log M)
  have hκ : 0 < κ := div_pos (neg_pos.2 hlogδ) (by positivity)
  set B : ℝ := δ⁻¹ * 2 ^ κ
  have hB : 0 < B := by positivity
  refine ⟨κ / 2, (1 + B) * X, by positivity, by positivity, ?_⟩
  intro ū z₀ r₀ s₀ Ω₀ hr₀ hs₀ hΩ₀ hcont hnn hME
  set K₀ := {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀}
  have hsn : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hsn1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn)
  have hK₀m : MeasurableSet K₀ := measurableSet_cube' z₀ r₀
  have hK₀Ω : K₀ ⊆ Ω₀ := fun x hx => hΩ₀ (by
    rw [mem_closedBall, dist_eq_norm]
    have := norm_le_of_mem_cube hr₀.le fun i => (hx i).le
    nlinarith)
  have hballK : ball z₀ r₀ ⊆ K₀ := fun x hx => mem_cube_of_mem_ball hx
  have hdist := ae_volume_superlevel_le hn hM hμ hμ1 hr₀ hs₀ hΩ₀ hcont hME
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hballK hdist,
    ae_restrict_mem measurableSet_ball] with x' hx' hx'b
  set W : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (ū x) s₀
  set m := W x'
  have hm : 0 < m := lt_max_of_lt_right hs₀
  -- The tail bound for `t > m`.
  have htail : ∀ t, m < t → (volume.restrict K₀) {y | ENNReal.ofReal t < ENNReal.ofReal (W y)} ≤
      ENNReal.ofReal (t ^ (-κ)) * (ENNReal.ofReal (B * m ^ κ) * volume K₀) := by
    intro t ht
    have ht0 : 0 < t := hm.trans ht
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (half_lt_self ht0)
    have hq0 : (0 : ℝ) < q := (half_pos ht0).trans hq1
    rw [Measure.restrict_apply' hK₀m]
    have hsub : {y | ENNReal.ofReal t < ENNReal.ofReal (W y)} ∩ K₀ ⊆
        {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ (q : ℝ) ≤ max (ū x) s₀} := by
      rintro y ⟨hy, hyK⟩
      rw [Set.mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff'] at hy
      exact ⟨hyK, hq2.le.trans hy.1.le⟩
    refine (measure_mono hsub).trans ((hx' q hq0).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    have h1 : m / q ≤ 2 * m / t := by
      rw [div_le_div_iff₀ hq0 ht0]; nlinarith
    calc δ⁻¹ * (m / q) ^ κ ≤ δ⁻¹ * (2 * m / t) ^ κ := by
          gcongr
      _ = t ^ (-κ) * (B * m ^ κ) := by
          rw [Real.div_rpow (by positivity) ht0.le, Real.mul_rpow (by norm_num) hm.le,
            Real.rpow_neg ht0.le]
          simp only [B]
          field_simp
  have hu : AEMeasurable (fun y ↦ ENNReal.ofReal (W y)) (volume.restrict K₀) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hcont.mono hK₀Ω).sup continuousOn_const).aemeasurable hK₀m)
  have hlc := TauCeti.lintegral_rpow_le_of_measure_lt_le_rpow_mul (volume.restrict K₀) hu
    (p := κ / 2) (ε := κ) (by positivity) (by linarith) hm htail
  rw [Measure.restrict_apply_univ] at hlc
  have hK₀vol := volume_cube_le hn z₀ hr₀.le
  have hmle : ENNReal.ofReal (m ^ (κ / 2)) ≤ ENNReal.ofReal (ū x' + s₀) ^ (κ / 2) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hm.le (by positivity)]
    gcongr
    exact max_le (by linarith) (by linarith [hnn x' (hK₀Ω (hballK hx'b))])
  have e1 : ENNReal.ofReal (m ^ (κ / 2)) * volume K₀ +
      ENNReal.ofReal (κ / 2 / (κ - κ / 2) * m ^ (κ / 2 - κ)) *
        (ENNReal.ofReal (B * m ^ κ) * volume K₀) =
      ENNReal.ofReal (1 + B) * ENNReal.ofReal (m ^ (κ / 2)) * volume K₀ := by
    have e2 : κ / 2 / (κ - κ / 2) * m ^ (κ / 2 - κ) * (B * m ^ κ) = B * m ^ (κ / 2) := by
      have : κ / 2 / (κ - κ / 2) = 1 := by field_simp; ring
      rw [this, one_mul, mul_left_comm, ← Real.rpow_add hm]
      ring_nf
    have hnn' : 0 ≤ κ / 2 / (κ - κ / 2) * m ^ (κ / 2 - κ) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hm.le _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hnn', e2, ← add_mul,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  rw [e1] at hlc
  calc ∫⁻ x in ball z₀ r₀, ENNReal.ofReal (ū x) ^ (κ / 2)
      ≤ ∫⁻ x in ball z₀ r₀, ENNReal.ofReal (W x) ^ (κ / 2) :=
        lintegral_mono fun x => by gcongr; exact le_max_left _ _
    _ ≤ ∫⁻ x in K₀, ENNReal.ofReal (W x) ^ (κ / 2) := lintegral_mono_set hballK
    _ ≤ ENNReal.ofReal (1 + B) * ENNReal.ofReal (m ^ (κ / 2)) * volume K₀ := hlc
    _ ≤ ENNReal.ofReal (1 + B) * ENNReal.ofReal (ū x' + s₀) ^ (κ / 2) *
          (ENNReal.ofReal X * volume (ball z₀ r₀)) := by gcongr
    _ = ENNReal.ofReal ((1 + B) * X) * volume (ball z₀ r₀) *
          ENNReal.ofReal (ū x' + s₀) ^ (κ / 2) := by
        rw [ENNReal.ofReal_mul (by positivity)]; ring

end ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

end
