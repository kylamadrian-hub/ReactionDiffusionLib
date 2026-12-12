/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.HeatConvTranslation

/-!
# Heat-kernel estimates with exponential weights

For `λ ≥ 0` and `r : ℕ` we use the weights

* `decayWeight λ r x = e^{−λx} (1 + |x|)^r`, the size of a solution that decays like `x^r e^{−λx}`;
* `growthWeight λ r z = e^{λ|z|} (1 + |z|)^r`, so that
  `decayWeight x ≤ decayWeight a · growthWeight (x − a)`.

The basic fact is `growthWeight z ≤ C e^{z²/(8T₁)}`, whence `G(T, z) growthWeight z ≤ C√2 G(2T, z)`
for `T ≤ T₁`. This gives the weighted moment bounds and a weighted Lipschitz bound for heat
convolutions.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

/-- `e^{−λx} (1 + |x|)^r`. -/
@[expose] noncomputable def decayWeight (lam : ℝ) (r : ℕ) (x : ℝ) : ℝ := exp
    (-(lam * x)) * (1 + |x|) ^ r

/-- `e^{λ|z|} (1 + |z|)^r`. -/
@[expose] noncomputable def growthWeight (lam : ℝ) (r : ℕ) (z : ℝ) : ℝ := exp
    (lam * |z|) * (1 + |z|) ^ r

variable {lam : ℝ} {r : ℕ}

theorem decayWeight_pos (x : ℝ) : 0 < decayWeight lam r x := by unfold decayWeight; positivity

theorem growthWeight_pos (z : ℝ) : 0 < growthWeight lam r z := by unfold growthWeight; positivity

theorem one_le_growthWeight (hlam : 0 ≤ lam) (z : ℝ) : 1 ≤ growthWeight lam r z := by
  unfold growthWeight
  have h1 : 1 ≤ exp (lam * |z|) := one_le_exp (by positivity)
  have h2 : 1 ≤ (1 + |z|) ^ r := one_le_pow₀ (by linarith [abs_nonneg z])
  nlinarith

theorem growthWeight_neg (z : ℝ) : growthWeight lam r
    (-z) = growthWeight lam r z := by unfold growthWeight; rw [abs_neg]

theorem continuous_decayWeight : Continuous (decayWeight lam r) := by unfold decayWeight; fun_prop

theorem continuous_growthWeight : Continuous
    (growthWeight lam r) := by unfold growthWeight; fun_prop

theorem growthWeight_mono (hlam : 0 ≤ lam) {a b : ℝ}
    (h : |a| ≤ |b|) : growthWeight lam r a ≤ growthWeight lam r b := by
  unfold growthWeight
  gcongr

theorem one_add_abs_le (x a : ℝ) : 1 + |x| ≤ (1 + |a|) * (1 + |x - a|) := by
  have := abs_sub_abs_le_abs_sub x a
  nlinarith [abs_nonneg a, abs_nonneg (x - a)]

/-- `decayWeight x ≤ decayWeight a · growthWeight (x − a)`. -/
theorem decayWeight_le (hlam : 0 ≤ lam)
    (x a : ℝ) : decayWeight lam r x ≤ decayWeight lam r a * growthWeight lam r (x - a) := by
  unfold decayWeight growthWeight
  have h1 : exp (-(lam * x)) ≤ exp (-(lam * a)) * exp (lam * |x - a|) := by
    rw [← exp_add]
    exact exp_le_exp.2 (by nlinarith [neg_abs_le (x - a)])
  have h2 : (1 + |x|) ^ r ≤ (1 + |a|) ^ r * (1 + |x - a|) ^ r := by
    rw [← mul_pow]; gcongr; exact one_add_abs_le x a
  calc exp (-(lam * x)) * (1 + |x|) ^ r
      ≤ (exp (-(lam * a)) * exp (lam * |x - a|)) * ((1 + |a|) ^ r * (1 + |x - a|) ^ r) := by
        gcongr
    _ = _ := by ring

/-- `growthWeight (a + b) ≤ growthWeight a · growthWeight b`. -/
theorem growthWeight_add_le (hlam : 0 ≤ lam) (a b : ℝ) : growthWeight lam r
    (a + b) ≤ growthWeight lam r a * growthWeight lam r b := by
  unfold growthWeight
  have h1 : exp (lam * |a + b|) ≤ exp (lam * |a|) * exp (lam * |b|) := by
    rw [← exp_add]; exact exp_le_exp.2 (by nlinarith [abs_add_le a b])
  have h2 : (1 + |a + b|) ^ r ≤ (1 + |a|) ^ r * (1 + |b|) ^ r := by
    rw [← mul_pow]; gcongr
    nlinarith [abs_add_le a b, abs_nonneg a, abs_nonneg b]
  calc exp (lam * |a + b|) * (1 + |a + b|) ^ r
      ≤ (exp (lam * |a|) * exp (lam * |b|)) * ((1 + |a|) ^ r * (1 + |b|) ^ r) := by gcongr
    _ = _ := by ring

/-- **`growthWeight` is dominated by any Gaussian growth.** -/
theorem growthWeight_le_exp_sq {a : ℝ} (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ z, growthWeight lam r z ≤ C * exp (a * z ^ 2) := by
  refine ⟨r.factorial * exp 1 * exp ((lam + 1) ^ 2 / (4 * a)), by positivity, fun z => ?_⟩
  have h1 : (1 + |z|) ^ r ≤ r.factorial * exp (1 + |z|) := by
    have := Real.pow_div_factorial_le_exp (1 + |z|) (by positivity) r
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h2 : (lam + 1) * |z| ≤ (lam + 1) ^ 2 / (4 * a) + a * z ^ 2 := by
    have h3 : 0 ≤ (2 * a * |z| - (lam + 1)) ^ 2 := sq_nonneg _
    have h4 : |z| ^ 2 = z ^ 2 := sq_abs z
    have h5 : (2 * a * |z| - (lam + 1)) ^ 2 =
        4 * a ^ 2 * z ^ 2 - 4 * a * (lam + 1) * |z| + (lam + 1) ^ 2 := by
      rw [← h4]; ring
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  unfold growthWeight
  calc exp (lam * |z|) * (1 + |z|) ^ r ≤ exp (lam * |z|) * (r.factorial * exp (1 + |z|)) := by
        gcongr
    _ = r.factorial * exp 1 * exp ((lam + 1) * |z|) := by
        have e1 : exp (1 + |z|) = exp 1 * exp |z| := exp_add _ _
        have e2 : exp ((lam + 1) * |z|) = exp (lam * |z|) * exp |z| := by
          rw [← exp_add]; ring_nf
        rw [e1, e2]; ring
    _ ≤ r.factorial * exp 1 * exp ((lam + 1) ^ 2 / (4 * a) + a * z ^ 2) := by gcongr
    _ = _ := by rw [exp_add]; ring

/-- `G(T, z) e^{z²/(8T)} = √2 G(2T, z)`. -/
theorem heatKernel_mul_exp_sq {T : ℝ} (hT : 0 < T) (z : ℝ) :
    heatKernel T z * exp (z ^ 2 / (8 * T)) = √2 * heatKernel (2 * T) z := by
  unfold heatKernel
  have h8 : √(4 * π * (2 * T)) = √2 * √(4 * π * T) := by
    rw [← sqrt_mul (by norm_num)]; ring_nf
  rw [h8, div_mul_eq_mul_div, ← exp_add]
  have he : -z ^ 2 / (4 * T) + z ^ 2 / (8 * T) = -z ^ 2 / (4 * (2 * T)) := by
    field_simp; ring
  rw [he]
  have : 0 < √2 := by positivity
  have : 0 < √(4 * π * T) := sqrt_pos.2 (by positivity)
  field_simp

/-- **Domination by a wider Gaussian.** For `0 < T ≤ T₁`, `G(T,z) growthWeight z ≤ C√2 G(2T,z)`. -/
theorem exists_hk_growthWeight_le {T₁ : ℝ} (hT₁ : 0 < T₁) :
    ∃ C, 0 ≤ C ∧ ∀ T, 0 < T → T ≤ T₁ → ∀ z,
      heatKernel T z * growthWeight lam r z ≤ C * √2 * heatKernel (2 * T) z := by
  obtain ⟨C, hC, hom⟩ :=
      growthWeight_le_exp_sq (lam := lam) (r := r) (by positivity : (0 : ℝ) < 1 / (8 * T₁))
  refine ⟨C, hC, fun T hT hTT z => ?_⟩
  have h1 : exp (1 / (8 * T₁) * z ^ 2) ≤ exp (z ^ 2 / (8 * T)) := by
    apply exp_le_exp.2
    have : 1 / (8 * T₁) ≤ 1 / (8 * T) := by gcongr
    calc 1 / (8 * T₁) * z ^ 2 ≤ 1 / (8 * T) * z ^ 2 := by gcongr
      _ = z ^ 2 / (8 * T) := by ring
  have hG := heatKernel_nonneg T z
  calc heatKernel T z * growthWeight lam r z ≤ heatKernel T z * (C * exp
      (1 / (8 * T₁) * z ^ 2)) := by
        gcongr; exact hom z
    _ ≤ heatKernel T z * (C * exp (z ^ 2 / (8 * T))) := by gcongr
    _ = C * (heatKernel T z * exp (z ^ 2 / (8 * T))) := by ring
    _ = C * √2 * heatKernel (2 * T) z := by rw [heatKernel_mul_exp_sq hT]; ring

theorem integrable_hk_growthWeight {T : ℝ} (hT : 0 < T) :
    Integrable fun z => heatKernel T z * growthWeight lam r z := by
  obtain ⟨C, hC, hle⟩ := exists_hk_growthWeight_le (lam := lam) (r := r) hT
  refine ((integrable_heatKernel (by positivity : (0 : ℝ) < 2 * T)).const_mul (C * √2)).mono'
    (((continuous_heatKernel T).mul continuous_growthWeight).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (growthWeight_pos z).le)]
  exact hle T hT le_rfl z

theorem integrable_abs_hk_growthWeight {T : ℝ} (hT : 0 < T) :
    Integrable fun z => |z| * (heatKernel T z * growthWeight lam r z) := by
  obtain ⟨C, hC, hle⟩ := exists_hk_growthWeight_le (lam := lam) (r := r) hT
  have hI : Integrable fun z => |z| * heatKernel (2 * T) z := by
    have e : (fun z => |z| * heatKernel (2 * T) z) = fun z => 2 * (2 * T) * |hkD (2 * T) z| := by
      funext z
      unfold hkD
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (2 * T)),
        abs_of_nonneg (heatKernel_nonneg _ z)]
      field_simp
    rw [e]
    exact ((integrable_hkD (by positivity)).abs).const_mul _
  refine (hI.const_mul (C * √2)).mono'
    ((continuous_abs.mul
        ((continuous_heatKernel T).mul continuous_growthWeight)).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg z)
    (mul_nonneg (heatKernel_nonneg _ _) (growthWeight_pos z).le))]
  calc |z| * (heatKernel T z * growthWeight lam r z) ≤ |z| * (C * √2 * heatKernel (2 * T) z) :=
        mul_le_mul_of_nonneg_left (hle T hT le_rfl z) (abs_nonneg z)
    _ = C * √2 * (|z| * heatKernel (2 * T) z) := by ring

/-- **Weighted moments.** For `0 < T ≤ T₁`: `∫ G(T,z) growthWeight z ≤ M₀` and
`∫ |z| G(T,z) growthWeight z ≤ M₁ √T`. -/
theorem exists_hk_growthWeight_moments {T₁ : ℝ} (hT₁ : 0 < T₁) :
    ∃ M₀ M₁, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ ∀ T, 0 < T → T ≤ T₁ →
      (∫ z, heatKernel T z * growthWeight lam r z) ≤ M₀ ∧
      (∫ z, |z| * (heatKernel T z * growthWeight lam r z)) ≤ M₁ * √T := by
  obtain ⟨C, hC, hle⟩ := exists_hk_growthWeight_le (lam := lam) (r := r) hT₁
  refine ⟨C * √2, C * √2 * (2 * √2 / √π), by positivity, by positivity, fun T hT hTT => ⟨?_, ?_⟩⟩
  · calc (∫ z, heatKernel T z * growthWeight lam r z) ≤ ∫ z, C * √2 * heatKernel (2 * T) z :=
          integral_mono (integrable_hk_growthWeight hT)
            ((integrable_heatKernel (by positivity)).const_mul _) fun z => hle T hT hTT z
      _ = C * √2 := by rw [integral_const_mul, integral_heatKernel (by positivity), mul_one]
  · have hm := integral_abs_mul_heatKernel (by positivity : (0 : ℝ) < 2 * T)
    calc (∫ z, |z| * (heatKernel T z * growthWeight lam r z))
        ≤ ∫ z, C * √2 * (|z| * heatKernel (2 * T) z) := by
          refine integral_mono (integrable_abs_hk_growthWeight hT) ?_ fun z => ?_
          · refine Integrable.const_mul ?_ _
            have e : (fun z => |z| * heatKernel (2 * T) z) =
                fun z => 2 * (2 * T) * |hkD (2 * T) z| := by
              funext z
              unfold hkD
              rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (2 * T)),
                abs_of_nonneg (heatKernel_nonneg _ z)]
              field_simp
            rw [e]
            exact ((integrable_hkD (by positivity)).abs).const_mul _
          · change |z| * (heatKernel T z * growthWeight lam r z) ≤ C * √2 *
              (|z| * heatKernel (2 * T) z)
            calc |z| * (heatKernel T z *
                growthWeight lam r z) ≤ |z| * (C * √2 * heatKernel (2 * T) z) :=
                  mul_le_mul_of_nonneg_left (hle T hT hTT z) (abs_nonneg z)
              _ = _ := by ring
      _ = C * √2 * (2 * (2 * T) / √(π * (2 * T))) := by rw [integral_const_mul, hm]
      _ = C * √2 * (2 * √2 / √π) * √T := by
          have hs : √(π * (2 * T)) = √π * √2 * √T := by
            rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]; ring_nf
          rw [hs, show (2 : ℝ) * T = √2 * √2 * (√T * √T) by
            rw [mul_self_sqrt (by norm_num), mul_self_sqrt hT.le]]
          have : 0 < √π := sqrt_pos.2 pi_pos
          have : 0 < √T := sqrt_pos.2 hT
          have : 0 < √2 := by positivity
          field_simp

/-! ### Weighted convolutions -/

theorem integrable_conv_decayWeight (hlam : 0 ≤ lam) {T : ℝ} (hT : 0 < T) {φ : ℝ → ℝ} {A : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hA : ∀ x, |φ x| ≤ A * decayWeight lam r x) (y : ℝ) :
    Integrable fun x => heatKernel T (y - x) * φ x := by
  have hI : Integrable fun x => heatKernel T (y - x) * growthWeight lam r (y - x) :=
    (integrable_hk_growthWeight (lam := lam) (r := r) hT).comp_sub_left y
  refine (hI.const_mul (A * decayWeight lam r y)).mono'
    (((continuous_heatKernel T).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hφ) (Eventually.of_forall fun x => ?_)
  have hA0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hA 0)
    exact nonneg_of_mul_nonneg_left this (decayWeight_pos 0)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
  have h1 := decayWeight_le (r := r) hlam x y
  have h2 : growthWeight lam r (x - y) = growthWeight lam r
      (y - x) := by rw [← growthWeight_neg, neg_sub]
  calc heatKernel T (y - x) * |φ x| ≤ heatKernel T (y - x) * (A * (decayWeight lam r y *
        growthWeight lam r (y - x))) := by
        have key : A * decayWeight lam r x ≤ A *
            (decayWeight lam r y * growthWeight lam r (y - x)) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hA0
        exact mul_le_mul_of_nonneg_left ((hA x).trans key) (heatKernel_nonneg _ _)
    _ = A * decayWeight lam r y * (heatKernel T (y - x) * growthWeight lam r (y - x)) := by ring

/-- `|∫ G(T, y − x) φ(x) dx| ≤ A M₀ decayWeight y` when `|φ| ≤ A decayWeight`. -/
theorem abs_conv_decayWeight_le (hlam : 0 ≤ lam) {T M₀ : ℝ} (hT : 0 < T)
    (hM₀ : (∫ z, heatKernel T z * growthWeight lam r z) ≤ M₀) {φ : ℝ → ℝ} {A : ℝ}
    (hA : ∀ x, |φ x| ≤ A * decayWeight lam r x) (y : ℝ) :
    |∫ x, heatKernel T (y - x) * φ x| ≤ A * M₀ * decayWeight lam r y := by
  have hA0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hA 0)
    exact nonneg_of_mul_nonneg_left this (decayWeight_pos 0)
  have hI : Integrable fun x => heatKernel T (y - x) * growthWeight lam r (y - x) :=
    (integrable_hk_growthWeight (lam := lam) (r := r) hT).comp_sub_left y
  calc |∫ x, heatKernel T (y - x) * φ x| ≤ ∫ x, |heatKernel T (y - x) * φ x| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, A * decayWeight lam r y * (heatKernel T (y - x) * growthWeight lam r (y - x)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (hI.const_mul _) (Eventually.of_forall fun x => ?_)
        change |heatKernel T (y - x) * φ x| ≤ A * decayWeight lam r y *
          (heatKernel T (y - x) * growthWeight lam r (y - x))
        rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
        have h1 := decayWeight_le (r := r) hlam x y
        have h2 : growthWeight lam r (x - y) = growthWeight lam r
            (y - x) := by rw [← growthWeight_neg, neg_sub]
        calc heatKernel T (y - x) * |φ x| ≤ heatKernel T (y - x) * (A * (decayWeight lam r y *
              growthWeight lam r (y - x))) := by
              have key : A * decayWeight lam r x ≤ A *
                  (decayWeight lam r y * growthWeight lam r (y - x)) := by
                rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hA0
              exact mul_le_mul_of_nonneg_left ((hA x).trans key) (heatKernel_nonneg _ _)
          _ = _ := by ring
    _ = A * decayWeight lam r y * ∫ z, heatKernel T z * growthWeight lam r z := by
        rw [integral_const_mul]
        congr 1
        exact integral_sub_left_eq_self (fun z => heatKernel T z * growthWeight lam r z) volume y
    _ ≤ A * decayWeight lam r y * M₀ := by gcongr; exact mul_nonneg hA0 (decayWeight_pos y).le
    _ = A * M₀ * decayWeight lam r y := by ring

/-- Pointwise bound for a kernel difference: for `|a − b| ≤ 1`,
`|G(T, a−x) − G(T, b−x)| ≤ |a−b| (|a−x|+1)/(2T) √2 e^{1/(4T)} G(2T, a−x)`. -/
theorem abs_hk_sub_le {T : ℝ} (hT : 0 < T) {a b : ℝ} (hab : |a - b| ≤ 1) (x : ℝ) :
    |heatKernel T (a - x) - heatKernel T (b - x)| ≤
      |a - b| * ((|a - x| + 1) / (2 * T) * √2 * exp (1 / (4 * T)) *
        heatKernel (2 * T) (a - x)) := by
  rw [heatKernel_sub_eq hT a b x]
  have hbound : ∀ η ∈ uIoc b a, ‖-hkD T (η - x)‖ ≤
      (|a - x| + 1) / (2 * T) * √2 * exp (1 / (4 * T)) * heatKernel (2 * T) (a - x) := by
    intro η hη
    have hη' : |η - a| ≤ 1 := by
      have := uIoc_subset_uIcc hη
      rw [mem_uIcc] at this
      rcases this with h | h
      · rw [abs_le] at hab ⊢; constructor <;> linarith [h.1, h.2]
      · rw [abs_le] at hab ⊢; constructor <;> linarith [h.1, h.2]
    rw [norm_neg, Real.norm_eq_abs]
    unfold hkD
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * T),
      abs_of_nonneg (heatKernel_nonneg _ _)]
    have hnum : |η - x| ≤ |a - x| + 1 := by
      have := abs_sub_le (η - x) (a - x) 0
      calc |η - x| ≤ |a - x| + |η - a| := by
            have := abs_add_le (a - x) (η - a); rw [show a - x + (η - a) = η - x by ring] at this
            linarith
        _ ≤ _ := by linarith
    have hG : heatKernel T (η - x) ≤ √2 * exp (1 / (4 * T)) * heatKernel (2 * T) (a - x) := by
      have hsq : (a - x) ^ 2 / 2 - 1 ≤ (η - x) ^ 2 := by
        have : (a - x) ^ 2 ≤ 2 * (η - x) ^ 2 + 2 * (η - a) ^ 2 := by
          nlinarith [sq_nonneg ((η - x) + (η - a))]
        have h1 : (η - a) ^ 2 ≤ 1 := by
          have := sq_abs (η - a)
          nlinarith [abs_nonneg (η - a)]
        nlinarith
      have hT2 := heatKernel_mul_exp_sq hT (a - x)
      have hle : heatKernel T (η - x) ≤ exp (1 / (4 * T)) * (heatKernel T (a - x) *
          exp ((a - x) ^ 2 / (8 * T))) := by
        have e1 : exp (1 / (4 * T)) * (heatKernel T (a - x) * exp ((a - x) ^ 2 / (8 * T))) =
            exp (1 / (4 * T) + (-(a - x) ^ 2 / (4 * T) + (a - x) ^ 2 / (8 * T))) /
              √(4 * π * T) := by
          unfold heatKernel; rw [exp_add, exp_add]; ring
        rw [e1]
        unfold heatKernel
        apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
        apply exp_le_exp.2
        have e : 1 / (4 * T) + (-(a - x) ^ 2 / (4 * T) + (a - x) ^ 2 / (8 * T)) -
            (-(η - x) ^ 2 / (4 * T)) = ((η - x) ^ 2 - (a - x) ^ 2 / 2 + 1) / (4 * T) := by
          field_simp; ring
        have : 0 ≤ ((η - x) ^ 2 - (a - x) ^ 2 / 2 + 1) / (4 * T) :=
          div_nonneg (by linarith) (by positivity)
        linarith
      rw [hT2] at hle
      linarith
    calc |η - x| / (2 * T) * heatKernel T (η - x)
        ≤ (|a - x| + 1) / (2 * T) * (√2 * exp (1 / (4 * T)) * heatKernel (2 * T) (a - x)) :=
          mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity)) hG
            (heatKernel_nonneg _ _) (by positivity)
      _ = _ := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at this
  calc _ ≤ _ := this
    _ = _ := by ring

end ReactionDiffusionLib.Heat
