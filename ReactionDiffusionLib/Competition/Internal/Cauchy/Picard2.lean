/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Cauchy.ScaledDuhamel
public import ReactionDiffusionLib.Competition.Internal.Cauchy.KernelHelpers

/-!
# Picard iteration for the clipped Lotka–Volterra system

Fix `R ≥ 0`, `r, a, b ≥ 0`, `d ≥ 0` and measurable data `u₀`, `v₀` (the estimates below do not
use bounds on the data). With the clip `c = exClip R` and `lvF R γ u (τ, z) = c(u) (γ − c(u))`,
the clipped sources are

`lvFu = c(u) (1 − a c(v) − c(u))`, `lvFv = r c(v) (1 − b c(u) − c(v))`,

bounded by `B = (1 + r) R Λ` and Lipschitz with constant `(1 + r) Λ` in `|Δu| + |Δv|`, where
`Λ = 1 + (a + b + 2) R`. The Picard iterates (`lvIter`)

`u_{k+1} = G_t ∗ u₀ + ∫₀ᵗ G_{t−τ} ∗ lvFu(u_k, v_k)`,
`v_{k+1} = G_{dt} ∗ v₀ + ∫₀ᵗ G_{d(t−τ)} ∗ lvFv(u_k, v_k)`

are jointly measurable, vanish for `t ≤ 0`, and satisfy `|Δ_k| ≤ B L^k t^{k+1}/(k+1)!`
(`L = 2 (1 + r) Λ`, `lvIter_diff_le`). They converge pointwise (`lvLimU`, `lvLimV`), and the
limits are measurable and solve the clipped Duhamel system (`lvLim_duhamel`).
-/

public section

open ReactionDiffusionLib.Cauchy

namespace ReactionDiffusionLib.Competition.Internal.Cauchy

open Set Filter Topology MeasureTheory

/-! ## The clipped nonlinearity -/

/-- The clipped logistic term `c (γ − c)`, `c = exClip R (u (τ, z))`. -/
@[expose] noncomputable def lvF (R : ℝ) (γ u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  clipTo R (u q) * (γ q - clipTo R (u q))

/-- The clipped source of the `u`-equation, `c(u) (1 − a c(v) − c(u))`. -/
@[expose] noncomputable def lvFu (R a : ℝ) (u v : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  lvF R (fun q => 1 - a * clipTo R (v q)) u

/-- The clipped source of the `v`-equation, `r c(v) (1 − b c(u) − c(v))`. -/
@[expose] noncomputable def lvFv (R r b : ℝ) (u v : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => r * lvF R (fun q => 1 - b * clipTo R (u q)) v q

lemma lvF_measurable {R : ℝ} {γ u : ℝ × ℝ → ℝ} (hγ : Measurable γ) (hu : Measurable u) :
    Measurable (lvF R γ u) := by
  have hc : Measurable (fun q => clipTo R (u q)) := (exClip_continuous R).measurable.comp hu
  exact hc.mul (hγ.sub hc)

lemma lv_clip_measurable (R : ℝ) {u : ℝ × ℝ → ℝ} (hu : Measurable u) :
    Measurable (fun q => clipTo R (u q)) :=
  (exClip_continuous R).measurable.comp hu

lemma lvFu_measurable {R a : ℝ} {u v : ℝ × ℝ → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (lvFu R a u v) :=
  lvF_measurable (measurable_const.sub (measurable_const.mul (lv_clip_measurable R hv))) hu

lemma lvFv_measurable {R r b : ℝ} {u v : ℝ × ℝ → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (lvFv R r b u v) :=
  measurable_const.mul
    (lvF_measurable (measurable_const.sub (measurable_const.mul (lv_clip_measurable R hu))) hv)

lemma lvF_abs_le {R G : ℝ} (hR : 0 ≤ R) {γ : ℝ × ℝ → ℝ} (u : ℝ × ℝ → ℝ) {q : ℝ × ℝ}
    (hγ : |γ q| ≤ G) : |lvF R γ u q| ≤ R * (G + R) := by
  unfold lvF
  have h0 := exClip_nonneg R (u q)
  have h1 := exClip_le hR (u q)
  have hg := abs_le.1 hγ
  rw [abs_mul, abs_of_nonneg h0]
  refine mul_le_mul h1 ?_ (abs_nonneg _) hR
  rw [abs_le]; constructor <;> linarith

lemma lvF_lip {R G : ℝ} (hR : 0 ≤ R) {γ γ' u u' : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hγ : |γ q| ≤ G) :
    |lvF R γ u q - lvF R γ' u' q| ≤ (G + 2 * R) * |u q - u' q| + R * |γ q - γ' q| := by
  unfold lvF
  set c := clipTo R (u q)
  set c' := clipTo R (u' q)
  have hc0 : 0 ≤ c := exClip_nonneg _ _
  have hc'0 : 0 ≤ c' := exClip_nonneg _ _
  have hc1 : c ≤ R := exClip_le hR _
  have hc'1 : c' ≤ R := exClip_le hR _
  have hg := abs_le.1 hγ
  have hcc : |c - c'| ≤ |u q - u' q| := exClip_lip _ _ _
  have e : c * (γ q - c) - c' * (γ' q - c') = (c - c') * (γ q - c - c') + c' * (γ q - γ' q) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, mul_comm]
    refine mul_le_mul ?_ hcc (abs_nonneg _) (by linarith [abs_nonneg (γ q)])
    rw [abs_le]; constructor <;> linarith
  · rw [abs_mul, abs_of_nonneg hc'0]
    exact mul_le_mul_of_nonneg_right hc'1 (abs_nonneg _)

lemma lv_gamma_abs_le {R a : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (w : ℝ) :
    |1 - a * clipTo R w| ≤ 1 + a * R := by
  have h0 := mul_nonneg ha (exClip_nonneg R w)
  have h1 := mul_le_mul_of_nonneg_left (exClip_le hR w) ha
  rw [abs_le]; constructor <;> linarith

lemma lv_gamma_sub {R a : ℝ} (ha : 0 ≤ a) (w w' : ℝ) :
    |(1 - a * clipTo R w) - (1 - a * clipTo R w')| ≤ a * |w - w'| := by
  rw [show (1 - a * clipTo R w) - (1 - a * clipTo R w') = a * (clipTo R w' - clipTo R w) by
    ring, abs_mul, abs_of_nonneg ha, abs_sub_comm w w']
  exact mul_le_mul_of_nonneg_left (exClip_lip _ _ _) ha

/-- The constant `Λ = 1 + (a + b + 2) R`. -/
@[expose] noncomputable def lvΛ (R a b : ℝ) : ℝ := 1 + (a + b + 2) * R

lemma lvFu_abs_le {R r a b : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : |lvFu R a u v q| ≤ (1 + r) * R * lvΛ R a b := by
  refine (lvF_abs_le hR u (lv_gamma_abs_le hR ha (v q))).trans ?_
  unfold lvΛ
  have : 0 ≤ R * (1 + (a + b + 2) * R) := by positivity
  nlinarith [mul_nonneg hR (mul_nonneg hb hR), mul_nonneg hR hR]

lemma lvFv_abs_le {R r a b : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : |lvFv R r b u v q| ≤ (1 + r) * R * lvΛ R a b := by
  unfold lvFv
  rw [abs_mul, abs_of_nonneg hr]
  have h := lvF_abs_le (γ := fun q => 1 - b * clipTo R (u q)) (q := q) hR v
    (lv_gamma_abs_le hR hb (u q))
  have h2 : R * (1 + b * R + R) ≤ R * lvΛ R a b := by
    unfold lvΛ
    nlinarith [mul_nonneg hR (mul_nonneg ha hR), mul_nonneg hR hR]
  have h3 : 0 ≤ R * lvΛ R a b := by unfold lvΛ; positivity
  calc r * |lvF R (fun q => 1 - b * clipTo R (u q)) v q| ≤ r * (R * lvΛ R a b) :=
        mul_le_mul_of_nonneg_left (h.trans h2) hr
    _ ≤ (1 + r) * R * lvΛ R a b := by nlinarith

lemma lvFu_lip {R r a b : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u v u' v' : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    |lvFu R a u v q - lvFu R a u' v' q| ≤
      (1 + r) * lvΛ R a b * (|u q - u' q| + |v q - v' q|) := by
  unfold lvFu
  refine (lvF_lip hR (lv_gamma_abs_le hR ha (v q))).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (lv_gamma_sub (R := R) ha (v q) (v' q)) hR
  have hu := abs_nonneg (u q - u' q)
  have hv := abs_nonneg (v q - v' q)
  have hΛ : 0 ≤ lvΛ R a b := by unfold lvΛ; positivity
  unfold lvΛ at hΛ ⊢
  nlinarith [mul_nonneg (mul_nonneg hb hR) hu, mul_nonneg (mul_nonneg ha hR) hv,
    mul_nonneg hR hv, mul_nonneg hr (mul_nonneg hΛ hu), mul_nonneg hr (mul_nonneg hΛ hv),
    mul_nonneg hv (show (0 : ℝ) ≤ 1 by norm_num)]

lemma lvFv_lip {R r a b : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u v u' v' : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    |lvFv R r b u v q - lvFv R r b u' v' q| ≤
      (1 + r) * lvΛ R a b * (|u q - u' q| + |v q - v' q|) := by
  unfold lvFv
  rw [← mul_sub, abs_mul, abs_of_nonneg hr]
  have h := lvF_lip (γ := fun q => 1 - b * clipTo R (u q))
    (γ' := fun q => 1 - b * clipTo R (u' q)) (u := v) (u' := v') (q := q) hR
    (lv_gamma_abs_le hR hb (u q))
  have h1 := mul_le_mul_of_nonneg_left (lv_gamma_sub (R := R) hb (u q) (u' q)) hR
  have hu := abs_nonneg (u q - u' q)
  have hv := abs_nonneg (v q - v' q)
  have hΛ : 0 ≤ lvΛ R a b := by unfold lvΛ; positivity
  have h2 : |lvF R (fun q => 1 - b * clipTo R (u q)) v q -
      lvF R (fun q => 1 - b * clipTo R (u' q)) v' q| ≤
      lvΛ R a b * (|u q - u' q| + |v q - v' q|) := by
    refine h.trans ?_
    unfold lvΛ
    nlinarith [mul_nonneg (mul_nonneg ha hR) hv, mul_nonneg (mul_nonneg hb hR) hu,
      mul_nonneg (mul_nonneg ha hR) hu, mul_nonneg hR hu]
  have h3 : 0 ≤ lvΛ R a b * (|u q - u' q| + |v q - v' q|) := by positivity
  calc r * |lvF R (fun q => 1 - b * clipTo R (u q)) v q -
        lvF R (fun q => 1 - b * clipTo R (u' q)) v' q|
      ≤ r * (lvΛ R a b * (|u q - u' q| + |v q - v' q|)) := mul_le_mul_of_nonneg_left h2 hr
    _ ≤ (1 + r) * lvΛ R a b * (|u q - u' q| + |v q - v' q|) := by nlinarith

/-! ## The Picard iterates -/

/-- The Picard iterates `(u_k, v_k)` of the clipped Lotka–Volterra system. -/
@[expose] noncomputable def lvIter (d r a b R : ℝ) (u₀ v₀ : ℝ → ℝ) :
    ℕ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)
  | 0 => (fun q => lvConv 1 q.1 u₀ q.2, fun q => lvConv d q.1 v₀ q.2)
  | k + 1 =>
    (fun q => lvConv 1 q.1 u₀ q.2 +
        lvDuh 1 (lvFu R a (lvIter d r a b R u₀ v₀ k).1 (lvIter d r a b R u₀ v₀ k).2) q.1 q.2,
      fun q => lvConv d q.1 v₀ q.2 +
        lvDuh d (lvFv R r b (lvIter d r a b R u₀ v₀ k).1 (lvIter d r a b R u₀ v₀ k).2) q.1 q.2)

lemma lvIter_measurable {d r a b R : ℝ} (hd : 0 ≤ d) {u₀ v₀ : ℝ → ℝ} (hu₀ : Measurable u₀)
    (hv₀ : Measurable v₀) (k : ℕ) :
    Measurable (lvIter d r a b R u₀ v₀ k).1 ∧ Measurable (lvIter d r a b R u₀ v₀ k).2 := by
  induction k with
  | zero => exact ⟨lv_conv_measurable 1 hu₀, lv_conv_measurable d hv₀⟩
  | succ k ih =>
    exact ⟨(lv_conv_measurable 1 hu₀).add (lv_duh_measurable zero_le_one
        (lvFu_measurable ih.1 ih.2)),
      (lv_conv_measurable d hv₀).add (lv_duh_measurable hd (lvFv_measurable ih.1 ih.2))⟩

lemma lvIter_of_nonpos {d r a b R : ℝ} (hd : 0 ≤ d) (u₀ v₀ : ℝ → ℝ) (k : ℕ) {q : ℝ × ℝ}
    (hq : q.1 ≤ 0) : (lvIter d r a b R u₀ v₀ k).1 q = 0 ∧ (lvIter d r a b R u₀ v₀ k).2 q = 0 := by
  cases k with
  | zero => exact ⟨lv_conv_of_nonpos zero_le_one hq _ _, lv_conv_of_nonpos hd hq _ _⟩
  | succ k =>
    simp only [lvIter]
    rw [lv_conv_of_nonpos zero_le_one hq, lv_duh_of_nonpos zero_le_one hq,
      lv_conv_of_nonpos hd hq, lv_duh_of_nonpos hd hq]
    simp

/-! ## The contraction estimate -/

/-- One step of the contraction estimate for a Duhamel term. -/
lemma lv_step {δ B L C : ℝ} (k : ℕ) {F₁ F₂ : ℝ × ℝ → ℝ} (h₁ : Measurable F₁)
    (h₂ : Measurable F₂) (hC₁ : ∀ q, |F₁ q| ≤ C) (hC₂ : ∀ q, |F₂ q| ≤ C)
    (hF : ∀ τ z, 0 ≤ τ → |F₁ (τ, z) - F₂ (τ, z)| ≤
      L * (B * L ^ k * τ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |lvDuh δ F₁ t x - lvDuh δ F₂ t x| ≤
      B * L ^ (k + 1) * t ^ (k + 1 + 1) / (Nat.factorial (k + 1 + 1) : ℝ) := by
  rw [lv_duh_sub δ h₁ h₂ hC₁ hC₂]
  calc |∫ τ in (0 : ℝ)..t, ∫ z, heatKernel (δ * (t - τ)) (x - z) * (F₁ (τ, z) - F₂ (τ, z))|
      ≤ ∫ τ in (0 : ℝ)..t, L * (B * L ^ k * τ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le ht
          (Eventually.of_forall fun τ hτ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
        rw [Real.norm_eq_abs]
        exact dh_conv_abs_le _ _ fun z => hF τ z hτ.1.le
    _ = B * L ^ (k + 1) * t ^ (k + 1 + 1) / (Nat.factorial (k + 1 + 1) : ℝ) := by
        simp_rw [mul_div_assoc]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_div, integral_pow]
        rw [Nat.factorial_succ (k + 1)]
        push_cast
        field_simp
        ring

/-- **Contraction estimate** for both components, `t ≥ 0`. -/
lemma lvIter_diff_le {d r a b R : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {u₀ v₀ : ℝ → ℝ} (hu₀ : Measurable u₀) (hv₀ : Measurable v₀) (k : ℕ) :
    ∀ t, 0 ≤ t → ∀ x,
      |(lvIter d r a b R u₀ v₀ (k + 1)).1 (t, x) - (lvIter d r a b R u₀ v₀ k).1 (t, x)| ≤
        (1 + r) * R * lvΛ R a b * (2 * (1 + r) * lvΛ R a b) ^ k * t ^ (k + 1) /
          (Nat.factorial (k + 1) : ℝ) ∧
      |(lvIter d r a b R u₀ v₀ (k + 1)).2 (t, x) - (lvIter d r a b R u₀ v₀ k).2 (t, x)| ≤
        (1 + r) * R * lvΛ R a b * (2 * (1 + r) * lvΛ R a b) ^ k * t ^ (k + 1) /
          (Nat.factorial (k + 1) : ℝ) := by
  set B := (1 + r) * R * lvΛ R a b with hB
  set L := 2 * (1 + r) * lvΛ R a b with hL
  have hΛ : 0 ≤ lvΛ R a b := by unfold lvΛ; positivity
  have hL0 : 0 ≤ L := by positivity
  have hm := lvIter_measurable (r := r) (a := a) (b := b) (R := R) hd hu₀ hv₀
  have hFu := lvFu_abs_le (r := r) (b := b) hR hr ha hb
  have hFv := lvFv_abs_le (a := a) hR hr ha hb
  induction k with
  | zero =>
    intro t ht x
    simp only [lvIter, add_sub_cancel_left, pow_zero, mul_one, zero_add, Nat.factorial_one,
      Nat.cast_one, div_one, pow_one]
    exact ⟨lv_duh_abs_le (hFu _ _) ht x, lv_duh_abs_le (hFv _ _) ht x⟩
  | succ k ih =>
    intro t ht x
    have hdiff : ∀ τ z, 0 ≤ τ →
        (1 + r) * lvΛ R a b *
          (|(lvIter d r a b R u₀ v₀ (k + 1)).1 (τ, z) - (lvIter d r a b R u₀ v₀ k).1 (τ, z)| +
            |(lvIter d r a b R u₀ v₀ (k + 1)).2 (τ, z) - (lvIter d r a b R u₀ v₀ k).2 (τ, z)|) ≤
          L * (B * L ^ k * τ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
      intro τ z hτ
      have h := ih τ hτ z
      have h0 : 0 ≤ (1 + r) * lvΛ R a b := by positivity
      calc _ ≤ (1 + r) * lvΛ R a b *
            (B * L ^ k * τ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) +
              B * L ^ k * τ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add h.1 h.2) h0
        _ = _ := by rw [hL]; ring
    simp only [lvIter]
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    exact ⟨lv_step k (lvFu_measurable (hm _).1 (hm _).2) (lvFu_measurable (hm _).1 (hm _).2)
        (hFu _ _) (hFu _ _) (fun τ z hτ => (lvFu_lip hR hr ha hb _ _ _ _ _).trans
          (hdiff τ z hτ)) ht x,
      lv_step k (lvFv_measurable (hm _).1 (hm _).2) (lvFv_measurable (hm _).1 (hm _).2)
        (hFv _ _) (hFv _ _) (fun τ z hτ => (lvFv_lip hR hr ha hb _ _ _ _ _).trans
          (hdiff τ z hτ)) ht x⟩

/-! ## Convergence -/

lemma lv_summable {f : ℕ → ℝ} {B L t : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (h : ∀ k, |f (k + 1) - f k| ≤ B * L ^ k * t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) :
    Summable (fun k => f (k + 1) - f k) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (L * t)).mul_left (B * t))
    fun k => ?_
  rw [Real.norm_eq_abs]
  refine (h k).trans ?_
  rw [mul_pow, pow_succ, ← mul_div_assoc]
  have e : B * L ^ k * (t ^ k * t) = B * t * (L ^ k * t ^ k) := by ring
  rw [e]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))

lemma lv_tendsto_of_summable {f : ℕ → ℝ} (hs : Summable fun k => f (k + 1) - f k) :
    Tendsto f atTop (𝓝 (f 0 + ∑' k, (f (k + 1) - f k))) := by
  have h := (hs.hasSum.tendsto_sum_nat).const_add (f 0)
  refine h.congr fun k => ?_
  rw [Finset.sum_range_sub f]
  ring

/-- The `u`-limit of the Picard iterates. -/
@[expose] noncomputable def lvLimU (d r a b R : ℝ) (u₀ v₀ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (lvIter d r a b R u₀ v₀ 0).1 q +
    ∑' k, ((lvIter d r a b R u₀ v₀ (k + 1)).1 q - (lvIter d r a b R u₀ v₀ k).1 q)

/-- The `v`-limit of the Picard iterates. -/
@[expose] noncomputable def lvLimV (d r a b R : ℝ) (u₀ v₀ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (lvIter d r a b R u₀ v₀ 0).2 q +
    ∑' k, ((lvIter d r a b R u₀ v₀ (k + 1)).2 q - (lvIter d r a b R u₀ v₀ k).2 q)

lemma lvIter_tendsto {d r a b R : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {u₀ v₀ : ℝ → ℝ} (hu₀ : Measurable u₀) (hv₀ : Measurable v₀) (q : ℝ × ℝ) :
    Tendsto (fun k => (lvIter d r a b R u₀ v₀ k).1 q) atTop
        (𝓝 (lvLimU d r a b R u₀ v₀ q)) ∧
      Tendsto (fun k => (lvIter d r a b R u₀ v₀ k).2 q) atTop
        (𝓝 (lvLimV d r a b R u₀ v₀ q)) := by
  have hΛ : 0 ≤ lvΛ R a b := by unfold lvΛ; positivity
  obtain ⟨t, x⟩ := q
  have hsU : (Summable fun k => (lvIter d r a b R u₀ v₀ (k + 1)).1 (t, x) -
        (lvIter d r a b R u₀ v₀ k).1 (t, x)) ∧
      Summable fun k => (lvIter d r a b R u₀ v₀ (k + 1)).2 (t, x) -
        (lvIter d r a b R u₀ v₀ k).2 (t, x) := by
    rcases le_or_gt t 0 with hq | hq
    · have h0 := fun k => lvIter_of_nonpos (r := r) (a := a) (b := b) (R := R) hd u₀ v₀ k
        (q := (t, x)) hq
      simp only [(h0 _).1, (h0 _).2, sub_self]
      exact ⟨summable_zero, summable_zero⟩
    · have hd' := lvIter_diff_le hd hR hr ha hb hu₀ hv₀
      have hB : 0 ≤ (1 + r) * R * lvΛ R a b := by positivity
      have hL : 0 ≤ 2 * (1 + r) * lvΛ R a b := by positivity
      exact ⟨lv_summable (f := fun k => (lvIter d r a b R u₀ v₀ k).1 (t, x)) hB hL hq.le
          fun k => (hd' k t hq.le x).1,
        lv_summable (f := fun k => (lvIter d r a b R u₀ v₀ k).2 (t, x)) hB hL hq.le
          fun k => (hd' k t hq.le x).2⟩
  exact ⟨lv_tendsto_of_summable (f := fun k => (lvIter d r a b R u₀ v₀ k).1 (t, x)) hsU.1,
    lv_tendsto_of_summable (f := fun k => (lvIter d r a b R u₀ v₀ k).2 (t, x)) hsU.2⟩

lemma lvLim_measurable {d r a b R : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {u₀ v₀ : ℝ → ℝ} (hu₀ : Measurable u₀) (hv₀ : Measurable v₀) :
    Measurable (lvLimU d r a b R u₀ v₀) ∧ Measurable (lvLimV d r a b R u₀ v₀) :=
  ⟨measurable_of_tendsto_metrizable (fun k => (lvIter_measurable hd hu₀ hv₀ k).1)
      (tendsto_pi_nhds.2 fun q => (lvIter_tendsto hd hR hr ha hb hu₀ hv₀ q).1),
    measurable_of_tendsto_metrizable (fun k => (lvIter_measurable hd hu₀ hv₀ k).2)
      (tendsto_pi_nhds.2 fun q => (lvIter_tendsto hd hR hr ha hb hu₀ hv₀ q).2)⟩

lemma lv_clip_tendsto {R : ℝ} {f : ℕ → ℝ} {l : ℝ} (h : Tendsto f atTop (𝓝 l)) :
    Tendsto (fun k => clipTo R (f k)) atTop (𝓝 (clipTo R l)) :=
  ((exClip_continuous R).tendsto _).comp h

/-- **The limits solve the clipped Duhamel system** (for every `t`). -/
theorem lvLim_duhamel {d r a b R : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {u₀ v₀ : ℝ → ℝ} (hu₀ : Measurable u₀) (hv₀ : Measurable v₀) (t x : ℝ) :
    lvLimU d r a b R u₀ v₀ (t, x) = lvConv 1 t u₀ x +
        lvDuh 1 (lvFu R a (lvLimU d r a b R u₀ v₀) (lvLimV d r a b R u₀ v₀)) t x ∧
      lvLimV d r a b R u₀ v₀ (t, x) = lvConv d t v₀ x +
        lvDuh d (lvFv R r b (lvLimU d r a b R u₀ v₀) (lvLimV d r a b R u₀ v₀)) t x := by
  set p := lvIter d r a b R u₀ v₀ with hp
  have hm := lvIter_measurable (r := r) (a := a) (b := b) (R := R) hd hu₀ hv₀
  have hlim := lvIter_tendsto hd hR hr ha hb hu₀ hv₀
  have hFu : ∀ q, Tendsto (fun k => lvFu R a (p k).1 (p k).2 q) atTop
      (𝓝 (lvFu R a (lvLimU d r a b R u₀ v₀) (lvLimV d r a b R u₀ v₀) q)) := by
    intro q
    have hc := lv_clip_tendsto (R := R) (hlim q).1
    have hc' := lv_clip_tendsto (R := R) (hlim q).2
    exact hc.mul ((tendsto_const_nhds.sub (hc'.const_mul a)).sub hc)
  have hFv : ∀ q, Tendsto (fun k => lvFv R r b (p k).1 (p k).2 q) atTop
      (𝓝 (lvFv R r b (lvLimU d r a b R u₀ v₀) (lvLimV d r a b R u₀ v₀) q)) := by
    intro q
    have hc := lv_clip_tendsto (R := R) (hlim q).1
    have hc' := lv_clip_tendsto (R := R) (hlim q).2
    exact (hc'.mul ((tendsto_const_nhds.sub (hc.const_mul b)).sub hc')).const_mul r
  have hdu := lv_duh_tendsto (δ := 1) (fun k => lvFu_measurable (hm k).1 (hm k).2)
    (fun k => lvFu_abs_le (r := r) (b := b) hR hr ha hb _ _) hFu t x
  have hdv := lv_duh_tendsto (δ := d) (fun k => lvFv_measurable (hm k).1 (hm k).2)
    (fun k => lvFv_abs_le (a := a) hR hr ha hb _ _) hFv t x
  constructor
  · have h1 := (tendsto_add_atTop_iff_nat 1).2 (hlim (t, x)).1
    exact tendsto_nhds_unique h1 (hdu.const_add (lvConv 1 t u₀ x))
  · have h1 := (tendsto_add_atTop_iff_nat 1).2 (hlim (t, x)).2
    exact tendsto_nhds_unique h1 (hdv.const_add (lvConv d t v₀ x))

end ReactionDiffusionLib.Competition.Internal.Cauchy

end
