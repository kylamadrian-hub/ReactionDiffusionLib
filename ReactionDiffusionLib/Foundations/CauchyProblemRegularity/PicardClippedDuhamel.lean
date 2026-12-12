/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.DuhamelComPrinFromZero

/-!
# Picard iteration for the clipped Duhamel equation

Fix `R ≥ 0`, `M ≥ 0`, `g` measurable with `|g| ≤ M`, `s` and `n₀` measurable, `|n₀| ≤ K`.
With the clip `clipTo R u = max 0 (min u R)` and the clipped nonlinearity
`clippedReaction g s R u (τ, z) = c (g(z − s τ) − c)`, `c = clipTo R (u (τ, z))`, which is bounded
by `B = R (M + R)` and Lipschitz in `u` with constant `L = M + 2R`, the Picard iterates

`u₀(t, x) = G_t ∗ n₀(x)`, `u_{k+1}(t, x) = G_t ∗ n₀(x) + ∫₀ᵗ G_{t−τ} ∗ clippedReaction(u_k)(τ) dτ`

(`picardIter`) are jointly measurable (`measurable_picardIter`) and satisfy, for `t ≥ 0`,
`|u_{k+1} − u_k|(t, x) ≤ B L^k t^{k+1}/(k+1)!` (`exIter_diff_le`); they vanish for `t ≤ 0`.
Hence they converge pointwise to `picardLim` (`tendsto_picardIter`), which is measurable and solves
the clipped Duhamel equation (`picardLim_duhamel`), by dominated convergence.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory

/-! ## The clip and the clipped nonlinearity -/

/-- The clip `u ↦ max 0 (min u R)` to `[0, R]`. -/
@[expose] noncomputable def clipTo (R u : ℝ) : ℝ := max 0 (min u R)

private lemma exClip_nonneg (R u : ℝ) : 0 ≤ clipTo R u := le_max_left _ _

private lemma exClip_le {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : clipTo R u ≤ R :=
  max_le hR (min_le_right _ _)

private lemma exClip_of_mem {R u : ℝ} (h0 : 0 ≤ u) (hR : u ≤ R) : clipTo R u = u := by
  unfold clipTo; rw [min_eq_left hR, max_eq_right h0]

private lemma exClip_continuous (R : ℝ) : Continuous (clipTo R) := by
  unfold clipTo; fun_prop

private lemma exClip_lip (R u v : ℝ) : |clipTo R u - clipTo R v| ≤ |u - v| := by
  unfold clipTo
  exact (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (by simp) (abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)))

/-- The clipped nonlinearity `c (g(z − s τ) − c)`, `c = clipTo R (u (τ, z))`. -/
@[expose] noncomputable def clippedReaction (g s : ℝ → ℝ) (R : ℝ) (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => clipTo R (u q) * (g (q.2 - s q.1) - clipTo R (u q))

private lemma exF_measurable {g s : ℝ → ℝ} {u : ℝ × ℝ → ℝ} (R : ℝ) (hg : Measurable g)
    (hs : Measurable s) (hu : Measurable u) : Measurable (clippedReaction g s R u) := by
  have hc : Measurable (fun q => clipTo R (u q)) := (exClip_continuous R).measurable.comp hu
  have hgs : Measurable (fun q : ℝ × ℝ => g (q.2 - s q.1)) :=
    hg.comp (measurable_snd.sub (hs.comp measurable_fst))
  exact hc.mul (hgs.sub hc)

private lemma exF_abs_le {g s : ℝ → ℝ} {R M : ℝ} (hR : 0 ≤ R) (hgM : ∀ x, |g x| ≤ M)
    (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : |clippedReaction g s R u q| ≤ R * (M + R) := by
  unfold clippedReaction
  have h0 := exClip_nonneg R (u q)
  have h1 := exClip_le hR (u q)
  have hg := abs_le.1 (hgM (q.2 - s q.1))
  rw [abs_mul, abs_of_nonneg h0]
  refine mul_le_mul h1 ?_ (abs_nonneg _) hR
  rw [abs_le]; constructor <;> linarith

private lemma exF_lip {g s : ℝ → ℝ} {R M : ℝ} (hR : 0 ≤ R) (hgM : ∀ x, |g x| ≤ M)
    (u v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    |clippedReaction g s R u q - clippedReaction g s R v q| ≤ (M + 2 * R) * |u q - v q| := by
  unfold clippedReaction
  set a := clipTo R (u q)
  set b := clipTo R (v q)
  set γ := g (q.2 - s q.1)
  have ha0 : 0 ≤ a := exClip_nonneg _ _
  have hb0 : 0 ≤ b := exClip_nonneg _ _
  have ha1 : a ≤ R := exClip_le hR _
  have hb1 : b ≤ R := exClip_le hR _
  have hg := abs_le.1 (hgM (q.2 - s q.1))
  have hab : |a - b| ≤ |u q - v q| := exClip_lip _ _ _
  have e : a * (γ - a) - b * (γ - b) = (a - b) * (γ - a - b) := by ring
  rw [e, abs_mul, mul_comm]
  refine mul_le_mul ?_ hab (abs_nonneg _) (by linarith [abs_nonneg γ])
  rw [abs_le]; constructor <;> linarith

/-! ## Joint measurability of the heat convolution and of the Duhamel term -/

private lemma ex_conv_measurable {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (fun q : ℝ × ℝ => heatConv q.1 φ q.2) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => heatKernel p.1.1 (p.1.2 - p.2) * φ p.2) := by
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma ex_conv_of_nonpos {t : ℝ} (ht : t ≤ 0) (φ : ℝ → ℝ) (x : ℝ) : heatConv t φ x = 0 := by
  unfold heatConv; simp [heatKernel_of_nonpos ht]

private lemma ex_duh_of_nonpos {t : ℝ} (ht : t ≤ 0) (F : ℝ × ℝ → ℝ)
    (x : ℝ) : duhamelTerm F t x = 0 := by
  unfold duhamelTerm
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro τ hτ
  rw [uIcc_of_ge ht] at hτ
  simp [heatKernel_of_nonpos (show t - τ ≤ 0 by linarith [hτ.1])]

private lemma ex_duh_measurable {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    Measurable (fun q : ℝ × ℝ => duhamelTerm F q.1 q.2) := by
  set φ : (ℝ × ℝ) × ℝ → ℝ := fun p => ∫ z, heatKernel (p.1.1 - p.2) (p.1.2 - z) * F (p.2, z)
    with hφ
  have hφm : StronglyMeasurable φ := by
    have hm : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
        heatKernel (p.1.1.1 - p.1.2) (p.1.1.2 - p.2) * F (p.1.2, p.2)) := by
      fun_prop
    exact hm.stronglyMeasurable.integral_prod_right'
  set S : Set ((ℝ × ℝ) × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ p.1.1} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hψ : StronglyMeasurable (S.indicator φ) := hφm.indicator hSm
  have hm := hψ.integral_prod_right' (ν := (volume : Measure ℝ))
  have key : ∀ q : ℝ × ℝ, duhamelTerm F q.1 q.2 = ∫ τ, S.indicator φ (q, τ) := by
    intro q
    rcases le_or_gt q.1 0 with hq | hq
    · rw [ex_duh_of_nonpos hq]
      refine (integral_eq_zero_of_ae (Eventually.of_forall fun τ => ?_)).symm
      simp only [Pi.zero_apply]
      refine indicator_of_notMem (fun h => ?_) _
      exact absurd (h.1.trans_le h.2) (not_lt.2 hq)
    · unfold duhamelTerm
      rw [intervalIntegral.integral_of_le hq.le, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      simp only
      by_cases hτ : τ ∈ Ioc 0 q.1
      · rw [indicator_of_mem hτ, indicator_of_mem (show (q, τ) ∈ S from hτ)]
      · rw [indicator_of_notMem hτ, indicator_of_notMem (show (q, τ) ∉ S from hτ)]
  rw [show (fun q : ℝ × ℝ => duhamelTerm F q.1 q.2) = fun q => ∫ τ, S.indicator φ (q, τ) from
    funext key]
  exact hm.measurable

/-! ## The Picard iterates -/

/-- The Picard iterates of the clipped Duhamel equation. -/
@[expose] noncomputable def picardIter (g s n₀ : ℝ → ℝ) (R : ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => fun q => heatConv q.1 n₀ q.2
  | k + 1 => fun q => heatConv q.1 n₀ q.2 + duhamelTerm (clippedReaction g s R
      (picardIter g s n₀ R k)) q.1 q.2

lemma measurable_picardIter {g s n₀ : ℝ → ℝ} (R : ℝ) (hg : Measurable g) (hs : Measurable s)
    (hn₀ : Measurable n₀) (k : ℕ) : Measurable (picardIter g s n₀ R k) := by
  induction k with
  | zero => exact ex_conv_measurable hn₀
  | succ k ih => exact (ex_conv_measurable hn₀).add (ex_duh_measurable (exF_measurable R hg hs ih))

private lemma exIter_of_nonpos (g s n₀ : ℝ → ℝ) (R : ℝ) (k : ℕ) {q : ℝ × ℝ} (hq : q.1 ≤ 0) :
    picardIter g s n₀ R k q = 0 := by
  cases k with
  | zero => exact ex_conv_of_nonpos hq _ _
  | succ k =>
    change heatConv q.1 n₀ q.2 + duhamelTerm _ q.1 q.2 = 0
    rw [ex_conv_of_nonpos hq, ex_duh_of_nonpos hq, add_zero]

/-! ## The contraction estimate -/

private lemma ex_param_ii {H : ℝ × ℝ → ℝ} (hH : Measurable H) {C : ℝ} (hC : ∀ q, |H q| ≤ C)
    (t x a b : ℝ) :
    IntervalIntegrable (fun τ => ∫ z, heatKernel (t - τ) (x - z) * H (τ, z)) volume a b :=
  intervalIntegrable_of_bdd_aestronglyMeasurable
      (stronglyMeasurable_heatConv_param hH t x).aestronglyMeasurable
    (fun _ => dh_conv_abs_le _ _ fun _ => hC _) a b

private lemma ex_conv_integrable' {H : ℝ × ℝ → ℝ} (hH : Measurable H) {C : ℝ} (hC : ∀ q, |H q| ≤ C)
    (t x τ : ℝ) : Integrable (fun z => heatKernel t (x - z) * H (τ, z)) :=
  integrable_heatKernel_mul t x (hH.comp measurable_prodMk_left).aestronglyMeasurable fun _ => hC _

/-- Linearity of the Duhamel term. -/
private lemma ex_duh_sub {F₁ F₂ : ℝ × ℝ → ℝ} (h₁ : Measurable F₁) (h₂ : Measurable F₂) {C : ℝ}
    (hC₁ : ∀ q, |F₁ q| ≤ C) (hC₂ : ∀ q, |F₂ q| ≤ C) (t x : ℝ) :
    duhamelTerm F₁ t x - duhamelTerm F₂ t x =
      ∫ τ in (0 : ℝ)..t, ∫ z, heatKernel (t - τ) (x - z) * (F₁ (τ, z) - F₂ (τ, z)) := by
  unfold duhamelTerm
  rw [← intervalIntegral.integral_sub (ex_param_ii h₁ hC₁ t x 0 t) (ex_param_ii h₂ hC₂ t x 0 t)]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  rw [← integral_sub (ex_conv_integrable' h₁ hC₁ _ _ τ) (ex_conv_integrable' h₂ hC₂ _ _ τ)]
  congr 1
  funext z
  ring

private lemma ex_M_nonneg {g : ℝ → ℝ} {M : ℝ} (hgM : ∀ x, |g x| ≤ M) : 0 ≤ M :=
  (abs_nonneg _).trans (hgM 0)

/-- **Contraction estimate**: `|u_{k+1} − u_k|(t, x) ≤ B L^k t^{k+1}/(k+1)!` for `t ≥ 0`,
with `B = R (M + R)` and `L = M + 2R`. -/
private lemma exIter_diff_le {g s n₀ : ℝ → ℝ} {R M : ℝ} (hR : 0 ≤ R) (hgM : ∀ x, |g x| ≤ M)
    (hg : Measurable g) (hs : Measurable s) (hn₀ : Measurable n₀) (k : ℕ) :
    ∀ t, 0 ≤ t → ∀ x, |picardIter g s n₀ R (k + 1) (t, x) - picardIter g s n₀ R k (t, x)| ≤
      R * (M + R) * (M + 2 * R) ^ k * t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
  have hM := ex_M_nonneg hgM
  induction k with
  | zero =>
    intro t ht x
    change |heatConv t n₀ x + duhamelTerm _ t x - heatConv t n₀ x| ≤ _
    rw [add_sub_cancel_left]
    simpa using abs_duhamelTerm_le (exF_abs_le hR hgM _) ht x
  | succ k ih =>
    intro t ht x
    change |(heatConv t n₀ x + duhamelTerm
        (clippedReaction g s R (picardIter g s n₀ R (k + 1))) t x) -
      (heatConv t n₀ x + duhamelTerm (clippedReaction g s R (picardIter g s n₀ R k)) t x)| ≤ _
    rw [add_sub_add_left_eq_sub, ex_duh_sub
      (exF_measurable R hg hs (measurable_picardIter R hg hs hn₀ _))
      (exF_measurable R hg hs (measurable_picardIter R hg hs hn₀ _))
      (exF_abs_le hR hgM _) (exF_abs_le hR hgM _)]
    set B := R * (M + R) with hB
    set L := M + 2 * R with hL
    have hL0 : 0 ≤ L := by positivity
    calc |∫ τ in (0 : ℝ)..t, ∫ z, heatKernel (t - τ) (x - z) *
            (clippedReaction g s R (picardIter g s n₀ R (k + 1)) (τ, z) - clippedReaction g s R
                (picardIter g s n₀ R k) (τ, z))|
        ≤ ∫ τ in (0 : ℝ)..t, L * (B * L ^ k * τ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le ht
            (Eventually.of_forall fun τ hτ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
          rw [Real.norm_eq_abs]
          refine dh_conv_abs_le _ _ fun z => ?_
          exact (exF_lip hR hgM _ _ _).trans (mul_le_mul_of_nonneg_left (ih τ hτ.1.le z) hL0)
      _ = B * L ^ (k + 1) * t ^ (k + 1 + 1) / (Nat.factorial (k + 1 + 1) : ℝ) := by
          simp_rw [mul_div_assoc]
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_div, integral_pow]
          rw [Nat.factorial_succ (k + 1)]
          push_cast
          field_simp
          ring

private lemma exIter_diff_le' {g s n₀ : ℝ → ℝ} {R M : ℝ} (hR : 0 ≤ R) (hgM : ∀ x, |g x| ≤ M)
    (hg : Measurable g) (hs : Measurable s) (hn₀ : Measurable n₀) (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (x : ℝ) : ‖picardIter g s n₀ R (k + 1) (t, x) - picardIter g s n₀ R k (t, x)‖ ≤
      R * (M + R) * t * ((M + 2 * R) * t) ^ k / (Nat.factorial k : ℝ) := by
  have hM := ex_M_nonneg hgM
  rw [Real.norm_eq_abs]
  refine (exIter_diff_le hR hgM hg hs hn₀ k t ht x).trans ?_
  rw [mul_pow, pow_succ]
  have e : R * (M + R) * (M + 2 * R) ^ k * (t ^ k * t) =
    R * (M + R) * t * ((M + 2 * R) ^ k * t ^ k) := by ring
  rw [e]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))

private lemma exIter_summable {g s n₀ : ℝ → ℝ} {R M : ℝ} (hR : 0 ≤ R) (hgM : ∀ x, |g x| ≤ M)
    (hg : Measurable g) (hs : Measurable s) (hn₀ : Measurable n₀) (q : ℝ × ℝ) :
    Summable (fun k => picardIter g s n₀ R (k + 1) q - picardIter g s n₀ R k q) := by
  rcases le_or_gt q.1 0 with hq | hq
  · simp only [exIter_of_nonpos g s n₀ R _ hq, sub_self]
    exact summable_zero
  · refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial ((M + 2 * R) * q.1)).mul_left (R * (M + R) * q.1))
      fun k => ?_
    have := exIter_diff_le' hR hgM hg hs hn₀ k hq.le q.2
    rw [mul_div_assoc] at this
    exact this

/-! ## The limit -/

/-- The limit of the Picard iterates. -/
@[expose] noncomputable def picardLim (g s n₀ : ℝ → ℝ) (R : ℝ) (q : ℝ × ℝ) : ℝ :=
  picardIter g s n₀ R 0 q + ∑' k, (picardIter g s n₀ R (k + 1) q - picardIter g s n₀ R k q)

lemma tendsto_picardIter {g s n₀ : ℝ → ℝ} {R M : ℝ} (hR : 0 ≤ R) (hgM : ∀ x, |g x| ≤ M)
    (hg : Measurable g) (hs : Measurable s) (hn₀ : Measurable n₀) (q : ℝ × ℝ) :
    Tendsto (fun k => picardIter g s n₀ R k q) atTop (𝓝 (picardLim g s n₀ R q)) := by
  have h := ((exIter_summable hR hgM hg hs hn₀ q).hasSum.tendsto_sum_nat).const_add
    (picardIter g s n₀ R 0 q)
  refine h.congr fun k => ?_
  rw [Finset.sum_range_sub (fun i => picardIter g s n₀ R i q)]
  ring

private lemma exLim_measurable {g s n₀ : ℝ → ℝ} {R M : ℝ} (hR : 0 ≤ R) (hgM : ∀ x, |g x| ≤ M)
    (hg : Measurable g) (hs : Measurable s) (hn₀ : Measurable n₀) :
    Measurable (picardLim g s n₀ R) :=
  measurable_of_tendsto_metrizable (measurable_picardIter R hg hs hn₀)
    (tendsto_pi_nhds.2 (tendsto_picardIter hR hgM hg hs hn₀))

/-- **The limit solves the clipped Duhamel equation** (for every `t`). -/
theorem picardLim_duhamel {g s n₀ : ℝ → ℝ} {R M : ℝ} (hR : 0 ≤ R) (hgM : ∀ x, |g x| ≤ M)
    (hg : Measurable g) (hs : Measurable s) (hn₀ : Measurable n₀) (t x : ℝ) :
    picardLim g s n₀ R (t, x) =
      heatConv t n₀ x + duhamelTerm (clippedReaction g s R (picardLim g s n₀ R)) t x := by
  set u := picardIter g s n₀ R with hu
  set n := picardLim g s n₀ R with hn
  have hum := measurable_picardIter R hg hs hn₀
  have hlim := tendsto_picardIter hR hgM hg hs hn₀
  have hFlim : ∀ q,
      Tendsto (fun k => clippedReaction g s R (u k) q) atTop (𝓝 (clippedReaction g s R n q)) := by
    intro q
    have hc := ((exClip_continuous R).tendsto _).comp (hlim q)
    exact hc.mul (tendsto_const_nhds.sub hc)
  have hB := exF_abs_le (s := s) hR hgM
  have hin : ∀ τ, Tendsto (fun k => ∫ z,
      heatKernel (t - τ) (x - z) * clippedReaction g s R (u k) (τ, z))
      atTop (𝓝 (∫ z, heatKernel (t - τ) (x - z) * clippedReaction g s R n (τ, z))) := by
    intro τ
    refine tendsto_integral_of_dominated_convergence
      (fun z => heatKernel (t - τ) (x - z) * (R * (M + R)))
      (fun k => (ex_conv_integrable' (exF_measurable R hg hs (hum k)) (hB _) _ _ τ).1)
      (integrable_heatKernel_mul _ _ aestronglyMeasurable_const fun _ => le_abs_self _)
      (fun k => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => (hFlim (τ, z)).const_mul _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Heat.heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hB _ _) (Heat.heatKernel_nonneg _ _)
  have hduh : Tendsto (fun k => duhamelTerm (clippedReaction g s R (u k)) t x) atTop
      (𝓝 (duhamelTerm (clippedReaction g s R n) t x)) := by
    unfold duhamelTerm
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => R * (M + R))
      (Eventually.of_forall fun k =>
        (stronglyMeasurable_heatConv_param
            (exF_measurable R hg hs (hum k)) t x).aestronglyMeasurable)
      (Eventually.of_forall fun k => Eventually.of_forall fun τ _ => ?_)
      intervalIntegrable_const (Eventually.of_forall fun τ _ => hin τ)
    rw [Real.norm_eq_abs]
    exact dh_conv_abs_le _ _ fun _ => hB _ _
  have h1 : Tendsto (fun k => u (k + 1) (t, x)) atTop (𝓝 (n (t, x))) :=
    (tendsto_add_atTop_iff_nat 1).2 (hlim (t, x))
  have h2 : Tendsto (fun k => u (k + 1) (t, x)) atTop
      (𝓝 (heatConv t n₀ x + duhamelTerm (clippedReaction g s R n) t x)) := by
    have := hduh.const_add (heatConv t n₀ x)
    exact this
  exact tendsto_nhds_unique h1 h2

end ReactionDiffusionLib.Cauchy

end
