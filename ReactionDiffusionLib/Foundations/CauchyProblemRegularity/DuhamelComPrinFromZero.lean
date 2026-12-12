/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.HeatKernelMassL1
public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.DuhamelSpaceLipschitz
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Comparison from `t = 0` via the Duhamel identity

For bounded measurable `u₀`, `F`, write `heatConv t u₀ = G_t ∗ u₀` and
`duhamelTerm F t = ∫₀ᵗ G_{t−τ} ∗ F(τ) dτ`.

* `heatKernel_semigroup`: Chapman–Kolmogorov, `∫ G(a, x − y) G(b, y − z) dy = G(a + b, x − z)`;
* `heatConv_restart`, `duhamel_restart_at`: restart of a Duhamel formula at a time `t₁ > 0`;
* `duhamel_exp_shift`: the exponentially shifted formula, for every `L`;
* `mild_comparison_from_zero`: two bounded measurable functions satisfying Duhamel formulas with
  sources such that `(F₁ + L u₁) − (F₂ + L u₂) ≤ K (u₁ − u₂)₊` and ordered data are ordered for
  `t > 0`.

Only measurability, bounds and the Duhamel formulas are used; no continuity or derivatives.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory

/-! ## The heat kernel -/

/-- For `t ≤ 0` the formula of `heatKernel` gives `0` (division by `√0 = 0`). -/
lemma heatKernel_of_nonpos {t : ℝ} (ht : t ≤ 0) (w : ℝ) : heatKernel t w = 0 := by
  unfold heatKernel
  rw [Real.sqrt_eq_zero'.2 (by nlinarith [Real.pi_pos]), div_zero]

/-- Chapman–Kolmogorov: `∫ G(a, x − y) G(b, y − z) dy = G(a + b, x − z)`. -/
lemma heatKernel_semigroup {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x z : ℝ) :
    ∫ y, heatKernel a (x - y) * heatKernel b (y - z) = heatKernel (a + b) (x - z) := by
  set m := (b * x + a * z) / (a + b) with hm
  set β := (a + b) / (4 * a * b) with hβ
  have hβpos : 0 < β := by positivity
  have hpt : ∀ y, heatKernel a (x - y) * heatKernel b (y - z) =
      (Real.exp (-(x - z) ^ 2 / (4 * (a + b))) /
        (Real.sqrt (4 * Real.pi * a) * Real.sqrt (4 * Real.pi * b))) *
        Real.exp (-β * (y - m) ^ 2) := by
    intro y
    unfold heatKernel
    rw [div_mul_div_comm, ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    rw [hm, hβ]
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => Real.exp (-β * y ^ 2)) m,
    integral_gaussian]
  unfold heatKernel
  have hkey : Real.sqrt (4 * Real.pi * a) * Real.sqrt (4 * Real.pi * b) =
      Real.sqrt (4 * Real.pi * (a + b)) * Real.sqrt (Real.pi / β) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [hβ]
    field_simp
  have h1 : 0 < Real.sqrt (4 * Real.pi * (a + b)) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < Real.sqrt (Real.pi / β) := Real.sqrt_pos.2 (by positivity)
  rw [hkey]
  field_simp

/-- Measurability of `p ↦ G(f p, g p)`. -/
@[fun_prop]
lemma measurable_heatKernel_comp {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable (fun p => heatKernel (f p) (g p)) := by
  have := Heat.measurable_heatKernel.comp (hf.prodMk hg)
  exact this

/-- The convolution `∫ G(t, x − z) φ(z) dz` of a bounded a.e.-measurable `φ`. -/
@[expose] noncomputable def heatConv (t : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, heatKernel t (x - z) * φ z

/-- The Duhamel term `∫₀ᵗ ∫ G(t − τ, x − z) F(τ, z) dz dτ`. -/
@[expose] noncomputable def duhamelTerm (F : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, ∫ z, heatKernel (t - τ) (x - z) * F (τ, z)

/-- `z ↦ G(t, x − z) φ(z)` is integrable for bounded a.e.-measurable `φ` (any `t`). -/
lemma integrable_heatKernel_mul (t x : ℝ) {φ : ℝ → ℝ} {M : ℝ} (hφ : AEStronglyMeasurable φ volume)
    (hM : ∀ z, |φ z| ≤ M) : Integrable (fun z => heatKernel t (x - z) * φ z) := by
  rcases le_or_gt t 0 with ht | ht
  · simp only [heatKernel_of_nonpos ht, zero_mul]; exact integrable_zero _ _ _
  · refine Integrable.mono' ((Heat.integrable_heatKernel_sub ht x).mul_const M) ?_ ?_
    · exact (measurable_heatKernel_comp measurable_const
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hφ
    · refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Heat.heatKernel_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hM z) (Heat.heatKernel_nonneg _ _)

/-- `|∫ G(t, x − z) φ(z) dz| ≤ M` when `|φ| ≤ M` (any `t`). -/
lemma dh_conv_abs_le (t x : ℝ) {φ : ℝ → ℝ} {M : ℝ} (hM : ∀ z, |φ z| ≤ M) :
    |∫ z, heatKernel t (x - z) * φ z| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rcases le_or_gt t 0 with ht | ht
  · simp [heatKernel_of_nonpos ht, hM0]
  · calc |∫ z, heatKernel t (x - z) * φ z| ≤ ∫ z, heatKernel t (x - z) * M := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le ((Heat.integrable_heatKernel_sub ht x).mul_const M)
            (Eventually.of_forall fun z => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Heat.heatKernel_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left (hM z) (Heat.heatKernel_nonneg _ _)
      _ = M := by rw [integral_mul_const, Heat.integral_heatKernel_sub ht, one_mul]

/-- `(y, z) ↦ G(a, x − y) G(b, y − z) φ(z)` is integrable on `ℝ²`. -/
private lemma dh_prod_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) {φ : ℝ → ℝ} {M : ℝ}
    (hφ : Measurable φ) (hM : ∀ z, |φ z| ≤ M) :
    Integrable (fun p : ℝ × ℝ => heatKernel a (x - p.1) * (heatKernel b (p.1 - p.2) * φ p.2))
      (volume.prod volume) := by
  have hmeas2 : Measurable (fun p : ℝ × ℝ => heatKernel a (x - p.1) * heatKernel b (p.1 - p.2)) :=
    (measurable_heatKernel_comp measurable_const (measurable_const.sub measurable_fst)).mul
      (measurable_heatKernel_comp measurable_const (measurable_fst.sub measurable_snd))
  have hbd : Integrable (fun p : ℝ × ℝ => heatKernel a (x - p.1) * heatKernel b (p.1 - p.2) * M)
      (volume.prod volume) := by
    refine Integrable.mul_const ?_ M
    rw [integrable_prod_iff hmeas2.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun y => ?_
      have h := (Heat.integrable_heatKernel_sub hb y).const_mul (heatKernel a (x - y))
      exact h
    · have h : ∀ y, ∫ z, ‖heatKernel a (x - y) * heatKernel b (y - z)‖ = heatKernel a (x - y) := by
        intro y
        simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Heat.heatKernel_nonneg _ _)]
        rw [integral_const_mul, Heat.integral_heatKernel_sub hb, mul_one]
      have h2 : (fun y => ∫ z, ‖heatKernel a (x - y) * heatKernel b (y - z)‖) =
          fun y => heatKernel a (x - y) := funext h
      have h3 := Heat.integrable_heatKernel_sub ha x
      rw [← h2] at h3
      exact h3
  have hm3 : AEStronglyMeasurable
      (fun p : ℝ × ℝ => heatKernel a (x - p.1) * (heatKernel b (p.1 - p.2) * φ p.2))
      (volume.prod volume) := by
    have : Measurable
        (fun p : ℝ × ℝ => heatKernel a (x - p.1) * (heatKernel b (p.1 - p.2) * φ p.2)) := by
      fun_prop
    exact this.aestronglyMeasurable
  refine hbd.mono' hm3 (Eventually.of_forall fun p => ?_)
  have h1 := Heat.heatKernel_nonneg a (x - p.1)
  have h2 := Heat.heatKernel_nonneg b (p.1 - p.2)
  rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg h1 h2)]
  exact mul_le_mul_of_nonneg_left (hM _) (mul_nonneg h1 h2)

/-- Semigroup property applied to a convolution. -/
lemma heatConv_heatConv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) {φ : ℝ → ℝ} {M : ℝ}
    (hφ : Measurable φ) (hM : ∀ z, |φ z| ≤ M) :
    ∫ y, heatKernel a (x - y) * heatConv b φ y = heatConv (a + b) φ x := by
  unfold heatConv
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun y z => heatKernel a (x - y) * (heatKernel b (y - z) * φ z))
    (dh_prod_integrable ha hb x hφ hM)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  simp_rw [← mul_assoc]
  rw [integral_mul_const, heatKernel_semigroup ha hb]

/-- The inner convolution `(y, σ) ↦ ∫ G(c − σ, y − z) F(σ, z) dz` is strongly measurable. -/
private lemma dh_inner_measurable {F : ℝ × ℝ → ℝ} (hF : Measurable F) (c : ℝ) :
    StronglyMeasurable (fun p : ℝ × ℝ => ∫ z, heatKernel (c - p.2) (p.1 - z) * F (p.2, z)) := by
  have hm : Measurable
      (fun q : (ℝ × ℝ) × ℝ => heatKernel (c - q.1.2) (q.1.1 - q.2) * F (q.1.2, q.2)) := by
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'

/-- Semigroup property applied to the Duhamel term. -/
private lemma dh_term2 {F : ℝ × ℝ → ℝ} {M : ℝ} (hF : Measurable F) (hFM : ∀ q, |F q| ≤ M)
    {t τ : ℝ} (hτ : 0 < τ) (hτt : τ < t) (x : ℝ) :
    ∫ y, heatKernel (t - τ) (x - y) * duhamelTerm F τ y =
      ∫ σ in (0:ℝ)..τ, ∫ z, heatKernel (t - σ) (x - z) * F (σ, z) := by
  have htτ : 0 < t - τ := sub_pos.2 hτt
  unfold duhamelTerm
  have hint : Integrable (Function.uncurry fun y σ => heatKernel (t - τ) (x - y) *
      ∫ z, heatKernel (τ - σ) (y - z) * F (σ, z)) (volume.prod (volume.restrict (Ioc 0 τ))) := by
    refine Integrable.mono' ((Heat.integrable_heatKernel_sub htτ x).mul_prod
      (integrable_const M (μ := volume.restrict (Ioc 0 τ)))) ?_ ?_
    · have h1 : Measurable (fun p : ℝ × ℝ => heatKernel (t - τ) (x - p.1)) := by fun_prop
      exact h1.aestronglyMeasurable.mul (dh_inner_measurable hF τ).aestronglyMeasurable
    · refine Eventually.of_forall fun ⟨y, σ⟩ => ?_
      have h1 := Heat.heatKernel_nonneg (t - τ) (x - y)
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
      exact mul_le_mul_of_nonneg_left (dh_conv_abs_le _ _ fun z => hFM _) h1
  calc ∫ y, heatKernel (t - τ) (x - y) *
        ∫ σ in (0:ℝ)..τ, ∫ z, heatKernel (τ - σ) (y - z) * F (σ, z)
      = ∫ y, ∫ σ in Ioc 0 τ, heatKernel (t - τ) (x - y) *
          ∫ z, heatKernel (τ - σ) (y - z) * F (σ, z) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [intervalIntegral.integral_of_le hτ.le, integral_const_mul]
    _ = ∫ σ in Ioc 0 τ, ∫ y, heatKernel (t - τ) (x - y) *
          ∫ z, heatKernel (τ - σ) (y - z) * F (σ, z) := integral_integral_swap hint
    _ = ∫ σ in Ioc 0 τ, ∫ z, heatKernel (t - σ) (x - z) * F (σ, z) := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [(MeasureTheory.Measure.ae_ne MeasureTheory.volume) τ] with σ hστ hσ
        have hσ' : 0 < τ - σ := sub_pos.2 (lt_of_le_of_ne hσ.2 hστ)
        have := heatConv_heatConv htτ hσ' x (φ := fun z => F (σ, z))
            (hF.comp measurable_prodMk_left)
          (fun z => hFM _)
        unfold heatConv at this
        rw [show t - τ + (τ - σ) = t - σ by ring] at this
        exact this
    _ = ∫ σ in (0:ℝ)..τ, ∫ z, heatKernel (t - σ) (x - z) * F (σ, z) :=
        (intervalIntegral.integral_of_le hτ.le).symm

/-- The heat convolution of a measurable function is strongly measurable in `x`. -/
lemma stronglyMeasurable_heatConv (t : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    StronglyMeasurable (heatConv t φ) := by
  have hm : Measurable (fun q : ℝ × ℝ => heatKernel t (q.1 - q.2) * φ q.2) := by fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'

/-- The Duhamel term is strongly measurable in `x`. -/
private lemma dh_duh_measurable {F : ℝ × ℝ → ℝ} (hF : Measurable F) {τ : ℝ} (hτ : 0 ≤ τ) :
    StronglyMeasurable (duhamelTerm F τ) := by
  have h : duhamelTerm F τ = fun y => ∫ σ in Ioc 0 τ, ∫ z,
      heatKernel (τ - σ) (y - z) * F (σ, z) := by
    funext y; exact intervalIntegral.integral_of_le hτ
  rw [h]
  exact (dh_inner_measurable hF τ).integral_prod_right'

/-- `|∫₀^τ G_{τ−σ} ∗ F(σ) dσ| ≤ M τ` when `|F| ≤ M`. -/
lemma abs_duhamelTerm_le {F : ℝ × ℝ → ℝ} {M : ℝ} (hFM : ∀ q, |F q| ≤ M) {τ : ℝ} (hτ : 0 ≤ τ)
    (y : ℝ) : |duhamelTerm F τ y| ≤ M * τ := by
  unfold duhamelTerm
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ) (C := M)
    (f := fun σ => ∫ z, heatKernel (τ - σ) (y - z) * F (σ, z))
    (fun σ _ => by rw [Real.norm_eq_abs]; exact dh_conv_abs_le _ _ fun z => hFM _)
  rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ] at this

/-- **Restart identity**: `∫ G(t − τ, x − y) u(τ, y) dy = G_t ∗ u₀(x) + ∫₀^τ G_{t−σ} ∗ F(σ) dσ`
for `0 < τ < t`, where `u(τ) = G_τ ∗ u₀ + ∫₀^τ G_{τ−σ} ∗ F(σ) dσ`. -/
lemma heatConv_restart {u₀ : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {M : ℝ} (hu₀ : Measurable u₀)
    (hu₀M : ∀ z, |u₀ z| ≤ M) (hF : Measurable F) (hFM : ∀ q, |F q| ≤ M) {t τ : ℝ}
    (hτ : 0 < τ) (hτt : τ < t) (x : ℝ) :
    ∫ y, heatKernel (t - τ) (x - y) * (heatConv τ u₀ y + duhamelTerm F τ y) =
      heatConv t u₀ x + ∫ σ in (0:ℝ)..τ, ∫ z, heatKernel (t - σ) (x - z) * F (σ, z) := by
  simp_rw [mul_add]
  rw [integral_add (integrable_heatKernel_mul _ _
      (stronglyMeasurable_heatConv τ hu₀).aestronglyMeasurable
      (fun y => dh_conv_abs_le τ y hu₀M))
    (integrable_heatKernel_mul _ _ (dh_duh_measurable hF hτ.le).aestronglyMeasurable
      (fun y => abs_duhamelTerm_le hFM hτ.le y))]
  rw [heatConv_heatConv (sub_pos.2 hτt) hτ x hu₀ hu₀M, sub_add_cancel, dh_term2 hF hFM hτ hτt x]

/-- Exchange of the order of integration on the triangle `0 < σ ≤ τ ≤ t`. -/
private lemma dh_triangle {Φ k : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hΦ : IntegrableOn Φ (Ioc 0 t))
    (hk : Continuous k) :
    ∫ τ in (0:ℝ)..t, k τ * ∫ σ in (0:ℝ)..τ, Φ σ =
      ∫ σ in (0:ℝ)..t, Φ σ * ∫ τ in σ..t, k τ := by
  set S := Ioc (0:ℝ) t with hS
  set f : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => k p.1 * Φ p.2) with hf
  obtain ⟨C, hC⟩ : ∃ C, ∀ τ ∈ Icc (0:ℝ) t, ‖k τ‖ ≤ C :=
    (isCompact_Icc.image_of_continuousOn hk.continuousOn).isBounded.exists_norm_le.imp
      fun C hC τ hτ => hC _ (mem_image_of_mem _ hτ)
  have hint : Integrable (Function.uncurry fun τ σ => f (τ, σ))
      ((volume.restrict S).prod (volume.restrict S)) := by
    have hmeas : AEStronglyMeasurable f ((volume.restrict S).prod (volume.restrict S)) := by
      refine AEStronglyMeasurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
      exact (hk.comp continuous_fst).aestronglyMeasurable.mul hΦ.aestronglyMeasurable.comp_snd
    refine Integrable.mono' ((integrable_const C).mul_prod hΦ.norm) hmeas ?_
    have hae : ∀ᵐ p ∂((volume.restrict S).prod (volume.restrict S)), p.1 ∈ S :=
      (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod MeasurableSet.univ) |>.2
        ?_).mono fun p hp => hp.1
    · filter_upwards [hae] with ⟨τ, σ⟩ hp
      simp only [Function.uncurry_apply_pair, hf, Set.indicator]
      split_ifs
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _ (Ioc_subset_Icc_self hp)) (norm_nonneg _)
      · rw [norm_zero]
        exact mul_nonneg ((norm_nonneg _).trans (hC 0 ⟨le_rfl, ht⟩)) (norm_nonneg _)
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ =>
        Eventually.of_forall fun σ => ⟨hτ, mem_univ _⟩
  have hL : ∀ τ ∈ S, k τ * ∫ σ in (0:ℝ)..τ, Φ σ = ∫ σ in S, f (τ, σ) := by
    intro τ hτ
    have : (fun σ => f (τ, σ)) = (Iic τ).indicator (fun σ => k τ * Φ σ) := by
      funext σ; simp only [hf, Set.indicator, mem_ofPred_eq, mem_Iic]
    rw [this, setIntegral_indicator measurableSet_Iic, hS, Ioc_inter_Iic,
      min_eq_right hτ.2, integral_const_mul, intervalIntegral.integral_of_le hτ.1.le]
  have hR : ∀ σ ∈ S, Φ σ * ∫ τ in σ..t, k τ = ∫ τ in S, f (τ, σ) := by
    intro σ hσ
    have : (fun τ => f (τ, σ)) = (Ici σ).indicator (fun τ => k τ * Φ σ) := by
      funext τ; simp only [hf, Set.indicator, mem_ofPred_eq, mem_Ici]
    have hset : S ∩ Ici σ = Icc σ t := by
      ext τ; simp only [hS, mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨hσ.1.trans_le h1, h2⟩, h1⟩
    rw [this, setIntegral_indicator measurableSet_Ici, hset, integral_mul_const,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hσ.2, mul_comm]
  calc ∫ τ in (0:ℝ)..t, k τ * ∫ σ in (0:ℝ)..τ, Φ σ
      = ∫ τ in S, ∫ σ in S, f (τ, σ) := by
        rw [intervalIntegral.integral_of_le ht]
        exact setIntegral_congr_fun measurableSet_Ioc hL
    _ = ∫ σ in S, ∫ τ in S, f (τ, σ) := integral_integral_swap hint
    _ = ∫ σ in (0:ℝ)..t, Φ σ * ∫ τ in σ..t, k τ := by
        rw [intervalIntegral.integral_of_le ht]
        exact (setIntegral_congr_fun measurableSet_Ioc hR).symm

/-- A bounded a.e.-strongly measurable function is interval integrable. -/
lemma intervalIntegrable_of_bdd_aestronglyMeasurable {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) {C : ℝ}
    (hC : ∀ τ, |f τ| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  constructor <;>
  exact Integrable.mono' (integrable_const C) hf.restrict
    (Eventually.of_forall fun τ => by rw [Real.norm_eq_abs]; exact hC τ)

/-- `τ ↦ ∫ G(t − τ, x − z) H(τ, z) dz` is strongly measurable. -/
lemma stronglyMeasurable_heatConv_param {H : ℝ × ℝ → ℝ} (hH : Measurable H) (t x : ℝ) :
    StronglyMeasurable (fun τ => ∫ z, heatKernel (t - τ) (x - z) * H (τ, z)) := by
  have hm : Measurable (fun q : ℝ × ℝ => heatKernel (t - q.1) (x - q.2) * H (q.1, q.2)) := by
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'

/-- **Exponentially shifted Duhamel formula.** If `u = G_t ∗ u₀ + ∫₀ᵗ G_{t−τ} ∗ F(τ) dτ` for
`t > 0` (bounded measurable data), then for every `L`,
`u(t) = e^{−Lt} G_t ∗ u₀ + ∫₀ᵗ e^{−L(t−τ)} G_{t−τ} ∗ (F + L u)(τ) dτ`. -/
theorem duhamel_exp_shift {u : ℝ × ℝ → ℝ} {u₀ : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {M : ℝ} (L : ℝ)
    (hu : Measurable u) (huM : ∀ q, |u q| ≤ M) (hu₀ : Measurable u₀) (hu₀M : ∀ z, |u₀ z| ≤ M)
    (hF : Measurable F) (hFM : ∀ q, |F q| ≤ M)
    (hD : ∀ t x, 0 < t → u (t, x) = heatConv t u₀ x + duhamelTerm F t x) {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    u (t, x) = Real.exp (-(L * t)) * heatConv t u₀ x +
      ∫ τ in (0:ℝ)..t, Real.exp (-(L * (t - τ))) *
        ∫ z, heatKernel (t - τ) (x - z) * (F (τ, z) + L * u (τ, z)) := by
  set Φ : ℝ → ℝ := fun τ => ∫ z, heatKernel (t - τ) (x - z) * F (τ, z) with hΦ
  set Ψ : ℝ → ℝ := fun τ => ∫ z, heatKernel (t - τ) (x - z) * u (τ, z) with hΨ
  set P := heatConv t u₀ x with hP
  set e : ℝ → ℝ := fun τ => Real.exp (-(L * (t - τ))) with he
  set prim : ℝ → ℝ := fun τ => ∫ σ in (0:ℝ)..τ, Φ σ with hprim
  have he_cont : Continuous e := by fun_prop
  have hΦb : ∀ τ, |Φ τ| ≤ M := fun τ => dh_conv_abs_le _ _ fun z => hFM _
  have hΨb : ∀ τ, |Ψ τ| ≤ M := fun τ => dh_conv_abs_le _ _ fun z => huM _
  have hΦi : ∀ a b, IntervalIntegrable Φ volume a b :=
    intervalIntegrable_of_bdd_aestronglyMeasurable
        (stronglyMeasurable_heatConv_param hF t x).aestronglyMeasurable hΦb
  have hΨi : ∀ a b, IntervalIntegrable Ψ volume a b :=
    intervalIntegrable_of_bdd_aestronglyMeasurable
        (stronglyMeasurable_heatConv_param hu t x).aestronglyMeasurable hΨb
  have hprim_cont : Continuous prim := intervalIntegral.continuous_primitive hΦi 0
  have hsplit : ∀ τ, ∫ z, heatKernel (t - τ) (x - z) * (F (τ, z) + L * u (τ, z)) =
      Φ τ + L * Ψ τ := by
    intro τ
    have h1 := integrable_heatKernel_mul (t - τ) x (φ := fun z => F (τ, z))
      (hF.comp measurable_prodMk_left).aestronglyMeasurable (fun z => hFM _)
    have h2 := integrable_heatKernel_mul (t - τ) x (φ := fun z => u (τ, z))
      (hu.comp measurable_prodMk_left).aestronglyMeasurable (fun z => huM _)
    simp_rw [mul_add, mul_left_comm _ L]
    rw [integral_add h1 (h2.const_mul L), integral_const_mul]
  have hΨeq : ∀ τ, 0 < τ → τ < t → Ψ τ = P + prim τ := by
    intro τ hτ hτt
    have : Ψ τ = ∫ y, heatKernel (t - τ) (x - y) * (heatConv τ u₀ y + duhamelTerm F τ y) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only; rw [hD τ y hτ]
    rw [this, heatConv_restart hu₀ hu₀M hF hFM hτ hτt x]
  have hFTC : ∀ a, ∫ τ in a..t, L * e τ = 1 - e a := by
    intro a
    have hd : ∀ τ ∈ uIcc a t, HasDerivAt e (L * e τ) τ := by
      intro τ _
      have h1 : HasDerivAt (fun τ => -(L * (t - τ))) L τ := by
        have := (((hasDerivAt_id' τ).const_sub t).const_mul L).neg
        convert this using 1; ring
      have h2 := h1.exp
      rw [mul_comm] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((he_cont.const_mul L).intervalIntegrable _ _)]
    simp [he]
  -- the pieces
  have hA : ∫ τ in (0:ℝ)..t, e τ * ∫ z, heatKernel (t - τ) (x - z) * (F (τ, z) + L * u (τ, z))
      = (∫ τ in (0:ℝ)..t, e τ * Φ τ) + L * ∫ τ in (0:ℝ)..t, e τ * Ψ τ := by
    simp_rw [hsplit, mul_add, mul_left_comm (e _) L]
    rw [intervalIntegral.integral_add ((hΦi 0 t).continuousOn_mul he_cont.continuousOn)
      (((hΨi 0 t).continuousOn_mul he_cont.continuousOn).const_mul L),
      intervalIntegral.integral_const_mul]
  have hB : ∫ τ in (0:ℝ)..t, e τ * Ψ τ =
      P * (∫ τ in (0:ℝ)..t, e τ) + ∫ τ in (0:ℝ)..t, e τ * prim τ := by
    have h1 : ∫ τ in (0:ℝ)..t, e τ * Ψ τ = ∫ τ in (0:ℝ)..t, e τ * (P + prim τ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(MeasureTheory.Measure.ae_ne MeasureTheory.volume) t] with τ hτt hτ
      rw [uIoc_of_le ht.le] at hτ
      rw [hΨeq τ hτ.1 (lt_of_le_of_ne hτ.2 hτt)]
    rw [h1]
    simp_rw [mul_add]
    have hc1 : Continuous fun τ => e τ * P := he_cont.mul continuous_const
    have hc2 : Continuous fun τ => e τ * prim τ := he_cont.mul hprim_cont
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    simp_rw [mul_comm (e _) P]
    rw [intervalIntegral.integral_const_mul]
  have hC : L * ∫ τ in (0:ℝ)..t, e τ = 1 - e 0 := by
    rw [← intervalIntegral.integral_const_mul, hFTC 0]
  have hD' : L * ∫ τ in (0:ℝ)..t, e τ * prim τ = ∫ σ in (0:ℝ)..t, Φ σ * (1 - e σ) := by
    have hk : Continuous fun τ => L * e τ := continuous_const.mul he_cont
    have htri := dh_triangle (Φ := Φ) ht.le (hΦi 0 t).1 hk
    calc L * ∫ τ in (0:ℝ)..t, e τ * prim τ = ∫ τ in (0:ℝ)..t, (L * e τ) * prim τ := by
          rw [← intervalIntegral.integral_const_mul]; simp_rw [mul_assoc]
      _ = ∫ σ in (0:ℝ)..t, Φ σ * ∫ τ in σ..t, L * e τ := htri
      _ = ∫ σ in (0:ℝ)..t, Φ σ * (1 - e σ) :=
          intervalIntegral.integral_congr fun σ _ => by simp only [hFTC σ]
  have hE : (∫ τ in (0:ℝ)..t, e τ * Φ τ) + (∫ σ in (0:ℝ)..t, Φ σ * (1 - e σ)) =
      ∫ σ in (0:ℝ)..t, Φ σ := by
    have hc3 : Continuous fun σ => 1 - e σ := continuous_const.sub he_cont
    rw [← intervalIntegral.integral_add ((hΦi 0 t).continuousOn_mul he_cont.continuousOn)
      ((hΦi 0 t).mul_continuousOn hc3.continuousOn)]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    ring
  have hu' : u (t, x) = P + ∫ σ in (0:ℝ)..t, Φ σ := hD t x ht
  have he0 : e 0 = Real.exp (-(L * t)) := by simp [he]
  rw [← he0]
  linear_combination hu' - hA - L * hB - P * hC - hD' - hE

/-- **Comparison from `t = 0` for mild solutions.** Let `u₁, u₂` satisfy Duhamel formulas
`uᵢ(t) = G_t ∗ u₀ᵢ + ∫₀ᵗ G_{t−τ} ∗ Fᵢ(τ) dτ` (`t > 0`, bounded measurable data) with
`u₀₁ ≤ u₀₂`. If, for some `L, K ≥ 0`, `(F₁ + L u₁) − (F₂ + L u₂) ≤ K (u₁ − u₂)₊` for `t > 0`, then
`u₁ ≤ u₂` for `t > 0`. Proof: the shifted formula (`duhamel_exp_shift`) and positivity of the heat
kernel give `u₁ − u₂ ≤ B (Kt)^k / k!` for every `k`, by induction. -/
theorem mild_comparison_from_zero {u₁ u₂ F₁ F₂ : ℝ × ℝ → ℝ} {u₀₁ u₀₂ : ℝ → ℝ} {M L K : ℝ}
    (hu₁ : Measurable u₁) (hu₁M : ∀ q, |u₁ q| ≤ M) (hu₂ : Measurable u₂)
    (hu₂M : ∀ q, |u₂ q| ≤ M) (hu₀₁ : Measurable u₀₁) (hu₀₁M : ∀ z, |u₀₁ z| ≤ M)
    (hu₀₂ : Measurable u₀₂) (hu₀₂M : ∀ z, |u₀₂ z| ≤ M)
    (hF₁ : Measurable F₁) (hF₁M : ∀ q, |F₁ q| ≤ M) (hF₂ : Measurable F₂)
    (hF₂M : ∀ q, |F₂ q| ≤ M)
    (hD₁ : ∀ t x, 0 < t → u₁ (t, x) = heatConv t u₀₁ x + duhamelTerm F₁ t x)
    (hD₂ : ∀ t x, 0 < t → u₂ (t, x) = heatConv t u₀₂ x + duhamelTerm F₂ t x)
    (h₀ : ∀ z, u₀₁ z ≤ u₀₂ z) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hF : ∀ τ z, 0 < τ → (F₁ (τ, z) + L * u₁ (τ, z)) - (F₂ (τ, z) + L * u₂ (τ, z)) ≤
      K * max (u₁ (τ, z) - u₂ (τ, z)) 0) :
    ∀ t x, 0 < t → u₁ (t, x) ≤ u₂ (t, x) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hu₀₁M 0)
  set B := 2 * M with hB
  have hB0 : 0 ≤ B := by positivity
  have hw : ∀ q, u₁ q - u₂ q ≤ B := fun q => by
    have h1 := abs_le.1 (hu₁M q); have h2 := abs_le.1 (hu₂M q); linarith [h1.2, h2.1]
  set H₁ : ℝ × ℝ → ℝ := fun q => F₁ q + L * u₁ q with hH₁def
  set H₂ : ℝ × ℝ → ℝ := fun q => F₂ q + L * u₂ q with hH₂def
  have hH₁ : Measurable H₁ := hF₁.add (measurable_const.mul hu₁)
  have hH₂ : Measurable H₂ := hF₂.add (measurable_const.mul hu₂)
  have hHM : ∀ (F u : ℝ × ℝ → ℝ), (∀ q, |F q| ≤ M) → (∀ q, |u q| ≤ M) →
      ∀ q, |F q + L * u q| ≤ M + L * M := by
    intro F u hFM huM q
    calc |F q + L * u q| ≤ |F q| + |L * u q| := abs_add_le _ _
      _ ≤ M + L * M := by
        rw [abs_mul, abs_of_nonneg hL]
        exact add_le_add (hFM q) (mul_le_mul_of_nonneg_left (huM q) hL)
  have hH₁M : ∀ q, |H₁ q| ≤ M + L * M := hHM F₁ u₁ hF₁M hu₁M
  have hH₂M : ∀ q, |H₂ q| ≤ M + L * M := hHM F₂ u₂ hF₂M hu₂M
  have key : ∀ k : ℕ, ∀ t x, 0 < t →
      u₁ (t, x) - u₂ (t, x) ≤ B * (K * t) ^ k / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => intro t x _; simpa using hw (t, x)
    | succ k ih =>
      intro t x ht
      have e1 := duhamel_exp_shift L hu₁ hu₁M hu₀₁ hu₀₁M hF₁ hF₁M hD₁ ht x
      have e2 := duhamel_exp_shift L hu₂ hu₂M hu₀₂ hu₀₂M hF₂ hF₂M hD₂ ht x
      set e : ℝ → ℝ := fun τ => Real.exp (-(L * (t - τ))) with he
      have he_cont : Continuous e := by fun_prop
      set A₁ : ℝ → ℝ := fun τ => ∫ z, heatKernel (t - τ) (x - z) * H₁ (τ, z) with hA₁
      set A₂ : ℝ → ℝ := fun τ => ∫ z, heatKernel (t - τ) (x - z) * H₂ (τ, z) with hA₂
      have hA₁i : IntervalIntegrable (fun τ => e τ * A₁ τ) volume 0 t :=
        (intervalIntegrable_of_bdd_aestronglyMeasurable
            (stronglyMeasurable_heatConv_param hH₁ t x).aestronglyMeasurable
          (fun τ => dh_conv_abs_le _ _ (fun z => hH₁M _)) 0 t).continuousOn_mul
          he_cont.continuousOn
      have hA₂i : IntervalIntegrable (fun τ => e τ * A₂ τ) volume 0 t :=
        (intervalIntegrable_of_bdd_aestronglyMeasurable
            (stronglyMeasurable_heatConv_param hH₂ t x).aestronglyMeasurable
          (fun τ => dh_conv_abs_le _ _ (fun z => hH₂M _)) 0 t).continuousOn_mul
          he_cont.continuousOn
      have hconv : heatConv t u₀₁ x ≤ heatConv t u₀₂ x :=
        integral_mono (integrable_heatKernel_mul t x hu₀₁.aestronglyMeasurable hu₀₁M)
          (integrable_heatKernel_mul t x hu₀₂.aestronglyMeasurable hu₀₂M)
          (fun z => mul_le_mul_of_nonneg_left (h₀ z) (Heat.heatKernel_nonneg _ _))
      set c : ℝ := K * B * K ^ k / (k.factorial : ℝ) with hc
      have hc0 : 0 ≤ c := by positivity
      have hpt : ∀ τ ∈ Ioo 0 t, e τ * A₁ τ - e τ * A₂ τ ≤ c * τ ^ k := by
        intro τ hτ
        have htτ : 0 < t - τ := sub_pos.2 hτ.2
        have hcτ : 0 ≤ c * τ ^ k := mul_nonneg hc0 (pow_nonneg hτ.1.le _)
        have hdiff : A₁ τ - A₂ τ ≤ c * τ ^ k := by
          have i1 := integrable_heatKernel_mul (t - τ) x (φ := fun z => H₁ (τ, z))
            (hH₁.comp measurable_prodMk_left).aestronglyMeasurable (fun z => hH₁M _)
          have i2 := integrable_heatKernel_mul (t - τ) x (φ := fun z => H₂ (τ, z))
            (hH₂.comp measurable_prodMk_left).aestronglyMeasurable (fun z => hH₂M _)
          rw [hA₁, hA₂]
          simp only
          rw [← integral_sub i1 i2]
          calc ∫ z, (heatKernel (t - τ) (x - z) * H₁ (τ, z) -
                heatKernel (t - τ) (x - z) * H₂ (τ, z))
              ≤ ∫ z, heatKernel (t - τ) (x - z) * (c * τ ^ k) := by
                refine integral_mono (i1.sub i2)
                    ((Heat.integrable_heatKernel_sub htτ x).mul_const _)
                  fun z => ?_
                simp only
                rw [← mul_sub]
                refine mul_le_mul_of_nonneg_left ?_ (Heat.heatKernel_nonneg _ _)
                have h1 := hF τ z hτ.1
                have h2 := ih τ z hτ.1
                have h3 : max (u₁ (τ, z) - u₂ (τ, z)) 0 ≤ B * (K * τ) ^ k / (k.factorial : ℝ) :=
                  max_le h2 (div_nonneg (mul_nonneg hB0 (pow_nonneg (mul_nonneg hK hτ.1.le) _))
                    (Nat.cast_nonneg _))
                have h4 : c * τ ^ k = K * (B * (K * τ) ^ k / (k.factorial : ℝ)) := by
                  rw [hc, mul_pow]; ring
                rw [h4]
                exact h1.trans (mul_le_mul_of_nonneg_left h3 hK)
            _ = c * τ ^ k := by rw [integral_mul_const, Heat.integral_heatKernel_sub htτ, one_mul]
        have he1 : e τ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hτ.2])
        have he0 : 0 ≤ e τ := (Real.exp_pos _).le
        rw [← mul_sub]
        calc e τ * (A₁ τ - A₂ τ) ≤ e τ * (c * τ ^ k) := mul_le_mul_of_nonneg_left hdiff he0
          _ ≤ 1 * (c * τ ^ k) := mul_le_mul_of_nonneg_right he1 hcτ
          _ = c * τ ^ k := one_mul _
      have hint : (∫ τ in (0:ℝ)..t, e τ * A₁ τ) - (∫ τ in (0:ℝ)..t, e τ * A₂ τ) ≤
          ∫ τ in (0:ℝ)..t, c * τ ^ k := by
        rw [← intervalIntegral.integral_sub hA₁i hA₂i]
        exact intervalIntegral.integral_mono_on_of_le_Ioo ht.le (hA₁i.sub hA₂i)
          ((continuous_const.mul (continuous_pow k)).intervalIntegrable _ _) hpt
      have hcomp : ∫ τ in (0:ℝ)..t, c * τ ^ k =
          B * (K * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        rw [intervalIntegral.integral_const_mul, integral_pow, hc, Nat.factorial_succ]
        push_cast
        field_simp
        ring
      have hexp : Real.exp (-(L * t)) * heatConv t u₀₁ x ≤ Real.exp (-(L * t)) * heatConv t u₀₂ x :=
        mul_le_mul_of_nonneg_left hconv (Real.exp_pos _).le
      rw [e1, e2, ← hcomp]
      linarith [hint, hexp]
  intro t x ht
  have hlim : Tendsto (fun k : ℕ => B * ((K * t) ^ k / (k.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (K * t)).const_mul B
  have := ge_of_tendsto' hlim (fun k => by rw [← mul_div_assoc]; exact key k t x ht)
  linarith

/-- The indicator of a function continuous on a measurable set is measurable. -/
lemma measurable_indicator_of_continuousOn {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {f : α → ℝ} {S : Set α} (hf : ContinuousOn f S)
    (hS : MeasurableSet S) : Measurable (S.indicator f) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact hf.measurable_piecewise continuousOn_const hS

/-- **Restart of a Duhamel formula** at a time `t₁ > 0`. -/
theorem duhamel_restart_at {u : ℝ × ℝ → ℝ} {u₀ : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {M : ℝ}
    (hu₀ : Measurable u₀) (hu₀M : ∀ z, |u₀ z| ≤ M) (hF : Measurable F) (hFM : ∀ q, |F q| ≤ M)
    (hD : ∀ t x, 0 < t → u (t, x) = heatConv t u₀ x + duhamelTerm F t x) {t₁ : ℝ} (ht₁ : 0 < t₁)
    {T : ℝ} (hT : 0 < T) (x : ℝ) :
    u (t₁ + T, x) = heatConv T (fun y => u (t₁, y)) x +
      duhamelTerm (fun q => F (t₁ + q.1, q.2)) T x := by
  have hR := heatConv_restart hu₀ hu₀M hF hFM ht₁ (show t₁ < t₁ + T by linarith) x
  rw [show t₁ + T - t₁ = T by ring] at hR
  have hconv : heatConv T (fun y => u (t₁, y)) x =
      ∫ y, heatKernel T (x - y) * (heatConv t₁ u₀ y + duhamelTerm F t₁ y) := by
    unfold heatConv
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [hD t₁ y ht₁]
    rfl
  set Φ : ℝ → ℝ := fun σ => ∫ z, heatKernel (t₁ + T - σ) (x - z) * F (σ, z) with hΦ
  have hΦi : ∀ a b, IntervalIntegrable Φ volume a b :=
    intervalIntegrable_of_bdd_aestronglyMeasurable
        (stronglyMeasurable_heatConv_param hF (t₁ + T) x).aestronglyMeasurable
      (fun τ => dh_conv_abs_le _ _ fun z => hFM _)
  have hsplit : duhamelTerm F (t₁ + T) x = (∫ σ in (0:ℝ)..t₁, Φ σ) + ∫ σ in t₁..t₁ + T, Φ σ :=
    (intervalIntegral.integral_add_adjacent_intervals (hΦi 0 t₁) (hΦi t₁ (t₁ + T))).symm
  have hshift : ∫ σ in t₁..t₁ + T, Φ σ = duhamelTerm (fun q => F (t₁ + q.1, q.2)) T x := by
    unfold duhamelTerm
    have := intervalIntegral.integral_comp_add_left Φ t₁ (a := 0) (b := T)
    rw [add_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp only [hΦ]
    rw [show t₁ + T - (t₁ + σ) = T - σ by ring]
  rw [hD (t₁ + T) x (by linarith), hconv, hR, hsplit, hshift]
  ring

end ReactionDiffusionLib.Cauchy
