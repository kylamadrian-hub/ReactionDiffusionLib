/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Cauchy.ClipAlgebra
public import ReactionDiffusionLib.Competition.Internal.Cauchy.KernelHelpers

/-!
# Heat convolution and Duhamel term with diffusion `δ`

For `δ ≥ 0` put `lvConv δ t φ x = ∫ G(δ t, x − z) φ(z) dz` and
`lvDuh δ F t x = ∫₀ᵗ ∫ G(δ (t − τ), x − z) F(τ, z) dz dτ` (the kernel of `∂_t − δ ∂_xx`).

* joint measurability (`lv_conv_measurable`, `lv_duh_measurable`), vanishing for `t ≤ 0`,
  the bound `|lvDuh δ F t x| ≤ B t` (`lv_duh_abs_le`), linearity (`lv_duh_sub`);
* `lv_duh_tendsto`: dominated convergence in the source;
* `lv_duh_rescale`: `lvDuh δ F t x = ∫₀^{δt} G_{δt−σ} ∗ δ⁻¹F(σ/δ) dσ` (`δ > 0`), which reduces
  the equation with diffusion `δ` to the unit-diffusion case by the time change `s = δ t`.
-/

public section

open ReactionDiffusionLib.Cauchy ReactionDiffusionLib.Heat

namespace ReactionDiffusionLib.Competition.Internal.Cauchy

open Set Filter Topology MeasureTheory

/-- The heat convolution `∫ G(δ t, x − z) φ(z) dz`. -/
@[expose] noncomputable def lvConv (δ t : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := heatConv (δ * t) φ x

/-- The Duhamel term `∫₀ᵗ ∫ G(δ (t − τ), x − z) F(τ, z) dz dτ`. -/
@[expose] noncomputable def lvDuh (δ : ℝ) (F : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, ∫ z, ReactionDiffusionLib.heatKernel (δ * (t - τ)) (x - z) * F (τ, z)

lemma lv_conv_measurable (δ : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (fun q : ℝ × ℝ => lvConv δ q.1 φ q.2) :=
  (ex_conv_measurable hφ).comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)

lemma lv_conv_of_nonpos {δ t : ℝ} (hδ : 0 ≤ δ) (ht : t ≤ 0) (φ : ℝ → ℝ) (x : ℝ) :
    lvConv δ t φ x = 0 :=
  ex_conv_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hδ ht) _ _

lemma lv_duh_of_nonpos {δ t : ℝ} (hδ : 0 ≤ δ) (ht : t ≤ 0) (F : ℝ × ℝ → ℝ) (x : ℝ) :
    lvDuh δ F t x = 0 := by
  unfold lvDuh
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro τ hτ
  rw [uIcc_of_ge ht] at hτ
  simp [heatKernel_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hδ (show t - τ ≤ 0 by linarith
      [hτ.1]))]

lemma lv_duh_measurable {δ : ℝ} (hδ : 0 ≤ δ) {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    Measurable (fun q : ℝ × ℝ => lvDuh δ F q.1 q.2) := by
  set φ : (ℝ × ℝ) × ℝ → ℝ :=
    fun p => ∫ z, ReactionDiffusionLib.heatKernel (δ * (p.1.1 - p.2)) (p.1.2 - z) * F (p.2, z) with
        hφ
  have hφm : StronglyMeasurable φ := by
    have hm : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
        ReactionDiffusionLib.heatKernel (δ * (p.1.1.1 - p.1.2)) (p.1.1.2 - p.2) * F (p.1.2, p.2))
            := by
      fun_prop
    exact hm.stronglyMeasurable.integral_prod_right'
  set S : Set ((ℝ × ℝ) × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ p.1.1} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hψ : StronglyMeasurable (S.indicator φ) := hφm.indicator hSm
  have hm := hψ.integral_prod_right' (ν := (volume : Measure ℝ))
  have key : ∀ q : ℝ × ℝ, lvDuh δ F q.1 q.2 = ∫ τ, S.indicator φ (q, τ) := by
    intro q
    rcases le_or_gt q.1 0 with hq | hq
    · rw [lv_duh_of_nonpos hδ hq]
      refine (integral_eq_zero_of_ae (Eventually.of_forall fun τ => ?_)).symm
      simp only [Pi.zero_apply]
      refine indicator_of_notMem (fun h => ?_) _
      exact absurd (h.1.trans_le h.2) (not_lt.2 hq)
    · unfold lvDuh
      rw [intervalIntegral.integral_of_le hq.le, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      simp only
      by_cases hτ : τ ∈ Ioc 0 q.1
      · rw [indicator_of_mem hτ, indicator_of_mem (show (q, τ) ∈ S from hτ)]
      · rw [indicator_of_notMem hτ, indicator_of_notMem (show (q, τ) ∉ S from hτ)]
  rw [show (fun q : ℝ × ℝ => lvDuh δ F q.1 q.2) = fun q => ∫ τ, S.indicator φ (q, τ) from
    funext key]
  exact hm.measurable

lemma lv_param_measurable {H : ℝ × ℝ → ℝ} (hH : Measurable H) (δ t x : ℝ) :
    StronglyMeasurable (fun τ => ∫ z, ReactionDiffusionLib.heatKernel (δ * (t - τ)) (x - z) * H (τ,
        z)) := by
  have hm : Measurable (fun q : ℝ × ℝ =>
      ReactionDiffusionLib.heatKernel (δ * (t - q.1)) (x - q.2) * H (q.1, q.2)) := by
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'

lemma lv_param_ii {H : ℝ × ℝ → ℝ} (hH : Measurable H) {C : ℝ} (hC : ∀ q, |H q| ≤ C)
    (δ t x a b : ℝ) : IntervalIntegrable
      (fun τ => ∫ z, ReactionDiffusionLib.heatKernel (δ * (t - τ)) (x - z) * H (τ, z)) volume a b :=
  intervalIntegrable_of_bdd_aestronglyMeasurable (lv_param_measurable hH δ t x).aestronglyMeasurable
    (fun _ => dh_conv_abs_le _ _ fun _ => hC _) a b

/-- `|lvDuh δ F t x| ≤ B t` when `|F| ≤ B`, `t ≥ 0`. -/
lemma lv_duh_abs_le {δ : ℝ} {F : ℝ × ℝ → ℝ} {B : ℝ} (hFB : ∀ q, |F q| ≤ B) {t : ℝ}
    (ht : 0 ≤ t) (x : ℝ) : |lvDuh δ F t x| ≤ B * t := by
  unfold lvDuh
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := B)
    (f := fun τ => ∫ z, ReactionDiffusionLib.heatKernel (δ * (t - τ)) (x - z) * F (τ, z))
    (fun τ _ => by rw [Real.norm_eq_abs]; exact dh_conv_abs_le _ _ fun z => hFB _)
  rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at this

/-- Linearity of the Duhamel term. -/
lemma lv_duh_sub (δ : ℝ) {F₁ F₂ : ℝ × ℝ → ℝ} (h₁ : Measurable F₁) (h₂ : Measurable F₂)
    {C : ℝ} (hC₁ : ∀ q, |F₁ q| ≤ C) (hC₂ : ∀ q, |F₂ q| ≤ C) (t x : ℝ) :
    lvDuh δ F₁ t x - lvDuh δ F₂ t x =
      ∫ τ in (0 : ℝ)..t, ∫ z, ReactionDiffusionLib.heatKernel (δ * (t - τ)) (x - z) * (F₁ (τ, z) -
          F₂ (τ, z)) := by
  unfold lvDuh
  rw [← intervalIntegral.integral_sub (lv_param_ii h₁ hC₁ δ t x 0 t)
    (lv_param_ii h₂ hC₂ δ t x 0 t)]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  rw [← integral_sub (ex_conv_integrable' h₁ hC₁ _ _ τ) (ex_conv_integrable' h₂ hC₂ _ _ τ)]
  congr 1
  funext z
  ring

/-- **Dominated convergence** for the Duhamel term: `Fₖ → F` pointwise, `|Fₖ| ≤ B`. -/
lemma lv_duh_tendsto {δ : ℝ} {Fk : ℕ → ℝ × ℝ → ℝ} {F : ℝ × ℝ → ℝ} {B : ℝ}
    (hFk : ∀ k, Measurable (Fk k)) (hB : ∀ k q, |Fk k q| ≤ B)
    (hlim : ∀ q, Tendsto (fun k => Fk k q) atTop (𝓝 (F q))) (t x : ℝ) :
    Tendsto (fun k => lvDuh δ (Fk k) t x) atTop (𝓝 (lvDuh δ F t x)) := by
  have hin : ∀ τ, Tendsto (fun k => ∫ z, ReactionDiffusionLib.heatKernel (δ * (t - τ)) (x - z) * Fk
      k (τ, z))
      atTop (𝓝 (∫ z, ReactionDiffusionLib.heatKernel (δ * (t - τ)) (x - z) * F (τ, z))) := by
    intro τ
    refine tendsto_integral_of_dominated_convergence
      (fun z => ReactionDiffusionLib.heatKernel (δ * (t - τ)) (x - z) * B)
      (fun k => (ex_conv_integrable' (hFk k) (hB k) _ _ τ).1)
      (integrable_heatKernel_mul _ _ aestronglyMeasurable_const fun _ => le_abs_self _)
      (fun k => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => (hlim (τ, z)).const_mul _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hB _ _) (heatKernel_nonneg _ _)
  unfold lvDuh
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun k =>
      (lv_param_measurable (hFk k) δ t x).aestronglyMeasurable)
    (Eventually.of_forall fun k => Eventually.of_forall fun τ _ => ?_)
    intervalIntegrable_const (Eventually.of_forall fun τ _ => hin τ)
  rw [Real.norm_eq_abs]
  exact dh_conv_abs_le _ _ fun _ => hB _ _

lemma lv_conv_one (t : ℝ) (φ : ℝ → ℝ) (x : ℝ) : lvConv 1 t φ x = heatConv t φ x := by
  unfold lvConv; rw [one_mul]

lemma lv_duh_one (F : ℝ × ℝ → ℝ) (t x : ℝ) : lvDuh 1 F t x = duhamelTerm F t x := by
  unfold lvDuh duhamelTerm; simp only [one_mul]

/-- **Time change**: `lvDuh δ F t x = dhDuh (δ⁻¹ F(·/δ, ·)) (δ t) x` for `δ > 0`. -/
lemma lv_duh_rescale {δ : ℝ} (hδ : 0 < δ) (F : ℝ × ℝ → ℝ) (t x : ℝ) :
    lvDuh δ F t x = duhamelTerm (fun q => δ⁻¹ * F (q.1 / δ, q.2)) (δ * t) x := by
  set f : ℝ → ℝ := fun σ => ∫ z, ReactionDiffusionLib.heatKernel (δ * t - σ) (x - z) * (δ⁻¹ * F (σ
      / δ, z))
    with hf
  have key : ∀ τ, f (δ * τ) = δ⁻¹ * ∫ z, ReactionDiffusionLib.heatKernel (δ * (t - τ)) (x - z) * F
      (τ, z) := by
    intro τ
    rw [hf, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [mul_div_cancel_left₀ _ hδ.ne', show δ * t - δ * τ = δ * (t - τ) by ring]
    ring
  unfold duhamelTerm lvDuh
  change _ = ∫ σ in (0 : ℝ)..δ * t, f σ
  rw [← mul_zero δ, ← intervalIntegral.smul_integral_comp_mul_left, smul_eq_mul, mul_zero]
  simp_rw [key]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]

end ReactionDiffusionLib.Competition.Internal.Cauchy

end
