module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Temporal Cutoffs, Cylinder Congruence, and Parabolic $C^{\delta',\delta'/2}$ Interpolation

This module develops the geometric and analytic ingredients for interior-in-time parabolic
Schauder smoothing on smooth $C^{2,\theta}$ Neumann domains:

1. **Smooth temporal cutoffs (`timeCutoff`)**: rescaled `Real.smoothTransition` transitions from
   $0$ on $(-\infty, r_1]$ to $1$ on $[r_2, \infty)$ with universal first- and second-derivative
   bounds and parabolic Hölder multiplier estimates (`parabolicHolderNorm_mul_timeCutoff_le`,
   `parabolicHolderNorm_deriv_timeCutoff_mul_le`).
2. **Parabolic cylinder congruence and time-shift monotonicity**
   (`parabolicC21HolderNorm_congr_of_eqOn`, `parabolicC21HolderNorm_timeShift_le`): agreement of
   two $C^{2+\alpha, 1+\alpha/2}(\overline{Q_S})$ functions on $\overline{Q_S}$ forces equality of
   their `parabolicC21HolderNorm`.
3. **Uniform $C^1$-to-Lipschitz and elementary $C^{\delta',\delta'/2}$ interpolation**
   (`exists_spatial_lipschitz_const_of_isSmoothNeumannDomain`,
   `parabolicHolderNorm_le_add_parabolicC21HolderNorm`): for $0 < \delta' < 1 / 2$, splitting
   spatial distance at $\sigma^2$ and temporal distance at $\sigma^4$ yields
   $\|v\|_{C^{\delta',\delta'/2}} \le \varepsilon \|v\|_{C^{2+\delta',1+\delta'/2}} +
   C_{\mathrm{interp}} \varepsilon^{-1} B_0$ for all $\varepsilon \in (0, 1]$.

## Main declarations

* `TauCeti.PDE.timeCutoff`, `TauCeti.PDE.exists_timeCutoff_deriv_bounds`,
  `TauCeti.PDE.parabolicHolderNorm_mul_timeCutoff_le`,
  `TauCeti.PDE.parabolicHolderNorm_deriv_timeCutoff_mul_le`,
  `TauCeti.PDE.memParabolicHolder_add`: smooth temporal cutoffs and parabolic Hölder algebra.
* `TauCeti.PDE.parabolicC21HolderNorm_congr_of_eqOn`,
  `TauCeti.PDE.parabolicC21HolderNorm_timeShift_le`: cylinder norm congruence and time-shift
  monotonicity.
* `TauCeti.PDE.exists_spatial_lipschitz_const_of_isSmoothNeumannDomain`,
  `TauCeti.PDE.gradient_norm_le_of_memParabolicC21Holder`,
  `TauCeti.PDE.time_lipschitz_of_memParabolicC21Holder`,
  `TauCeti.PDE.parabolicHolderNorm_le_add_parabolicC21HolderNorm`: uniform spatial/temporal
  Lipschitz bounds and $C^{\delta',\delta'/2}$ interpolation.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap TauCeti ParabolicSpaceTime
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian

namespace TauCeti.PDE

/-! ### Section 1: Smooth Temporal Cutoff `timeCutoff` and Derivative Estimates -/

section TimeCutoff

/-- Smooth temporal cutoff $\eta(t) = \psi((t - r_1) / (r_2 - r_1))$ built from
`Real.smoothTransition`, equal to $0$ on $(-\infty, r_1]$ and $1$ on $[r_2, \infty)$ when
$r_1 < r_2$. -/
def timeCutoff (r₁ r₂ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - r₁) / (r₂ - r₁))

/-- Definitional unfolding of `timeCutoff`. -/
theorem timeCutoff_def (r₁ r₂ t : ℝ) :
    timeCutoff r₁ r₂ t = Real.smoothTransition ((t - r₁) / (r₂ - r₁)) := by rfl

@[simp]
theorem timeCutoff_of_le {r₁ r₂ t : ℝ} (hr : r₁ < r₂) (ht : t ≤ r₁) :
    timeCutoff r₁ r₂ t = 0 := by
  rw [timeCutoff_def]
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hr).le)

@[simp]
theorem timeCutoff_of_ge {r₁ r₂ t : ℝ} (hr : r₁ < r₂) (ht : r₂ ≤ t) :
    timeCutoff r₁ r₂ t = 1 := by
  rw [timeCutoff_def]
  exact Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr hr)).mpr (sub_le_sub_right ht r₁))

theorem timeCutoff_nonneg (r₁ r₂ t : ℝ) : 0 ≤ timeCutoff r₁ r₂ t := by
  rw [timeCutoff_def]; exact Real.smoothTransition.nonneg _

theorem timeCutoff_le_one (r₁ r₂ t : ℝ) : timeCutoff r₁ r₂ t ≤ 1 := by
  rw [timeCutoff_def]; exact Real.smoothTransition.le_one _

theorem abs_timeCutoff_le_one (r₁ r₂ t : ℝ) : |timeCutoff r₁ r₂ t| ≤ 1 := by
  rw [timeCutoff_def]; exact Real.smoothTransition.abs_le_one _

theorem contDiff_timeCutoff (r₁ r₂ : ℝ) : ContDiff ℝ ∞ (timeCutoff r₁ r₂) := by
  have hfun : timeCutoff r₁ r₂ = fun t ↦ Real.smoothTransition ((t - r₁) / (r₂ - r₁)) :=
    funext (timeCutoff_def r₁ r₂)
  rw [hfun]
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (r₂ - r₁))

theorem hasDerivAt_timeCutoff (r₁ r₂ t : ℝ) :
    HasDerivAt (timeCutoff r₁ r₂)
      (deriv Real.smoothTransition ((t - r₁) / (r₂ - r₁)) * (r₂ - r₁)⁻¹) t := by
  have hfun : timeCutoff r₁ r₂ = fun s ↦ Real.smoothTransition ((s - r₁) / (r₂ - r₁)) :=
    funext (timeCutoff_def r₁ r₂)
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ (s - r₁) / (r₂ - r₁)) (r₂ - r₁)⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const r₁).div_const (r₂ - r₁)
  exact hd.smoothTransition

theorem deriv_timeCutoff (r₁ r₂ t : ℝ) :
    deriv (timeCutoff r₁ r₂) t =
      deriv Real.smoothTransition ((t - r₁) / (r₂ - r₁)) * (r₂ - r₁)⁻¹ :=
  (hasDerivAt_timeCutoff r₁ r₂ t).deriv

theorem deriv_timeCutoff_of_le {r₁ r₂ t : ℝ} (hr : r₁ < r₂) (ht : t ≤ r₁) :
    deriv (timeCutoff r₁ r₂) t = 0 := by
  rw [deriv_timeCutoff]
  rcases ht.eq_or_lt with rfl | hlt
  · have hmin : IsLocalMin Real.smoothTransition 0 :=
      Eventually.of_forall fun x ↦ by simpa using Real.smoothTransition.nonneg x
    rw [sub_self, zero_div, hmin.deriv_eq_zero, zero_mul]
  · have hneg : (t - r₁) / (r₂ - r₁) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hr)
    rw [Real.smoothTransition.deriv_of_neg hneg, zero_mul]

theorem deriv_timeCutoff_of_gt {r₁ r₂ t : ℝ} (hr : r₁ < r₂) (ht : r₂ < t) :
    deriv (timeCutoff r₁ r₂) t = 0 := by
  rw [deriv_timeCutoff]
  have hgt1 : 1 < (t - r₁) / (r₂ - r₁) :=
    (one_lt_div (sub_pos.mpr hr)).mpr (sub_lt_sub_right ht r₁)
  rw [Real.smoothTransition.deriv_of_one_lt hgt1, zero_mul]

theorem deriv_deriv_timeCutoff (r₁ r₂ t : ℝ) :
    deriv (deriv (timeCutoff r₁ r₂)) t =
      deriv (deriv Real.smoothTransition) ((t - r₁) / (r₂ - r₁)) * ((r₂ - r₁)⁻¹ ^ 2) := by
  have hfun : deriv (timeCutoff r₁ r₂) =
      fun s ↦ (deriv Real.smoothTransition ∘ fun s ↦ (s - r₁) / (r₂ - r₁)) s * (r₂ - r₁)⁻¹ :=
    funext (deriv_timeCutoff r₁ r₂)
  rw [hfun]
  have hd_inner : HasDerivAt (fun s : ℝ ↦ (s - r₁) / (r₂ - r₁)) (r₂ - r₁)⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const r₁).div_const (r₂ - r₁)
  have hd_S' : HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) ((t - r₁) / (r₂ - r₁))) ((t - r₁) / (r₂ - r₁)) :=
    (((Real.smoothTransition.contDiff.iterate_deriv 1).of_le (by norm_num)).differentiable
      one_ne_zero _).hasDerivAt
  have hd_prod := (hd_S'.comp t hd_inner).mul_const (r₂ - r₁)⁻¹
  rw [hd_prod.deriv]
  ring

/-- Universal derivative bounds for `timeCutoff`: there exist universal constants
$L_1, L_2 \ge 1$ such that whenever $r_1 < r_2$,
$|\eta'(t)| \le L_1 (r_2 - r_1)^{-1}$, $|\eta''(t)| \le L_2 (r_2 - r_1)^{-2}$,
$|\eta(t) - \eta(s)| \le L_1 (r_2 - r_1)^{-1} |t - s|$, and
$|\eta'(t) - \eta'(s)| \le L_2 (r_2 - r_1)^{-2} |t - s|$ for all $t, s \in \mathbb{R}$. -/
theorem exists_timeCutoff_deriv_bounds :
    ∃ L₁ L₂ : ℝ, 1 ≤ L₁ ∧ 1 ≤ L₂ ∧
      ∀ {r₁ r₂ : ℝ}, r₁ < r₂ →
        (∀ t : ℝ, |deriv (timeCutoff r₁ r₂) t| ≤ L₁ * (r₂ - r₁)⁻¹) ∧
        (∀ t : ℝ, |deriv (deriv (timeCutoff r₁ r₂)) t| ≤ L₂ * (r₂ - r₁)⁻¹ ^ 2) ∧
        (∀ t s : ℝ, |timeCutoff r₁ r₂ t - timeCutoff r₁ r₂ s| ≤
          L₁ * (r₂ - r₁)⁻¹ * |t - s|) ∧
        (∀ t s : ℝ, |deriv (timeCutoff r₁ r₂) t - deriv (timeCutoff r₁ r₂) s| ≤
          L₂ * (r₂ - r₁)⁻¹ ^ 2 * |t - s|) := by
  obtain ⟨B₁, hB₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨B₂, hB₂⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  set L₁ : ℝ := max 1 B₁
  set L₂ : ℝ := max 1 B₂
  refine ⟨L₁, L₂, le_max_left _ _, le_max_left _ _, fun {r₁ r₂} hr ↦ ?_⟩
  have hd_pos : 0 < r₂ - r₁ := sub_pos.mpr hr
  have hd1 : ∀ t : ℝ, |deriv (timeCutoff r₁ r₂) t| ≤ L₁ * (r₂ - r₁)⁻¹ := fun t ↦ by
    rw [deriv_timeCutoff, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
    refine mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr hd_pos).le
    rw [← Real.norm_eq_abs]
    exact (hB₁ _).trans (le_max_right _ _)
  have hd2 : ∀ t : ℝ, |deriv (deriv (timeCutoff r₁ r₂)) t| ≤ L₂ * (r₂ - r₁)⁻¹ ^ 2 := fun t ↦ by
    rw [deriv_deriv_timeCutoff, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hd_pos) 2)]
    refine mul_le_mul_of_nonneg_right ?_ (pow_pos (inv_pos.mpr hd_pos) 2).le
    rw [← Real.norm_eq_abs]
    exact (hB₂ _).trans (le_max_right _ _)
  have hlip1 : ∀ t s : ℝ, |timeCutoff r₁ r₂ t - timeCutoff r₁ r₂ s| ≤
      L₁ * (r₂ - r₁)⁻¹ * |t - s| := fun t s ↦ by
    have hcd0 : ContDiff ℝ 1 (timeCutoff r₁ r₂) := (contDiff_timeCutoff r₁ r₂).of_le (by norm_num)
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := timeCutoff r₁ r₂)
      (C := L₁ * (r₂ - r₁)⁻¹)
      (fun x _ ↦ hcd0.differentiable one_ne_zero x)
      (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hd1 x) (mem_univ s) (mem_univ t)
    simpa only [Real.norm_eq_abs] using hmv
  have hlip2 : ∀ t s : ℝ, |deriv (timeCutoff r₁ r₂) t - deriv (timeCutoff r₁ r₂) s| ≤
      L₂ * (r₂ - r₁)⁻¹ ^ 2 * |t - s| := fun t s ↦ by
    have hcd1 : ContDiff ℝ 1 (deriv (timeCutoff r₁ r₂)) :=
      ((contDiff_timeCutoff r₁ r₂).iterate_deriv 1).of_le (by norm_num)
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := deriv (timeCutoff r₁ r₂))
      (C := L₂ * (r₂ - r₁)⁻¹ ^ 2)
      (fun x _ ↦ hcd1.differentiable one_ne_zero x)
      (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hd2 x) (mem_univ s) (mem_univ t)
    simpa only [Real.norm_eq_abs] using hmv
  exact ⟨hd1, hd2, hlip1, hlip2⟩

/-- Parabolic Hölder norm estimate for multiplication by `timeCutoff r₁ r₂`. -/
theorem parabolicHolderNorm_mul_timeCutoff_le {n : ℕ} {δ T r₁ r₂ L₁ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 0 < T)
    (hL₁ : 1 ≤ L₁)
    (hlip : ∀ t s : ℝ, |timeCutoff r₁ r₂ t - timeCutoff r₁ r₂ s| ≤ L₁ * (r₂ - r₁)⁻¹ * |t - s|)
    (hd : 0 < r₂ - r₁)
    {g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hg : MemParabolicHolder δ Ω T g) :
    MemParabolicHolder δ Ω T (fun p ↦ timeCutoff r₁ r₂ p.time * g p) ∧
      parabolicHolderNorm δ Ω T (fun p ↦ timeCutoff r₁ r₂ p.time * g p) ≤
        (2 + L₁ * max 1 (T ^ (1 - δ / 2)) * (r₂ - r₁)⁻¹) * parabolicHolderNorm δ Ω T g := by
  set η := timeCutoff r₁ r₂
  set d := r₂ - r₁
  set M_g := parabolicHolderNorm δ Ω T g
  have hMg_nn : 0 ≤ M_g := by
    rw [show M_g = parabolicHolderNorm δ Ω T g from rfl, parabolicHolderNorm_apply]
    exact ENNReal.toReal_nonneg
  have hcont_g : ContinuousOn g (closure (parabolicCylinder Ω T)) :=
    (memParabolicHolder_iff.mp hg).2.2.1
  have hcont_prod : ContinuousOn (fun p ↦ η p.time * g p) (closure (parabolicCylinder Ω T)) :=
    ((contDiff_timeCutoff r₁ r₂).continuous.comp continuous_time).continuousOn.mul hcont_g
  have hsup : ∀ p ∈ closure (parabolicCylinder Ω T), |η p.time * g p| ≤ M_g := fun p hp ↦ by
    rw [abs_mul]
    calc |η p.time| * |g p|
        ≤ 1 * M_g := mul_le_mul (abs_timeCutoff_le_one r₁ r₂ p.time)
              (abs_le_parabolicHolderNorm hg hp) (abs_nonneg _) zero_le_one
      _ = M_g := one_mul _
  have hdiff : ∀ p ∈ closure (parabolicCylinder Ω T),
      ∀ q ∈ closure (parabolicCylinder Ω T) \ {p},
        |η p.time * g p - η q.time * g q| ≤
          (1 + L₁ * max 1 (T ^ (1 - δ / 2)) * d⁻¹) * M_g * dist p q ^ δ := by
    intro p hp q hq
    obtain ⟨_, hp_tm⟩ := (mem_closure_parabolicCylinder_iff hT).mp hp
    obtain ⟨_, hq_tm⟩ := (mem_closure_parabolicCylinder_iff hT).mp hq.1
    have htri : η p.time * g p - η q.time * g q =
        η p.time * (g p - g q) + (η p.time - η q.time) * g q := by ring
    have h1 : |η p.time * (g p - g q)| ≤ M_g * dist p q ^ δ := by
      rw [abs_mul]
      calc |η p.time| * |g p - g q|
          ≤ 1 * (M_g * dist p q ^ δ) := mul_le_mul (abs_timeCutoff_le_one r₁ r₂ p.time)
                (abs_sub_le_parabolicHolderNorm hg hp hq.1) (abs_nonneg _) zero_le_one
        _ = M_g * dist p q ^ δ := one_mul _
    have h2 : |(η p.time - η q.time) * g q| ≤
        (L₁ * max 1 (T ^ (1 - δ / 2)) * d⁻¹) * M_g * dist p q ^ δ := by
      have hts_le_T : |p.time - q.time| ≤ T :=
        abs_le.mpr ⟨by linarith [hp_tm.1, hq_tm.2], by linarith [hp_tm.2, hq_tm.1]⟩
      have htm_rpow : |p.time - q.time| ≤ max 1 (T ^ (1 - δ / 2)) * dist p q ^ δ := by
        have ht_sqrt : |p.time - q.time| ^ (1 / 2 : ℝ) ≤ dist p q := by
          rw [← Real.sqrt_eq_rpow]; exact sqrt_abs_time_sub_le_dist p q
        have hts_rpow : |p.time - q.time| ^ (δ / 2) ≤ dist p q ^ δ := by
          rw [show |p.time - q.time| ^ (δ / 2) = (|p.time - q.time| ^ (1 / 2 : ℝ)) ^ δ by
            rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; ring]
          exact Real.rpow_le_rpow (by positivity) ht_sqrt hδ0.le
        rcases eq_or_lt_of_le (abs_nonneg (p.time - q.time)) with h0 | hpos
        · rw [← h0]; exact mul_nonneg (le_max_of_le_left zero_le_one)
            (Real.rpow_nonneg dist_nonneg δ)
        · have hexp : |p.time - q.time| =
              |p.time - q.time| ^ (1 - δ / 2) * |p.time - q.time| ^ (δ / 2) := by
            conv_lhs => rw [← Real.rpow_one |p.time - q.time|]
            rw [← Real.rpow_add hpos, sub_add_cancel]
          have hpow1 : |p.time - q.time| ^ (1 - δ / 2) ≤ max 1 (T ^ (1 - δ / 2)) := by
            rcases le_or_gt |p.time - q.time| 1 with hle1 | hgt1
            · exact (Real.rpow_le_one hpos.le hle1 (by linarith)).trans (le_max_left _ _)
            · exact (Real.rpow_le_rpow hpos.le hts_le_T (by linarith)).trans (le_max_right _ _)
          rw [hexp]
          exact mul_le_mul hpow1 hts_rpow (by positivity) (by positivity)
      rw [abs_mul]
      calc |η p.time - η q.time| * |g q|
          ≤ (L₁ * d⁻¹ * |p.time - q.time|) * M_g := mul_le_mul (hlip p.time q.time)
                (abs_le_parabolicHolderNorm hg hq.1) (abs_nonneg _) (by positivity)
        _ ≤ (L₁ * d⁻¹ * (max 1 (T ^ (1 - δ / 2)) * dist p q ^ δ)) * M_g := by
              have h0 : 0 ≤ L₁ * d⁻¹ := by positivity
              gcongr
        _ = (L₁ * max 1 (T ^ (1 - δ / 2)) * d⁻¹) * M_g * dist p q ^ δ := by ring
    calc |η p.time * g p - η q.time * g q|
        ≤ |η p.time * (g p - g q)| + |(η p.time - η q.time) * g q| := by
          rw [htri]; exact abs_add_le _ _
      _ ≤ M_g * dist p q ^ δ +
            (L₁ * max 1 (T ^ (1 - δ / 2)) * d⁻¹) * M_g * dist p q ^ δ := add_le_add h1 h2
      _ = (1 + L₁ * max 1 (T ^ (1 - δ / 2)) * d⁻¹) * M_g * dist p q ^ δ := by ring
  have hdinv_nn : 0 ≤ d⁻¹ := (inv_pos.mpr hd).le
  have hhenorm : parabolicHolderENorm δ Ω T (fun p ↦ η p.time * g p) ≤
      ENNReal.ofReal ((2 + L₁ * max 1 (T ^ (1 - δ / 2)) * d⁻¹) * M_g) := by
    have hsum : (2 + L₁ * max 1 (T ^ (1 - δ / 2)) * d⁻¹) * M_g =
        M_g + (1 + L₁ * max 1 (T ^ (1 - δ / 2)) * d⁻¹) * M_g := by ring
    rw [hsum, ENNReal.ofReal_add hMg_nn (by positivity)]
    exact parabolicHolderENorm_le_of_bounds hsup hdiff
  refine ⟨memParabolicHolder_iff.mpr ⟨hδ0, hδ1, hcont_prod, hhenorm.trans_lt ENNReal.ofReal_lt_top⟩,
    ?_⟩
  rw [parabolicHolderNorm_apply]
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hhenorm).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Parabolic Hölder norm estimate for `deriv (timeCutoff r₁ r₂) p.time * u p` in terms of the
shifted Hölder norm on $[r_1, T]$ and the global supremum $B_0$ (using $\eta'(s) = 0$ for
$s \le r_1$). -/
theorem parabolicHolderNorm_deriv_timeCutoff_mul_le {n : ℕ} {δ T r₁ r₂ L₁ L₂ B₀ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hr₁_pos : 0 < r₁) (hr : r₁ < r₂) (hr₂_lt : r₂ < T) (hd_le1 : r₂ - r₁ ≤ 1)
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (hd1 : ∀ t : ℝ, |deriv (timeCutoff r₁ r₂) t| ≤ L₁ * (r₂ - r₁)⁻¹)
    (hlip2 : ∀ t s : ℝ, |deriv (timeCutoff r₁ r₂) t - deriv (timeCutoff r₁ r₂) s| ≤
      L₂ * (r₂ - r₁)⁻¹ ^ 2 * |t - s|)
    (hB₀ : 0 ≤ B₀)
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu_cont : ContinuousOn u (closure (parabolicCylinder Ω T)))
    (hu_sup : ∀ p ∈ closure (parabolicCylinder Ω T), |u p| ≤ B₀)
    (hu_sh : MemParabolicHolder δ Ω (T - r₁) (fun p ↦ u (timeShift r₁ p))) :
    let d := r₂ - r₁
    let K₁ := L₁ * max 1 (T ^ (1 - δ / 2))
    let K₂ := L₂ * (T ^ (1 - δ / 2) + 2)
    MemParabolicHolder δ Ω T (fun p ↦ deriv (timeCutoff r₁ r₂) p.time * u p) ∧
      parabolicHolderNorm δ Ω T (fun p ↦ deriv (timeCutoff r₁ r₂) p.time * u p) ≤
        K₁ * d⁻¹ * parabolicHolderNorm δ Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)) +
          (L₁ + K₂) * d⁻¹ ^ 2 * B₀ := by
  intro d K₁ K₂
  have hT : 0 < T := lt_trans hr₁_pos (hr.trans hr₂_lt)
  have hTr₁ : 0 < T - r₁ := sub_pos.mpr (hr.trans hr₂_lt)
  have hd_pos : 0 < d := sub_pos.mpr hr
  have hdinv_ge1 : 1 ≤ d⁻¹ := (one_le_inv₀ hd_pos).mpr hd_le1
  have hdinv_le_sq : d⁻¹ ≤ d⁻¹ ^ 2 := by
    calc d⁻¹ = d⁻¹ * 1 := (mul_one _).symm
      _ ≤ d⁻¹ * d⁻¹ := mul_le_mul_of_nonneg_left hdinv_ge1 (by positivity)
      _ = d⁻¹ ^ 2 := (sq d⁻¹).symm
  set η' := deriv (timeCutoff r₁ r₂)
  set M_sh := parabolicHolderNorm δ Ω (T - r₁) (fun p ↦ u (timeShift r₁ p))
  have hMsh_nn : 0 ≤ M_sh := by
    rw [show M_sh = parabolicHolderNorm δ Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)) from rfl,
      parabolicHolderNorm_apply]
    exact ENNReal.toReal_nonneg
  have hη'_cont : Continuous η' :=
    ((contDiff_timeCutoff r₁ r₂).iterate_deriv 1).continuous
  have hcont_prod : ContinuousOn (fun p ↦ η' p.time * u p) (closure (parabolicCylinder Ω T)) :=
    (hη'_cont.comp continuous_time).continuousOn.mul hu_cont
  have hsup : ∀ p ∈ closure (parabolicCylinder Ω T), |η' p.time * u p| ≤ L₁ * d⁻¹ ^ 2 * B₀ := by
    intro p hp
    rw [abs_mul]
    calc |η' p.time| * |u p|
        ≤ (L₁ * d⁻¹) * B₀ := mul_le_mul (hd1 p.time) (hu_sup p hp) (abs_nonneg _) (by positivity)
      _ = L₁ * d⁻¹ * B₀ := by ring
      _ ≤ L₁ * d⁻¹ ^ 2 * B₀ := by gcongr
  have hsh_mem : ∀ {p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))},
      p ∈ closure (parabolicCylinder Ω T) → r₁ ≤ p.time →
      timeShift (-r₁) p ∈ closure (parabolicCylinder Ω (T - r₁)) := by
    intro p hp hpr₁
    obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hT).mp hp
    rw [mem_closure_parabolicCylinder_iff hTr₁, space_timeShift, time_timeShift]
    exact ⟨hpx, ⟨by linarith [hpt.1, hpr₁], by linarith [hpt.2]⟩⟩
  have htm_rpow' : ∀ {p q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))},
      p.time ∈ Icc (0 : ℝ) T → q.time ∈ Icc (0 : ℝ) T →
      |p.time - q.time| ≤ (T ^ (1 - δ / 2) + 2) * dist p q ^ δ := by
    intro p q hp_tm hq_tm
    have hts_le_T : |p.time - q.time| ≤ T :=
      abs_le.mpr ⟨by linarith [hp_tm.1, hq_tm.2], by linarith [hp_tm.2, hq_tm.1]⟩
    have ht_sqrt : |p.time - q.time| ^ (1 / 2 : ℝ) ≤ dist p q := by
      rw [← Real.sqrt_eq_rpow]; exact sqrt_abs_time_sub_le_dist p q
    have hts_rpow : |p.time - q.time| ^ (δ / 2) ≤ dist p q ^ δ := by
      rw [show |p.time - q.time| ^ (δ / 2) = (|p.time - q.time| ^ (1 / 2 : ℝ)) ^ δ by
        rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; ring]
      exact Real.rpow_le_rpow (by positivity) ht_sqrt hδ0.le
    rcases eq_or_lt_of_le (abs_nonneg (p.time - q.time)) with h0 | hpos
    · rw [← h0]; exact mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg δ)
    · have hexp : |p.time - q.time| =
          |p.time - q.time| ^ (1 - δ / 2) * |p.time - q.time| ^ (δ / 2) := by
        conv_lhs => rw [← Real.rpow_one |p.time - q.time|]
        rw [← Real.rpow_add hpos, sub_add_cancel]
      have hpow1 : |p.time - q.time| ^ (1 - δ / 2) ≤ T ^ (1 - δ / 2) + 2 := by
        rcases le_or_gt |p.time - q.time| 1 with hle1 | hgt1
        · exact (Real.rpow_le_one hpos.le hle1 (by linarith)).trans
            (by linarith [Real.rpow_nonneg hT.le (1 - δ / 2)])
        · exact (Real.rpow_le_rpow hpos.le hts_le_T (by linarith)).trans (by linarith)
      rw [hexp]
      exact mul_le_mul hpow1 hts_rpow (by positivity) (by positivity)
  have hcross_le_r1 : ∀ p ∈ closure (parabolicCylinder Ω T),
      ∀ q ∈ closure (parabolicCylinder Ω T), p.time ≤ r₁ →
      |η' p.time * u p - η' q.time * u q| ≤
        K₂ * d⁻¹ ^ 2 * B₀ * dist p q ^ δ := by
    intro p hp q hq hpr₁
    obtain ⟨_, hp_tm⟩ := (mem_closure_parabolicCylinder_iff hT).mp hp
    obtain ⟨_, hq_tm⟩ := (mem_closure_parabolicCylinder_iff hT).mp hq
    have hp0 : η' p.time = 0 := deriv_timeCutoff_of_le hr hpr₁
    have hr1_zero : η' r₁ = 0 := deriv_timeCutoff_of_le hr le_rfl
    rw [hp0, zero_mul, zero_sub, abs_neg]
    rcases le_or_gt q.time r₁ with hqr₁ | hqr₁
    · have hq0 : η' q.time = 0 := deriv_timeCutoff_of_le hr hqr₁
      rw [hq0, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hB₀) (Real.rpow_nonneg dist_nonneg δ)
    · have hq_sub : |η' q.time| ≤ L₂ * d⁻¹ ^ 2 * |q.time - r₁| := by
        simpa [η', hr1_zero, sub_zero] using hlip2 q.time r₁
      have hqr_le_qp : |q.time - r₁| ≤ |q.time - p.time| := by
        rw [abs_of_pos (sub_pos.mpr hqr₁), abs_of_pos (sub_pos.mpr (lt_of_le_of_lt hpr₁ hqr₁))]
        linarith
      have hrpow_qp : |q.time - p.time| ≤ (T ^ (1 - δ / 2) + 2) * dist p q ^ δ := by
        rw [dist_comm]; exact htm_rpow' hq_tm hp_tm
      rw [abs_mul]
      calc |η' q.time| * |u q|
          ≤ (L₂ * d⁻¹ ^ 2 * |q.time - r₁|) * B₀ :=
              mul_le_mul hq_sub (hu_sup q hq) (abs_nonneg _) (by positivity)
        _ ≤ (L₂ * d⁻¹ ^ 2 * |q.time - p.time|) * B₀ := by
              have h0 : 0 ≤ L₂ * d⁻¹ ^ 2 := by positivity
              gcongr
        _ ≤ (L₂ * d⁻¹ ^ 2 * ((T ^ (1 - δ / 2) + 2) * dist p q ^ δ)) * B₀ := by
              have h0 : 0 ≤ L₂ * d⁻¹ ^ 2 := by positivity
              gcongr
        _ = K₂ * d⁻¹ ^ 2 * B₀ * dist p q ^ δ := by dsimp [K₂]; ring
  have hdiff : ∀ p ∈ closure (parabolicCylinder Ω T),
      ∀ q ∈ closure (parabolicCylinder Ω T) \ {p},
        |η' p.time * u p - η' q.time * u q| ≤
          (K₁ * d⁻¹ * M_sh + K₂ * d⁻¹ ^ 2 * B₀) * dist p q ^ δ := by
    intro p hp q hq
    obtain ⟨_, hp_tm⟩ := (mem_closure_parabolicCylinder_iff hT).mp hp
    obtain ⟨_, hq_tm⟩ := (mem_closure_parabolicCylinder_iff hT).mp hq.1
    rcases le_or_gt p.time r₁ with hpr₁ | hpr₁
    · exact (hcross_le_r1 p hp q hq.1 hpr₁).trans (by
        have h0 : 0 ≤ K₁ * d⁻¹ * M_sh := by positivity
        have h1 : 0 ≤ dist p q ^ δ := Real.rpow_nonneg dist_nonneg δ
        nlinarith)
    · rcases le_or_gt q.time r₁ with hqr₁ | hqr₁
      · rw [abs_sub_comm, dist_comm]
        exact (hcross_le_r1 q hq.1 p hp hqr₁).trans (by
          have h0 : 0 ≤ K₁ * d⁻¹ * M_sh := by positivity
          have h1 : 0 ≤ dist q p ^ δ := Real.rpow_nonneg dist_nonneg δ
          nlinarith)
      · have hp_sh : timeShift (-r₁) p ∈ closure (parabolicCylinder Ω (T - r₁)) :=
          hsh_mem hp hpr₁.le
        have hq_sh : timeShift (-r₁) q ∈ closure (parabolicCylinder Ω (T - r₁)) :=
          hsh_mem hq.1 hqr₁.le
        have hu_pq : |u p - u q| ≤ M_sh * dist p q ^ δ := by
          have hp_eq : timeShift r₁ (timeShift (-r₁) p) = p := by
            rw [timeShift_timeShift, add_neg_cancel, timeShift_zero]; rfl
          have hq_eq : timeShift r₁ (timeShift (-r₁) q) = q := by
            rw [timeShift_timeShift, add_neg_cancel, timeShift_zero]; rfl
          have h1 := abs_sub_le_parabolicHolderNorm hu_sh hp_sh hq_sh
          rw [hp_eq, hq_eq, (timeShift (-r₁)).dist_eq p q] at h1
          exact h1
        have htri : η' p.time * u p - η' q.time * u q =
            η' p.time * (u p - u q) + (η' p.time - η' q.time) * u q := by ring
        have h1 : |η' p.time * (u p - u q)| ≤ K₁ * d⁻¹ * M_sh * dist p q ^ δ := by
          rw [abs_mul]
          have hK1_ge : 1 ≤ max 1 (T ^ (1 - δ / 2)) := le_max_left _ _
          have hL1_le_K1 : L₁ ≤ K₁ := le_mul_of_one_le_right (by linarith) hK1_ge
          calc |η' p.time| * |u p - u q|
              ≤ (L₁ * d⁻¹) * (M_sh * dist p q ^ δ) :=
                  mul_le_mul (hd1 p.time) hu_pq (abs_nonneg _) (by positivity)
            _ ≤ (K₁ * d⁻¹) * (M_sh * dist p q ^ δ) := by gcongr
            _ = K₁ * d⁻¹ * M_sh * dist p q ^ δ := by ring
        have h2 : |(η' p.time - η' q.time) * u q| ≤ K₂ * d⁻¹ ^ 2 * B₀ * dist p q ^ δ := by
          have hrpow_pq : |p.time - q.time| ≤ (T ^ (1 - δ / 2) + 2) * dist p q ^ δ :=
            htm_rpow' hp_tm hq_tm
          rw [abs_mul]
          calc |η' p.time - η' q.time| * |u q|
              ≤ (L₂ * d⁻¹ ^ 2 * |p.time - q.time|) * B₀ :=
                  mul_le_mul (hlip2 p.time q.time) (hu_sup q hq.1) (abs_nonneg _) (by positivity)
            _ ≤ (L₂ * d⁻¹ ^ 2 * ((T ^ (1 - δ / 2) + 2) * dist p q ^ δ)) * B₀ := by
                  have h0 : 0 ≤ L₂ * d⁻¹ ^ 2 := by positivity
                  gcongr
            _ = K₂ * d⁻¹ ^ 2 * B₀ * dist p q ^ δ := by dsimp [K₂]; ring
        rw [htri]
        calc |η' p.time * (u p - u q) + (η' p.time - η' q.time) * u q|
            ≤ |η' p.time * (u p - u q)| + |(η' p.time - η' q.time) * u q| := abs_add_le _ _
          _ ≤ K₁ * d⁻¹ * M_sh * dist p q ^ δ + K₂ * d⁻¹ ^ 2 * B₀ * dist p q ^ δ :=
              add_le_add h1 h2
          _ = (K₁ * d⁻¹ * M_sh + K₂ * d⁻¹ ^ 2 * B₀) * dist p q ^ δ := by ring
  have hhenorm : parabolicHolderENorm δ Ω T (fun p ↦ η' p.time * u p) ≤
      ENNReal.ofReal (K₁ * d⁻¹ * M_sh + (L₁ + K₂) * d⁻¹ ^ 2 * B₀) := by
    have hsum : K₁ * d⁻¹ * M_sh + (L₁ + K₂) * d⁻¹ ^ 2 * B₀ =
        L₁ * d⁻¹ ^ 2 * B₀ + (K₁ * d⁻¹ * M_sh + K₂ * d⁻¹ ^ 2 * B₀) := by ring
    rw [hsum, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact parabolicHolderENorm_le_of_bounds hsup hdiff
  refine ⟨memParabolicHolder_iff.mpr ⟨hδ0, hδ1, hcont_prod, hhenorm.trans_lt ENNReal.ofReal_lt_top⟩,
    ?_⟩
  rw [parabolicHolderNorm_apply]
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hhenorm).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Subadditivity of `MemParabolicHolder` and `parabolicHolderNorm` under pointwise addition. -/
theorem memParabolicHolder_add {n : ℕ} {δ T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g₁ g₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hg₁ : MemParabolicHolder δ Ω T g₁) (hg₂ : MemParabolicHolder δ Ω T g₂) :
    MemParabolicHolder δ Ω T (fun p ↦ g₁ p + g₂ p) ∧
      parabolicHolderNorm δ Ω T (fun p ↦ g₁ p + g₂ p) ≤
        parabolicHolderNorm δ Ω T g₁ + parabolicHolderNorm δ Ω T g₂ := by
  obtain ⟨hδ0, hδ1, hcont₁, hlt₁⟩ := memParabolicHolder_iff.mp hg₁
  obtain ⟨_, _, hcont₂, hlt₂⟩ := memParabolicHolder_iff.mp hg₂
  have hsubadd : parabolicHolderENorm δ Ω T (fun p ↦ g₁ p + g₂ p) ≤
      parabolicHolderENorm δ Ω T g₁ + parabolicHolderENorm δ Ω T g₂ := by
    rw [parabolicHolderENorm_apply, parabolicHolderENorm_apply, parabolicHolderENorm_apply]
    have hA : (⨆ p ∈ closure (parabolicCylinder Ω T), ENNReal.ofReal |g₁ p + g₂ p|) ≤
        (⨆ p ∈ closure (parabolicCylinder Ω T), ENNReal.ofReal |g₁ p|) +
          (⨆ p ∈ closure (parabolicCylinder Ω T), ENNReal.ofReal |g₂ p|) := by
      refine iSup₂_le fun p hp ↦ ?_
      refine (ENNReal.ofReal_le_ofReal (abs_add_le (g₁ p) (g₂ p))).trans ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact add_le_add
        (le_biSup (fun q ↦ ENNReal.ofReal |g₁ q|) hp)
        (le_biSup (fun q ↦ ENNReal.ofReal |g₂ q|) hp)
    have hB : (⨆ p ∈ closure (parabolicCylinder Ω T),
          ⨆ q ∈ closure (parabolicCylinder Ω T) \ {p},
            ENNReal.ofReal (|(g₁ p + g₂ p) - (g₁ q + g₂ q)| / dist p q ^ δ)) ≤
        (⨆ p ∈ closure (parabolicCylinder Ω T),
          ⨆ q ∈ closure (parabolicCylinder Ω T) \ {p},
            ENNReal.ofReal (|g₁ p - g₁ q| / dist p q ^ δ)) +
        (⨆ p ∈ closure (parabolicCylinder Ω T),
          ⨆ q ∈ closure (parabolicCylinder Ω T) \ {p},
            ENNReal.ofReal (|g₂ p - g₂ q| / dist p q ^ δ)) := by
      refine iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_
      have hdiv : |(g₁ p + g₂ p) - (g₁ q + g₂ q)| / dist p q ^ δ ≤
          |g₁ p - g₁ q| / dist p q ^ δ + |g₂ p - g₂ q| / dist p q ^ δ := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg δ)
        rw [show (g₁ p + g₂ p) - (g₁ q + g₂ q) = (g₁ p - g₁ q) + (g₂ p - g₂ q) by ring]
        exact abs_add_le _ _
      refine (ENNReal.ofReal_le_ofReal hdiv).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add
        ((le_biSup (fun q' ↦ ENNReal.ofReal (|g₁ p - g₁ q'| / dist p q' ^ δ)) hq).trans
          (le_biSup (fun p' ↦ ⨆ q' ∈ closure (parabolicCylinder Ω T) \ {p'},
            ENNReal.ofReal (|g₁ p' - g₁ q'| / dist p' q' ^ δ)) hp))
        ((le_biSup (fun q' ↦ ENNReal.ofReal (|g₂ p - g₂ q'| / dist p q' ^ δ)) hq).trans
          (le_biSup (fun p' ↦ ⨆ q' ∈ closure (parabolicCylinder Ω T) \ {p'},
            ENNReal.ofReal (|g₂ p' - g₂ q'| / dist p' q' ^ δ)) hp))
    calc _ ≤ ((⨆ p ∈ closure (parabolicCylinder Ω T), ENNReal.ofReal |g₁ p|) +
              (⨆ p ∈ closure (parabolicCylinder Ω T), ENNReal.ofReal |g₂ p|)) +
            ((⨆ p ∈ closure (parabolicCylinder Ω T),
              ⨆ q ∈ closure (parabolicCylinder Ω T) \ {p},
                ENNReal.ofReal (|g₁ p - g₁ q| / dist p q ^ δ)) +
             (⨆ p ∈ closure (parabolicCylinder Ω T),
              ⨆ q ∈ closure (parabolicCylinder Ω T) \ {p},
                ENNReal.ofReal (|g₂ p - g₂ q| / dist p q ^ δ))) := add_le_add hA hB
      _ = _ := add_add_add_comm _ _ _ _
  refine ⟨memParabolicHolder_iff.mpr ⟨hδ0, hδ1, hcont₁.add hcont₂,
    hsubadd.trans_lt (ENNReal.add_lt_top.mpr ⟨hlt₁, hlt₂⟩)⟩, ?_⟩
  rw [parabolicHolderNorm_apply, parabolicHolderNorm_apply, parabolicHolderNorm_apply,
    ← ENNReal.toReal_add hlt₁.ne hlt₂.ne]
  exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hlt₁, hlt₂⟩).ne hsubadd

end TimeCutoff

/-! ### Section 2: Parabolic Cylinder Norm Congruence and Time-Shift Monotonicity -/

section CylinderCongruence

private lemma parabolicHolderENorm_congr_of_eqOn {n : ℕ} {α S : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f₁ f₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (heq : EqOn f₁ f₂ (closure (parabolicCylinder Ω S))) :
    parabolicHolderENorm α Ω S f₁ = parabolicHolderENorm α Ω S f₂ := by
  rw [parabolicHolderENorm_apply, parabolicHolderENorm_apply]
  congr 1
  · exact iSup_congr fun p ↦ iSup_congr fun hp ↦ by rw [heq hp]
  · exact iSup_congr fun p ↦ iSup_congr fun hp ↦
      iSup_congr fun q ↦ iSup_congr fun hq ↦ by rw [heq hp, heq hq.1]

/-- If `w₁, w₂` both belong to `MemParabolicC21Holder α Ω S` on an open domain `Ω` (`S > 0`) and
agree on `closure (parabolicCylinder Ω S)`, then their spatial and temporal derivatives agree on
`closure (parabolicCylinder Ω S)` and `parabolicC21HolderNorm α Ω S w₁ =
parabolicC21HolderNorm α Ω S w₂`. -/
theorem parabolicC21HolderNorm_congr_of_eqOn {n : ℕ} {α S : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {w₁ w₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hw₁ : MemParabolicC21Holder α Ω S w₁) (hw₂ : MemParabolicC21Holder α Ω S w₂)
    (heq : EqOn w₁ w₂ (closure (parabolicCylinder Ω S))) :
    parabolicC21HolderNorm α Ω S w₁ = parabolicC21HolderNorm α Ω S w₂ := by
  obtain ⟨_, _, hS, _, _, _, hcg₁, hcs₁, hct₁, _⟩ := memParabolicC21Holder_iff.mp hw₁
  obtain ⟨_, _, _, _, _, _, hcg₂, hcs₂, hct₂, _⟩ := memParabolicC21Holder_iff.mp hw₂
  have hslice_ev : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) S,
      (fun y ↦ w₁ (ofCoords y t)) =ᶠ[𝓝 x] (fun y ↦ w₂ (ofCoords y t)) := by
    intro x hx t ht
    filter_upwards [hΩ_open.mem_nhds hx] with y hy
    refine heq ?_
    rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
    exact ⟨subset_closure hy, ht⟩
  have hgrad_open : ∀ i : Fin n, EqOn (fun p ↦ parabolicSpatialGrad w₁ p i)
      (fun p ↦ parabolicSpatialGrad w₂ p i) (parabolicCylinder Ω S) := by
    intro i p hp
    obtain ⟨hpx, hpt⟩ := mem_parabolicCylinder_iff.mp hp
    have ht_icc : p.time ∈ Icc (0 : ℝ) S := ⟨hpt.1.le, hpt.2.le⟩
    dsimp only
    rw [parabolicSpatialGrad_apply, parabolicSpatialGrad_apply,
      gradient_apply_eq_fderiv, gradient_apply_eq_fderiv,
      (hslice_ev p.space hpx p.time ht_icc).fderiv_eq]
  have hgrad_cl : ∀ i : Fin n, EqOn (fun p ↦ parabolicSpatialGrad w₁ p i)
      (fun p ↦ parabolicSpatialGrad w₂ p i) (closure (parabolicCylinder Ω S)) :=
    fun i ↦ (hgrad_open i).of_subset_closure (hcg₁ i) (hcg₂ i) subset_closure subset_rfl
  have hsec_open : ∀ i j : Fin n, EqOn (parabolicSpatialSecondPartial i j w₁)
      (parabolicSpatialSecondPartial i j w₂) (parabolicCylinder Ω S) := by
    intro i j p hp
    obtain ⟨hpx, hpt⟩ := mem_parabolicCylinder_iff.mp hp
    have ht_icc : p.time ∈ Icc (0 : ℝ) S := ⟨hpt.1.le, hpt.2.le⟩
    have hgj_ev : (fun y ↦ gradient (fun z ↦ w₁ (ofCoords z p.time)) y j) =ᶠ[𝓝 p.space]
        (fun y ↦ gradient (fun z ↦ w₂ (ofCoords z p.time)) y j) := by
      filter_upwards [hΩ_open.mem_nhds hpx] with y hy
      rw [gradient_apply_eq_fderiv, gradient_apply_eq_fderiv,
        (hslice_ev y hy p.time ht_icc).fderiv_eq]
    rw [parabolicSpatialSecondPartial_apply, parabolicSpatialSecondPartial_apply,
      spatialSecondPartial_apply, spatialSecondPartial_apply, hgj_ev.fderiv_eq]
  have hsec_cl : ∀ i j : Fin n, EqOn (parabolicSpatialSecondPartial i j w₁)
      (parabolicSpatialSecondPartial i j w₂) (closure (parabolicCylinder Ω S)) :=
    fun i j ↦ (hsec_open i j).of_subset_closure (hcs₁ i j) (hcs₂ i j) subset_closure subset_rfl
  have hdt_open : EqOn (parabolicTimeDeriv w₁) (parabolicTimeDeriv w₂)
      (parabolicCylinder Ω S) := by
    intro p hp
    obtain ⟨hpx, hpt⟩ := mem_parabolicCylinder_iff.mp hp
    have htm_ev : (fun s ↦ w₁ (ofCoords p.space s)) =ᶠ[𝓝 p.time]
        (fun s ↦ w₂ (ofCoords p.space s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hpt] with s hs
      refine heq ?_
      rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
      exact ⟨subset_closure hpx, ⟨hs.1.le, hs.2.le⟩⟩
    rw [parabolicTimeDeriv_apply, parabolicTimeDeriv_apply, htm_ev.deriv_eq]
  have hdt_cl : EqOn (parabolicTimeDeriv w₁) (parabolicTimeDeriv w₂)
      (closure (parabolicCylinder Ω S)) :=
    hdt_open.of_subset_closure hct₁ hct₂ subset_closure subset_rfl
  have hgt_eq : ∀ i : Fin n,
      parabolicGradTimeENorm α Ω S i w₁ = parabolicGradTimeENorm α Ω S i w₂ := fun i ↦ by
    rw [parabolicGradTimeENorm_apply, parabolicGradTimeENorm_apply]
    refine iSup_congr fun x ↦ iSup_congr fun hx ↦ iSup_congr fun t ↦ iSup_congr fun ht ↦
      iSup_congr fun s ↦ iSup_congr fun hs ↦ ?_
    have hpt1 : ofCoords x t ∈ closure (parabolicCylinder Ω S) := by
      rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]; exact ⟨hx, ht⟩
    have hpt2 : ofCoords x s ∈ closure (parabolicCylinder Ω S) := by
      rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]; exact ⟨hx, hs.1⟩
    have h1 : parabolicSpatialGrad w₁ (ofCoords x t) i =
        parabolicSpatialGrad w₂ (ofCoords x t) i := hgrad_cl i hpt1
    have h2 : parabolicSpatialGrad w₁ (ofCoords x s) i =
        parabolicSpatialGrad w₂ (ofCoords x s) i := hgrad_cl i hpt2
    rw [h1, h2]
  have henorm_eq : parabolicC21HolderENorm α Ω S w₁ = parabolicC21HolderENorm α Ω S w₂ := by
    rw [parabolicC21HolderENorm_apply, parabolicC21HolderENorm_apply,
      parabolicHolderENorm_congr_of_eqOn heq,
      parabolicHolderENorm_congr_of_eqOn hdt_cl]
    congr 2
    · congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [parabolicHolderENorm_congr_of_eqOn (hgrad_cl i), hgt_eq i]
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        parabolicHolderENorm_congr_of_eqOn (hsec_cl i j)
  rw [parabolicC21HolderNorm_apply, parabolicC21HolderNorm_apply, henorm_eq]

/-- Time-shift monotonicity of `parabolicC21HolderNorm`: for
$w \in C^{2+\alpha, 1+\alpha/2}(\overline{Q_T})$ and $\tau \in (0, T)$,
$\|w \circ \mathrm{timeShift}\,\tau\|_{C^{2+\alpha, 1+\alpha/2}(\overline{Q_{T - \tau}})} \le
\|w\|_{C^{2+\alpha, 1+\alpha/2}(\overline{Q_T})}$. -/
theorem parabolicC21HolderNorm_timeShift_le {n : ℕ} {α T τ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hw : MemParabolicC21Holder α Ω T w) (hτ : τ ∈ Ioo (0 : ℝ) T) :
    parabolicC21HolderNorm α Ω (T - τ) (fun p ↦ w (timeShift τ p)) ≤
      parabolicC21HolderNorm α Ω T w := by
  obtain ⟨_, _, hT, _, _, _, _, _, _, hlt⟩ := memParabolicC21Holder_iff.mp hw
  have hTτ : 0 < T - τ := sub_pos.mpr hτ.2
  let shift : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) ≃ᵢ
      ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) := timeShift τ
  have hshift_maps :
      MapsTo shift (closure (parabolicCylinder Ω (T - τ))) (closure (parabolicCylinder Ω T)) := by
    intro p hp
    rw [mem_closure_parabolicCylinder_iff hTτ] at hp
    rw [mem_closure_parabolicCylinder_iff hT]
    exact ⟨by simpa [shift] using hp.1,
      by simp only [shift, time_timeShift, mem_Icc]; exact ⟨by linarith [hp.2.1, hτ.1],
        by linarith [hp.2.2]⟩⟩
  have hholder_shift : ∀ F : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
      parabolicHolderENorm α Ω (T - τ) (fun p ↦ F (shift p)) ≤
        parabolicHolderENorm α Ω T F := fun F ↦ by
    rw [parabolicHolderENorm_apply, parabolicHolderENorm_apply]
    refine add_le_add
      (iSup₂_le fun p hp ↦ le_biSup (fun p' ↦ ENNReal.ofReal |F p'|) (hshift_maps hp))
      (iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_)
    have hq_mem : shift q ∈ closure (parabolicCylinder Ω T) \ {shift p} :=
      ⟨hshift_maps hq.1, fun heq ↦ hq.2 (shift.injective heq)⟩
    rw [← shift.dist_eq p q]
    exact (le_biSup (fun q' ↦ ENNReal.ofReal
      (|F (shift p) - F q'| / dist (shift p) q' ^ α)) hq_mem).trans
      (le_biSup (fun p' ↦ ⨆ q' ∈ closure (parabolicCylinder Ω T) \ {p'},
        ENNReal.ofReal (|F p' - F q'| / dist p' q' ^ α)) (hshift_maps hp))
  have hg_time : ∀ i : Fin n,
      parabolicGradTimeENorm α Ω (T - τ) i (fun p ↦ w (shift p)) ≤
        parabolicGradTimeENorm α Ω T i w := fun i ↦ by
    rw [parabolicGradTimeENorm_apply, parabolicGradTimeENorm_apply]
    refine iSup₂_le fun x hx ↦ iSup₂_le fun t ht ↦ iSup₂_le fun s hs ↦ ?_
    have ht' : t + τ ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.1, hτ.1], by linarith [ht.2]⟩
    have hs' : s + τ ∈ Icc (0 : ℝ) T \ {t + τ} :=
      ⟨⟨by linarith [hs.1.1, hτ.1], by linarith [hs.1.2]⟩,
        fun heq ↦ hs.2 (by rw [mem_singleton_iff] at heq ⊢; linarith)⟩
    have hsub : |(t + τ) - (s + τ)| = |t - s| := congrArg abs (by ring)
    simp only [shift, parabolicSpatialGrad_apply, timeShift_ofCoords, space_ofCoords,
      time_ofCoords]
    rw [← hsub]
    exact ((le_biSup (fun s' ↦ ENNReal.ofReal
      (|gradient (fun y ↦ w (ofCoords y (t + τ))) x i -
        gradient (fun y ↦ w (ofCoords y s')) x i| / |(t + τ) - s'| ^ ((1 + α) / 2))) hs').trans
      (le_biSup (fun t' ↦ ⨆ s' ∈ Icc (0 : ℝ) T \ {t'}, ENNReal.ofReal
        (|gradient (fun y ↦ w (ofCoords y t')) x i -
          gradient (fun y ↦ w (ofCoords y s')) x i| / |t' - s'| ^ ((1 + α) / 2))) ht')).trans
      (le_biSup (fun x' ↦ ⨆ t' ∈ Icc (0 : ℝ) T, ⨆ s' ∈ Icc (0 : ℝ) T \ {t'},
        ENNReal.ofReal
          (|gradient (fun y ↦ w (ofCoords y t')) x' i -
            gradient (fun y ↦ w (ofCoords y s')) x' i| / |t' - s'| ^ ((1 + α) / 2))) hx)
  have hgrad_eq : ∀ i : Fin n,
      (fun p ↦ parabolicSpatialGrad (fun q ↦ w (shift q)) p i) =
        fun p ↦ parabolicSpatialGrad w (shift p) i :=
    fun i ↦ funext fun p ↦ by
      simp [shift, parabolicSpatialGrad_apply, timeShift_ofCoords]
  have hsec_eq : ∀ i j : Fin n,
      parabolicSpatialSecondPartial i j (fun q ↦ w (shift q)) =
        fun p ↦ parabolicSpatialSecondPartial i j w (shift p) :=
    fun i j ↦ funext fun p ↦ by
      simp [shift, parabolicSpatialSecondPartial_apply, timeShift_ofCoords]
  have hdt_eq : parabolicTimeDeriv (fun q ↦ w (shift q)) =
      fun p ↦ parabolicTimeDeriv w (shift p) :=
    funext fun p ↦ by
      simp only [shift, parabolicTimeDeriv_apply, timeShift_ofCoords, space_timeShift,
        time_timeShift]
      exact deriv_comp_add_const (fun s ↦ w (ofCoords p.space s)) τ p.time
  have hle_c21 : parabolicC21HolderENorm α Ω (T - τ) (fun p ↦ w (shift p)) ≤
      parabolicC21HolderENorm α Ω T w := by
    rw [parabolicC21HolderENorm_apply, parabolicC21HolderENorm_apply]
    simp_rw [hgrad_eq, hsec_eq, hdt_eq]
    exact add_le_add (add_le_add (add_le_add (hholder_shift w)
      (Finset.sum_le_sum fun i _ ↦
        add_le_add (hholder_shift (fun p ↦ parabolicSpatialGrad w p i)) (hg_time i)))
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        hholder_shift (parabolicSpatialSecondPartial i j w)))
      (hholder_shift (parabolicTimeDeriv w))
  rw [parabolicC21HolderNorm_apply, parabolicC21HolderNorm_apply]
  exact ENNReal.toReal_mono hlt.ne hle_c21

end CylinderCongruence

/-! ### Section 3: Uniform $C^1$-to-Lipschitz and Parabolic $C^{\delta',\delta'/2}$ Interpolation -/

section ParabolicInterpolation

private def splitJoinCLM' (n : ℕ) :
    EuclideanSpace ℝ (Fin (n - 1)) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun pq ↦ @euclideanSplitJoin n pq.1 pq.2
      map_add' := fun a b ↦ by
        ext i; simp only [euclideanSplitJoin_apply, PiLp.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> rfl
      map_smul' := fun c a ↦ by
        ext i; simp only [euclideanSplitJoin_apply, PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
    2 fun pq ↦ by
      change ‖@euclideanSplitJoin n pq.1 pq.2‖ ≤ 2 * ‖pq‖
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [Subsingleton.elim (@euclideanSplitJoin 0 pq.1 pq.2) 0]
      · have hsq := norm_sq_euclideanSplitJoin hn pq.1 pq.2
        have h1 : ‖pq.1‖ ≤ ‖pq‖ := le_max_left _ _; have h2 : |pq.2| ≤ ‖pq‖ := le_max_right _ _
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        have : ‖pq.1‖ ^ 2 ≤ ‖pq‖ ^ 2 := by nlinarith [norm_nonneg pq.1]
        have : pq.2 ^ 2 ≤ ‖pq‖ ^ 2 := by rw [← sq_abs pq.2]; nlinarith [abs_nonneg pq.2]
        nlinarith [sq_nonneg ‖pq‖]

private lemma norm_splitJoinCLM'_le {n : ℕ} (hn : 0 < n) (p : EuclideanSpace ℝ (Fin (n - 1)))
    (q : ℝ) : ‖splitJoinCLM' n (p, q)‖ ≤ ‖p‖ + |q| :=
  (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
    rw [show ‖splitJoinCLM' n (p, q)‖ ^ 2 = ‖p‖ ^ 2 + q ^ 2 from
      norm_sq_euclideanSplitJoin hn p q, ← sq_abs q]
    nlinarith [norm_nonneg p, abs_nonneg q])

private lemma fromCoord_mem_closure_iff' {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {r₀ M : ℝ}
    (hΩ_open : IsOpen Ω) {C : BoundaryGraphChart n} (hmatch : C.MatchesCylinder r₀ M Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ boundaryCylinder n r₀ M) :
    C.fromCoord y ∈ closure Ω ↔ C.profile (tangentialCoord y) ≤ verticalCoord y := by
  obtain ⟨hΩm, hfrm⟩ := BoundaryGraphChart.matchesCylinder_iff.mp hmatch
  have hslice : ∀ {S : Set _} {P : EuclideanSpace ℝ (Fin n) → Prop},
      C.toCoord '' S ∩ boundaryCylinder n r₀ M = {w | w ∈ boundaryCylinder n r₀ M ∧ P w} →
      (C.fromCoord y ∈ S ↔ P y) := fun hEq ↦ by
    have hm := congrArg (y ∈ ·) hEq
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, eq_iff_iff] at hm
    exact ⟨fun h ↦ (hm.mp ⟨h, hy⟩).2, fun h ↦ (hm.mpr ⟨hy, h⟩).1⟩
  rw [closure_eq_interior_union_frontier, hΩ_open.interior_eq, mem_union, hslice hΩm, hslice hfrm,
    le_iff_lt_or_eq, eq_comm]

private lemma chartCurve_mem_closure' {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {r₀ M : ℝ}
    (hn : 0 < n) (hr₀ : 0 < r₀) (hM : 0 < M) (hΩ_open : IsOpen Ω) {C : BoundaryGraphChart n}
    (h0 : C.profile 0 = 0) (hprof_lip : ∀ x y, |C.profile x - C.profile y| ≤ M * ‖x - y‖)
    (hmatch : C.MatchesCylinder r₀ M Ω) {a b : EuclideanSpace ℝ (Fin n)}
    (ha_ball : a ∈ ball C.center r₀) (hb_ball : b ∈ ball C.center r₀)
    (ha_cl : a ∈ closure Ω) (hb_cl : b ∈ closure Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let ya := C.toCoord a; let yb := C.toCoord b
    let p := (1 - t) • tangentialCoord ya + t • tangentialCoord yb
    let q := C.profile p + (1 - t) * (verticalCoord ya - C.profile (tangentialCoord ya)) +
      t * (verticalCoord yb - C.profile (tangentialCoord yb))
    C.fromCoord (splitJoinCLM' n (p, q)) ∈ closure Ω := by
  intro ya yb p q
  set ga := verticalCoord ya - C.profile (tangentialCoord ya)
  set gb := verticalCoord yb - C.profile (tangentialCoord yb)
  have hnorm_of : ∀ x ∈ ball C.center r₀, ‖C.toCoord x‖ < r₀ := fun x hx ↦ by
    rw [BoundaryGraphChart.toCoord_apply, C.rotation.norm_map]; simpa [mem_ball, dist_eq_norm]
  have hgap : ∀ x ∈ ball C.center r₀, x ∈ closure Ω →
      0 ≤ verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)) ∧
      verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x)) < (M + 1) * r₀ := by
    intro x hxb hxcl; have hxn := hnorm_of x hxb
    have hnn := sub_nonneg.mpr ((fromCoord_mem_closure_iff' hΩ_open hmatch
      (C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hxb)).mp (by rwa [C.fromCoord_toCoord]))
    have hv_le : |verticalCoord (C.toCoord x)| ≤ ‖C.toCoord x‖ := by
      simpa [verticalCoord_apply_of_pos hn] using
        PiLp.norm_apply_le (C.toCoord x) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    have hp_le : |C.profile (tangentialCoord (C.toCoord x))| ≤
        M * ‖tangentialCoord (C.toCoord x)‖ := by
      simpa [h0] using hprof_lip (tangentialCoord (C.toCoord x)) 0
    have hv_lt := hv_le.trans_lt hxn
    have hp_lt :=
      hp_le.trans_lt (mul_lt_mul_of_pos_left ((norm_tangentialCoord_le _).trans_lt hxn) hM)
    have h1 := le_abs_self (verticalCoord (C.toCoord x))
    have h2 := neg_le_abs (C.profile (tangentialCoord (C.toCoord x)))
    exact ⟨hnn, by linarith⟩
  obtain ⟨hha_nn, hha_lt⟩ := hgap a ha_ball ha_cl; obtain ⟨hhb_nn, hhb_lt⟩ := hgap b hb_ball hb_cl
  have hconv : ∀ {u₁ u₂ c : ℝ}, u₁ < c → u₂ < c → (1 - t) * u₁ + t * u₂ < c :=
    fun {u₁ u₂ c} h₁ h₂ ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [h₁]
      · linarith [add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr ht.2))
          (mul_lt_mul_of_pos_left h₂ ht0)]
  have hp_norm : ‖p‖ < r₀ := ((norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      Real.norm_of_nonneg ht.1])).trans_lt
    (hconv ((norm_tangentialCoord_le _).trans_lt (hnorm_of a ha_ball))
      ((norm_tangentialCoord_le _).trans_lt (hnorm_of b hb_ball)))
  have hgap_nn : 0 ≤ (1 - t) * ga + t * gb :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hha_nn) (mul_nonneg ht.1 hhb_nn)
  have hcyl : splitJoinCLM' n (p, q) ∈ boundaryCylinder n r₀ M := by
    change @euclideanSplitJoin n p q ∈ boundaryCylinder n r₀ M
    rw [mem_boundaryCylinder, tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin hn]; refine ⟨hp_norm, ?_⟩
    have hp_le : |C.profile p| ≤ M * ‖p‖ := by simpa [h0] using hprof_lip p 0
    have hq_abs : |q| ≤ |C.profile p| + ((1 - t) * ga + t * gb) := by
      rw [show q = C.profile p + ((1 - t) * ga + t * gb) by dsimp [q, ga, gb]; ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hgap_nn])
    linarith [hp_le.trans_lt (mul_lt_mul_of_pos_left hp_norm hM), hconv hha_lt hhb_lt]
  refine (fromCoord_mem_closure_iff' hΩ_open hmatch hcyl).mpr ?_
  change C.profile (tangentialCoord (@euclideanSplitJoin n p q)) ≤
    verticalCoord (@euclideanSplitJoin n p q)
  rw [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hn]
  dsimp only [q]; linarith

private lemma abs_sub_le_in_boundaryChart' {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {r₀ M : ℝ}
    (hn : 0 < n) (hr₀ : 0 < r₀) (hM : 0 < M) (hΩ_open : IsOpen Ω) (C : BoundaryGraphChart n)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 1 C.profile)
    (hfd_le : ∀ x, ‖fderiv ℝ C.profile x‖ ≤ M) (hmatch : C.MatchesCylinder r₀ M Ω)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v) {B : ℝ} (hB : 0 ≤ B)
    (hgrad : ∀ x ∈ closure Ω, ‖fderiv ℝ v x‖ ≤ B) {a b : EuclideanSpace ℝ (Fin n)}
    (ha_ball : a ∈ ball C.center r₀) (hb_ball : b ∈ ball C.center r₀)
    (ha_cl : a ∈ closure Ω) (hb_cl : b ∈ closure Ω) :
    |v a - v b| ≤ (2 + 2 * M) * B * ‖a - b‖ := by
  have hprof_lip : ∀ x y, |C.profile x - C.profile y| ≤ M * ‖x - y‖ := fun x y ↦ by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hcd.differentiable one_ne_zero w) (fun w _ ↦ hfd_le w) (mem_univ y) (mem_univ x)
  set ya := C.toCoord a; set yb := C.toCoord b
  set ga := verticalCoord ya - C.profile (tangentialCoord ya)
  set gb := verticalCoord yb - C.profile (tangentialCoord yb)
  set dp := tangentialCoord yb - tangentialCoord ya; set dg := gb - ga
  let p := fun t : ℝ ↦ (1 - t) • tangentialCoord ya + t • tangentialCoord yb
  let q := fun t : ℝ ↦ C.profile (p t) + (1 - t) * ga + t * gb
  let γ := fun t : ℝ ↦ C.fromCoord (splitJoinCLM' n (p t, q t))
  let dq := fun t : ℝ ↦ fderiv ℝ C.profile (p t) dp + dg
  have hdy : ‖yb - ya‖ = ‖b - a‖ := by
    rw [show yb - ya = C.rotation (b - a) by
      simp [ya, yb, BoundaryGraphChart.toCoord_apply, ← map_sub], C.rotation.norm_map]
  have hdp_norm : ‖dp‖ ≤ ‖b - a‖ := by
    rw [show dp = tangentialCoord (yb - ya) by ext i; simp [dp], ← hdy]
    exact norm_tangentialCoord_le _
  have hdg_abs : |dg| ≤ (1 + M) * ‖b - a‖ := by
    have hv_sub : |verticalCoord yb - verticalCoord ya| ≤ ‖b - a‖ := by
      have heq : verticalCoord yb - verticalCoord ya =
          (yb - ya) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by simp [verticalCoord_apply_of_pos hn]
      rw [heq, ← hdy]; exact PiLp.norm_apply_le (yb - ya) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    have hp_sub := (hprof_lip (tangentialCoord yb) (tangentialCoord ya)).trans
      (mul_le_mul_of_nonneg_left hdp_norm hM.le)
    rw [show dg = (verticalCoord yb - verticalCoord ya) -
      (C.profile (tangentialCoord yb) - C.profile (tangentialCoord ya)) by dsimp [dg, ga, gb]; ring]
    linarith [abs_sub (verticalCoord yb - verticalCoord ya)
      (C.profile (tangentialCoord yb) - C.profile (tangentialCoord ya))]
  have hderiv : ∀ t : ℝ, HasDerivAt (v ∘ γ)
      (fderiv ℝ v (γ t) (C.rotation.symm (splitJoinCLM' n (dp, dq t)))) t := fun t ↦ by
    have hp' : HasDerivAt p dp t :=
      ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const _).add
        ((hasDerivAt_id t).smul_const _)).congr_deriv (by simp [dp, sub_eq_add_neg, add_comm])
    have hq' : HasDerivAt q (dq t) t :=
      ((((hcd.differentiable one_ne_zero (p t)).hasFDerivAt.comp_hasDerivAt t hp').add
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const ga)).add
        ((hasDerivAt_id t).mul_const gb)).congr_deriv (by dsimp [dq, dg]; ring)
    have hpq' : HasDerivAt (fun s ↦ (p s, q s)) (dp, dq t) t := HasDerivAt.prodMk hp' hq'
    have hγ' : HasDerivAt γ (C.rotation.symm (splitJoinCLM' n (dp, dq t))) t :=
      ((C.rotation.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        ((splitJoinCLM' n).hasFDerivAt.comp_hasDerivAt t hpq')).const_add
          C.center).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
            simp [γ, BoundaryGraphChart.fromCoord_apply])
    exact (hv.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t hγ'
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := v ∘ γ)
    (C := (2 + 2 * M) * B * ‖b - a‖) (fun t _ ↦ (hderiv t).differentiableAt) (fun t ht ↦ by
      rw [(hderiv t).deriv]
      have hv_bd := hgrad (γ t) (chartCurve_mem_closure' hn hr₀ hM hΩ_open h0 hprof_lip hmatch
        ha_ball hb_ball ha_cl hb_cl ht)
      have hf1 : |fderiv ℝ C.profile (p t) dp| ≤ M * ‖b - a‖ := by
        have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ C.profile (p t)) dp
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (mul_le_mul (hfd_le (p t)) hdp_norm (norm_nonneg _) hM.le)
      have hq_bd : |dq t| ≤ (1 + 2 * M) * ‖b - a‖ := (abs_add_le _ _).trans (by linarith)
      have hγ_bd : ‖C.rotation.symm (splitJoinCLM' n (dp, dq t))‖ ≤ (2 + 2 * M) * ‖b - a‖ := by
        rw [C.rotation.symm.norm_map]; linarith [norm_splitJoinCLM'_le hn dp (dq t)]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul hv_bd hγ_bd (norm_nonneg _) hB).trans_eq (by ring)))
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = a := by
    simp only [γ, p, q, sub_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul, ga,
      add_sub_cancel]
    change C.fromCoord (@euclideanSplitJoin n (tangentialCoord ya) (verticalCoord ya)) = a
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord, C.fromCoord_toCoord]
  have hγ1 : γ 1 = b := by
    simp only [γ, p, q, sub_self, zero_smul, one_smul, zero_add, zero_mul, one_mul, add_zero,
      gb, add_sub_cancel]
    change C.fromCoord (@euclideanSplitJoin n (tangentialCoord yb) (verticalCoord yb)) = b
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord, C.fromCoord_toCoord]
  simpa only [Function.comp_apply, hγ0, hγ1, Real.norm_eq_abs, zero_sub, abs_neg, abs_one,
    mul_one, norm_sub_rev b a] using hmv

/-- Uniform $C^1$-to-Lipschitz bound on smooth Neumann domains: on any
`IsSmoothNeumannDomain θ D`, there exists a domain-only constant $C_{\mathrm{lip}} \ge 0$ such
that every $v \in C^1(\mathbb{R}^n)$ with $|v| \le A$ and $\|\nabla v\| \le B$ on
$\overline{\Omega}$ obeys $|v(x) - v(y)| \le C_{\mathrm{lip}} (A + B) \|x - y\|$ on
$\overline{\Omega}$. -/
theorem exists_spatial_lipschitz_const_of_isSmoothNeumannDomain {n : ℕ} {θ : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D) :
    ∃ C_lip : ℝ, 0 ≤ C_lip ∧
      ∀ {v : EuclideanSpace ℝ (Fin n) → ℝ} {A B : ℝ}, ContDiff ℝ 1 v → 0 ≤ A → 0 ≤ B →
        (∀ x ∈ closure D.interiorSet, |v x| ≤ A) →
        (∀ x ∈ closure D.interiorSet, ‖gradient v x‖ ≤ B) →
        ∀ x ∈ closure D.interiorSet, ∀ y ∈ closure D.interiorSet,
          |v x - v y| ≤ C_lip * (A + B) * ‖x - y‖ := by
  classical
  set Ω := D.interiorSet; obtain ⟨r₀, M, hck⟩ := hD.hasCkHolderBoundary
  obtain ⟨hn, _, _, _, hr₀, hM, hΩ_open, hcharts⟩ := hasCkHolderBoundary_iff.mp hck
  have hball_int : ∀ x ∈ Ω, ∃ r > 0, ball x r ⊆ Ω := fun x hx ↦ Metric.isOpen_iff.mp hΩ_open x hx
  let U : closure Ω → Set (EuclideanSpace ℝ (Fin n)) := fun z ↦
    if hz : z.1 ∈ Ω then ball z.1 (Classical.choose (hball_int z.1 hz)) else ball z.1 r₀
  have hU_cover : closure Ω ⊆ ⋃ z : closure Ω, U z := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, by
    dsimp only [U]; split_ifs with hxΩ
    · exact mem_ball_self (Classical.choose_spec (hball_int x hxΩ)).1
    · exact mem_ball_self hr₀⟩
  obtain ⟨ε₀, hε₀_pos, hleb⟩ := lebesgue_number_lemma_of_metric hD.isBounded.isCompact_closure
    (fun z ↦ by dsimp only [U]; split_ifs <;> exact isOpen_ball) hU_cover
  have hC_nn : 0 ≤ max (2 + 2 * M) (2 / ε₀) := le_trans (by positivity) (le_max_left _ _)
  refine ⟨max (2 + 2 * M) (2 / ε₀), hC_nn, fun {v A B} hv hA hB hval hgrad a ha b hb ↦ ?_⟩
  have hfd_bd : ∀ x ∈ closure Ω, ‖fderiv ℝ v x‖ ≤ B := fun x hx ↦ by
    rw [← LinearIsometryEquiv.norm_map
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm]; exact hgrad x hx
  by_cases hclose : ‖a - b‖ < ε₀
  · obtain ⟨z, hz_sub⟩ := hleb a ha
    have haU : a ∈ U z := hz_sub (mem_ball_self hε₀_pos)
    have hbU : b ∈ U z := hz_sub (by rwa [mem_ball, dist_eq_norm, norm_sub_rev])
    have hloc : |v a - v b| ≤ (2 + 2 * M) * B * ‖a - b‖ := by
      dsimp only [U] at haU hbU; split_ifs at haU hbU with hzΩ
      · have hmv := (convex_ball z.1 _).norm_image_sub_le_of_norm_fderiv_le (f := v) (C := B)
          (fun w _ ↦ hv.differentiable one_ne_zero w) (fun w hw ↦ hfd_bd w
            (subset_closure ((Classical.choose_spec (hball_int z.1 hzΩ)).2 hw))) hbU haU
        rw [Real.norm_eq_abs] at hmv; nlinarith [mul_nonneg hB (norm_nonneg (a - b))]
      · have hz_fr : z.1 ∈ frontier Ω := by rw [frontier, hΩ_open.interior_eq]; exact ⟨z.2, hzΩ⟩
        obtain ⟨C, hcent, hC0, hCcd, hCbd, _, hCmatch⟩ := hcharts z.1 hz_fr
        rw [← hcent] at haU hbU
        exact abs_sub_le_in_boundaryChart' hn hr₀ hM hΩ_open C hC0 (hCcd.of_le (by norm_num))
          (fun x ↦ by rw [← norm_iteratedFDeriv_one]; exact hCbd 1 (by omega) x)
          hCmatch hv hB hfd_bd haU hbU ha hb
    exact hloc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (by linarith) hB hC_nn) (norm_nonneg _))
  · push Not at hclose
    have h1 : |v a - v b| ≤ (2 / ε₀) * A * ε₀ := by
      have h2 : |v a - v b| ≤ 2 * A := by linarith [abs_sub (v a) (v b), hval a ha, hval b hb]
      rwa [show 2 * A = (2 / ε₀) * A * ε₀ by field_simp] at h2
    exact (h1.trans (mul_le_mul_of_nonneg_left hclose (by positivity))).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) (by linarith) hA hC_nn) (norm_nonneg _))

/-- Spatial gradient bound
$\|\nabla_x v(x, t)\| \le n \|v\|_{C^{2+\alpha, 1+\alpha/2}(\overline{Q_S})}$
for $v \in C^{2+\alpha, 1+\alpha/2}(\overline{Q_S})$. -/
theorem gradient_norm_le_of_memParabolicC21Holder {n : ℕ} {α S : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hv : MemParabolicC21Holder α Ω S v) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S,
      ‖gradient (fun y ↦ v (ofCoords y t)) x‖ ≤ (n : ℝ) * parabolicC21HolderNorm α Ω S v := by
  obtain ⟨_, _, hS, _, _, _, _, _, _, hlt⟩ := memParabolicC21Holder_iff.mp hv
  set M₂ := parabolicC21HolderNorm α Ω S v
  have hgrad_comp : ∀ i : Fin n, ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S,
      |gradient (fun y ↦ v (ofCoords y t)) x i| ≤ M₂ := by
    intro i x hx t ht
    have hp : ofCoords x t ∈ closure (parabolicCylinder Ω S) := by
      rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]; exact ⟨hx, ht⟩
    have h1 := abs_le_parabolicHolderNorm (hv.memParabolicHolder_grad i) hp
    have h2 : parabolicHolderENorm α Ω S (fun p ↦ parabolicSpatialGrad v p i) ≤
        parabolicC21HolderENorm α Ω S v := by
      rw [parabolicC21HolderENorm_apply]
      exact ((le_self_add.trans (Finset.single_le_sum
        (f := fun k ↦ parabolicHolderENorm α Ω S (fun p ↦ parabolicSpatialGrad v p k) +
          parabolicGradTimeENorm α Ω S k v) (fun _ _ ↦ bot_le) (Finset.mem_univ i))).trans
        le_add_self).trans (le_self_add.trans le_self_add)
    have h3 : parabolicHolderNorm α Ω S (fun p ↦ parabolicSpatialGrad v p i) ≤ M₂ := by
      rw [parabolicHolderNorm_apply,
        show M₂ = parabolicC21HolderNorm α Ω S v from rfl, parabolicC21HolderNorm_apply]
      exact ENNReal.toReal_mono hlt.ne h2
    simpa [parabolicSpatialGrad_apply] using h1.trans h3
  intro x hx t ht
  have hsum_nn : 0 ≤ ∑ i : Fin n, ‖gradient (fun y ↦ v (ofCoords y t)) x i‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  calc ‖gradient (fun y ↦ v (ofCoords y t)) x‖
      ≤ ∑ i : Fin n, ‖gradient (fun y ↦ v (ofCoords y t)) x i‖ := by
        rw [← Real.sqrt_sq hsum_nn, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ?_
        calc ∑ i : Fin n, ‖gradient (fun y ↦ v (ofCoords y t)) x i‖ ^ 2
            ≤ ∑ i : Fin n, ‖gradient (fun y ↦ v (ofCoords y t)) x i‖ *
                (∑ j : Fin n, ‖gradient (fun y ↦ v (ofCoords y t)) x j‖) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [sq]
              exact mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
                (norm_nonneg _)
          _ = (∑ i : Fin n, ‖gradient (fun y ↦ v (ofCoords y t)) x i‖) ^ 2 := by
              rw [← Finset.sum_mul, sq]
    _ ≤ ∑ _i : Fin n, M₂ := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]; exact hgrad_comp i x hx t ht
    _ = (n : ℝ) * M₂ := by simp

/-- Temporal Lipschitz bound
$|v(x, t) - v(x, s)| \le \|v\|_{C^{2+\alpha, 1+\alpha/2}(\overline{Q_S})} |t - s|$
for $v \in C^{2+\alpha, 1+\alpha/2}(\overline{Q_S})$. -/
theorem time_lipschitz_of_memParabolicC21Holder {n : ℕ} {α S : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hv : MemParabolicC21Holder α Ω S v) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S, ∀ s ∈ Icc (0 : ℝ) S,
      |v (ofCoords x t) - v (ofCoords x s)| ≤ parabolicC21HolderNorm α Ω S v * |t - s| := by
  obtain ⟨_, _, hS, _, htdiff, hcont, _, _, _, hlt⟩ := memParabolicC21Holder_iff.mp hv
  set M₂ := parabolicC21HolderNorm α Ω S v
  have hdt_bd : ∀ x ∈ closure Ω, ∀ r ∈ Ioc (0 : ℝ) S,
      |deriv (fun s ↦ v (ofCoords x s)) r| ≤ M₂ := by
    intro x hx r hr
    have hp : ofCoords x r ∈ closure (parabolicCylinder Ω S) := by
      rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
      exact ⟨hx, ⟨hr.1.le, hr.2⟩⟩
    have h1 := abs_le_parabolicHolderNorm hv.memParabolicHolder_timeDeriv hp
    have h2 : parabolicHolderENorm α Ω S (parabolicTimeDeriv v) ≤
        parabolicC21HolderENorm α Ω S v := by
      rw [parabolicC21HolderENorm_apply]; exact le_add_self
    have h3 : parabolicHolderNorm α Ω S (parabolicTimeDeriv v) ≤ M₂ := by
      rw [parabolicHolderNorm_apply,
        show M₂ = parabolicC21HolderNorm α Ω S v from rfl, parabolicC21HolderNorm_apply]
      exact ENNReal.toReal_mono hlt.ne h2
    simpa [parabolicTimeDeriv_apply] using h1.trans h3
  intro x hx t ht s hs
  rcases eq_or_lt_of_le (abs_nonneg (t - s)) with h0 | hpos
  · have hts : t = s := sub_eq_zero.mp (abs_eq_zero.mp h0.symm)
    subst hts; simp
  · set a := min t s
    set b := max t s
    have hab : a < b := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hpos)) with hlt | hgt
      · simp [a, b, min_eq_left hlt.le, max_eq_right hlt.le, hlt]
      · simp [a, b, min_eq_right hgt.le, max_eq_left hgt.le, hgt]
    have ha_ge : 0 ≤ a := le_min ht.1 hs.1
    have hb_le : b ≤ S := max_le ht.2 hs.2
    let φ : ℝ → ℝ := fun r ↦ v (ofCoords x r)
    have hφ_cont : ContinuousOn φ (Icc a b) := by
      refine hcont.comp
        (continuous_ofCoords.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun r hr ↦ ?_
      rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
      exact ⟨hx, ⟨ha_ge.trans hr.1, hr.2.trans hb_le⟩⟩
    have hφ_diff : DifferentiableOn ℝ φ (Ioo a b) := fun r hr ↦
      (htdiff x hx r ⟨lt_of_le_of_lt ha_ge hr.1, le_trans hr.2.le hb_le⟩).differentiableWithinAt
    obtain ⟨c, hc_ioo, hc_eq⟩ := exists_deriv_eq_slope φ hab hφ_cont hφ_diff
    have hc_ioc : c ∈ Ioc (0 : ℝ) S := ⟨lt_of_le_of_lt ha_ge hc_ioo.1, le_trans hc_ioo.2.le hb_le⟩
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hslope : |φ b - φ a| ≤ M₂ * (b - a) := by
      have h1 : φ b - φ a = deriv φ c * (b - a) :=
        ((eq_div_iff hba_pos.ne').mp hc_eq).symm
      rw [h1, abs_mul, abs_of_pos hba_pos]
      exact mul_le_mul_of_nonneg_right (hdt_bd x hx c hc_ioc) hba_pos.le
    have hba_eq : b - a = |t - s| := by
      rcases le_total t s with hle | hge
      · simp [a, b, min_eq_left hle, max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      · simp [a, b, min_eq_right hge, max_eq_left hge, abs_of_nonneg (sub_nonneg.mpr hge)]
    have hφ_eq : |φ b - φ a| = |v (ofCoords x t) - v (ofCoords x s)| := by
      rcases le_total t s with hle | hge
      · simp [φ, a, b, min_eq_left hle, max_eq_right hle, abs_sub_comm]
      · simp [φ, a, b, min_eq_right hge, max_eq_left hge]
    rwa [← hφ_eq, ← hba_eq]

/-- **Quantitative $C^{\delta',\delta'/2}$ interpolation for $0 < \delta' < 1 / 2$**: on any smooth
$C^{2,\theta}$ Neumann domain $D$, there exists a domain-only constant $C_{\mathrm{interp}} \ge 1$
(independent of the horizon $S > 0$) such that for every $0 < \delta' < 1 / 2$, every $S > 0$,
every $v \in C^{2+\delta', 1+\delta'/2}(\overline{Q_S})$ with $|v| \le B_0$ on $\overline{Q_S}$
($B_0 \ge 0$), and every $\varepsilon \in (0, 1]$,
$\|v\|_{C^{\delta',\delta'/2}(\overline{Q_S})} \le
\varepsilon \|v\|_{C^{2+\delta',1+\delta'/2}(\overline{Q_S})}
+ C_{\mathrm{interp}} \varepsilon^{-1} B_0$. -/
theorem parabolicHolderNorm_le_add_parabolicC21HolderNorm {n : ℕ} {θ δ' : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D)
    (hδ'0 : 0 < δ') (hδ'half : δ' < 1 / 2) :
    ∃ C_interp : ℝ, 1 ≤ C_interp ∧
      ∀ {S B₀ ε : ℝ} {v : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ},
        0 < S → 0 ≤ B₀ → 0 < ε → ε ≤ 1 →
        MemParabolicC21Holder δ' D.interiorSet S v →
        (∀ p ∈ closure (parabolicCylinder D.interiorSet S), |v p| ≤ B₀) →
        parabolicHolderNorm δ' D.interiorSet S v ≤
          ε * parabolicC21HolderNorm δ' D.interiorSet S v + C_interp * ε⁻¹ * B₀ := by
  obtain ⟨C_lip, hClip_nn, hlip⟩ := exists_spatial_lipschitz_const_of_isSmoothNeumannDomain hD
  set C_high : ℝ := 2 * (C_lip * (n : ℝ) + 1)
  have hChigh_ge2 : 2 ≤ C_high := by dsimp [C_high]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  set C_low : ℝ := 5 + 2 * C_lip
  have hClow_ge5 : 5 ≤ C_low := by dsimp [C_low]; linarith
  set C_interp : ℝ := C_high * C_low
  have hCinterp_ge1 : 1 ≤ C_interp := by nlinarith
  refine ⟨C_interp, hCinterp_ge1, fun {S B₀ ε v} hS hB₀ hε0 hε1 hv hsup ↦ ?_⟩
  set Ω := D.interiorSet
  set M₂ := parabolicC21HolderNorm δ' Ω S v
  have hM₂_nn : 0 ≤ M₂ := by
    rw [show M₂ = parabolicC21HolderNorm δ' Ω S v from rfl, parabolicC21HolderNorm_apply]
    exact ENNReal.toReal_nonneg
  obtain ⟨_, _, _, hsp2, _, _, _, _, _, _⟩ := memParabolicC21Holder_iff.mp hv
  have hgrad_norm := gradient_norm_le_of_memParabolicC21Holder hv
  have hsp_lip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S,
      |v (ofCoords x t) - v (ofCoords y t)| ≤ C_lip * (B₀ + (n : ℝ) * M₂) * ‖x - y‖ := by
    intro x hx y hy t ht
    exact hlip ((hsp2 t ht).of_le (by norm_num)) hB₀ (by positivity)
      (fun z hz ↦ hsup (ofCoords z t) (by
        rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]; exact ⟨hz, ht⟩))
      (fun z hz ↦ hgrad_norm z hz t ht) x hx y hy
  have htm_lip := time_lipschitz_of_memParabolicC21Holder hv
  set σ : ℝ := ε / C_high
  have hσ_pos : 0 < σ := div_pos hε0 (by linarith)
  have hσ_le1 : σ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h1_le_inv : 1 ≤ σ⁻¹ := (one_le_inv₀ hσ_pos).mpr hσ_le1
  have hσσ : σ ≤ σ⁻¹ := hσ_le1.trans h1_le_inv
  set B_sp : ℝ := C_lip * (n : ℝ) * M₂ * σ + (2 + 2 * C_lip) * B₀ * σ⁻¹
  have hBsp_nn : 0 ≤ B_sp := by positivity
  have hsp_bound : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S,
      |v (ofCoords x t) - v (ofCoords y t)| ≤ B_sp * ‖x - y‖ ^ δ' := by
    intro x hx y hy t ht
    rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hd0 | hd_pos
    · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hd0.symm)
      subst hxy
      rw [sub_self, abs_zero, sub_self, norm_zero]
      exact mul_nonneg hBsp_nn (Real.rpow_nonneg le_rfl δ')
    · rcases le_or_gt ‖x - y‖ (σ ^ 2) with hd_le | hd_gt
      · have hexp1 : ‖x - y‖ = ‖x - y‖ ^ (1 - δ') * ‖x - y‖ ^ δ' := by
          conv_lhs => rw [← Real.rpow_one ‖x - y‖]
          rw [← Real.rpow_add hd_pos, sub_add_cancel]
        have hr1 : ‖x - y‖ ^ (1 - δ') ≤ (σ ^ 2) ^ (1 - δ') :=
          Real.rpow_le_rpow hd_pos.le hd_le (by linarith)
        have hr2 : (σ ^ 2) ^ (1 - δ') = σ ^ (2 - 2 * δ') := by
          rw [show (σ ^ 2 : ℝ) = σ ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hσ_pos.le]
          congr 1; ring
        have hr3 : σ ^ (2 - 2 * δ') ≤ σ := by
          conv_rhs => rw [← Real.rpow_one σ]
          exact Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le1 (by linarith)
        have hd_rpow : ‖x - y‖ ≤ σ * ‖x - y‖ ^ δ' := by
          calc ‖x - y‖
              = ‖x - y‖ ^ (1 - δ') * ‖x - y‖ ^ δ' := hexp1
            _ ≤ σ * ‖x - y‖ ^ δ' := mul_le_mul_of_nonneg_right (hr1.trans (hr2 ▸ hr3))
                  (Real.rpow_nonneg hd_pos.le δ')
        calc |v (ofCoords x t) - v (ofCoords y t)|
            ≤ C_lip * (B₀ + (n : ℝ) * M₂) * ‖x - y‖ := hsp_lip x hx y hy t ht
          _ ≤ C_lip * (B₀ + (n : ℝ) * M₂) * (σ * ‖x - y‖ ^ δ') :=
              mul_le_mul_of_nonneg_left hd_rpow (by positivity)
          _ = (C_lip * (n : ℝ) * M₂ * σ + C_lip * σ * B₀) * ‖x - y‖ ^ δ' := by ring
          _ ≤ B_sp * ‖x - y‖ ^ δ' := by
              have h1 : C_lip * σ * B₀ ≤ (2 + 2 * C_lip) * B₀ * σ⁻¹ := by
                calc C_lip * σ * B₀
                    ≤ (2 + 2 * C_lip) * σ * B₀ := by
                      have : C_lip ≤ 2 + 2 * C_lip := by linarith
                      gcongr
                  _ = (2 + 2 * C_lip) * B₀ * σ := by ring
                  _ ≤ (2 + 2 * C_lip) * B₀ * σ⁻¹ :=
                      mul_le_mul_of_nonneg_left hσσ (by positivity)
              exact mul_le_mul_of_nonneg_right (by dsimp [B_sp]; linarith)
                (Real.rpow_nonneg hd_pos.le δ')
      · have hr1 : (σ ^ 2) ^ δ' ≤ ‖x - y‖ ^ δ' :=
          Real.rpow_le_rpow (sq_pos_of_pos hσ_pos).le hd_gt.le hδ'0.le
        have hinv1 : 1 ≤ σ⁻¹ * (σ ^ 2) ^ δ' := by
          have hr2 : (σ ^ 2) ^ δ' = σ ^ (2 * δ') := by
            rw [show (σ ^ 2 : ℝ) = σ ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hσ_pos.le]
          have hr3 : σ ^ (1 : ℝ) ≤ σ ^ (2 * δ') :=
            Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le1 (by linarith)
          rw [hr2]
          calc (1 : ℝ) = σ⁻¹ * σ := (inv_mul_cancel₀ hσ_pos.ne').symm
            _ = σ⁻¹ * σ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ ≤ σ⁻¹ * σ ^ (2 * δ') := mul_le_mul_of_nonneg_left hr3 (by positivity)
        have h2B : |v (ofCoords x t) - v (ofCoords y t)| ≤ 2 * B₀ := by
          have hxt := hsup (ofCoords x t) (by
            rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
            exact ⟨hx, ht⟩)
          have hyt := hsup (ofCoords y t) (by
            rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
            exact ⟨hy, ht⟩)
          linarith [abs_sub (v (ofCoords x t)) (v (ofCoords y t))]
        calc |v (ofCoords x t) - v (ofCoords y t)|
            ≤ 2 * B₀ * 1 := by linarith
          _ ≤ 2 * B₀ * (σ⁻¹ * (σ ^ 2) ^ δ') :=
              mul_le_mul_of_nonneg_left hinv1 (by positivity)
          _ ≤ 2 * B₀ * (σ⁻¹ * ‖x - y‖ ^ δ') :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1 (by positivity))
                (by positivity)
          _ = 2 * B₀ * σ⁻¹ * ‖x - y‖ ^ δ' := by ring
          _ ≤ B_sp * ‖x - y‖ ^ δ' := by
              have hle : 2 * B₀ * σ⁻¹ ≤ B_sp := by
                have h1 : 0 ≤ C_lip * (n : ℝ) * M₂ * σ := by positivity
                have h2 : 0 ≤ 2 * C_lip * B₀ * σ⁻¹ := by positivity
                have h3 : B_sp =
                    C_lip * (n : ℝ) * M₂ * σ + 2 * B₀ * σ⁻¹ + 2 * C_lip * B₀ * σ⁻¹ := by
                  dsimp [B_sp]; ring
                linarith
              exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hd_pos.le δ')
  set B_tm : ℝ := M₂ * σ + 2 * B₀ * σ⁻¹
  have hBtm_nn : 0 ≤ B_tm := by positivity
  have htm_bound : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S, ∀ s ∈ Icc (0 : ℝ) S,
      |v (ofCoords x t) - v (ofCoords x s)| ≤ B_tm * |t - s| ^ (δ' / 2) := by
    intro x hx t ht s hs
    rcases eq_or_lt_of_le (abs_nonneg (t - s)) with hd0 | hd_pos
    · have hts : t = s := sub_eq_zero.mp (abs_eq_zero.mp hd0.symm)
      subst hts
      rw [sub_self, abs_zero]
      exact mul_nonneg hBtm_nn (Real.rpow_nonneg (abs_nonneg _) (δ' / 2))
    · rcases le_or_gt |t - s| (σ ^ 4) with hd_le | hd_gt
      · have hexp1 : |t - s| = |t - s| ^ (1 - δ' / 2) * |t - s| ^ (δ' / 2) := by
          conv_lhs => rw [← Real.rpow_one |t - s|]
          rw [← Real.rpow_add hd_pos, sub_add_cancel]
        have hr1 : |t - s| ^ (1 - δ' / 2) ≤ (σ ^ 4) ^ (1 - δ' / 2) :=
          Real.rpow_le_rpow hd_pos.le hd_le (by linarith)
        have hr2 : (σ ^ 4) ^ (1 - δ' / 2) = σ ^ (4 - 2 * δ') := by
          rw [show (σ ^ 4 : ℝ) = σ ^ (4 : ℝ) by norm_num, ← Real.rpow_mul hσ_pos.le]
          congr 1; ring
        have hr3 : σ ^ (4 - 2 * δ') ≤ σ := by
          conv_rhs => rw [← Real.rpow_one σ]
          exact Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le1 (by linarith)
        have hd_rpow : |t - s| ≤ σ * |t - s| ^ (δ' / 2) := by
          calc |t - s|
              = |t - s| ^ (1 - δ' / 2) * |t - s| ^ (δ' / 2) := hexp1
            _ ≤ σ * |t - s| ^ (δ' / 2) := mul_le_mul_of_nonneg_right (hr1.trans (hr2 ▸ hr3))
                  (Real.rpow_nonneg hd_pos.le (δ' / 2))
        calc |v (ofCoords x t) - v (ofCoords x s)|
            ≤ M₂ * |t - s| := htm_lip x hx t ht s hs
          _ ≤ M₂ * (σ * |t - s| ^ (δ' / 2)) := mul_le_mul_of_nonneg_left hd_rpow hM₂_nn
          _ = M₂ * σ * |t - s| ^ (δ' / 2) := by ring
          _ ≤ B_tm * |t - s| ^ (δ' / 2) := by
              have hle : M₂ * σ ≤ B_tm := by
                dsimp [B_tm]; linarith [show 0 ≤ 2 * B₀ * σ⁻¹ by positivity]
              exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hd_pos.le (δ' / 2))
      · have hr1 : (σ ^ 4) ^ (δ' / 2) ≤ |t - s| ^ (δ' / 2) :=
          Real.rpow_le_rpow (pow_pos hσ_pos 4).le hd_gt.le (by positivity)
        have hinv1 : 1 ≤ σ⁻¹ * (σ ^ 4) ^ (δ' / 2) := by
          have hr2 : (σ ^ 4) ^ (δ' / 2) = σ ^ (2 * δ') := by
            rw [show (σ ^ 4 : ℝ) = σ ^ (4 : ℝ) by norm_num, ← Real.rpow_mul hσ_pos.le]
            congr 1; ring
          have hr3 : σ ^ (1 : ℝ) ≤ σ ^ (2 * δ') :=
            Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le1 (by linarith)
          rw [hr2]
          calc (1 : ℝ) = σ⁻¹ * σ := (inv_mul_cancel₀ hσ_pos.ne').symm
            _ = σ⁻¹ * σ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ ≤ σ⁻¹ * σ ^ (2 * δ') := mul_le_mul_of_nonneg_left hr3 (by positivity)
        have h2B : |v (ofCoords x t) - v (ofCoords x s)| ≤ 2 * B₀ := by
          have hxt := hsup (ofCoords x t) (by
            rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
            exact ⟨hx, ht⟩)
          have hxs := hsup (ofCoords x s) (by
            rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
            exact ⟨hx, hs⟩)
          linarith [abs_sub (v (ofCoords x t)) (v (ofCoords x s))]
        calc |v (ofCoords x t) - v (ofCoords x s)|
            ≤ 2 * B₀ * 1 := by linarith
          _ ≤ 2 * B₀ * (σ⁻¹ * (σ ^ 4) ^ (δ' / 2)) :=
              mul_le_mul_of_nonneg_left hinv1 (by positivity)
          _ ≤ 2 * B₀ * (σ⁻¹ * |t - s| ^ (δ' / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1 (by positivity))
                (by positivity)
          _ = 2 * B₀ * σ⁻¹ * |t - s| ^ (δ' / 2) := by ring
          _ ≤ B_tm * |t - s| ^ (δ' / 2) := by
              have hle : 2 * B₀ * σ⁻¹ ≤ B_tm := by
                have h1 : 0 ≤ M₂ * σ := by positivity
                dsimp [B_tm]; linarith
              exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hd_pos.le (δ' / 2))
  have hnorm_le := parabolicHolderNorm_le_of_spatial_and_time_rpow hδ'0 hS hB₀ hBsp_nn hBtm_nn
    (fun x hx t ht ↦ hsup (ofCoords x t) (by
      rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]; exact ⟨hx, ht⟩))
    hsp_bound htm_bound
  have hM₂_term : (C_lip * (n : ℝ) * M₂ * σ + M₂ * σ) ≤ ε * M₂ := by
    have hcoeff : (C_lip * (n : ℝ) + 1) ≤ C_high := by dsimp [C_high]; linarith
    calc (C_lip * (n : ℝ) * M₂ * σ + M₂ * σ)
        = (C_lip * (n : ℝ) + 1) * M₂ * (ε / C_high) := by dsimp [σ]; ring
      _ = ((C_lip * (n : ℝ) + 1) / C_high) * (ε * M₂) := by ring
      _ ≤ 1 * (ε * M₂) := mul_le_mul_of_nonneg_right
            ((div_le_one (by linarith)).mpr hcoeff) (by positivity)
      _ = ε * M₂ := one_mul _
  have hB₀_term : B₀ + ((2 + 2 * C_lip) * B₀ * σ⁻¹ + 2 * B₀ * σ⁻¹) ≤ C_interp * ε⁻¹ * B₀ := by
    have hinv_eq : σ⁻¹ = C_high * ε⁻¹ := by dsimp [σ]; rw [inv_div, div_eq_mul_inv]
    calc B₀ + ((2 + 2 * C_lip) * B₀ * σ⁻¹ + 2 * B₀ * σ⁻¹)
        ≤ 1 * (B₀ * σ⁻¹) + ((4 + 2 * C_lip) * (B₀ * σ⁻¹)) := by
          have : B₀ ≤ B₀ * σ⁻¹ := le_mul_of_one_le_right hB₀ h1_le_inv
          linarith
      _ = C_low * (B₀ * (C_high * ε⁻¹)) := by dsimp [C_low]; rw [hinv_eq]; ring
      _ = C_interp * ε⁻¹ * B₀ := by dsimp [C_interp]; ring
  calc parabolicHolderNorm δ' Ω S v
      ≤ B₀ + (B_sp + B_tm) := hnorm_le
    _ = (C_lip * (n : ℝ) * M₂ * σ + M₂ * σ) +
          (B₀ + ((2 + 2 * C_lip) * B₀ * σ⁻¹ + 2 * B₀ * σ⁻¹)) := by
        dsimp [B_sp, B_tm]; ring
    _ ≤ ε * M₂ + C_interp * ε⁻¹ * B₀ := add_le_add hM₂_term hB₀_term

end ParabolicInterpolation

end TauCeti.PDE

end
