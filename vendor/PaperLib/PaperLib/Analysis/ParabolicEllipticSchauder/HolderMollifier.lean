module

public import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# McShane–Whitney Hölder Extensions and Scaled Spatial Mollifiers

This module provides McShane–Whitney $\theta$-Hölder extension and scaled spatial mollification
tools for constructing Neumann-compatible $C^{2,\delta}(\overline{\Omega})$ approximations:

1. **Elementary Hölder interpolation & order-2 derivative bridge**: global $C^0$/$C^1$
   interpolation (`holder_of_bounded_and_lipschitz`, `abs_sub_le_of_c0_c1_scale`) and norms of
   second Fréchet derivatives via `iteratedFDeriv ℝ 2`.
2. **McShane–Whitney global extension** (`mcshaneHolderExt`): extends any nonnegative
   $u_0 \in C^\theta(\overline{\Omega})$ to all of $\mathbb{R}^n$ while preserving its exact
   $C^0(\overline{\Omega})$ range $[0, M_0]$ and its global $\theta$-Hölder constant $L$.
3. **Scaled spatial mollifier** (`spatialMollify`): convolves a globally $\theta$-Hölder function
   against a rescaled canonical smooth bump at scale $h > 0$, yielding $C^\infty$ regularity,
   exact range preservation, $O(h^\theta)$ uniform approximation, preserved $\theta$-Hölder
   seminorm, and dimension-only constants $C_1, C_2$ controlling $\|Dw_h\| \le C_1 L h^{\theta-1}$,
   $\|D^2 w_h\| \le C_2 L h^{\theta-2}$, and global $\theta$-Hölder continuity of $D^2 w_h$.

## Main declarations

* `TauCeti.PDE.holder_of_bounded_and_lipschitz`, `TauCeti.PDE.abs_sub_le_of_c0_c1_scale`:
  $\theta$-Hölder interpolation from $C^0$/$C^1$ bounds.
* `TauCeti.PDE.mcshaneHolderExt`: clipped McShane–Whitney $\theta$-Hölder extension.
* `TauCeti.PDE.spatialMollify`, `TauCeti.PDE.exists_spatialMollify_constants`: scaled smooth
  mollification with exact quantitative derivative and Hölder bounds.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped Convolution ENNReal Topology

namespace TauCeti.PDE

/-! ### Elementary Hölder and Derivative Norm Helpers -/

section ElementaryHelpers

/-- Subadditivity $(a + b)^\theta \le a^\theta + b^\theta$ for $a, b \ge 0$ and
$0 < \theta \le 1$. -/
private lemma rpow_add_le_add_rpow {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hzero | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0, add_zero, Real.zero_rpow hθ0.ne', add_zero]
  · have hu_le : a / (a + b) ≤ (a / (a + b)) ^ θ := by
      rcases eq_or_lt_of_le ha with rfl | hapos
      · rw [zero_div, Real.zero_rpow hθ0.ne']
      · have h1 : a / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (div_pos hapos hpos) h1 hθ1
    have hv_le : b / (a + b) ≤ (b / (a + b)) ^ θ := by
      rcases eq_or_lt_of_le hb with rfl | hbpos
      · rw [zero_div, Real.zero_rpow hθ0.ne']
      · have h1 : b / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (div_pos hbpos hpos) h1 hθ1
    have hsum : 1 ≤ (a / (a + b)) ^ θ + (b / (a + b)) ^ θ := by
      have h1 : a / (a + b) + b / (a + b) = 1 := by field_simp [hpos.ne']
      linarith
    rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, ← add_div] at hsum
    have hpow_pos : 0 < (a + b) ^ θ := Real.rpow_pos_of_pos hpos θ
    exact (one_le_div hpow_pos).mp hsum

/-- A globally bounded and globally Lipschitz map is globally $\theta$-Hölder for every
$\theta \in (0, 1]$. -/
theorem holder_of_bounded_and_lipschitz {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {θ B K : ℝ} {f : E → F}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hf0 : ∀ x, ‖f x‖ ≤ B) (hf1 : ∀ x y, ‖f x - f y‖ ≤ K * ‖x - y‖) (x y : E) :
    ‖f x - f y‖ ≤ max K (2 * B) * ‖x - y‖ ^ θ := by
  rcases le_or_gt ‖x - y‖ 1 with hle | hgt
  · rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
    · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
      subst hxy
      simp [hθ0.ne']
    · calc ‖f x - f y‖ ≤ K * ‖x - y‖ := hf1 x y
        _ ≤ K * ‖x - y‖ ^ θ := by
            refine mul_le_mul_of_nonneg_left ?_ hK
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle hθ1
        _ ≤ max K (2 * B) * ‖x - y‖ ^ θ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  · calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hf0 x) (hf0 y)
      _ = (2 * B) * 1 := by ring
      _ ≤ (2 * B) * ‖x - y‖ ^ θ :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hgt.le hθ0.le) (by positivity)
      _ ≤ max K (2 * B) * ‖x - y‖ ^ θ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Scale-invariant $C^0$/$C^1$ interpolation: if $|R(x)| \le A h^\theta$ and
$\|DR(x)\| \le B h^{\theta - 1}$ on $\mathbb{R}^n$, then $R$ is globally $\theta$-Hölder
with constant $\max(B, 2A)$ independent of $h > 0$. -/
theorem abs_sub_le_of_c0_c1_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ h A B : ℝ} {R : E → ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 < h)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : ContDiff ℝ 1 R)
    (hR0 : ∀ x, |R x| ≤ A * h ^ θ) (hR1 : ∀ x, ‖fderiv ℝ R x‖ ≤ B * h ^ (θ - 1))
    (x y : E) :
    |R x - R y| ≤ max B (2 * A) * ‖x - y‖ ^ θ := by
  rcases le_or_gt ‖x - y‖ h with hle | hgt
  · rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
    · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
      subst hxy
      simp [hθ0.ne']
    · have hmvt : |R x - R y| ≤ (B * h ^ (θ - 1)) * ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using
          convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun z _ ↦ hR.differentiable one_ne_zero z) (fun z _ ↦ hR1 z)
            (mem_univ y) (mem_univ x)
      have hscale : h ^ (θ - 1) * ‖x - y‖ ≤ ‖x - y‖ ^ θ := by
        have h1 : ‖x - y‖ / h ≤ 1 := (div_le_one hh).mpr hle
        have hpow_le : (‖x - y‖ / h) ^ (1 - θ) ≤ 1 :=
          Real.rpow_le_one (div_nonneg hpos.le hh.le) h1 (by linarith)
        have hrew : h ^ (θ - 1) * ‖x - y‖ =
            (‖x - y‖ / h) ^ (1 - θ) * ‖x - y‖ ^ θ := by
          rw [Real.div_rpow hpos.le hh.le,
            show θ - 1 = -(1 - θ) by ring, Real.rpow_neg hh.le]
          have hnorm : ‖x - y‖ = ‖x - y‖ ^ (1 - θ) * ‖x - y‖ ^ θ := by
            rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
          conv_lhs => rw [hnorm]
          ring
        rw [hrew]
        simpa [one_mul] using
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hpos.le θ)
      calc |R x - R y| ≤ B * (h ^ (θ - 1) * ‖x - y‖) := by linarith
        _ ≤ B * ‖x - y‖ ^ θ := mul_le_mul_of_nonneg_left hscale hB
        _ ≤ max B (2 * A) * ‖x - y‖ ^ θ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpos.le θ)
  · calc |R x - R y| ≤ |R x| + |R y| := abs_sub _ _
      _ ≤ A * h ^ θ + A * h ^ θ := add_le_add (hR0 x) (hR0 y)
      _ = (2 * A) * h ^ θ := by ring
      _ ≤ (2 * A) * ‖x - y‖ ^ θ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le hgt.le hθ0.le) (by positivity)
      _ ≤ max B (2 * A) * ‖x - y‖ ^ θ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) θ)

/-- Continuity of `f` from a global $\theta$-Hölder bound ($\theta > 0$). -/
private lemma continuous_of_holder {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {θ L : ℝ} {f : E → F} (hθ0 : 0 < θ)
    (hf : ∀ a b, ‖f a - f b‖ ≤ L * ‖a - b‖ ^ θ) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [Metric.continuousAt_iff]
  intro ε hε
  have htend : Tendsto (fun b : E ↦ L * ‖b - a‖ ^ θ) (𝓝 a) (𝓝 0) := by
    have h0 : (0 : ℝ) = L * ‖a - a‖ ^ θ := by
      rw [sub_self, norm_zero, Real.zero_rpow hθ0.ne', mul_zero]
    rw [h0]
    exact (continuous_const.mul
      ((Real.continuous_rpow_const hθ0.le).comp
        (continuous_norm.comp (continuous_id.sub continuous_const)))).continuousAt
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (htend (Iio_mem_nhds hε))
  refine ⟨δ, hδ, fun b hb ↦ ?_⟩
  rw [dist_eq_norm]
  exact (hf b a).trans_lt (hsub hb)

/-- Relation between `fderiv ℝ (fderiv ℝ f)` and `iteratedFDeriv ℝ 2 f` on two vectors. -/
theorem iteratedFDeriv_two_eq_fderiv_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 2 f) (x v w : E) :
    iteratedFDeriv ℝ 2 f x ![v, w] = fderiv ℝ (fderiv ℝ f) x v w := by
  have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
    (hf.iteratedFDeriv_right (m := 1) (i := 1) (by norm_num)).differentiable one_ne_zero x
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h1 := hdiff1.iteratedFDeriv_succ_apply_left' (m := ![v, w])
  have htail : (fun y ↦ iteratedFDeriv ℝ 1 f y (Fin.tail ![v, w])) =
      fun y ↦ fderiv ℝ f y w := by
    funext y
    rw [iteratedFDeriv_one_apply]
    rfl
  change iteratedFDeriv ℝ (Nat.succ 0 + 1) f x ![v, w] = _
  rw [h1, htail]
  have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ f y w)
      ((ContinuousLinearMap.apply ℝ F w).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp x hdiff_fd.hasFDerivAt
  rw [hcomp.fderiv]
  rfl

/-- Operator norm bound `‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖`. -/
theorem norm_fderiv_fderiv_le_iteratedFDeriv_two {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun w ↦ ?_
  rw [← iteratedFDeriv_two_eq_fderiv_fderiv hf x v w]
  calc ‖iteratedFDeriv ℝ 2 f x ![v, w]‖
      ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ∏ i : Fin 2, ‖(![v, w] : Fin 2 → E) i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 2 f x‖ * ‖v‖ * ‖w‖ := by
        simp [Fin.prod_univ_two, mul_assoc]

/-- Difference norm bound for second Fréchet derivatives via `iteratedFDeriv ℝ 2`. -/
theorem norm_fderiv_fderiv_sub_le_iteratedFDeriv_two {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 2 f) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
      ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun w ↦ ?_
  have hsub : (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) v w =
      (iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y) ![v, w] := by
    simp only [sub_apply, iteratedFDeriv_two_eq_fderiv_fderiv hf]
  rw [hsub]
  calc ‖(iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y) ![v, w]‖
      ≤ ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ *
          ∏ i : Fin 2, ‖(![v, w] : Fin 2 → E) i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ * ‖v‖ * ‖w‖ := by
        simp [Fin.prod_univ_two, mul_assoc]

end ElementaryHelpers

/-! ### McShane–Whitney Global $\theta$-Hölder Extension -/

section McShaneExtension

variable {n : ℕ}

/-- Clipped McShane–Whitney global $\theta$-Hölder extension of $u_0$ from $\overline{\Omega}$
to $\mathbb{R}^n$. -/
def mcshaneHolderExt (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  min (spatialC0Norm Ω u₀)
    (sInf {r : ℝ | ∃ y ∈ closure Ω,
      r = u₀ y + spatialHolderNorm θ Ω u₀ * ‖x - y‖ ^ θ})

/-- Definitional unfolding of `mcshaneHolderExt`. -/
theorem mcshaneHolderExt_def (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    mcshaneHolderExt θ Ω u₀ = fun x ↦
      min (spatialC0Norm Ω u₀)
        (sInf {r : ℝ | ∃ y ∈ closure Ω,
          r = u₀ y + spatialHolderNorm θ Ω u₀ * ‖x - y‖ ^ θ}) := by
  rfl

/-- Pointwise evaluation of `mcshaneHolderExt`. -/
@[simp, grind =] theorem mcshaneHolderExt_apply (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mcshaneHolderExt θ Ω u₀ x =
      min (spatialC0Norm Ω u₀)
        (sInf {r : ℝ | ∃ y ∈ closure Ω,
          r = u₀ y + spatialHolderNorm θ Ω u₀ * ‖x - y‖ ^ θ}) := by
  rfl

private lemma mcshane_set_nonempty {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : Ω.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) :
    {r : ℝ | ∃ y ∈ closure Ω,
      r = u₀ y + spatialHolderNorm θ Ω u₀ * ‖x - y‖ ^ θ}.Nonempty := by
  obtain ⟨y₀, hy₀⟩ := hΩ
  exact ⟨u₀ y₀ + spatialHolderNorm θ Ω u₀ * ‖x - y₀‖ ^ θ,
    y₀, subset_closure hy₀, rfl⟩

private lemma mcshane_set_bddBelow {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_nn : ∀ y ∈ closure Ω, 0 ≤ u₀ y)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow {r : ℝ | ∃ y ∈ closure Ω,
      r = u₀ y + spatialHolderNorm θ Ω u₀ * ‖x - y‖ ^ θ} := by
  refine ⟨0, ?_⟩
  rintro r ⟨y, hy, rfl⟩
  have hL_nn : 0 ≤ spatialHolderNorm θ Ω u₀ := by
    rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
  exact add_nonneg (hu₀_nn y hy) (mul_nonneg hL_nn (Real.rpow_nonneg (norm_nonneg _) θ))

/-- `mcshaneHolderExt θ Ω u₀` agrees with `u₀` on `closure Ω`. -/
theorem mcshaneHolderExt_eq_of_mem {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : Ω.Nonempty) (hu₀ : MemSpatialHolder θ Ω u₀)
    (hu₀_nn : ∀ y ∈ closure Ω, 0 ≤ u₀ y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    mcshaneHolderExt θ Ω u₀ x = u₀ x := by
  obtain ⟨hθ0, _, _, hlt⟩ := memSpatialHolder_iff.mp hu₀
  have hS_ne := mcshane_set_nonempty (θ := θ) (u₀ := u₀) hΩ x
  have hS_bb := mcshane_set_bddBelow (θ := θ) hu₀_nn x
  have hle : sInf {r : ℝ | ∃ y ∈ closure Ω,
      r = u₀ y + spatialHolderNorm θ Ω u₀ * ‖x - y‖ ^ θ} ≤ u₀ x := by
    refine csInf_le hS_bb ⟨x, hx, ?_⟩
    rw [sub_self, norm_zero, Real.zero_rpow hθ0.ne', mul_zero, add_zero]
  have hge : u₀ x ≤ sInf {r : ℝ | ∃ y ∈ closure Ω,
      r = u₀ y + spatialHolderNorm θ Ω u₀ * ‖x - y‖ ^ θ} := by
    refine le_csInf hS_ne ?_
    rintro r ⟨y, hy, rfl⟩
    have hdiff := abs_sub_le_spatialHolderNorm hu₀ hx hy
    linarith [(le_abs_self (u₀ x - u₀ y)).trans hdiff]
  have hinf_eq : sInf {r : ℝ | ∃ y ∈ closure Ω,
      r = u₀ y + spatialHolderNorm θ Ω u₀ * ‖x - y‖ ^ θ} = u₀ x :=
    le_antisymm hle hge
  have hc0_lt : spatialC0ENorm Ω u₀ < ⊤ := by
    rw [spatialHolderENorm_apply] at hlt
    exact lt_of_le_of_lt le_self_add hlt
  have hu_le : u₀ x ≤ spatialC0Norm Ω u₀ :=
    (le_abs_self _).trans (abs_le_spatialC0Norm_of_lt_top hc0_lt hx)
  rw [mcshaneHolderExt_apply, hinf_eq, min_eq_right hu_le]

/-- Global range bound $0 \le \bar{u}_0(x) \le \|u_0\|_{C^0(\overline{\Omega})}$ for
`mcshaneHolderExt`. -/
theorem mcshaneHolderExt_bounds {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : Ω.Nonempty)
    (hu₀_nn : ∀ y ∈ closure Ω, 0 ≤ u₀ y) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ mcshaneHolderExt θ Ω u₀ x ∧
      mcshaneHolderExt θ Ω u₀ x ≤ spatialC0Norm Ω u₀ := by
  rw [mcshaneHolderExt_apply]
  refine ⟨le_min (by rw [spatialC0Norm_apply]; exact ENNReal.toReal_nonneg) ?_, min_le_left _ _⟩
  refine le_csInf (mcshane_set_nonempty hΩ x) ?_
  rintro r ⟨y, hy, rfl⟩
  have hL_nn : 0 ≤ spatialHolderNorm θ Ω u₀ := by
    rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
  exact add_nonneg (hu₀_nn y hy) (mul_nonneg hL_nn (Real.rpow_nonneg (norm_nonneg _) θ))

/-- Global $\theta$-Hölder bound $|\bar{u}_0(x) - \bar{u}_0(z)| \le
\|u_0\|_{C^\theta(\overline{\Omega})} \|x - z\|^\theta$ for `mcshaneHolderExt`. -/
theorem abs_sub_mcshaneHolderExt_le {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hΩ : Ω.Nonempty) (hu₀_nn : ∀ y ∈ closure Ω, 0 ≤ u₀ y)
    (x z : EuclideanSpace ℝ (Fin n)) :
    |mcshaneHolderExt θ Ω u₀ x - mcshaneHolderExt θ Ω u₀ z| ≤
      spatialHolderNorm θ Ω u₀ * ‖x - z‖ ^ θ := by
  set L : ℝ := spatialHolderNorm θ Ω u₀
  have hL_nn : 0 ≤ L := by dsimp [L]; rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hstep : ∀ a b : EuclideanSpace ℝ (Fin n),
      mcshaneHolderExt θ Ω u₀ a ≤ mcshaneHolderExt θ Ω u₀ b + L * ‖a - b‖ ^ θ := by
    intro a b
    set c : ℝ := L * ‖a - b‖ ^ θ
    have hc_nn : 0 ≤ c := mul_nonneg hL_nn (Real.rpow_nonneg (norm_nonneg _) θ)
    have hinf : sInf {r : ℝ | ∃ y ∈ closure Ω, r = u₀ y + L * ‖a - y‖ ^ θ} ≤
        sInf {r : ℝ | ∃ y ∈ closure Ω, r = u₀ y + L * ‖b - y‖ ^ θ} + c := by
      have hle_sub :
          sInf {r : ℝ | ∃ y ∈ closure Ω, r = u₀ y + L * ‖a - y‖ ^ θ} - c ≤
          sInf {r : ℝ | ∃ y ∈ closure Ω, r = u₀ y + L * ‖b - y‖ ^ θ} := by
        refine le_csInf (mcshane_set_nonempty hΩ b) ?_
        rintro r ⟨y, hy, rfl⟩
        have htri : ‖a - y‖ ≤ ‖a - b‖ + ‖b - y‖ := by
          have : a - y = (a - b) + (b - y) := by abel
          rw [this]; exact norm_add_le _ _
        have hrpow : ‖a - y‖ ^ θ ≤ ‖a - b‖ ^ θ + ‖b - y‖ ^ θ :=
          (Real.rpow_le_rpow (norm_nonneg _) htri hθ0.le).trans
            (rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hθ0 hθ1)
        have hmem := csInf_le (mcshane_set_bddBelow (θ := θ) hu₀_nn a) ⟨y, hy, rfl⟩
        have hmul : L * ‖a - y‖ ^ θ ≤ L * ‖a - b‖ ^ θ + L * ‖b - y‖ ^ θ := by
          nlinarith [mul_le_mul_of_nonneg_left hrpow hL_nn]
        linarith
      linarith
    rw [mcshaneHolderExt_apply, mcshaneHolderExt_apply]
    have hmin_add : min (spatialC0Norm Ω u₀)
          (sInf {r : ℝ | ∃ y ∈ closure Ω, r = u₀ y + L * ‖b - y‖ ^ θ}) + c =
        min (spatialC0Norm Ω u₀ + c)
          (sInf {r : ℝ | ∃ y ∈ closure Ω, r = u₀ y + L * ‖b - y‖ ^ θ} + c) :=
      (min_add_add_right _ _ _).symm
    rw [hmin_add]
    exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans hinf)
  rw [abs_le]
  have h1 := hstep x z
  have h2 := hstep z x
  rw [norm_sub_rev] at h2
  exact ⟨by linarith, by linarith⟩

end McShaneExtension

/-! ### Scaled Spatial Mollifier with Exact Derivative Rates -/

section SpatialMollifier

variable {n : ℕ}

private abbrev Amb (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Canonical radial smooth bump on $\mathbb{R}^n$ with `rIn = 1/2` and `rOut = 1`. -/
private def spatialMollifierBump (n : ℕ) : ContDiffBump (0 : Amb n) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Normalized $C_c^\infty$ mollifier kernel on $\mathbb{R}^n$ supported in $\overline{B(0, 1)}$. -/
private def spatialMollifierKernel (n : ℕ) : Amb n → ℝ :=
  (spatialMollifierBump n).normed volume

private lemma spatialMollifierKernel_nonneg (z : Amb n) : 0 ≤ spatialMollifierKernel n z :=
  (spatialMollifierBump n).nonneg_normed z

private lemma integral_spatialMollifierKernel (n : ℕ) :
    ∫ z : Amb n, spatialMollifierKernel n z = 1 :=
  (spatialMollifierBump n).integral_normed

private lemma spatialMollifierKernel_contDiff (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (spatialMollifierKernel n) :=
  (spatialMollifierBump n).contDiff_normed

private lemma spatialMollifierKernel_hasCompactSupport (n : ℕ) :
    HasCompactSupport (spatialMollifierKernel n) :=
  (spatialMollifierBump n).hasCompactSupport_normed

private lemma tsupport_spatialMollifierKernel_subset (n : ℕ) :
    tsupport (spatialMollifierKernel n) ⊆ closedBall (0 : Amb n) 1 := by
  rw [spatialMollifierKernel, (spatialMollifierBump n).tsupport_normed_eq]
  rfl

/-- Rescaled kernel $\eta_h(y) = h^{-n} \eta(h^{-1} y)$ for $h > 0$. -/
private def scaledMollifierKernel (n : ℕ) (h : ℝ) (y : Amb n) : ℝ :=
  (h ^ n)⁻¹ * spatialMollifierKernel n (h⁻¹ • y)

/-- Scaled spatial mollification $w_h(x) = \int_{\mathbb{R}^n} u(x - h z)\,\eta(z)\,dz$. -/
def spatialMollify (h : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin n), u (x - h • z) * spatialMollifierKernel n z

private lemma spatialMollify_eq_convolution {h : ℝ} (hh : 0 < h) (u : Amb n → ℝ) :
    spatialMollify h u =
      (scaledMollifierKernel n h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
  funext x
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, scaledMollifierKernel, spatialMollify]
  let g : Amb n → ℝ :=
    fun w ↦ (h ^ n)⁻¹ * spatialMollifierKernel n (h⁻¹ • w) * u (x - w)
  have hcomp := Measure.integral_comp_smul_of_nonneg (hR := hh.le) volume g h
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
  have hstep : ∫ z : Amb n, u (x - h • z) * spatialMollifierKernel n z =
      h ^ n * ∫ z : Amb n, g (h • z) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [g]
    rw [inv_smul_smul₀ hh.ne']
    have hpow : h ^ n ≠ 0 := pow_ne_zero n hh.ne'
    field_simp [hpow]
  rw [hstep, hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hh.ne'), one_mul]

private lemma scaledMollifierKernel_contDiff {h : ℝ} :
    ContDiff ℝ (⊤ : ℕ∞) (scaledMollifierKernel n h) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun y : Amb n ↦ h⁻¹ • y) :=
    contDiff_id.const_smul h⁻¹
  exact contDiff_const.mul ((spatialMollifierKernel_contDiff n).comp hlin)

private lemma scaledMollifierKernel_hasCompactSupport {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (scaledMollifierKernel n h) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Amb n) h)
    fun y hy ↦ ?_
  have hmem : h⁻¹ • y ∈ tsupport (spatialMollifierKernel n) := by
    by_contra hnot
    exact hy (by
      simp [scaledMollifierKernel, image_eq_zero_of_notMem_tsupport hnot])
  have hnorm : ‖h⁻¹ • y‖ ≤ 1 := by
    have := tsupport_spatialMollifierKernel_subset n hmem
    rwa [mem_closedBall, dist_zero_right] at this
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh, inv_mul_le_iff₀ hh, mul_one] at hnorm
  rwa [mem_closedBall, dist_zero_right]

private lemma fderiv_scaledMollifierKernel_apply {h : ℝ} (w v : Amb n) :
    fderiv ℝ (scaledMollifierKernel n h) w v =
      (h ^ n)⁻¹ * h⁻¹ * fderiv ℝ (spatialMollifierKernel n) (h⁻¹ • w) v := by
  let η := spatialMollifierKernel n
  have hlin : HasFDerivAt (fun y : Amb n ↦ h⁻¹ • y)
      (h⁻¹ • ContinuousLinearMap.id ℝ (Amb n)) w :=
    (hasFDerivAt_id w).const_smul h⁻¹
  have hη : HasFDerivAt η (fderiv ℝ η (h⁻¹ • w)) (h⁻¹ • w) :=
    ((spatialMollifierKernel_contDiff n).of_le (by norm_num)).differentiable
      one_ne_zero (h⁻¹ • w) |>.hasFDerivAt
  have hcomp := (hη.comp w hlin).const_mul (h ^ n)⁻¹
  change fderiv ℝ (fun y ↦ (h ^ n)⁻¹ * (η ∘ HSMul.hSMul h⁻¹) y) w v = _
  rw [hcomp.fderiv]
  simp only [smul_apply, comp_apply, id_apply, smul_eq_mul, map_smul]
  ring

private lemma fderiv_fderiv_scaledMollifierKernel_apply {h : ℝ} (q v w : Amb n) :
    fderiv ℝ (fun z ↦ fderiv ℝ (scaledMollifierKernel n h) z w) q v =
      (h ^ n)⁻¹ * h⁻¹ * h⁻¹ *
        fderiv ℝ (fderiv ℝ (spatialMollifierKernel n)) (h⁻¹ • q) v w := by
  let η := spatialMollifierKernel n
  have hfun : (fun z : Amb n ↦ fderiv ℝ (scaledMollifierKernel n h) z w) =
      fun z ↦ ((h ^ n)⁻¹ * h⁻¹) * fderiv ℝ η (h⁻¹ • z) w :=
    funext fun z ↦ fderiv_scaledMollifierKernel_apply z w
  rw [hfun]
  have hη2 : ContDiff ℝ 2 η := (spatialMollifierKernel_contDiff n).of_le (by norm_num)
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ η) (h⁻¹ • q) :=
    (hη2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (h⁻¹ • q)
  have happly : HasFDerivAt (fun z ↦ fderiv ℝ η z w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp
        (fderiv ℝ (fderiv ℝ η) (h⁻¹ • q))) (h⁻¹ • q) :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (h⁻¹ • q) hdiff_fd.hasFDerivAt
  have hlin : HasFDerivAt (fun z : Amb n ↦ h⁻¹ • z)
      (h⁻¹ • ContinuousLinearMap.id ℝ (Amb n)) q :=
    (hasFDerivAt_id q).const_smul h⁻¹
  have htot := (happly.comp q hlin).const_mul ((h ^ n)⁻¹ * h⁻¹)
  change fderiv ℝ (fun y ↦ (h ^ n)⁻¹ * h⁻¹ * ((fun z ↦ fderiv ℝ η z w) ∘ HSMul.hSMul h⁻¹) y)
      q v = _
  rw [htot.fderiv]
  simp only [smul_apply, comp_apply, apply_apply, id_apply, smul_eq_mul, map_smul]
  ring

/-- Range preservation $0 \le w_h(x) \le M_0$ for `spatialMollify h u`. -/
theorem spatialMollify_mem_Icc {h M₀ : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : Continuous u) (hu : ∀ y, 0 ≤ u y ∧ u y ≤ M₀)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ spatialMollify h u x ∧ spatialMollify h u x ≤ M₀ := by
  let η := spatialMollifierKernel n
  have hη_c : Continuous η := (spatialMollifierKernel_contDiff n).continuous
  have hη_cs : HasCompactSupport η := spatialMollifierKernel_hasCompactSupport n
  have hη_int : Integrable η := hη_c.integrable_of_hasCompactSupport hη_cs
  have harg : Continuous (fun z : Amb n ↦ x - h • z) :=
    continuous_const.sub (continuous_id.const_smul h)
  have hint : Integrable (fun z : Amb n ↦ u (x - h • z) * η z) :=
    ((hu_cont.comp harg).mul hη_c).integrable_of_hasCompactSupport hη_cs.mul_left
  refine ⟨?_, ?_⟩
  · exact integral_nonneg fun z ↦ mul_nonneg (hu _).1 (spatialMollifierKernel_nonneg z)
  · calc spatialMollify h u x
        ≤ ∫ z : Amb n, M₀ * η z :=
          integral_mono hint (hη_int.const_mul M₀) fun z ↦
            mul_le_mul_of_nonneg_right (hu _).2 (spatialMollifierKernel_nonneg z)
      _ = M₀ := by rw [integral_const_mul, integral_spatialMollifierKernel, mul_one]

/-- Master quantitative estimate for `spatialMollify`: there exist dimension-only constants
$C_1, C_2 \ge 0$ controlling $C^\infty$ smoothness, uniform approximation, $\theta$-Hölder
seminorm, first and second derivatives, and global $\theta$-Hölder continuity of $D^2 w_h$. -/
theorem exists_spatialMollify_constants (n : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {θ L h : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ},
        0 < θ → 0 ≤ L → 0 < h →
        (∀ a b, |u a - u b| ≤ L * ‖a - b‖ ^ θ) →
        ContDiff ℝ (⊤ : ℕ∞) (spatialMollify h u) ∧
        (∀ x, |spatialMollify h u x - u x| ≤ L * h ^ θ) ∧
        (∀ x y, |spatialMollify h u x - spatialMollify h u y| ≤ L * ‖x - y‖ ^ θ) ∧
        (∀ x, ‖fderiv ℝ (spatialMollify h u) x‖ ≤ C₁ * L * h ^ (θ - 1)) ∧
        (∀ x, ‖fderiv ℝ (fderiv ℝ (spatialMollify h u)) x‖ ≤
          C₂ * L * h ^ (θ - 2)) ∧
        (∀ x y, ‖fderiv ℝ (fderiv ℝ (spatialMollify h u)) x -
            fderiv ℝ (fderiv ℝ (spatialMollify h u)) y‖ ≤
          (C₂ * L * h⁻¹ ^ 2) * ‖x - y‖ ^ θ) := by
  let η := spatialMollifierKernel n
  have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η := spatialMollifierKernel_contDiff n
  have hη_c1 : ContDiff ℝ 1 η := hη_smooth.of_le (by norm_num)
  have hη_c2 : ContDiff ℝ 2 η := hη_smooth.of_le (by norm_num)
  have hη_cs : HasCompactSupport η := spatialMollifierKernel_hasCompactSupport n
  have hη_int : Integrable η := hη_smooth.continuous.integrable_of_hasCompactSupport hη_cs
  have hD1_int : Integrable (fun z : Amb n ↦ ‖fderiv ℝ η z‖) :=
    (hη_c1.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport
      (hη_cs.fderiv (𝕜 := ℝ)).norm
  have hD2_cont : Continuous (fderiv ℝ (fderiv ℝ η)) :=
    (hη_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hD2_cs : HasCompactSupport (fderiv ℝ (fderiv ℝ η)) :=
    (hη_cs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hD2_int : Integrable (fun z : Amb n ↦ ‖fderiv ℝ (fderiv ℝ η) z‖) :=
    hD2_cont.norm.integrable_of_hasCompactSupport hD2_cs.norm
  refine ⟨∫ z : Amb n, ‖fderiv ℝ η z‖, ∫ z : Amb n, ‖fderiv ℝ (fderiv ℝ η) z‖,
    integral_nonneg fun _ ↦ norm_nonneg _, integral_nonneg fun _ ↦ norm_nonneg _, ?_⟩
  intro θ L h u hθ0 hL hh hu_hold
  have hu_cont : Continuous u :=
    continuous_of_holder hθ0 fun a b ↦ by simpa [Real.norm_eq_abs] using hu_hold a b
  have hconv : spatialMollify h u =
      (scaledMollifierKernel n h) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u :=
    spatialMollify_eq_convolution hh u
  have hkh_smooth : ContDiff ℝ (⊤ : ℕ∞) (scaledMollifierKernel n h) :=
    scaledMollifierKernel_contDiff
  have hkh_cs : HasCompactSupport (scaledMollifierKernel n h) :=
    scaledMollifierKernel_hasCompactSupport hh
  have hw_smooth : ContDiff ℝ (⊤ : ℕ∞) (spatialMollify h u) := by
    rw [hconv]
    exact hkh_cs.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hkh_smooth hu_cont.locallyIntegrable
  have harg : ∀ x : Amb n, Continuous (fun z : Amb n ↦ x - h • z) := fun x ↦
    continuous_const.sub (continuous_id.const_smul h)
  have hint_u : ∀ x : Amb n, Integrable (fun z : Amb n ↦ u (x - h • z) * η z) := fun x ↦
    ((hu_cont.comp (harg x)).mul hη_smooth.continuous).integrable_of_hasCompactSupport
      hη_cs.mul_left
  have happrox : ∀ x : Amb n, |spatialMollify h u x - u x| ≤ L * h ^ θ := by
    intro x
    have hsub : spatialMollify h u x - u x = ∫ z : Amb n, (u (x - h • z) - u x) * η z := by
      have h1 : u x = ∫ z : Amb n, u x * η z := by
        rw [integral_const_mul, integral_spatialMollifierKernel, mul_one]
      conv_lhs => rw [spatialMollify, h1]
      rw [← integral_sub (hint_u x) (hη_int.const_mul (u x))]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
    rw [hsub, ← Real.norm_eq_abs]
    calc ‖∫ z : Amb n, (u (x - h • z) - u x) * η z‖
        ≤ ∫ z : Amb n, (L * h ^ θ) * η z := by
          refine norm_integral_le_of_norm_le (hη_int.const_mul _)
            (Eventually.of_forall fun z ↦ ?_)
          by_cases hz : z ∈ tsupport η
          · have hz_norm : ‖z‖ ≤ 1 := by
              have := tsupport_spatialMollifierKernel_subset n hz
              rwa [mem_closedBall, dist_zero_right] at this
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spatialMollifierKernel_nonneg z)]
            refine mul_le_mul_of_nonneg_right ?_ (spatialMollifierKernel_nonneg z)
            have hdist : ‖(x - h • z) - x‖ ≤ h := by
              rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
              simpa [mul_one] using mul_le_mul_of_nonneg_left hz_norm hh.le
            exact (hu_hold _ _).trans
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (norm_nonneg _) hdist hθ0.le) hL)
          · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero, norm_zero]
      _ = L * h ^ θ := by rw [integral_const_mul, integral_spatialMollifierKernel, mul_one]
  have hhold_w : ∀ x y : Amb n, |spatialMollify h u x - spatialMollify h u y| ≤
      L * ‖x - y‖ ^ θ := by
    intro x y
    rw [spatialMollify, spatialMollify, ← integral_sub (hint_u x) (hint_u y),
      ← Real.norm_eq_abs]
    calc ‖∫ z : Amb n, (u (x - h • z) * η z - u (y - h • z) * η z)‖
        ≤ ∫ z : Amb n, (L * ‖x - y‖ ^ θ) * η z := by
          refine norm_integral_le_of_norm_le (hη_int.const_mul _)
            (Eventually.of_forall fun z ↦ ?_)
          rw [← sub_mul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (spatialMollifierKernel_nonneg z)]
          refine mul_le_mul_of_nonneg_right ?_ (spatialMollifierKernel_nonneg z)
          have heq : (x - h • z) - (y - h • z) = x - y := by abel
          simpa [heq] using hu_hold (x - h • z) (y - h • z)
      _ = L * ‖x - y‖ ^ θ := by
        rw [integral_const_mul, integral_spatialMollifierKernel, mul_one]
  have hfd1_eq : ∀ x v : Amb n,
      fderiv ℝ (spatialMollify h u) x v =
        h⁻¹ * ∫ z : Amb n, fderiv ℝ η z v * (u (x - h • z) - u x) := by
    intro x v
    have hflip : spatialMollify h u =
        u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] scaledMollifierKernel n h := by
      rw [hconv, convolution_flip]
    rw [hflip, hkh_cs.fderiv_convolution_right_apply _ hu_cont.locallyIntegrable
      (hkh_smooth.of_le (by norm_num)) x v, convolution_def]
    simp only [flip_apply, lsmul_apply, smul_eq_mul]
    have hsub_chg : ∫ y : Amb n, fderiv ℝ (scaledMollifierKernel n h) (x - y) v * u y =
        ∫ w : Amb n, fderiv ℝ (scaledMollifierKernel n h) w v * u (x - w) := by
      have := integral_sub_left_eq_self
        (fun w : Amb n ↦ fderiv ℝ (scaledMollifierKernel n h) w v * u (x - w)) volume x
      simpa [sub_sub_cancel] using this
    rw [hsub_chg]
    have hscale_chg : ∫ w : Amb n, fderiv ℝ (scaledMollifierKernel n h) w v * u (x - w) =
        h⁻¹ * ∫ z : Amb n, fderiv ℝ η z v * u (x - h • z) := by
      let g : Amb n → ℝ := fun w ↦ fderiv ℝ (scaledMollifierKernel n h) w v * u (x - w)
      have hc := Measure.integral_comp_smul_of_nonneg (hR := hh.le) volume g h
      rw [finrank_euclideanSpace_fin, smul_eq_mul] at hc
      have h1 : ∫ w : Amb n, g w = h ^ n * ∫ z : Amb n, g (h • z) := by
        rw [hc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hh.ne'), one_mul]
      rw [show (∫ w : Amb n, fderiv ℝ (scaledMollifierKernel n h) w v * u (x - w)) =
        ∫ w : Amb n, g w from rfl, h1, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [g]
      rw [fderiv_scaledMollifierKernel_apply, inv_smul_smul₀ hh.ne']
      have hpow : h ^ n ≠ 0 := pow_ne_zero n hh.ne'
      field_simp [hpow]
      dsimp only [η]
      ring
    rw [hscale_chg]
    congr 1
    have hzero := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
      hη_c1 hη_cs v
    have hint1 : Integrable (fun z : Amb n ↦ fderiv ℝ η z v * u (x - h • z)) := by
      have hc : Continuous (fun z : Amb n ↦ fderiv ℝ η z v * u (x - h • z)) :=
        ((hη_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          (hu_cont.comp (harg x))
      exact hc.integrable_of_hasCompactSupport
        (hη_cs.fderiv_apply (𝕜 := ℝ) v).mul_right
    have hint2 : Integrable (fun z : Amb n ↦ fderiv ℝ η z v * u x) :=
      (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hη_c1 hη_cs v).mul_const (u x)
    have hsub_int : ∫ z : Amb n, fderiv ℝ η z v * (u (x - h • z) - u x) =
        (∫ z : Amb n, fderiv ℝ η z v * u (x - h • z)) -
          (∫ z : Amb n, fderiv ℝ η z v) * u x := by
      simp_rw [mul_sub]
      rw [integral_sub hint1 hint2, integral_mul_const]
    rw [hsub_int, hzero, zero_mul, sub_zero]
  have hfd1_bd : ∀ x : Amb n, ‖fderiv ℝ (spatialMollify h u) x‖ ≤
      (∫ z : Amb n, ‖fderiv ℝ η z‖) * L * h ^ (θ - 1) := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hL)
        (Real.rpow_nonneg hh.le _)) fun v ↦ ?_
    rw [hfd1_eq x v, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hh), ← Real.norm_eq_abs]
    calc h⁻¹ * ‖∫ z : Amb n, fderiv ℝ η z v * (u (x - h • z) - u x)‖
        ≤ h⁻¹ * ∫ z : Amb n, ‖fderiv ℝ η z‖ * (‖v‖ * (L * h ^ θ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh.le)
          refine norm_integral_le_of_norm_le (hD1_int.mul_const _)
            (Eventually.of_forall fun z ↦ ?_)
          by_cases hz : z ∈ tsupport η
          · have hz_norm : ‖z‖ ≤ 1 := by
              have := tsupport_spatialMollifierKernel_subset n hz
              rwa [mem_closedBall, dist_zero_right] at this
            rw [Real.norm_eq_abs, abs_mul]
            have hdist : ‖(x - h • z) - x‖ ≤ h := by
              rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
              simpa [mul_one] using mul_le_mul_of_nonneg_left hz_norm hh.le
            have hu_diff : |u (x - h • z) - u x| ≤ L * h ^ θ :=
              (hu_hold _ _).trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (norm_nonneg _) hdist hθ0.le) hL)
            have hfd_le : |fderiv ℝ η z v| ≤ ‖fderiv ℝ η z‖ * ‖v‖ := by
              simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ η z) v
            calc |fderiv ℝ η z v| * |u (x - h • z) - u x|
                ≤ (‖fderiv ℝ η z‖ * ‖v‖) * (L * h ^ θ) :=
                  mul_le_mul hfd_le hu_diff (abs_nonneg _) (by positivity)
              _ = ‖fderiv ℝ η z‖ * (‖v‖ * (L * h ^ θ)) := by ring
          · have h0 : fderiv ℝ η z = 0 := fderiv_of_notMem_tsupport ℝ hz
            simp [h0]
      _ = (∫ z : Amb n, ‖fderiv ℝ η z‖) * L * h ^ (θ - 1) * ‖v‖ := by
          rw [integral_mul_const, Real.rpow_sub hh, Real.rpow_one]
          field_simp [hh.ne']
  have hfd2_eq : ∀ x v w : Amb n,
      fderiv ℝ (fderiv ℝ (spatialMollify h u)) x v w =
        (h⁻¹ * h⁻¹) * ∫ z : Amb n, fderiv ℝ (fderiv ℝ η) z v w * u (x - h • z) := by
    intro x v w
    have hw2 : ContDiff ℝ 2 (spatialMollify h u) := hw_smooth.of_le (by norm_num)
    have hdiff_fdw : DifferentiableAt ℝ (fderiv ℝ (spatialMollify h u)) x :=
      (hw2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hclm : fderiv ℝ (fderiv ℝ (spatialMollify h u)) x v w =
        fderiv ℝ (fun y ↦ fderiv ℝ (spatialMollify h u) y w) x v := by
      have hc : HasFDerivAt (fun y ↦ fderiv ℝ (spatialMollify h u) y w)
          ((ContinuousLinearMap.apply ℝ ℝ w).comp
            (fderiv ℝ (fderiv ℝ (spatialMollify h u)) x)) x :=
        (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hdiff_fdw.hasFDerivAt
      rw [hc.fderiv]; rfl
    rw [hclm]
    have hflip : spatialMollify h u =
        u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] scaledMollifierKernel n h := by
      rw [hconv, convolution_flip]
    rw [hflip, hkh_cs.fderiv_fderiv_convolution_right_apply _ hu_cont.locallyIntegrable
      (hkh_smooth.of_le (by norm_num)) x v w, convolution_def]
    simp only [flip_apply, lsmul_apply, smul_eq_mul]
    have hsub_chg : ∫ y : Amb n,
          fderiv ℝ (fun z ↦ fderiv ℝ (scaledMollifierKernel n h) z w) (x - y) v * u y =
        ∫ q : Amb n,
          fderiv ℝ (fun z ↦ fderiv ℝ (scaledMollifierKernel n h) z w) q v * u (x - q) := by
      have := integral_sub_left_eq_self
        (fun q : Amb n ↦
          fderiv ℝ (fun z ↦ fderiv ℝ (scaledMollifierKernel n h) z w) q v *
            u (x - q)) volume x
      simpa [sub_sub_cancel] using this
    rw [hsub_chg]
    let g : Amb n → ℝ := fun q ↦
      fderiv ℝ (fun z ↦ fderiv ℝ (scaledMollifierKernel n h) z w) q v * u (x - q)
    have hc := Measure.integral_comp_smul_of_nonneg (hR := hh.le) volume g h
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hc
    have h1 : ∫ q : Amb n, g q = h ^ n * ∫ z : Amb n, g (h • z) := by
      rw [hc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hh.ne'), one_mul]
    rw [show (∫ q : Amb n,
        fderiv ℝ (fun z ↦ fderiv ℝ (scaledMollifierKernel n h) z w) q v * u (x - q)) =
      ∫ q : Amb n, g q from rfl, h1, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [g]
    rw [fderiv_fderiv_scaledMollifierKernel_apply, inv_smul_smul₀ hh.ne']
    have hpow : h ^ n ≠ 0 := pow_ne_zero n hh.ne'
    field_simp [hpow]
    dsimp only [η]
    ring
  have hint_D2u : ∀ x v w : Amb n,
      Integrable (fun z : Amb n ↦ fderiv ℝ (fderiv ℝ η) z v w * u (x - h • z)) := by
    intro x v w
    have hc : Continuous (fun z : Amb n ↦ fderiv ℝ (fderiv ℝ η) z v w * u (x - h • z)) :=
      ((hD2_cont.clm_apply continuous_const).clm_apply continuous_const).mul
        (hu_cont.comp (harg x))
    have hcs : HasCompactSupport (fun z : Amb n ↦ fderiv ℝ (fderiv ℝ η) z v w) :=
      hD2_cs.mono fun z hz ↦ by
        simp only [Function.mem_support, ne_eq] at hz ⊢
        intro h0; exact hz (by rw [h0, zero_apply, zero_apply])
    exact hc.integrable_of_hasCompactSupport hcs.mul_right
  have hD2_zero : ∀ v w : Amb n, ∫ z : Amb n, fderiv ℝ (fderiv ℝ η) z v w = 0 := by
    intro v w
    have hfw : ContDiff ℝ 1 (fun z : Amb n ↦ fderiv ℝ η z w) :=
      (hη_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hcw : HasCompactSupport (fun z : Amb n ↦ fderiv ℝ η z w) :=
      hη_cs.fderiv_apply (𝕜 := ℝ) w
    have hpt : ∀ z : Amb n,
        fderiv ℝ (fderiv ℝ η) z v w =
          fderiv ℝ (fun y ↦ fderiv ℝ η y w) z v := fun z ↦ by
      have hdiff : DifferentiableAt ℝ (fderiv ℝ η) z :=
        (hη_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
      have hc : HasFDerivAt (fun y ↦ fderiv ℝ η y w)
          ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ η) z)) z :=
        (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z hdiff.hasFDerivAt
      rw [hc.fderiv]; rfl
    simp_rw [hpt]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) hfw hcw v
  have hfd2_bd : ∀ x : Amb n, ‖fderiv ℝ (fderiv ℝ (spatialMollify h u)) x‖ ≤
      (∫ z : Amb n, ‖fderiv ℝ (fderiv ℝ η) z‖) * L * h ^ (θ - 2) := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hL)
        (Real.rpow_nonneg hh.le _)) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hL)
        (Real.rpow_nonneg hh.le _)) (norm_nonneg v)) fun w ↦ ?_
    have hsub_int : ∫ z : Amb n, fderiv ℝ (fderiv ℝ η) z v w * u (x - h • z) =
        ∫ z : Amb n, fderiv ℝ (fderiv ℝ η) z v w * (u (x - h • z) - u x) := by
      have hcs : HasCompactSupport (fun z : Amb n ↦ fderiv ℝ (fderiv ℝ η) z v w) :=
        hD2_cs.mono fun z hz ↦ by
          simp only [Function.mem_support, ne_eq] at hz ⊢
          intro h0; exact hz (by rw [h0, zero_apply, zero_apply])
      have hint2 : Integrable (fun z : Amb n ↦ fderiv ℝ (fderiv ℝ η) z v w * u x) :=
        (((hD2_cont.clm_apply continuous_const).clm_apply
          continuous_const).integrable_of_hasCompactSupport
          hcs).mul_const (u x)
      have hrew : ∫ z : Amb n, fderiv ℝ (fderiv ℝ η) z v w * (u (x - h • z) - u x) =
          (∫ z : Amb n, fderiv ℝ (fderiv ℝ η) z v w * u (x - h • z)) -
            (∫ z : Amb n, fderiv ℝ (fderiv ℝ η) z v w) * u x := by
        simp_rw [mul_sub]
        rw [integral_sub (hint_D2u x v w) hint2, integral_mul_const]
      rw [hrew, hD2_zero v w, zero_mul, sub_zero]
    rw [hfd2_eq x v w, hsub_int, Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos (inv_pos.mpr hh) (inv_pos.mpr hh)), ← Real.norm_eq_abs]
    calc (h⁻¹ * h⁻¹) *
          ‖∫ z : Amb n, fderiv ℝ (fderiv ℝ η) z v w * (u (x - h • z) - u x)‖
        ≤ (h⁻¹ * h⁻¹) * ∫ z : Amb n,
            ‖fderiv ℝ (fderiv ℝ η) z‖ * (‖v‖ * ‖w‖ * (L * h ^ θ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine norm_integral_le_of_norm_le (hD2_int.mul_const _)
            (Eventually.of_forall fun z ↦ ?_)
          by_cases hz : z ∈ tsupport η
          · have hz_norm : ‖z‖ ≤ 1 := by
              have := tsupport_spatialMollifierKernel_subset n hz
              rwa [mem_closedBall, dist_zero_right] at this
            rw [Real.norm_eq_abs, abs_mul]
            have hdist : ‖(x - h • z) - x‖ ≤ h := by
              rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
              simpa [mul_one] using mul_le_mul_of_nonneg_left hz_norm hh.le
            have hu_diff : |u (x - h • z) - u x| ≤ L * h ^ θ :=
              (hu_hold _ _).trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (norm_nonneg _) hdist hθ0.le) hL)
            have hd2_le : |fderiv ℝ (fderiv ℝ η) z v w| ≤
                ‖fderiv ℝ (fderiv ℝ η) z‖ * ‖v‖ * ‖w‖ := by
              calc |fderiv ℝ (fderiv ℝ η) z v w|
                  = ‖fderiv ℝ (fderiv ℝ η) z v w‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖fderiv ℝ (fderiv ℝ η) z v‖ * ‖w‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ (‖fderiv ℝ (fderiv ℝ η) z‖ * ‖v‖) * ‖w‖ :=
                    mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
                      (norm_nonneg _)
            calc |fderiv ℝ (fderiv ℝ η) z v w| * |u (x - h • z) - u x|
                ≤ (‖fderiv ℝ (fderiv ℝ η) z‖ * ‖v‖ * ‖w‖) * (L * h ^ θ) :=
                  mul_le_mul hd2_le hu_diff (abs_nonneg _) (by positivity)
              _ = ‖fderiv ℝ (fderiv ℝ η) z‖ * (‖v‖ * ‖w‖ * (L * h ^ θ)) := by ring
          · have h0 : fderiv ℝ (fderiv ℝ η) z = 0 :=
              fderiv_of_notMem_tsupport ℝ fun hmem ↦ hz (tsupport_fderiv_subset ℝ hmem)
            simp [h0]
      _ = (∫ z : Amb n, ‖fderiv ℝ (fderiv ℝ η) z‖) * L * h ^ (θ - 2) *
            ‖v‖ * ‖w‖ := by
          rw [integral_mul_const, Real.rpow_sub hh,
            show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          field_simp [hh.ne']
  have hfd2_hold : ∀ x y : Amb n,
      ‖fderiv ℝ (fderiv ℝ (spatialMollify h u)) x -
          fderiv ℝ (fderiv ℝ (spatialMollify h u)) y‖ ≤
        ((∫ z : Amb n, ‖fderiv ℝ (fderiv ℝ η) z‖) * L * h⁻¹ ^ 2) *
          ‖x - y‖ ^ θ := by
    intro x y
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hL)
        (sq_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) θ)) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hL)
        (sq_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) θ)) (norm_nonneg v)) fun w ↦ ?_
    rw [sub_apply, sub_apply, hfd2_eq x v w, hfd2_eq y v w, ← mul_sub,
      ← integral_sub (hint_D2u x v w) (hint_D2u y v w), Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos (inv_pos.mpr hh) (inv_pos.mpr hh)), ← Real.norm_eq_abs]
    calc (h⁻¹ * h⁻¹) * ‖∫ z : Amb n, (fderiv ℝ (fderiv ℝ η) z v w * u (x - h • z) -
            fderiv ℝ (fderiv ℝ η) z v w * u (y - h • z))‖
        ≤ (h⁻¹ * h⁻¹) * ∫ z : Amb n,
            ‖fderiv ℝ (fderiv ℝ η) z‖ * (‖v‖ * ‖w‖ * (L * ‖x - y‖ ^ θ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine norm_integral_le_of_norm_le (hD2_int.mul_const _)
            (Eventually.of_forall fun z ↦ ?_)
          rw [← mul_sub, Real.norm_eq_abs, abs_mul]
          have heq : (x - h • z) - (y - h • z) = x - y := by abel
          have hu_diff : |u (x - h • z) - u (y - h • z)| ≤ L * ‖x - y‖ ^ θ := by
            simpa [heq] using hu_hold (x - h • z) (y - h • z)
          have hd2_le : |fderiv ℝ (fderiv ℝ η) z v w| ≤
              ‖fderiv ℝ (fderiv ℝ η) z‖ * ‖v‖ * ‖w‖ := by
            calc |fderiv ℝ (fderiv ℝ η) z v w|
                = ‖fderiv ℝ (fderiv ℝ η) z v w‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ (fderiv ℝ η) z v‖ * ‖w‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ (‖fderiv ℝ (fderiv ℝ η) z‖ * ‖v‖) * ‖w‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
                    (norm_nonneg _)
          calc |fderiv ℝ (fderiv ℝ η) z v w| * |u (x - h • z) - u (y - h • z)|
              ≤ (‖fderiv ℝ (fderiv ℝ η) z‖ * ‖v‖ * ‖w‖) *
                  (L * ‖x - y‖ ^ θ) :=
                mul_le_mul hd2_le hu_diff (abs_nonneg _) (by positivity)
            _ = ‖fderiv ℝ (fderiv ℝ η) z‖ *
                  (‖v‖ * ‖w‖ * (L * ‖x - y‖ ^ θ)) := by ring
      _ = (∫ z : Amb n, ‖fderiv ℝ (fderiv ℝ η) z‖) * L * h⁻¹ ^ 2 *
            ‖x - y‖ ^ θ * ‖v‖ * ‖w‖ := by
          rw [integral_mul_const]; ring
  exact ⟨hw_smooth, happrox, hhold_w, hfd1_bd, hfd2_bd, hfd2_hold⟩

end SpatialMollifier

end TauCeti.PDE

end
