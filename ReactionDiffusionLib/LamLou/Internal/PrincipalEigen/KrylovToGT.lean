/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.IsW2pSobolevOn
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Krylov's `W^2_p(Ω)` gives Gilbarg–Trudinger weak derivatives

The sealed oblique `W^{2,p}` theory (`EllipticOblique.elliptic_obliqueRobin_W2p`) produces
solutions in Krylov's class `IsW2pSobolevOn` (complex-valued, limits in `L_p(Ω)` of `C²(Ω̄)`
functions with their classical derivatives), whereas Lam–Lou's strong solutions
(`IsObliqueStrongSolution`) use the Gilbarg–Trudinger weak derivatives `HasW2pWeakDerivs`
(real-valued, integration by parts against `C_c¹`/`C_c²` test functions). This file proves that the
real part of a Krylov `W^2_p(Ω)` function has the real parts of the Krylov derivatives as GT weak
derivatives (Lam–Lou, proof of Theorem 1.3.6, p. 16: "(1.25) has a unique solution
`v ∈ ∩_{p>1} W^{2,p}(Ω)`").

## Main statements

* `setIntegral_mul_of_hasLineDeriv_eq_neg`: integration by parts on `Ω` for a function with
  coordinate-line derivatives in `Ω` only.
* `tendsto_setIntegral_mul_of_eLpNorm`: `L_p(Ω)` convergence passes to `∫_Ω F gₙ`.
* `hasW2pWeakDerivs_re_of_isW2pSobolevOn`: the bridge.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

open ReactionDiffusionLib.GilbargTrudinger ReactionDiffusionLib.EllipticOblique

variable {n : ℕ}

/-- A continuous compactly supported `F` with `tsupport F ⊆ Ω` times a function continuous on the
open set `Ω` is integrable on the whole space. -/
theorem integrable_mul_of_continuousOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F G : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F)
    (hFΩ : tsupport F ⊆ Ω) (hG : ContinuousOn G Ω) :
    Integrable (fun x => F x * G x) := by
  have h1 : IntegrableOn (fun x => F x * G x) (tsupport F) :=
    (hF.continuousOn.mul (hG.mono hFΩ)).integrableOn_compact hFc.isCompact
  refine h1.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

/-- **Integration by parts on `Ω` along a direction `e`** for a function `w` that has the
derivative `dw` along the lines `s ↦ x + s e` at the points `x ∈ Ω` only (as Krylov's `C²(Ω̄)`
approximants do), against a `C¹` test function `φ` with compact support in `Ω`:
`∫_Ω φ dw = −∫_Ω w ∂_e φ`. -/
theorem setIntegral_mul_of_hasLineDeriv_eq_neg {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) {w dw : EuclideanSpace ℝ (Fin n) → ℝ} (e : EuclideanSpace ℝ (Fin n))
    (hw : ContinuousOn w Ω) (hdw : ContinuousOn dw Ω)
    (hder : ∀ x ∈ Ω, HasDerivAt (fun s : ℝ => w (x + s • e)) (dw x) 0) :
    ∫ x in Ω, φ x * dw x = -∫ x in Ω, w x * fderiv ℝ φ x e := by
  have hφ' : Continuous fun x => fderiv ℝ φ x e :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc' : HasCompactSupport fun x => fderiv ℝ φ x e := hc.fderiv_apply (𝕜 := ℝ) e
  have hs' : tsupport (fun x => fderiv ℝ φ x e) ⊆ Ω := (tsupport_fderiv_apply_subset ℝ e).trans hs
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (f := φ) (f' := fun x => fderiv ℝ φ x e)
    (g := w) (g' := dw) (v := e)
    (integrable_mul_of_continuousOn hφ' hc' hs' hw)
    (integrable_mul_of_continuousOn hφ.continuous hc hs hdw)
    (integrable_mul_of_continuousOn hφ.continuous hc hs hw)
    (fun x _ => ((hφ.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt e)
    (fun x hx => hder x (hs hx))
  simp only [ContinuousLinearMap.mul_apply'] at key
  have h0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have h0' : ∀ x, x ∉ tsupport φ → fderiv ℝ φ x e = 0 := fun x hx => by
    rw [fderiv_of_notMem_tsupport ℝ hx]; rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [h0 x fun h => hx (hs h), zero_mul],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [h0' x fun h => hx (hs h), mul_zero], key]
  simp only [mul_comm]

/-- **`L_p(Ω)` convergence passes to `∫_Ω F gₙ`** for a continuous compactly supported `F`, on a
bounded measurable `Ω`, `p ≥ 1`. -/
theorem tendsto_setIntegral_mul_of_eLpNorm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Continuous F) (hFc : HasCompactSupport F) {g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ k, MemLp (g k) p (volume.restrict Ω))
    (hg₀ : MemLp g₀ p (volume.restrict Ω))
    (hlim : Tendsto (fun k => eLpNorm (g k - g₀) p (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in Ω, F x * g k x) atTop (𝓝 (∫ x in Ω, F x * g₀ x)) := by
  set μ := volume.restrict Ω with hμ
  have hfin : volume Ω < ∞ := hΩ.measure_lt_top
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hfin.ne
  obtain ⟨C, hC⟩ := hF.bounded_above_of_compact_support hFc
  have hFm : AEStronglyMeasurable F μ := hF.aestronglyMeasurable
  have hint : ∀ k, Integrable (fun x => F x * g k x) μ := fun k =>
    ((hg k).mono_exponent hp |> memLp_one_iff_integrable.mp).bdd_mul hFm
      (ae_of_all _ fun x => hC x)
  refine tendsto_integral_of_L1' _ (Eventually.of_forall hint) ?_
  -- `‖F (gₖ − g₀)‖_{L¹} ≤ C ‖gₖ − g₀‖_{L¹} ≤ C ‖gₖ − g₀‖_{L^p} μ(univ)^{1 − 1/p}`
  have hbound : ∀ k, eLpNorm ((fun x => F x * g k x) - fun x => F x * g₀ x) 1 μ ≤
      ENNReal.ofReal C * (eLpNorm (g k - g₀) p μ * μ univ ^ (1 / (1 : ℝ≥0∞).toReal -
        1 / p.toReal)) := by
    intro k
    have hm : AEStronglyMeasurable (g k - g₀) μ :=
      ((hg k).aestronglyMeasurable.sub hg₀.aestronglyMeasurable)
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := g k - g₀) (c := C)
      ((hFm.mul (hg k).aestronglyMeasurable).sub (hFm.mul hg₀.aestronglyMeasurable))
      (ae_of_all _ fun x => ?_) 1).trans ?_
    · change ‖F x * g k x - F x * g₀ x‖ ≤ C * ‖g k x - g₀ x‖
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
    · gcongr
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hm
  have hmu : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by
      have h1 : (1 : ℝ≥0∞).toReal = 1 := by simp
      rw [h1, sub_nonneg]
      rcases eq_or_ne p ∞ with rfl | hpt
      · simp
      · have h2 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
        simpa using one_div_le_one_div_of_le zero_lt_one h2) (measure_ne_top μ univ)
  have hup : Tendsto (fun k => ENNReal.ofReal C * (eLpNorm (g k - g₀) p μ *
      μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hlim (Or.inr hmu))
      (Or.inr (ENNReal.ofReal_ne_top (r := C)))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun _ => zero_le) hbound

/-- The real part of an `L_p` convergent sequence converges in `L_p`. -/
theorem tendsto_eLpNorm_re {μ : Measure (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {v : ℕ → EuclideanSpace ℝ (Fin n) → ℂ} {u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hv : ∀ k, AEStronglyMeasurable (v k) μ) (hu : AEStronglyMeasurable u μ)
    (h : Tendsto (fun k => eLpNorm (v k - u) p μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm ((fun x => (v k x).re) - fun x => (u x).re) p μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun k => eLpNorm_mono ((Complex.continuous_re.comp_aestronglyMeasurable (hv k)).sub
      (Complex.continuous_re.comp_aestronglyMeasurable hu)) fun x => ?_
  simp only [Pi.sub_apply, Real.norm_eq_abs, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

/-- The coordinate-line derivative of the real part. -/
theorem hasDerivAt_re_line {v : EuclideanSpace ℝ (Fin n) → ℂ} {x e : EuclideanSpace ℝ (Fin n)}
    {d : ℂ} (h : HasDerivAt (fun s : ℝ => v (x + s • e)) d 0) :
    HasDerivAt (fun s : ℝ => (v (x + s • e)).re) d.re 0 :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) h

/-- **Krylov ⇒ Gilbarg–Trudinger.** On a bounded `Ω`, if `u ∈ W^2_p(Ω)` in Krylov's sense
(`IsW2pSobolevOn`, complex-valued) with derivatives `Du`, `D2u` (`D2u i j = D_j D_i u`), `p ≥ 1`,
then `Re u ∈ W^{2,p}(Ω)` in the sense of Gilbarg–Trudinger with weak derivatives `Re Du`,
`Re D2u`. -/
theorem hasW2pWeakDerivs_re_of_isW2pSobolevOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℂ}
    {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℂ} (hu : IsW2pSobolevOn p Ω u Du D2u) :
    HasW2pWeakDerivs Ω p (fun x => (u x).re) (fun i x => (Du i x).re)
      (fun i j x => (D2u i j x).re) := by
  obtain ⟨hu0, hu1, hu2, v, vx, vxx, hC2, hvL, hv0, hv1, hv2⟩ := hu
  have hre : ∀ {f : EuclideanSpace ℝ (Fin n) → ℂ}, MemLp f p (volume.restrict Ω) →
      MemLp (fun x => (f x).re) p (volume.restrict Ω) := fun h => h.re
  -- continuity of the real parts of the approximants in `Ω`
  have hcv : ∀ k, ContinuousOn (fun x => (v k x).re) Ω := fun k =>
    Complex.continuous_re.comp_continuousOn (hC2 k).2.2.1.2.1
  have hcvx : ∀ k i, ContinuousOn (fun x => (vx k i x).re) Ω := fun k i =>
    Complex.continuous_re.comp_continuousOn ((hC2 k).2.2.2.1 i).2.1
  have hcvxx : ∀ k i j, ContinuousOn (fun x => (vxx k i j x).re) Ω := fun k i j =>
    Complex.continuous_re.comp_continuousOn ((hC2 k).2.2.2.2 i j).2.1
  -- first-order integration by parts for the approximants
  have ibp1 : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → ∀ k i, ∫ x in Ω, φ x * (vx k i x).re =
        -∫ x in Ω, (v k x).re * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    fun φ hφ hc hs k i => setIntegral_mul_of_hasLineDeriv_eq_neg hφ hc hs _ (hcv k) (hcvx k i)
      fun x hx => hasDerivAt_re_line ((hC2 k).1 i x hx)
  have ibp1' : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → ∀ k i j, ∫ x in Ω, φ x * (vxx k i j x).re =
        -∫ x in Ω, (vx k i x).re * fderiv ℝ φ x (EuclideanSpace.single j 1) :=
    fun φ hφ hc hs k i j => setIntegral_mul_of_hasLineDeriv_eq_neg hφ hc hs _ (hcvx k i)
      (hcvxx k i j) fun x hx => hasDerivAt_re_line ((hC2 k).2.1 i j x hx)
  refine ⟨hp, hre hu0, fun i => hre (hu1 i), fun i j => hre (hu2 i j), ?_, ?_⟩
  · intro φ hφ hc hs i
    have hφ' : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hc' : HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      hc.fderiv_apply (𝕜 := ℝ) _
    have hL := tendsto_setIntegral_mul_of_eLpNorm hΩ hp hφ.continuous hc
      (fun k => hre ((hvL k).2.1 i)) (hre (hu1 i)) (tendsto_eLpNorm_re
        (fun k => ((hvL k).2.1 i).aestronglyMeasurable) (hu1 i).aestronglyMeasurable (hv1 i))
    have hR := tendsto_setIntegral_mul_of_eLpNorm hΩ hp hφ' hc'
      (fun k => hre (hvL k).1) (hre hu0) (tendsto_eLpNorm_re
        (fun k => (hvL k).1.aestronglyMeasurable) hu0.aestronglyMeasurable hv0)
    have e : (fun k => -∫ x in Ω, fderiv ℝ φ x (EuclideanSpace.single i 1) * (v k x).re) =
        fun k => ∫ x in Ω, φ x * (vx k i x).re := funext fun k => by
      rw [ibp1 φ hφ hc hs k i]; simp only [mul_comm]
    have hR' := hR.neg
    rw [e] at hR'
    rw [tendsto_nhds_unique hL hR']
    simp only [mul_comm]
  · intro φ hφ hc hs i j
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)
    have hψ : ContDiff ℝ 1 ψ := (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hψc : HasCompactSupport ψ := hc.fderiv_apply (𝕜 := ℝ) _
    have hψs : tsupport ψ ⊆ Ω := (tsupport_fderiv_apply_subset ℝ _).trans hs
    have key : ∀ x, iteratedFDeriv ℝ 2 φ x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
          fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
      intro x
      have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
        ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
      rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have hψ' : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
      (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hψc' : HasCompactSupport fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
      hψc.fderiv_apply (𝕜 := ℝ) _
    -- for the approximants: `∫ φ ∂ⱼ∂ᵢv = −∫ ψ ∂ᵢv = ∫ v ∂ᵢψ`
    have e : ∀ k, ∫ x in Ω, φ x * (vxx k i j x).re =
        ∫ x in Ω, fderiv ℝ ψ x (EuclideanSpace.single i 1) * (v k x).re := fun k => by
      rw [ibp1' φ hφ1 hc hs k i j]
      have h2 := ibp1 ψ hψ hψc hψs k i
      have h3 : ∫ x in Ω, (vx k i x).re * fderiv ℝ φ x (EuclideanSpace.single j 1) =
          ∫ x in Ω, ψ x * (vx k i x).re := by simp only [ψ, mul_comm]
      rw [h3, h2, neg_neg]
      simp only [mul_comm]
    have hL := tendsto_setIntegral_mul_of_eLpNorm hΩ hp hφ.continuous hc
      (fun k => hre ((hvL k).2.2 i j)) (hre (hu2 i j)) (tendsto_eLpNorm_re
        (fun k => ((hvL k).2.2 i j).aestronglyMeasurable) (hu2 i j).aestronglyMeasurable
        (hv2 i j))
    have hR := tendsto_setIntegral_mul_of_eLpNorm hΩ hp hψ' hψc'
      (fun k => hre (hvL k).1) (hre hu0) (tendsto_eLpNorm_re
        (fun k => (hvL k).1.aestronglyMeasurable) hu0.aestronglyMeasurable hv0)
    simp only [← e] at hR
    rw [tendsto_nhds_unique hL hR]
    simp only [key, mul_comm]

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
