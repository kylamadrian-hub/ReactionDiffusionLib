/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.GreenOp
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ModelOperator
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import ReactionDiffusionLib.Krylov.Ch02_Parabolic.Lemma2_2_11i
import ReactionDiffusionLib.Krylov.Ch02_Parabolic.DensityC012W12p
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_2_11Bound
import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_1_1Aux
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Krylov, Lemma 2.2.11 (ii): passage to the limit

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §2, proof of Lemma 2.2.11 (ii), p. 55: "By (i) both parts of (8) are continuous
`𝓛_p(ℝ^{d+1}_T)`-valued functions on `W^{1,2}_p(ℝ^{d+1}_T)`. Therefore, (8) follows from the fact
that it holds on `C_0^{1,2}(ℝ^{d+1}_T)` by Remark 1.3 and `C_0^{1,2}(ℝ^{d+1}_T)` is dense in
`W^{1,2}_p(ℝ^{d+1}_T)`."

This file proves the passage to the limit: `lemma_2_2_11_ii_of_smooth` derives (8) for every
`u ∈ W^{1,2}_p(ℝ^{d+1}_T)` from (8) for `C_0^{1,2}` functions (taken as a hypothesis), using the
density theorem (p. 51) and part (i). Linearity of `𝒢_λ` holds almost
everywhere, where the double integrals converge absolutely (`greenOp_sub_ae`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Chapter 2, §2, p. 51 and Lemma 2.2.11.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Lemma2211

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ}

/-- Where the double integral (6) converges absolutely, `𝒢_λ g` is the integral over the
product. -/
theorem greenOp_eq_integral_prod {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    {g : ℝ × (Fin d → ℝ) → ℂ} {z : ℝ × (Fin d → ℝ)}
    (hint : Integrable (fun q : ℝ × (Fin d → ℝ) => (Real.exp (-(lam * q.1)) : ℂ) *
        (g (z.1 + q.1, z.2 - q.2) * (heatKernelP a z.1 (z.1 + q.1) q.2 : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ)))) :
    greenOp a lam g z = ∫ q, (Real.exp (-(lam * q.1)) : ℂ) *
        (g (z.1 + q.1, z.2 - q.2) * (heatKernelP a z.1 (z.1 + q.1) q.2 : ℂ))
      ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin d → ℝ))) := by
  rw [integral_prod _ hint]
  unfold greenOp
  congr 1
  funext r
  rw [← integral_const_mul]

/-- Linearity of `𝒢_λ` on `𝓛_p(ℝ^{d+1}_T)`, almost everywhere in `ℝ^{d+1}_T`. -/
theorem greenOp_sub_ae (d : ℕ) {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p < ⊤)
    (T : WithBot ℝ) {f g : ℝ × (Fin d → ℝ) → ℂ}
    (hf : MemLp f p (volume.restrict (halfSpace d T)))
    (hg : MemLp g p (volume.restrict (halfSpace d T))) :
    ∀ᵐ z ∂(volume.restrict (halfSpace d T)),
      greenOp a lam (f - g) z = greenOp a lam f z - greenOp a lam g z := by
  filter_upwards [(krylov_lemma_2_2_11_i d hκ ha hlam hp hp' T f hf).1,
    (krylov_lemma_2_2_11_i d hκ ha hlam hp hp' T g hg).1,
    (krylov_lemma_2_2_11_i d hκ ha hlam hp hp' T (f - g) (hf.sub hg)).1] with z h1 h2 h3
  rw [greenOp_eq_integral_prod h1, greenOp_eq_integral_prod h2, greenOp_eq_integral_prod h3,
    ← integral_sub h1 h2]
  congr 1
  funext q
  simp only [Pi.sub_apply]
  ring

/-- The coefficients `a^{ij}(t)`, as complex functions of `(t, x)`, are a.e. strongly measurable
for every measure `μ ≤ volume`. -/
private theorem aestronglyMeasurable_coeff_of_le {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (μ : Measure (ℝ × (Fin d → ℝ))) (hμ : μ ≤ volume) (i j : Fin d) :
    AEStronglyMeasurable (fun z : ℝ × (Fin d → ℝ) => (a z.1 i j : ℂ)) μ := by
  have h : AEMeasurable (fun z : ℝ × (Fin d → ℝ) => a z.1 i j)
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
    (ha.1 i j).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  rw [← Measure.volume_eq_prod] at h
  exact (Complex.measurable_ofReal.comp_aemeasurable (h.mono_measure hμ)).aestronglyMeasurable

/-- `‖Lw‖_p ≤ κ⁻¹ Σ_{i,j} ‖w_{ij}‖_p`. -/
theorem eLpNorm_modelOp_le {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {μ : Measure (ℝ × (Fin d → ℝ))} (hμ : μ ≤ volume) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {w : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hw : ∀ i j, AEStronglyMeasurable (w i j) μ) :
    eLpNorm (modelOp a w) p μ ≤ ∑ i, ∑ j, ENNReal.ofReal κ⁻¹ * eLpNorm (w i j) p μ := by
  have hm : ∀ i j, AEStronglyMeasurable (fun z => (a z.1 i j : ℂ) * w i j z) μ :=
    fun i j => (aestronglyMeasurable_coeff_of_le ha μ hμ i j).mul (hw i j)
  have heq : modelOp a w = ∑ i, ∑ j, fun z => (a z.1 i j : ℂ) * w i j z := by
    funext z
    simp [modelOp, Finset.sum_apply]
  rw [heq]
  refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun j _ => ?_)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm i j) (Eventually.of_forall fun z => ?_) p
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ha.abs_entry_le hκ z.1 i j) (norm_nonneg _)

/-- `L v − L w = L (v − w)`, as functions. -/
private theorem modelOp_sub_modelOp (a : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (v w : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    modelOp a v - modelOp a w = modelOp a (v - w) := by
  funext z
  simp [modelOp, mul_sub, Finset.sum_sub_distrib]

/-- `‖(λv − Lv − v_t) − (λu − Lu − u_t)‖_p ≤ λ‖v − u‖_p + κ⁻¹ Σ ‖v_{ij} − u_{ij}‖_p +
‖v_t − u_t‖_p`. -/
theorem eLpNorm_rhs_sub_le {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam) {μ : Measure (ℝ × (Fin d → ℝ))}
    (hμ : μ ≤ volume) {p : ℝ≥0∞} (hp : 1 ≤ p) {u ut v vt : ℝ × (Fin d → ℝ) → ℂ}
    {uxx vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (h2 : ∀ i j, AEStronglyMeasurable (vxx i j - uxx i j) μ) :
    eLpNorm ((fun z => (lam : ℂ) * v z - modelOp a vxx z - vt z) -
        fun z => (lam : ℂ) * u z - modelOp a uxx z - ut z) p μ ≤
      ENNReal.ofReal lam * eLpNorm (v - u) p μ +
        ∑ i, ∑ j, ENNReal.ofReal κ⁻¹ * eLpNorm (vxx i j - uxx i j) p μ +
        eLpNorm (vt - ut) p μ := by
  have heq : ((fun z => (lam : ℂ) * v z - modelOp a vxx z - vt z) -
        fun z => (lam : ℂ) * u z - modelOp a uxx z - ut z) =
      (lam : ℂ) • (v - u) - modelOp a (vxx - uxx) - (vt - ut) := by
    rw [← modelOp_sub_modelOp]
    funext z
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hw : ∀ i j, AEStronglyMeasurable ((vxx - uxx) i j) μ := h2
  rw [heq]
  refine (eLpNorm_sub_le hp).trans (add_le_add ?_ le_rfl)
  refine (eLpNorm_sub_le hp).trans (add_le_add ?_ ?_)
  · rw [eLpNorm_const_smul]
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  · exact eLpNorm_modelOp_le hκ ha hμ hp hw

/-- **Passage to the limit in Krylov, Lemma 2.2.11 (ii) (p. 55).** If (8) holds almost
everywhere for every `C_0^{1,2}(ℝ̄^{d+1}_T)` function, it holds for every
`u ∈ W^{1,2}_p(ℝ^{d+1}_T)`. -/
theorem lemma_2_2_11_ii_of_smooth (d : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p < ⊤) (T : WithBot ℝ)
    (hsmooth : ∀ (v vt : ℝ × (Fin d → ℝ) → ℂ) (vx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsC12BarWitness (halfSpace d T) v vt vx vxx →
      (∃ R : ℝ, ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → v z = 0) →
      v =ᵐ[volume.restrict (halfSpace d T)]
        greenOp a lam (fun z => (lam : ℂ) * v z - modelOp a vxx z - vt z))
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx) :
    u =ᵐ[volume.restrict (halfSpace d T)]
      greenOp a lam (fun z => (lam : ℂ) * u z - modelOp a uxx z - ut z) := by
  set μ := volume.restrict (halfSpace d T) with hμdef
  have hμ : μ ≤ volume := Measure.restrict_le_self
  have hH : MeasurableSet (halfSpace d T) := measurableSet_halfSpace d T
  set f : ℝ × (Fin d → ℝ) → ℂ := fun z => (lam : ℂ) * u z - modelOp a uxx z - ut z with hfdef
  have hLu : MemLp (modelOp a uxx) p μ := by
    refine (eLpNorm_modelOp_le hκ ha hμ hp fun i j =>
      (hu.2.2.2.1 i j).aestronglyMeasurable).trans_lt ?_
    exact ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu.2.2.2.1 i j)
  have hf : MemLp f p μ := ((hu.1.const_mul (lam : ℂ)).sub hLu).sub hu.2.1
  have hGf := krylov_lemma_2_2_11_i d hκ ha hlam hp hp' T f hf
  set K : ℝ≥0∞ := 1 + ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal lam + ENNReal.ofReal κ⁻¹ + 1)
    with hK
  have hKt : K ≠ ⊤ := by simp [hK, ENNReal.mul_eq_top]
  -- the key estimate: `‖u − 𝒢_λ f‖_p ≤ K ε` for every `ε > 0`
  have key : ∀ ε : ℝ, 0 < ε →
      eLpNorm (u - greenOp a lam f) p μ ≤ K * ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨v, vt, vx, vxx, hv, hvR, hS⟩ :=
      krylov_density_C012_W12p d T hp hp' u ut ux uxx hu hε
    set S := eLpNorm (v - u) p μ + eLpNorm (vt - ut) p μ + ∑ i, eLpNorm (vx i - ux i) p μ +
      ∑ i, ∑ j, eLpNorm (vxx i j - uxx i j) p μ with hSdef
    have hcont : ∀ g : ℝ × (Fin d → ℝ) → ℂ, IsBddContExtendsToClosure (halfSpace d T) g →
        AEStronglyMeasurable g μ := fun g hg => hg.2.1.aestronglyMeasurable hH
    have h2 : ∀ i j, AEStronglyMeasurable (vxx i j - uxx i j) μ :=
      fun i j => (hcont _ (hv.2.2.2.2.2.2 i j)).sub (hu.2.2.2.1 i j).aestronglyMeasurable
    set fv : ℝ × (Fin d → ℝ) → ℂ := fun z => (lam : ℂ) * v z - modelOp a vxx z - vt z
      with hfvdef
    have hdiff := eLpNorm_rhs_sub_le (u := u) (ut := ut) (v := v) (vt := vt) (uxx := uxx)
      hκ ha hlam hμ hp h2
    -- `‖fv − f‖_p ≤ (λ + κ⁻¹ + 1) S`
    have hS1 : eLpNorm (v - u) p μ ≤ S := by
      rw [hSdef]; exact le_add_right (le_add_right (le_add_right le_rfl))
    have hS2 : eLpNorm (vt - ut) p μ ≤ S := by
      rw [hSdef]; exact le_add_right (le_add_right (le_add_left le_rfl))
    have hS3 : ∑ i, ∑ j, eLpNorm (vxx i j - uxx i j) p μ ≤ S := by
      rw [hSdef]; exact le_add_left le_rfl
    have hdiff' : eLpNorm (fv - f) p μ ≤ (ENNReal.ofReal lam + ENNReal.ofReal κ⁻¹ + 1) * S := by
      refine hdiff.trans ?_
      simp only [← Finset.mul_sum]
      rw [add_mul, add_mul, one_mul]
      gcongr
    have hfvf : MemLp (fv - f) p μ :=
      hdiff'.trans_lt (ENNReal.mul_lt_top (by simp) (hS.trans ENNReal.ofReal_lt_top))
    have hfv : MemLp fv p μ := by
      have := hfvf.add hf
      simpa using this
    have hGd := (krylov_lemma_2_2_11_i d hκ ha hlam hp hp' T (fv - f) hfvf).2.2
    have hlin := greenOp_sub_ae d hκ ha hlam hp hp' T hfv hf
    have hsm := hsmooth v vt vx vxx hv hvR
    have hGfv := (krylov_lemma_2_2_11_i d hκ ha hlam hp hp' T fv hfv).2.1
    -- `u − 𝒢f = (u − v) + 𝒢(fv − f)` a.e.
    have hae : u - greenOp a lam f =ᵐ[μ] (u - v) + greenOp a lam (fv - f) := by
      filter_upwards [hlin, hsm] with z h1 h2
      simp only [Pi.sub_apply, Pi.add_apply, h1]
      rw [← h2]
      ring
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_add_le hp).trans ?_
    rw [eLpNorm_sub_comm]
    calc eLpNorm (v - u) p μ + eLpNorm (greenOp a lam (fv - f)) p μ
        ≤ S + ENNReal.ofReal lam⁻¹ * ((ENNReal.ofReal lam + ENNReal.ofReal κ⁻¹ + 1) * S) :=
          add_le_add hS1 (hGd.trans (mul_le_mul_right hdiff' _))
      _ = K * S := by rw [hK]; ring
      _ ≤ K * ENNReal.ofReal ε := mul_le_mul_right hS.le _
  have hzero : eLpNorm (u - greenOp a lam f) p μ = 0 := by
    have ht : Tendsto (fun n : ℕ => K * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hKt)
    exact le_antisymm (ge_of_tendsto' ht fun n => key _ (by positivity)) zero_le
  rw [eLpNorm_eq_zero_iff (by positivity)] at hzero
  filter_upwards [hzero] with z hz
  simpa [sub_eq_zero] using hz

end ReactionDiffusionLib.Krylov.Lemma2211

end
