/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.HalfSpaceReflection
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.PDE.Regularity.Hessian.MeanOscillation
import TauCeti.Analysis.SpecificLimits.DecayIteration
import TauCeti.MeasureTheory.Function.Campanato
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Global half-space Schauder estimate for the Laplacian

This file proves the global homogeneous half-space `C^{2,α}` Schauder estimate for the Laplacian
on the upper half-space `{x ∈ ℝ^{n + 1} | 0 < x 0}` under zero Dirichlet boundary conditions,
combining `W^{2,2}` odd reflection, constant-coefficient Hessian mean-oscillation decay, Campanato
iteration, and Campanato's Hölder characterization.

## Main results

* `PaperLib.PDE.exists_holderOnWith_iteratedFDeriv_two_halfSpace_of_laplacian`: For every dimension
  `n : ℕ` and Hölder exponent `α ∈ (0, 1)`, there exists a constant `C > 0` depending only on `n`
  and `α` such that every compactly supported `C²` function `w` on the upper half-space, continuous
  up to the closure and vanishing on the boundary hyperplane `{x 0 = 0}`, with uniformly bounded
  derivatives up to order `2` and `α`-Hölder continuous Laplacian `Δ w`, satisfies
  `HolderOnWith (C * K).toNNReal α (iteratedFDeriv ℝ 2 w) (halfSpace n)`.

## References

* S. Agmon, A. Douglis, L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions. I*, Comm. Pure Appl. Math.
  12 (1959), 623–727. DOI: 10.1002/cpa.3160120405.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001. DOI: 10.1007/978-3-642-61798-0.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics 12, American Mathematical Society, 1996. DOI: 10.1090/gsm/012.

## Tags

elliptic PDE, Schauder estimate, Laplacian, half-space, Campanato space, odd reflection
-/

public section

noncomputable section

namespace PaperLib.PDE

open MeasureTheory TauCeti TauCeti.MeasureTheory Metric Set Filter Topology TopologicalSpace
  InnerProductSpace Laplacian TauCeti.PDE
open scoped NNReal ENNReal ContDiff Gradient InnerProductSpace

/-! ### Column mean oscillation and interior Campanato decay -/

/-- Evaluation of a continuous linear endomorphism of `ℝ^{n + 1}` on the `k`-th basis vector. -/
private def evalSingleCLM {n : ℕ} (k : Fin (n + 1)) :
    (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
  ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace.single k (1 : ℝ))

/-- Column-sum square mean oscillation of a matrix-valued map on a ball `ball z t`. -/
private def colOsc {n : ℕ} (H : EuclideanSpace ℝ (Fin (n + 1)) →
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (z : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), ∫ x in ball z t,
    ‖H x (EuclideanSpace.single k 1) -
      ⨍ y in ball z t, H y (EuclideanSpace.single k 1)‖ ^ 2

/-- Column-sum square mean oscillation over `ball z t ∩ halfSpace n`. -/
private def colOscH {n : ℕ} (H : EuclideanSpace ℝ (Fin (n + 1)) →
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (z : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), ∫ x in ball z t ∩ halfSpace n,
    ‖H x (EuclideanSpace.single k 1) -
      ⨍ y in ball z t ∩ halfSpace n, H y (EuclideanSpace.single k 1)‖ ^ 2

private theorem colOsc_nonneg {n : ℕ}
    (H : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (z : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) : 0 ≤ colOsc H z t :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

private theorem colOsc_congr_ae {n : ℕ}
    {H₁ H₂ : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {z : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ}
    (h : H₁ =ᵐ[volume.restrict (ball z t)] H₂) :
    colOsc H₁ z t = colOsc H₂ z t := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (fun x => H₁ x (EuclideanSpace.single k 1)) =ᵐ[volume.restrict (ball z t)]
      fun x => H₂ x (EuclideanSpace.single k 1) := h.mono fun x hx => by dsimp only; rw [hx]
  rw [average_congr hk]
  exact integral_congr_ae (hk.mono fun x hx => by dsimp only at hx ⊢; rw [hx])

private theorem setAverage_apply_single {n : ℕ}
    {H : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hH : IntegrableOn H s μ) (k : Fin (n + 1)) :
    (⨍ y in s, H y ∂μ) (EuclideanSpace.single k 1) =
      ⨍ y in s, H y (EuclideanSpace.single k 1) ∂μ := by
  rw [setAverage_eq, setAverage_eq]
  change evalSingleCLM k ((μ.real s)⁻¹ • ∫ x in s, H x ∂μ) = _
  rw [map_smul, ← (evalSingleCLM k).integral_comp_comm hH]
  rfl

private theorem colOsc_le_card_mul_opOsc {n : ℕ}
    {H : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {z : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ}
    (hH : MemLp H 2 (volume.restrict (ball z t))) :
    colOsc H z t ≤ (n + 1 : ℝ) * ∫ x in ball z t, ‖H x - ⨍ y in ball z t, H y‖ ^ 2 := by
  have hfin : volume (ball z t) ≠ ⊤ := measure_ball_lt_top.ne
  have hHint : IntegrableOn H (ball z t) volume :=
    hH.integrableOn_of_subset one_le_two subset_rfl hfin
  have hsq : IntegrableOn (fun x => ‖H x - ⨍ y in ball z t, H y‖ ^ 2) (ball z t) volume :=
    hH.integrableOn_norm_sub_sq_of_subset subset_rfl hfin _
  calc colOsc H z t
      ≤ ∑ _k : Fin (n + 1), ∫ x in ball z t, ‖H x - ⨍ y in ball z t, H y‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have havg := setAverage_apply_single hHint k
        have hHk : MemLp (fun x => H x (EuclideanSpace.single k 1)) 2
            (volume.restrict (ball z t)) :=
          (evalSingleCLM k).comp_memLp' hH
        refine setIntegral_mono_on
          (hHk.integrableOn_norm_sub_sq_of_subset subset_rfl hfin _) hsq measurableSet_ball
          fun x _ => ?_
        rw [← havg, ← sub_apply]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        exact ((H x - ⨍ y in ball z t, H y).le_opNorm _).trans (by simp)
    _ = (n + 1 : ℝ) * ∫ x in ball z t, ‖H x - ⨍ y in ball z t, H y‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private theorem opOsc_le_card_mul_colOsc {n : ℕ}
    {H : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : MeasurableSet s) (hsf : volume s ≠ ⊤)
    (hH : MemLp H 2 (volume.restrict s)) :
    ∫ x in s, ‖H x - ⨍ y in s, H y‖ ^ 2 ≤
      (n + 1 : ℝ) * ∑ k : Fin (n + 1),
        ∫ x in s, ‖H x (EuclideanSpace.single k 1) -
          ⨍ y in s, H y (EuclideanSpace.single k 1)‖ ^ 2 := by
  have hHint : IntegrableOn H s volume := hH.integrableOn_of_subset one_le_two subset_rfl hsf
  have hintk : ∀ k : Fin (n + 1),
      IntegrableOn (fun x => ‖H x (EuclideanSpace.single k 1) -
        ⨍ y in s, H y (EuclideanSpace.single k 1)‖ ^ 2) s volume := fun k =>
    ((evalSingleCLM k).comp_memLp' hH
      ).integrableOn_norm_sub_sq_of_subset subset_rfl hsf _
  rw [← integral_finsetSum _ fun k _ => hintk k, ← integral_const_mul]
  refine setIntegral_mono_on (hH.integrableOn_norm_sub_sq_of_subset subset_rfl hsf _)
    ((integrable_finsetSum _ fun k _ => hintk k).const_mul _) hs fun x _ => ?_
  have h := ContinuousLinearMap.opNorm_sq_le_card_mul_sum_norm_apply_sq_orthonormalBasis
    (H x - ⨍ y in s, H y) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, EuclideanSpace.basisFun_apply] at h
  refine h.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sub_apply, setAverage_apply_single hHint k]

private theorem colOsc_monotoneOn {n : ℕ}
    {H : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hH : MemLp H 2 (volume.restrict (ball z R))) :
    MonotoneOn (colOsc H z) (Ioc 0 R) := by
  intro s hs t ht hst
  refine Finset.sum_le_sum fun k _ => ?_
  have hHk : MemLp (fun x => H x (EuclideanSpace.single k 1)) 2
      (volume.restrict (ball z R)) :=
    (evalSingleCLM k).comp_memLp' hH
  have hsub_s : ball z s ⊆ ball z R := ball_subset_ball hs.2
  have hsub_t : ball z t ⊆ ball z R := ball_subset_ball ht.2
  have h1 := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq
    (μ := volume) (s := ball z s) measure_ball_lt_top.ne
    (hHk.integrableOn_of_subset one_le_two hsub_s measure_ball_lt_top.ne)
    (c := ⨍ y in ball z t, H y (EuclideanSpace.single k 1))
    (hHk.integrableOn_norm_sub_sq_of_subset hsub_s measure_ball_lt_top.ne _)
  refine h1.trans ?_
  exact setIntegral_mono_set
    (hHk.integrableOn_norm_sub_sq_of_subset hsub_t measure_ball_lt_top.ne _)
    (ae_of_all _ fun _ => sq_nonneg _) (ball_subset_ball hst).eventuallySubset

private theorem colOsc_sub_const_le {n : ℕ}
    {H : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {s₁ s₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hsub : s₁ ⊆ s₂)
    (hs₂ : volume s₂ ≠ ⊤) (hH : MemLp H 2 (volume.restrict s₂))
    (Q : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ k : Fin (n + 1), ∫ x in s₁,
        ‖H x (EuclideanSpace.single k 1) -
          ⨍ y in s₁, H y (EuclideanSpace.single k 1)‖ ^ 2 ≤
      ∑ k : Fin (n + 1), ∫ x in s₂,
        ‖(H x - Q) (EuclideanSpace.single k 1) -
          ⨍ y in s₂, (H y - Q) (EuclideanSpace.single k 1)‖ ^ 2 := by
  have hs₁ : volume s₁ ≠ ⊤ := ne_top_of_le_ne_top hs₂ (measure_mono hsub)
  refine Finset.sum_le_sum fun k _ => ?_
  have hHk : MemLp (fun x => H x (EuclideanSpace.single k 1)) 2 (volume.restrict s₂) :=
    (evalSingleCLM k).comp_memLp' hH
  have : IsFiniteMeasure (volume.restrict s₂) := isFiniteMeasure_restrict.2 hs₂
  have hHQk : MemLp (fun x => (H x - Q) (EuclideanSpace.single k 1)) 2 (volume.restrict s₂) :=
    hHk.sub (memLp_const _)
  let m := (⨍ y in s₂, (H y - Q) (EuclideanSpace.single k 1)) + Q (EuclideanSpace.single k 1)
  have h1 := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq
    (μ := volume) (s := s₁) hs₁
    (hHk.integrableOn_of_subset one_le_two hsub hs₁)
    (c := m) (hHk.integrableOn_norm_sub_sq_of_subset hsub hs₁ m)
  refine h1.trans ?_
  have hpt : ∀ x, ‖H x (EuclideanSpace.single k 1) - m‖ ^ 2 =
      ‖(H x - Q) (EuclideanSpace.single k 1) -
        ⨍ y in s₂, (H y - Q) (EuclideanSpace.single k 1)‖ ^ 2 := fun x => by
    congr 1
    dsimp only [m]
    simp only [sub_apply]
    rw [sub_add_eq_sub_sub_swap]
  simp_rw [hpt]
  exact setIntegral_mono_set
    (hHQk.integrableOn_norm_sub_sq_of_subset subset_rfl hs₂ _)
    (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallySubset

/-- Real measure of a ball in `ℝ^{n + 1}` scales as `volB1 * r ^ (n + 1)`. -/
private theorem volume_real_ball_eq {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ}
    (hr : 0 < r) :
    volume.real (ball z r) = volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
      r ^ (n + 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume z hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- Uniform Campanato decay of `colOsc` for any `W^{2,2}` function solving `Δ U = f` with
`|f| ≤ K * r^α` on concentric balls `ball z r` (`0 < r ≤ R`). -/
private theorem exists_colOsc_decay_of_laplacian_ae {n : ℕ} {α : ℝ≥0}
    (hα1 : α < 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        (U : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω 2 2)
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} {K : ℝ≥0},
        0 < R → ball z R ⊆ Ω →
        (∀ᵐ x ∂volume.restrict (ball z R),
          ∑ i : Fin (n + 1),
            ⟪Wkp.iteratedGradient 1 U x (EuclideanSpace.single i 1),
              EuclideanSpace.single i 1⟫_ℝ = f x) →
        (∀ r, 0 < r → r ≤ R → ∀ᵐ x ∂volume.restrict (ball z r),
          |f x| ≤ (K : ℝ) * r ^ (α : ℝ)) →
        ∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R →
          colOsc (Wkp.iteratedGradient 1 U) z ρ ≤
            C₁ * ((ρ / r) ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) *
                colOsc (Wkp.iteratedGradient 1 U) z r +
              C₂ * (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ))) := by
  let D : ℝ := 2 ^ (3 * n + 13) * ((n : ℝ) + 2) ^ 2
  let A_dec : ℝ := ((n : ℝ) + 1) ^ 4 * (4 * D)
  let volB1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hvolB1_pos : 0 < volB1 := by
    dsimp only [volB1]
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  let C₂ : ℝ := ((n : ℝ) + 1) ^ 3 * (4 * D + 2) * volB1
  have hA_nonneg : 0 ≤ A_dec := by positivity
  have hβ_lt : (n : ℝ) + 1 + 2 * (α : ℝ) < (n : ℝ) + 3 := by
    have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
    linarith
  obtain ⟨ε₀, C₁, hε₀, hC₁, hdec⟩ :=
    exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add hA_nonneg hβ_lt hβ_lt
  refine ⟨C₁, C₂, hC₁, by positivity, fun {Ω} U {f z R K} _ hball hΔ hf => ?_⟩
  have hH_R : MemLp (Wkp.iteratedGradient 1 U) 2 (volume.restrict (ball z R)) :=
    (Lp.memLp (Wkp.iteratedGradient 1 U)).mono_measure (Measure.restrict_mono hball le_rfl)
  refine hdec (by positivity) hε₀.le (colOsc_monotoneOn hH_R)
    (fun r _ => colOsc_nonneg _ _ _) ?_
  intro ρ r hρ hρr hrR
  have hr : 0 < r := hρ.trans_le hρr
  have hH_r : MemLp (Wkp.iteratedGradient 1 U) 2 (volume.restrict (ball z r)) :=
    hH_R.mono_measure (Measure.restrict_mono (ball_subset_ball hrR) le_rfl)
  have hH_ρ : MemLp (Wkp.iteratedGradient 1 U) 2 (volume.restrict (ball z ρ)) :=
    hH_r.mono_measure (Measure.restrict_mono (ball_subset_ball hρr) le_rfl)
  have hEll : UniformlyEllipticOn (ball z r)
      (fun _ => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 1 1 :=
    uniformlyEllipticOn_const_one_one (ball z r)
  have heq_r : ∀ᵐ x ∂volume.restrict (ball z r),
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j *
        ⟪Wkp.iteratedGradient 1 U x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR) hΔ] with x hx
    simpa [Matrix.one_apply] using hx
  have hmo := setIntegral_ball_norm_iteratedGradient_sub_setAverage_sq_le_add_of_sum_mul_inner_eq
    hEll U ((ball_subset_ball hrR).trans hball) heq_r hρ hρr
  simp only [div_one, Real.sqrt_one, one_pow, mul_one, one_pow] at hmo
  have hf_int : ∫ x in ball z r, f x ^ 2 ≤
      volB1 * (K : ℝ) ^ 2 * r ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) := by
    have hfm : MemLp f 2 (volume.restrict (ball z r)) := by
      have hf_meas : AEStronglyMeasurable f (volume.restrict (ball z r)) := by
        have hsum_meas : AEStronglyMeasurable (fun x => ∑ i : Fin (n + 1),
            ⟪Wkp.iteratedGradient 1 U x (EuclideanSpace.single i 1),
              EuclideanSpace.single i 1⟫_ℝ) (volume.restrict (ball z r)) := by
          refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
          have hi := ((evalSingleCLM i).comp_memLp'
            hH_r).aestronglyMeasurable
          exact hi.inner aestronglyMeasurable_const
        exact hsum_meas.congr (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR) hΔ)
      have : IsFiniteMeasure (volume.restrict (ball z r)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      exact (memLp_const ((K : ℝ) * r ^ (α : ℝ))).mono' hf_meas
        ((hf r hr hrR).mono fun x hx => by simpa [Real.norm_eq_abs] using hx)
    have hf2_int : IntegrableOn (fun x => f x ^ 2) (ball z r) volume := by
      simpa [IntegrableOn, Real.norm_eq_abs] using hfm.integrable_norm_pow two_ne_zero
    calc ∫ x in ball z r, f x ^ 2
        ≤ ∫ _x in ball z r, ((K : ℝ) * r ^ (α : ℝ)) ^ 2 := by
          refine setIntegral_mono_ae_restrict hf2_int (integrableOn_const measure_ball_lt_top.ne) ?_
          filter_upwards [hf r hr hrR] with x hx
          have hsq : |f x| ^ 2 ≤ ((K : ℝ) * r ^ (α : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hx 2
          rwa [sq_abs] at hsq
      _ = volume.real (ball z r) * ((K : ℝ) * r ^ (α : ℝ)) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]
      _ = volB1 * (K : ℝ) ^ 2 * r ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) := by
          rw [volume_real_ball_eq z hr]
          have hrpow : (r ^ (n + 1) : ℝ) * (r ^ (α : ℝ)) ^ 2 =
              r ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast (r ^ (α : ℝ)),
              ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
            push_cast
            ring_nf
          calc volB1 * r ^ (n + 1) * ((K : ℝ) * r ^ (α : ℝ)) ^ 2
              = volB1 * (K : ℝ) ^ 2 * (r ^ (n + 1) * (r ^ (α : ℝ)) ^ 2) := by ring
            _ = volB1 * (K : ℝ) ^ 2 * r ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) := by rw [hrpow]
  have hop_r := opOsc_le_card_mul_colOsc measurableSet_ball measure_ball_lt_top.ne hH_r
  have hcol_ρ := colOsc_le_card_mul_opOsc hH_ρ
  have hrpow_nat : (ρ / r) ^ (n + 3) = (ρ / r) ^ ((n : ℝ) + 3) := by
    rw [← Real.rpow_natCast]; push_cast; ring_nf
  calc colOsc (Wkp.iteratedGradient 1 U) z ρ
      ≤ ((n : ℝ) + 1) * ∫ x in ball z ρ,
          ‖Wkp.iteratedGradient 1 U x - ⨍ y in ball z ρ, Wkp.iteratedGradient 1 U y‖ ^ 2 := hcol_ρ
    _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 *
          (4 * D * (ρ / r) ^ (n + 3) *
            (∫ x in ball z r,
              ‖Wkp.iteratedGradient 1 U x - ⨍ y in ball z r, Wkp.iteratedGradient 1 U y‖ ^ 2) +
            (4 * D + 2) * ∫ x in ball z r, f x ^ 2)) := by
        gcongr
    _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 *
          (4 * D * (ρ / r) ^ (n + 3) * (((n : ℝ) + 1) * colOsc (Wkp.iteratedGradient 1 U) z r) +
            (4 * D + 2) * (volB1 * (K : ℝ) ^ 2 * r ^ ((n : ℝ) + 1 + 2 * (α : ℝ))))) := by
        gcongr
        exact hop_r
    _ = A_dec * ((ρ / r) ^ ((n : ℝ) + 3) + 0) * colOsc (Wkp.iteratedGradient 1 U) z r +
          (C₂ * (K : ℝ) ^ 2) * r ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) := by
        rw [← hrpow_nat]
        dsimp only [A_dec, C₂]
        ring

/-- Hessian and Laplacian of the quadratic polynomial `q(y) = (1/2) * c * (y 0)^2`. -/
private theorem iteratedGradientChain_one_half_sq_coordZero {n : ℕ} (c : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    iteratedGradientChain (fun x : EuclideanSpace ℝ (Fin (n + 1)) => (2⁻¹ : ℝ) * c * (x 0) ^ 2)
      1 y = (c • EuclideanSpace.proj (0 : Fin (n + 1))).smulRight (EuclideanSpace.single 0 1) := by
  let q : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x => (2⁻¹ : ℝ) * c * (x 0) ^ 2
  let p0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (n + 1))
  have hq_cd : ContDiff ℝ 2 q :=
    contDiff_const.mul (p0.contDiff.pow 2)
  have hq1 : ∀ x, fderiv ℝ q x = (c * x 0) • p0 := fun x => by
    have h1 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin (n + 1)) => p0 t ^ 2)
        ((2 * p0 x) • p0) x := by
      simpa [pow_one, mul_comm] using p0.hasFDerivAt.pow 2
    have h2 : HasFDerivAt q ((2⁻¹ * c) • ((2 * p0 x) • p0)) x :=
      h1.const_mul (2⁻¹ * c)
    rw [h2.fderiv, smul_smul]
    congr 1
    change 2⁻¹ * c * (2 * x 0) = c * x 0
    ring
  have hq2 : fderiv ℝ (fderiv ℝ q) y = (c • p0).smulRight p0 := by
    have hfun : fderiv ℝ q = fun x => (c * p0 x) • p0 := funext hq1
    rw [hfun]
    have hlin : HasFDerivAt (fun x => (c * p0 x) • p0) ((c • p0).smulRight p0) y :=
      ((c • p0).smulRight p0).hasFDerivAt
    exact hlin.fderiv
  refine ContinuousLinearMap.ext fun v => ?_
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_iteratedGradientChain_one_eq_fderiv_fderiv hq_cd.contDiffAt v w, hq2]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left, one_mul]
  change c * v 0 * w 0 = c * v 0 * w 0
  rfl

/-- Statement of uniform Campanato decay for `colOsc` on interior balls. -/
private def ColOscDecayProp (n : ℕ) (α : ℝ≥0) (C₁ C₂ : ℝ) : Prop :=
  ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (U : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω 2 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} {K : ℝ≥0},
    0 < R → ball z R ⊆ Ω →
    (∀ᵐ x ∂volume.restrict (ball z R),
      ∑ i : Fin (n + 1),
        ⟪Wkp.iteratedGradient 1 U x (EuclideanSpace.single i 1),
          EuclideanSpace.single i 1⟫_ℝ = f x) →
    (∀ r, 0 < r → r ≤ R → ∀ᵐ x ∂volume.restrict (ball z r),
      |f x| ≤ (K : ℝ) * r ^ (α : ℝ)) →
    ∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R →
      colOsc (Wkp.iteratedGradient 1 U) z ρ ≤
        C₁ * ((ρ / r) ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) *
            colOsc (Wkp.iteratedGradient 1 U) z r +
          C₂ * (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)))

/-- Boundedness of `iteratedGradientChain w 1` on any finite-measure subset of `halfSpace n` gives
`MemLp _ 2`. -/
private lemma memLp_iteratedGradientChain_one_of_bound {n : ℕ}
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {B : ℝ} {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs_meas : MeasurableSet s) (hs_sub : s ⊆ halfSpace n) (hs_fin : volume s ≠ ⊤)
    (hw : ContDiffOn ℝ 2 w (halfSpace n))
    (hbound : ∀ x ∈ halfSpace n, ‖iteratedFDeriv ℝ 2 w x‖ ≤ B) :
    MemLp (iteratedGradientChain w 1) 2 (volume.restrict s) := by
  have hcont : ContinuousOn (iteratedGradientChain w 1) (halfSpace n) := fun y hy =>
    (contDiffAt_iteratedGradientChain (hw.contDiffAt ((isOpen_halfSpace n).mem_nhds hy)) 1
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable (iteratedGradientChain w 1) (volume.restrict s) :=
    (hcont.mono hs_sub).aestronglyMeasurable hs_meas
  have hdom : MemLp (s.indicator (fun _ => B)) 2 (volume.restrict s) :=
    memLp_indicator_const 2 hs_meas.nullMeasurableSet B (Or.inr (by simpa using hs_fin))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem hs_meas] with y hy
  rw [indicator_of_mem hy, norm_iteratedGradientChain]
  exact hbound y (hs_sub hy)

/-- Almost every point in any ball has nonzero `0`-th coordinate. -/
private lemma ae_coordZero_ne_zero_ball {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    ∀ᵐ y ∂volume.restrict (ball z r), y 0 ≠ 0 := by
  have hne : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) h
    simp at this
  have hzero : volume {y : EuclideanSpace ℝ (Fin (n + 1)) | y 0 = 0} = 0 := by
    have heq : {y : EuclideanSpace ℝ (Fin (n + 1)) | y 0 = 0} =
        {y : EuclideanSpace ℝ (Fin (n + 1)) |
          ⟪y, EuclideanSpace.single (0 : Fin (n + 1)) 1⟫_ℝ = 0} := by
      ext y; simp [EuclideanSpace.inner_single_right]
    rw [heq]
    exact Measure.addHaar_setOf_inner_eq volume hne 0
  have hsub : {y : EuclideanSpace ℝ (Fin (n + 1)) | ¬ y 0 ≠ 0} ⊆
      {y : EuclideanSpace ℝ (Fin (n + 1)) | y 0 = 0} := fun y hy => by simpa using hy
  rw [ae_iff]
  exact measure_mono_null hsub
    (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hzero) bot_le)

/-- The Laplacian equals the trace of `iteratedGradientChain w 1` at a `C²` point. -/
private lemma laplacian_eq_sum_inner_iteratedGradientChain_one {n : ℕ}
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hcd : ContDiffAt ℝ 2 w y) :
    Δ w y = ∑ i : Fin (n + 1),
      ⟪iteratedGradientChain w 1 y (EuclideanSpace.single i 1),
        EuclideanSpace.single i 1⟫_ℝ := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ w) y :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) hdiff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply,
    inner_iteratedGradientChain_one_eq_fderiv_fderiv hcd,
    fderiv_clm_apply hdiff (differentiableAt_const _)]
  simp

/-- Trace of `(c • proj 0).smulRight e₀` equals `c`. -/
private lemma sum_inner_projZero_smulRight_eq {n : ℕ} (c : ℝ) :
    ∑ i : Fin (n + 1),
      ⟪((c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).smulRight
          (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)))
        (EuclideanSpace.single i (1 : ℝ)),
        EuclideanSpace.single i (1 : ℝ)⟫_ℝ = c := by
  rw [Fin.sum_univ_succ]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    inner_smul_left, RCLike.conj_to_real]
  have h0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))
      (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
    change EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) 0 = 1
    simp
  have hs : ∀ j : Fin n,
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))
        (EuclideanSpace.single j.succ (1 : ℝ)) = 0 :=
    fun j => by
      change EuclideanSpace.single (j.succ : Fin (n + 1)) (1 : ℝ) 0 = 0
      simp
  simp [h0, hs, EuclideanSpace.inner_single_left]

/-- Single-scale `r₀ ≥ ρ` boundary half-ball oscillation bound via odd reflection of `w - η q_c`. -/
private theorem colOscH_le_step_of_mem_frontier {n : ℕ} {α : ℝ≥0}
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hdec : ColOscDecayProp n α C₁ C₂)
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {R₀ B : ℝ} {K : ℝ≥0}
    (_hR₀ : 0 < R₀)
    (hw : ContDiffOn ℝ 2 w (halfSpace n)) (hcont : ContinuousOn w (closure (halfSpace n)))
    (hbdry : ∀ x ∈ frontier (halfSpace n), w x = 0)
    (hsupp : ∀ x ∈ closure (halfSpace n), x ∉ closedBall 0 R₀ → w x = 0)
    (hbound : ∀ x ∈ halfSpace n, |w x| ≤ B ∧ ‖fderiv ℝ w x‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ B)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ frontier (halfSpace n))
    {c : ℝ} (hc : ∀ y ∈ halfSpace n, |Δ w y - c| ≤ (K : ℝ) * dist y z ^ (α : ℝ))
    {ρ r₀ : ℝ} (hρ : 0 < ρ) (hr₀ρ : ρ ≤ r₀) :
    colOscH (iteratedGradientChain w 1) z ρ ≤
      C₁ * ((ρ / r₀) ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) *
        (((n : ℝ) + 1) * (2 * B ^ 2 *
          volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀) +
          2 * |c| ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
            r₀ ^ (n + 1))) +
        C₂ * (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ))) := by
    let volB1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    let Hw := iteratedGradientChain w 1
    have hHw_norm : ∀ y ∈ halfSpace n, ‖Hw y‖ ≤ B := fun y hy => by
      dsimp only [Hw]
      rw [norm_iteratedGradientChain]
      exact (hbound y hy).2.2
    let Qc : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      (c • EuclideanSpace.proj (0 : Fin (n + 1))).smulRight (EuclideanSpace.single 0 1)
    have hQc_norm : ‖Qc‖ ≤ |c| :=
      ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun v => by
        simp only [Qc, ContinuousLinearMap.smulRight_apply, smul_apply,
          smul_eq_mul, norm_smul, Real.norm_eq_abs,
          PiLp.norm_single, norm_one, mul_one, abs_mul]
        gcongr
        exact PiLp.norm_apply_le v 0
    have hr₀ : 0 < r₀ := hρ.trans_le hr₀ρ
    obtain ⟨η, hη_cd, -, hη_one, hη_cs, hη_tsupp⟩ :=
      (isCompact_closedBall z r₀).exists_contDiff_cutoff isOpen_ball
        (closedBall_subset_ball (by linarith : r₀ < 2 * r₀))
    let qc : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y => (2⁻¹ : ℝ) * c * (y 0) ^ 2
    let qt : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y => η y * qc y
    let u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y => w y - qt y
    have hqc_cd : ContDiff ℝ 2 qc :=
      contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.pow 2)
    have hqt_cd : ContDiff ℝ 2 qt := (hη_cd.of_le (by simp)).mul hqc_cd
    have hqt_cs : HasCompactSupport qt := hη_cs.mul_right
    have hu_cd : ContDiffOn ℝ 2 u (halfSpace n) := hw.sub hqt_cd.contDiffOn
    have hu_cont : ContinuousOn u (closure (halfSpace n)) :=
      hcont.sub hqt_cd.continuous.continuousOn
    have hu_bdry : ∀ y ∈ frontier (halfSpace n), u y = 0 := fun y hy => by
      have hy0 : y 0 = 0 := by rwa [frontier_halfSpace] at hy
      simp [u, qt, qc, hbdry y hy, hy0]
    let R₁ : ℝ := max R₀ (‖z‖ + 2 * r₀)
    have hu_supp : ∀ y ∈ closure (halfSpace n), y ∉ closedBall 0 R₁ → u y = 0 := by
      intro y hy hball
      have hnot0 : y ∉ closedBall 0 R₀ := fun h => hball (closedBall_subset_closedBall
        (le_max_left _ _) h)
      have hnotη : y ∉ tsupport η := fun h => by
        have hyz : dist y z < 2 * r₀ := mem_ball.1 (hη_tsupp h)
        have hnorm : ‖y‖ ≤ R₁ := by
          calc ‖y‖ = dist y 0 := (dist_zero_right y).symm
            _ ≤ dist y z + dist z 0 := dist_triangle y z 0
            _ ≤ 2 * r₀ + ‖z‖ := by rw [dist_zero_right]; linarith
            _ ≤ R₁ := by linarith [le_max_right R₀ (‖z‖ + 2 * r₀)]
        exact hball (mem_closedBall_zero_iff.2 hnorm)
      have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hnotη
      simp [u, qt, hsupp y hy hnot0, hη0]
    obtain ⟨B₀, hB₀⟩ := hqt_cd.continuous.bounded_above_of_compact_support hqt_cs
    obtain ⟨B₁, hB₁⟩ := (hqt_cd.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
      (hqt_cs.fderiv ℝ)
    obtain ⟨B₂, hB₂⟩ := (hqt_cd.continuous_iteratedFDeriv (n := 2) (by norm_num)
      ).bounded_above_of_compact_support (hqt_cs.iteratedFDeriv 2)
    let Bq : ℝ := max 0 (max B₀ (max B₁ B₂))
    have hu_bound : ∀ y ∈ halfSpace n,
        |u y| ≤ B + Bq ∧ ‖fderiv ℝ u y‖ ≤ B + Bq ∧ ‖iteratedFDeriv ℝ 2 u y‖ ≤ B + Bq := by
      intro y hy
      have hwy := hbound y hy
      have hcdw := hw.contDiffAt ((isOpen_halfSpace n).mem_nhds hy)
      have h1 : fderiv ℝ u y = fderiv ℝ w y - fderiv ℝ qt y :=
        fderiv_sub (hcdw.differentiableAt (by norm_num))
          (hqt_cd.differentiable (by norm_num) y)
      have h2 : iteratedFDeriv ℝ 2 u y = iteratedFDeriv ℝ 2 w y - iteratedFDeriv ℝ 2 qt y :=
        iteratedFDeriv_sub_apply hcdw hqt_cd.contDiffAt
      refine ⟨?_, ?_, ?_⟩
      · calc |u y| = ‖w y - qt y‖ := rfl
          _ ≤ ‖w y‖ + ‖qt y‖ := norm_sub_le _ _
          _ ≤ B + Bq := add_le_add hwy.1 ((hB₀ y).trans (le_trans (le_max_left _ _)
              (le_max_right _ _)))
      · rw [h1]
        calc ‖fderiv ℝ w y - fderiv ℝ qt y‖ ≤ ‖fderiv ℝ w y‖ + ‖fderiv ℝ qt y‖ := norm_sub_le _ _
          _ ≤ B + Bq := add_le_add hwy.2.1 ((hB₁ y).trans (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _))))
      · rw [h2]
        calc ‖iteratedFDeriv ℝ 2 w y - iteratedFDeriv ℝ 2 qt y‖
            ≤ ‖iteratedFDeriv ℝ 2 w y‖ + ‖iteratedFDeriv ℝ 2 qt y‖ := norm_sub_le _ _
          _ ≤ B + Bq := add_le_add hwy.2.2 ((hB₂ y).trans (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _))))
    obtain ⟨U, hU_pos, hU_neg⟩ := exists_wkp_two_odd_reflection hu_cd hu_cont hu_bdry
      hu_supp hu_bound
    -- Identify `iteratedGradientChain u 1 = Hw - Qc` on `halfSpace n ∩ ball z r₀`.
    have hu_grad_eq : ∀ y ∈ ball z r₀ ∩ halfSpace n,
        iteratedGradientChain u 1 y = Hw y - Qc := fun y hy => by
      have hη_ev : η =ᶠ[𝓝 y] (fun _ => (1 : ℝ)) :=
        Filter.eventually_of_mem (isOpen_interior.mem_nhds
          (hη_one (ball_subset_closedBall hy.1))) fun t ht => interior_subset ht
      have hu_ev : u =ᶠ[𝓝 y] fun t => w t - qc t :=
        hη_ev.mono fun t ht => by simp [u, qt, ht]
      have hcdw := hw.contDiffAt ((isOpen_halfSpace n).mem_nhds hy.2)
      have hgrad_ev : gradient u =ᶠ[𝓝 y] fun t => gradient w t - gradient qc t := by
        filter_upwards [hu_ev.eventuallyEq_nhds,
          (isOpen_halfSpace n).mem_nhds hy.2] with t ht htH
        have h1 : gradient u t = gradient (fun s => w s - qc s) t := by
          simp only [gradient, ht.fderiv_eq]
        rw [h1]
        exact gradient_sub ((hw.contDiffAt ((isOpen_halfSpace n).mem_nhds htH)).differentiableAt
          (by norm_num)) (hqc_cd.differentiable (by norm_num) t)
      have hdiff_w : DifferentiableAt ℝ (gradient w) y :=
        ((InnerProductSpace.toDual ℝ _).symm.contDiff.contDiffAt.comp y
          (hcdw.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
      have hdiff_q : DifferentiableAt ℝ (gradient qc) y :=
        ((InnerProductSpace.toDual ℝ _).symm.contDiff.contDiffAt.comp y
          (hqc_cd.contDiffAt.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
      rw [iteratedGradientChain_succ, iteratedGradientChain_zero, hgrad_ev.fderiv_eq,
        fderiv_fun_sub hdiff_w hdiff_q]
      have hq_eq := iteratedGradientChain_one_half_sq_coordZero c y
      simpa [Hw, iteratedGradientChain_succ, iteratedGradientChain_zero, Qc] using
        congrArg (fun T => fderiv ℝ (gradient w) y - T) hq_eq
    -- Reflection preserves `ball z r` for every `r` since `R z = z`.
    have hR_ball : ∀ r, ∀ y, halfSpaceReflection n y ∈ ball z r ↔ y ∈ ball z r := fun r y => by
      rw [mem_ball, mem_ball, ← halfSpaceReflection_eq_self_of_mem_frontier hz,
        (halfSpaceReflection n).isometry.dist_eq, halfSpaceReflection_eq_self_of_mem_frontier hz]
    -- Identify `Wkp.iteratedGradient 1 U` a.e. on `ball z r₀`.
    have hU_ae : ∀ᵐ y ∂volume.restrict (ball z r₀),
        (y ∈ halfSpace n → Wkp.iteratedGradient 1 U y = Hw y - Qc) ∧
        (halfSpaceReflection n y ∈ halfSpace n →
          Wkp.iteratedGradient 1 U y =
            -((halfSpaceReflection n : _ →L[ℝ] _).comp
              ((Hw (halfSpaceReflection n y) - Qc).comp
                (halfSpaceReflection n : _ →L[ℝ] _)))) := by
      have h1 := (ae_restrict_iff' (isOpen_halfSpace n).measurableSet).1 hU_pos
      have h2 := (ae_restrict_iff'
        ((isOpen_halfSpace n).preimage (halfSpaceReflection n).continuous).measurableSet).1
        hU_neg
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2,
        ae_restrict_mem measurableSet_ball] with y hy1 hy2 hyB
      refine ⟨fun hyH => ?_, fun hyR => ?_⟩
      · rw [hy1 hyH, hu_grad_eq y ⟨hyB, hyH⟩]
      · rw [hy2 hyR, hu_grad_eq (halfSpaceReflection n y) ⟨(hR_ball r₀ y).2 hyB, hyR⟩]
    -- Define forcing `fU` on `ball z r₀` and verify `Δ U = fU` a.e. and `|fU| ≤ K r^α`.
    let fU : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y =>
      if 0 < y 0 then Δ w y - c else -(Δ w (halfSpaceReflection n y) - c)
    have hΔ_U : ∀ᵐ y ∂volume.restrict (ball z r₀),
        ∑ i : Fin (n + 1),
          ⟪Wkp.iteratedGradient 1 U y (EuclideanSpace.single i 1),
            EuclideanSpace.single i 1⟫_ℝ = fU y := by
      filter_upwards [hU_ae, ae_coordZero_ne_zero_ball z r₀,
        ae_restrict_mem measurableSet_ball] with y ⟨hpos, hneg⟩ hy0 _
      rcases lt_or_gt_of_ne hy0 with hlt | hgt
      · have hyR : halfSpaceReflection n y ∈ halfSpace n := by
          rw [mem_halfSpace, halfSpaceReflection_apply_zero]; linarith
        rw [hneg hyR]
        have hif : fU y = -(Δ w (halfSpaceReflection n y) - c) := by
          simp [fU, not_lt.mpr hlt.le]
        rw [hif]
        have hterm : ∀ i : Fin (n + 1),
            ⟪(-((halfSpaceReflection n :
                EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).comp
              ((Hw (halfSpaceReflection n y) - Qc).comp
                (halfSpaceReflection n :
                  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))))))
              (EuclideanSpace.single i (1 : ℝ)),
              EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
            -⟪(Hw (halfSpaceReflection n y) - Qc) (EuclideanSpace.single i (1 : ℝ)),
              EuclideanSpace.single i (1 : ℝ)⟫_ℝ := fun i => by
          rw [neg_apply, inner_neg_left, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.comp_apply]
          change -⟪halfSpaceReflection n ((Hw (halfSpaceReflection n y) - Qc)
            (halfSpaceReflection n (EuclideanSpace.single i (1 : ℝ)))),
            EuclideanSpace.single i (1 : ℝ)⟫_ℝ = _
          rw [halfSpaceReflection_inner_left]
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [halfSpaceReflection_single_zero, map_neg, inner_neg_right, inner_neg_left,
              neg_neg]
          · simp [halfSpaceReflection_single_succ]
        simp_rw [hterm, Finset.sum_neg_distrib]
        congr 1
        have hcd := hw.contDiffAt ((isOpen_halfSpace n).mem_nhds hyR)
        dsimp only [Hw, Qc]
        simp only [sub_apply, inner_sub_left, Finset.sum_sub_distrib,
          ← laplacian_eq_sum_inner_iteratedGradientChain_one hcd,
          sum_inner_projZero_smulRight_eq c]
      · have hyH : y ∈ halfSpace n := mem_halfSpace.2 hgt
        rw [hpos hyH]
        have hif : fU y = Δ w y - c := by simp [fU, hgt]
        rw [hif]
        have hcd := hw.contDiffAt ((isOpen_halfSpace n).mem_nhds hyH)
        dsimp only [Hw, Qc]
        simp only [sub_apply, inner_sub_left, Finset.sum_sub_distrib,
          ← laplacian_eq_sum_inner_iteratedGradientChain_one hcd,
          sum_inner_projZero_smulRight_eq c]
    have hfU_bound : ∀ r, 0 < r → r ≤ r₀ → ∀ᵐ y ∂volume.restrict (ball z r),
        |fU y| ≤ (K : ℝ) * r ^ (α : ℝ) := by
      intro r _ _
      filter_upwards [ae_coordZero_ne_zero_ball z r, ae_restrict_mem measurableSet_ball]
        with y hy0 hyB
      rcases lt_or_gt_of_ne hy0 with hlt | hgt
      · have hyR : halfSpaceReflection n y ∈ halfSpace n := by
          rw [mem_halfSpace, halfSpaceReflection_apply_zero]; linarith
        have hif : fU y = -(Δ w (halfSpaceReflection n y) - c) := by
          simp [fU, not_lt.mpr hlt.le]
        rw [hif, abs_neg]
        refine (hc _ hyR).trans ?_
        gcongr
        exact (mem_ball.1 ((hR_ball r y).2 hyB)).le
      · have hif : fU y = Δ w y - c := by simp [fU, hgt]
        rw [hif]
        refine (hc _ (mem_halfSpace.2 hgt)).trans ?_
        gcongr
        exact (mem_ball.1 hyB).le
    -- Apply uniform decay to `U` on `(0, r₀]`.
    have hU_dec := hdec U hr₀ (subset_univ _) hΔ_U hfU_bound ρ r₀ hρ hr₀ρ le_rfl
    -- Relate `colOscH Hw z ρ ≤ colOsc (Wkp.iteratedGradient 1 U) z ρ`.
    have hH_U_r₀ : MemLp (Wkp.iteratedGradient 1 U) 2 (volume.restrict (ball z r₀)) :=
      (Lp.memLp (Wkp.iteratedGradient 1 U)).mono_measure (Measure.restrict_mono (subset_univ _)
        le_rfl)
    have hcol_ρ_le : colOscH Hw z ρ ≤ colOsc (Wkp.iteratedGradient 1 U) z ρ := by
      have hsub : ball z ρ ∩ halfSpace n ⊆ ball z ρ := inter_subset_left
      have hsub_r₀ : ball z ρ ∩ halfSpace n ⊆ ball z r₀ :=
        inter_subset_left.trans (ball_subset_ball hr₀ρ)
      have hU_on_ρ : (Wkp.iteratedGradient 1 U : _ → _) =ᵐ[volume.restrict
          (ball z ρ ∩ halfSpace n)] fun y => Hw y - Qc := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_r₀ hU_ae,
          ae_restrict_mem (measurableSet_ball.inter (isOpen_halfSpace n).measurableSet)]
          with y hy hyS
        exact hy.1 hyS.2
      have hHw_ρ : MemLp Hw 2 (volume.restrict (ball z ρ ∩ halfSpace n)) :=
        memLp_iteratedGradientChain_one_of_bound
          (measurableSet_ball.inter (isOpen_halfSpace n).measurableSet) inter_subset_right
          (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))
          hw (fun y hy => (hbound y hy).2.2)
      calc colOscH Hw z ρ
          ≤ ∑ k : Fin (n + 1), ∫ x in ball z ρ ∩ halfSpace n,
              ‖(Hw x - Qc) (EuclideanSpace.single k 1) -
                ⨍ y in ball z ρ ∩ halfSpace n, (Hw y - Qc) (EuclideanSpace.single k 1)‖ ^ 2 :=
            colOsc_sub_const_le subset_rfl
              (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))
              hHw_ρ Qc
        _ = ∑ k : Fin (n + 1), ∫ x in ball z ρ ∩ halfSpace n,
              ‖Wkp.iteratedGradient 1 U x (EuclideanSpace.single k 1) -
                ⨍ y in ball z ρ ∩ halfSpace n,
                  Wkp.iteratedGradient 1 U y (EuclideanSpace.single k 1)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk : (fun x => (Hw x - Qc) (EuclideanSpace.single k 1))
                =ᵐ[volume.restrict (ball z ρ ∩ halfSpace n)]
                fun x => Wkp.iteratedGradient 1 U x (EuclideanSpace.single k 1) :=
              hU_on_ρ.symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx]
            rw [average_congr hk]
            exact integral_congr_ae (hk.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
        _ ≤ colOsc (Wkp.iteratedGradient 1 U) z ρ := by
            have hU_ρ := hH_U_r₀.mono_measure
              (Measure.restrict_mono (ball_subset_ball hr₀ρ) le_rfl)
            refine Finset.sum_le_sum fun k _ => ?_
            have hUk := (evalSingleCLM k).comp_memLp' hU_ρ
            have h1 := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq
              (μ := volume) (s := ball z ρ ∩ halfSpace n)
              (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub))
              (hUk.integrableOn_of_subset one_le_two hsub
                (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub)))
              (c := ⨍ y in ball z ρ, Wkp.iteratedGradient 1 U y (EuclideanSpace.single k 1))
              (hUk.integrableOn_norm_sub_sq_of_subset hsub
                (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub)) _)
            exact h1.trans (setIntegral_mono_set
              (hUk.integrableOn_norm_sub_sq_of_subset subset_rfl measure_ball_lt_top.ne _)
              (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallySubset)
    -- Bound `colOsc (Wkp.iteratedGradient 1 U) z r₀` using `supp(w) ⊆ closedBall 0 R₀`.
    have hU_r₀_bound : colOsc (Wkp.iteratedGradient 1 U) z r₀ ≤
        ((n : ℝ) + 1) * (2 * B ^ 2 *
          volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀) +
          2 * |c| ^ 2 * volB1 * r₀ ^ (n + 1)) := by
      have hcol_le_L2 : colOsc (Wkp.iteratedGradient 1 U) z r₀ ≤
          ((n : ℝ) + 1) * ∫ x in ball z r₀, ‖Wkp.iteratedGradient 1 U x‖ ^ 2 := by
        calc colOsc (Wkp.iteratedGradient 1 U) z r₀
            ≤ ∑ _k : Fin (n + 1), ∫ x in ball z r₀, ‖Wkp.iteratedGradient 1 U x‖ ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hUk := (evalSingleCLM k).comp_memLp' hH_U_r₀
              have h0 := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq
                (μ := volume) (s := ball z r₀) measure_ball_lt_top.ne
                (hUk.integrableOn_of_subset one_le_two subset_rfl measure_ball_lt_top.ne) (c := 0)
                (hUk.integrableOn_norm_sub_sq_of_subset subset_rfl measure_ball_lt_top.ne 0)
              refine h0.trans ?_
              refine setIntegral_mono_on
                (hUk.integrableOn_norm_sub_sq_of_subset subset_rfl measure_ball_lt_top.ne 0)
                (hH_U_r₀.integrable_norm_pow two_ne_zero) measurableSet_ball fun x _ => ?_
              simp only [sub_zero]
              exact pow_le_pow_left₀ (norm_nonneg _)
                ((Wkp.iteratedGradient 1 U x).le_opNorm _ |>.trans (by simp)) 2
          _ = ((n : ℝ) + 1) * ∫ x in ball z r₀, ‖Wkp.iteratedGradient 1 U x‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      have hpt_U : ∀ᵐ y ∂volume.restrict (ball z r₀),
          ‖Wkp.iteratedGradient 1 U y‖ ^ 2 ≤
            (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀).indicator
              (fun _ => 2 * B ^ 2) y + 2 * |c| ^ 2 := by
        have hHw_zero_out : ∀ y ∈ halfSpace n, y ∉ closedBall 0 R₀ → Hw y = 0 := by
          intro y hyH hyB
          have hopen : IsOpen (halfSpace n ∩ (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
              R₀)ᶜ) := (isOpen_halfSpace n).inter isClosed_closedBall.isOpen_compl
          have hev : w =ᶠ[𝓝 y] (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => (0 : ℝ)) :=
            Filter.eventually_of_mem (hopen.mem_nhds ⟨hyH, hyB⟩) fun t ht =>
              hsupp t (subset_closure ht.1) ht.2
          have hgrad : gradient w =ᶠ[𝓝 y]
              (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => (0 : EuclideanSpace ℝ (Fin (n + 1)))) :=
            hev.eventuallyEq_nhds.mono fun t ht => by
              simp only [gradient, ht.fderiv_eq, fderiv_const_apply, map_zero]
          dsimp only [Hw]
          rw [iteratedGradientChain_succ, iteratedGradientChain_zero, hgrad.fderiv_eq]
          exact fderiv_const_apply 0
        filter_upwards [hU_ae, ae_coordZero_ne_zero_ball z r₀] with y ⟨hpos, hneg⟩ hy0
        have hnorm_bound : ∀ t ∈ halfSpace n,
            ‖Hw t - Qc‖ ^ 2 ≤
              (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀).indicator
                (fun _ => 2 * B ^ 2) t + 2 * |c| ^ 2 := fun t ht => by
          by_cases htB : t ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀
          · rw [indicator_of_mem htB]
            have h1 : ‖Hw t - Qc‖ ≤ B + |c| :=
              (norm_sub_le _ _).trans (add_le_add (hHw_norm t ht) hQc_norm)
            have h2 : ‖Hw t - Qc‖ ^ 2 ≤ (B + |c|) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
            nlinarith [sq_nonneg (B - |c|)]
          · rw [indicator_of_notMem htB, zero_add, hHw_zero_out t ht htB, zero_sub, norm_neg]
            have h2 : ‖Qc‖ ^ 2 ≤ |c| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hQc_norm 2
            nlinarith [sq_nonneg |c|]
        rcases lt_or_gt_of_ne hy0 with hlt | hgt
        · have hyR : halfSpaceReflection n y ∈ halfSpace n := by
            rw [mem_halfSpace, halfSpaceReflection_apply_zero]; linarith
          rw [hneg hyR, norm_neg]
          have hop_refl : ‖(halfSpaceReflection n :
                EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).comp
              ((Hw (halfSpaceReflection n y) - Qc).comp
                (halfSpaceReflection n :
                  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))))‖ ≤
              ‖Hw (halfSpaceReflection n y) - Qc‖ :=
            ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
              rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
              change ‖halfSpaceReflection n ((Hw (halfSpaceReflection n y) - Qc)
                (halfSpaceReflection n v))‖ ≤ _
              rw [(halfSpaceReflection n).norm_map]
              exact ((Hw (halfSpaceReflection n y) - Qc).le_opNorm
                (halfSpaceReflection n v)).trans_eq (by rw [(halfSpaceReflection n).norm_map])
          have hmem_iff : halfSpaceReflection n y ∈
              closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀ ↔
              y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀ := by
            simp
          have hle := (pow_le_pow_left₀ (norm_nonneg _) hop_refl 2).trans (hnorm_bound _ hyR)
          by_cases hyB : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀
          · rw [indicator_of_mem (hmem_iff.2 hyB)] at hle
            rw [indicator_of_mem hyB]
            exact hle
          · rw [indicator_of_notMem (mt hmem_iff.1 hyB)] at hle
            rw [indicator_of_notMem hyB]
            exact hle
        · rw [hpos (mem_halfSpace.2 hgt)]
          exact hnorm_bound y (mem_halfSpace.2 hgt)
      refine hcol_le_L2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hint_ind : IntegrableOn
          ((closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀).indicator (fun _ => 2 * B ^ 2))
          (ball z r₀) volume :=
        (integrableOn_const measure_ball_lt_top.ne).indicator measurableSet_closedBall
      have hint_rhs : IntegrableOn (fun y =>
          (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀).indicator (fun _ => 2 * B ^ 2) y +
            2 * |c| ^ 2) (ball z r₀) volume :=
        hint_ind.add (integrableOn_const measure_ball_lt_top.ne)
      calc ∫ x in ball z r₀, ‖Wkp.iteratedGradient 1 U x‖ ^ 2
          ≤ ∫ x in ball z r₀,
              ((closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀).indicator
                (fun _ => 2 * B ^ 2) x + 2 * |c| ^ 2) :=
            integral_mono_ae (hH_U_r₀.integrable_norm_pow two_ne_zero) hint_rhs hpt_U
        _ = (∫ x in ball z r₀,
              (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀).indicator
                (fun _ => 2 * B ^ 2) x) +
            ∫ _x in ball z r₀, (2 * |c| ^ 2) :=
            integral_add hint_ind (integrableOn_const measure_ball_lt_top.ne)
        _ ≤ 2 * B ^ 2 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀) +
              2 * |c| ^ 2 * volB1 * r₀ ^ (n + 1) := by
            rw [setIntegral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
              setIntegral_const, smul_eq_mul, volume_real_ball_eq z hr₀]
            have hmono : volume.real
                (ball z r₀ ∩ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀) ≤
                volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀) :=
              measureReal_mono inter_subset_right measure_closedBall_lt_top.ne
            have h1 : volume.real
                (ball z r₀ ∩ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀) * (2 * B ^ 2) ≤
                2 * B ^ 2 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀) := by
              rw [mul_comm]; gcongr
            dsimp only [volB1]
            linarith
    exact hcol_ρ_le.trans (hU_dec.trans (by gcongr))

/-- Step 1: Boundary half-ball oscillation bound for `z ∈ frontier (halfSpace n)` and `ρ > 0`. -/
private theorem colOscH_le_of_mem_frontier {n : ℕ} {α : ℝ≥0} (hα : 0 < α)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hdec : ColOscDecayProp n α C₁ C₂)
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {R₀ B : ℝ} {K : ℝ≥0}
    (hR₀ : 0 < R₀)
    (hw : ContDiffOn ℝ 2 w (halfSpace n)) (hcont : ContinuousOn w (closure (halfSpace n)))
    (hbdry : ∀ x ∈ frontier (halfSpace n), w x = 0)
    (hsupp : ∀ x ∈ closure (halfSpace n), x ∉ closedBall 0 R₀ → w x = 0)
    (hbound : ∀ x ∈ halfSpace n, |w x| ≤ B ∧ ‖fderiv ℝ w x‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ B)
    (hΔ : HolderOnWith K α (Δ w) (halfSpace n))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ frontier (halfSpace n))
    {ρ : ℝ} (hρ : 0 < ρ) :
    colOscH (iteratedGradientChain w 1) z ρ ≤
      (C₁ * C₂) * (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) := by
    let volB1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    let C_bdry : ℝ := C₁ * C₂
    obtain ⟨c, hc⟩ := exists_limit_halfSpace_of_holderOnWith hα hΔ (frontier_subset_closure hz)
    have hstep := fun r₀ (hr₀ρ : ρ ≤ r₀) =>
      colOscH_le_step_of_mem_frontier hC₁ hdec hR₀ hw hcont hbdry hsupp hbound hz hc hρ hr₀ρ
    -- Let `r₀ → ∞`: the first term tends to `0` since `α > 0`.
    let A₁ : ℝ := C₁ * ((n : ℝ) + 1) * (2 * B ^ 2 *
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀)) *
      ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ))
    let A₂ : ℝ := C₁ * ((n : ℝ) + 1) * (2 * |c| ^ 2 * volB1) * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ))
    have htend : Tendsto (fun r₀ : ℝ =>
        A₁ * r₀ ^ (-(((n : ℝ) + 1) + 2 * (α : ℝ))) + A₂ * r₀ ^ (-(2 * (α : ℝ))) +
          C_bdry * (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)))
        atTop (𝓝 (C_bdry * (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)))) := by
      have h1 : Tendsto (fun r₀ : ℝ => r₀ ^ (-(((n : ℝ) + 1) + 2 * (α : ℝ)))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by positivity)
      have h2 : Tendsto (fun r₀ : ℝ => r₀ ^ (-(2 * (α : ℝ)))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by positivity)
      simpa using ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)).add
        tendsto_const_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop ρ] with r₀ hr₀
    have hr₀_pos : 0 < r₀ := hρ.trans_le hr₀
    refine (hstep r₀ hr₀).trans_eq ?_
    have hdiv : (ρ / r₀) ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) =
        ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) * r₀ ^ (-(((n : ℝ) + 1) + 2 * (α : ℝ))) := by
      rw [Real.div_rpow hρ.le hr₀_pos.le, div_eq_mul_inv, ← Real.rpow_neg hr₀_pos.le]
    have hpow : r₀ ^ (-(((n : ℝ) + 1) + 2 * (α : ℝ))) * r₀ ^ (n + 1) =
        r₀ ^ (-(2 * (α : ℝ))) := by
      rw [← Real.rpow_natCast r₀ (n + 1), ← Real.rpow_add hr₀_pos]
      congr 1; push_cast; ring
    rw [hdiv]
    dsimp only [A₁, A₂, C_bdry]
    calc C₁ * (ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) * r₀ ^ (-(((n : ℝ) + 1) + 2 * (α : ℝ))) *
            (((n : ℝ) + 1) * (2 * B ^ 2 *
              volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀) +
              2 * |c| ^ 2 * volB1 * r₀ ^ (n + 1))) +
            C₂ * (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)))
        = C₁ * ((n : ℝ) + 1) * (2 * B ^ 2 *
            volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀)) *
            ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) * r₀ ^ (-(((n : ℝ) + 1) + 2 * (α : ℝ))) +
          C₁ * ((n : ℝ) + 1) * (2 * |c| ^ 2 * volB1) * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) *
            (r₀ ^ (-(((n : ℝ) + 1) + 2 * (α : ℝ))) * r₀ ^ (n + 1)) +
          C₁ * C₂ * (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) := by ring
      _ = _ := by rw [hpow]

/-- Step 2: Interior + boundary unification for every `x ∈ halfSpace n` and every `ρ > 0`. -/
private theorem colOscH_le_of_mem_halfSpace {n : ℕ} {α : ℝ≥0}
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hdec : ColOscDecayProp n α C₁ C₂)
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {B : ℝ} {K : ℝ≥0}
    (hw : ContDiffOn ℝ 2 w (halfSpace n))
    (hbound : ∀ x ∈ halfSpace n, |w x| ≤ B ∧ ‖fderiv ℝ w x‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ B)
    (hΔ : HolderOnWith K α (Δ w) (halfSpace n))
    (hbdry_osc : ∀ z ∈ frontier (halfSpace n), ∀ ρ > 0,
      colOscH (iteratedGradientChain w 1) z ρ ≤
        (C₁ * C₂) * (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ halfSpace n)
    {ρ : ℝ} (hρ : 0 < ρ) :
    colOscH (iteratedGradientChain w 1) x ρ ≤
      max ((C₁ * C₂) * (3 : ℝ) ^ ((n : ℝ) + 1 + 2 * (α : ℝ)))
        (C₁ * ((C₁ * C₂) * (3 : ℝ) ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) + C₂)) *
        (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) := by
    let C_bdry : ℝ := C₁ * C₂
    let C_case1 : ℝ := C_bdry * (3 : ℝ) ^ ((n : ℝ) + 1 + 2 * (α : ℝ))
    let C_osc : ℝ := max C_case1 (C₁ * (C_case1 + C₂))
    let Hw := iteratedGradientChain w 1
    let zx : EuclideanSpace ℝ (Fin (n + 1)) := x - (x 0) • EuclideanSpace.single 0 1
    have hzx_fr : zx ∈ frontier (halfSpace n) := by
      rw [frontier_halfSpace]
      simp [zx]
    have hdist_xz : dist x zx = x 0 := by
      rw [dist_eq_norm]
      have hsub : x - zx = (x 0) • EuclideanSpace.single 0 1 := by simp [zx]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (mem_halfSpace.1 hx)]
      simp
    have hcase1 : ∀ r, x 0 / 2 ≤ r →
        colOscH Hw x r ≤ C_case1 * (K : ℝ) ^ 2 * r ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le (half_pos (mem_halfSpace.1 hx)) hr
      have hsub : ball x r ∩ halfSpace n ⊆ ball zx (3 * r) ∩ halfSpace n := fun y ⟨hyB, hyH⟩ => by
        refine ⟨mem_ball.2 ?_, hyH⟩
        calc dist y zx ≤ dist y x + dist x zx := dist_triangle y x zx
          _ < r + x 0 := by rw [hdist_xz]; linarith [mem_ball.1 hyB]
          _ ≤ 3 * r := by linarith
      have hHw_3r : MemLp Hw 2 (volume.restrict (ball zx (3 * r) ∩ halfSpace n)) :=
        memLp_iteratedGradientChain_one_of_bound
          (measurableSet_ball.inter (isOpen_halfSpace n).measurableSet) inter_subset_right
          (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))
          hw (fun y hy => (hbound y hy).2.2)
      have hmono : colOscH Hw x r ≤ colOscH Hw zx (3 * r) := by
        simpa only [colOscH, sub_zero] using colOsc_sub_const_le hsub
          (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))
          hHw_3r 0
      refine hmono.trans ((hbdry_osc zx hzx_fr (3 * r) (by positivity)).trans_eq ?_)
      rw [Real.mul_rpow (by norm_num) hr_pos.le]
      dsimp only [C_case1, C_bdry]
      ring
    by_cases hle : x 0 / 2 ≤ ρ
    · exact (hcase1 ρ hle).trans (by gcongr; exact le_max_left _ _)
    · push Not at hle
      let R : ℝ := x 0 / 2
      have hR_pos : 0 < R := half_pos (mem_halfSpace.1 hx)
      let Ωx : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x (3 * x 0 / 4), isOpen_ball⟩
      have hΩx_sub : (Ωx : Set _) ⊆ halfSpace n := fun y hy => by
        rw [mem_halfSpace]
        have h1 : |y 0 - x 0| ≤ dist y x := by
          rw [dist_eq_norm, ← Real.norm_eq_abs]
          simpa using PiLp.norm_apply_le (y - x) 0
        have h2 : dist y x < 3 * x 0 / 4 := mem_ball.1 hy
        linarith [(abs_le.1 h1).1]
      have hballR_sub : ball x R ⊆ (Ωx : Set _) := ball_subset_ball (by dsimp [R]; linarith)
      let cx : ℝ := Δ w x
      let ux : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y => w y - (2⁻¹ : ℝ) * cx * (y 0) ^ 2
      let Qx : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
        (cx • EuclideanSpace.proj (0 : Fin (n + 1))).smulRight (EuclideanSpace.single 0 1)
      have hq_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
          (2⁻¹ : ℝ) * cx * (y 0) ^ 2) :=
        contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.pow 2)
      have hux_cd : ContDiffOn ℝ 2 ux Ωx := (hw.mono hΩx_sub).sub hq_cd.contDiffOn
      have hux_memLp : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i ux) 2 (volume.restrict (Ωx : Set _)) := by
        intro i hi
        have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ i ux)
            (volume.restrict (Ωx : Set _)) :=
          (ContinuousOn.continuousOn_iteratedFDeriv hux_cd Ωx.isOpen (by exact_mod_cast hi)
            ).aestronglyMeasurable Ωx.isOpen.measurableSet
        have hcont_q : ContinuousOn (iteratedFDeriv ℝ i (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
            (2⁻¹ : ℝ) * cx * (y 0) ^ 2)) (closedBall x (3 * x 0 / 4)) :=
          (hq_cd.continuous_iteratedFDeriv (by exact_mod_cast hi)).continuousOn
        obtain ⟨Bq, hBq⟩ := (isCompact_closedBall x (3 * x 0 / 4)).exists_bound_of_continuousOn
          hcont_q
        have hfinΩ : volume (Ωx : Set (EuclideanSpace ℝ (Fin (n + 1)))) < ⊤ := by
          change volume (ball x (3 * x 0 / 4)) < ⊤
          exact measure_ball_lt_top
        have : IsFiniteMeasure (volume.restrict (Ωx : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
          isFiniteMeasure_restrict.2 hfinΩ.ne
        have hdom : MemLp (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => B + max 0 Bq) 2
            (volume.restrict (Ωx : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
          memLp_const (B + max 0 Bq)
        refine hdom.mono' hmeas ?_
        filter_upwards [ae_restrict_mem Ωx.isOpen.measurableSet] with y hy
        have hux_eq : ux = w - fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
            (2⁻¹ : ℝ) * cx * (y 0) ^ 2 := rfl
        have hi2 : (i : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
        have hcdw := (hw.contDiffAt ((isOpen_halfSpace n).mem_nhds (hΩx_sub hy))).of_le hi2
        rw [hux_eq, iteratedFDeriv_sub_apply hcdw (hq_cd.contDiffAt.of_le hi2)]
        refine (norm_sub_le _ _).trans (add_le_add ?_
          ((hBq y (ball_subset_closedBall hy)).trans (le_max_right _ _)))
        have hb := hbound y (hΩx_sub hy)
        interval_cases i
        · simpa [norm_iteratedFDeriv_zero] using hb.1
        · simpa [norm_iteratedFDeriv_one] using hb.2.1
        · exact hb.2.2
      obtain ⟨Ux, hUx_val⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := Ωx)
        (p := 2) 2 hux_cd hux_memLp
      have hUx_grad : (Wkp.iteratedGradient 1 Ux : _ → _) =ᵐ[volume.restrict (Ωx : Set _)]
          fun y => Hw y - Qx := by
        filter_upwards [Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 Ux hux_cd hUx_val,
          ae_restrict_mem Ωx.isOpen.measurableSet] with y hy hyΩ
        rw [hy]
        have hcdw := hw.contDiffAt ((isOpen_halfSpace n).mem_nhds (hΩx_sub hyΩ))
        have hgrad_ev : gradient ux =ᶠ[𝓝 y] fun t =>
            gradient w t - gradient (fun s : EuclideanSpace ℝ (Fin (n + 1)) =>
              (2⁻¹ : ℝ) * cx * (s 0) ^ 2) t := by
          filter_upwards [Ωx.isOpen.mem_nhds hyΩ] with t ht
          exact gradient_sub ((hw.contDiffAt ((isOpen_halfSpace n).mem_nhds (hΩx_sub ht))
            ).differentiableAt (by norm_num)) (hq_cd.differentiable (by norm_num) t)
        have hdiff_w : DifferentiableAt ℝ (gradient w) y :=
          ((InnerProductSpace.toDual ℝ _).symm.contDiff.contDiffAt.comp y
            (hcdw.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
        have hdiff_q : DifferentiableAt ℝ (gradient (fun s : EuclideanSpace ℝ (Fin (n + 1)) =>
            (2⁻¹ : ℝ) * cx * (s 0) ^ 2)) y :=
          ((InnerProductSpace.toDual ℝ _).symm.contDiff.contDiffAt.comp y
            (hq_cd.contDiffAt.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
        rw [iteratedGradientChain_succ, iteratedGradientChain_zero, hgrad_ev.fderiv_eq,
          fderiv_fun_sub hdiff_w hdiff_q]
        simpa [Hw, iteratedGradientChain_succ, iteratedGradientChain_zero, Qx] using
          congrArg (fun T => fderiv ℝ (gradient w) y - T)
            (iteratedGradientChain_one_half_sq_coordZero cx y)
      have hΔ_Ux : ∀ᵐ y ∂volume.restrict (ball x R),
          ∑ i : Fin (n + 1),
            ⟪Wkp.iteratedGradient 1 Ux y (EuclideanSpace.single i 1),
              EuclideanSpace.single i 1⟫_ℝ = Δ w y - cx := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hballR_sub hUx_grad,
          ae_restrict_mem measurableSet_ball] with y hy hyB
        rw [hy]
        have hyH : y ∈ halfSpace n := hΩx_sub (hballR_sub hyB)
        have hcd := hw.contDiffAt ((isOpen_halfSpace n).mem_nhds hyH)
        dsimp only [Hw, Qx]
        simp only [sub_apply, inner_sub_left, Finset.sum_sub_distrib,
          ← laplacian_eq_sum_inner_iteratedGradientChain_one hcd,
          sum_inner_projZero_smulRight_eq cx]
      have hf_Ux : ∀ r, 0 < r → r ≤ R → ∀ᵐ y ∂volume.restrict (ball x r),
          |Δ w y - cx| ≤ (K : ℝ) * r ^ (α : ℝ) := fun r _ hrR => by
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hyB
        have hyH : y ∈ halfSpace n := hΩx_sub (hballR_sub (ball_subset_ball hrR hyB))
        have hd := hΔ.dist_le hyH hx
        rw [Real.dist_eq] at hd
        exact hd.trans (by gcongr; exact (mem_ball.1 hyB).le)
      have hUx_dec := hdec Ux hR_pos hballR_sub hΔ_Ux hf_Ux ρ R hρ hle.le le_rfl
      have hcol_eq : ∀ t, 0 < t → t ≤ R →
          colOsc (Wkp.iteratedGradient 1 Ux) x t = colOscH Hw x t := fun t _ htR => by
        have htH : ball x t ∩ halfSpace n = ball x t :=
          inter_eq_left.2 ((ball_subset_ball htR).trans (hballR_sub.trans hΩx_sub))
        have hU_t : (Wkp.iteratedGradient 1 Ux : _ → _) =ᵐ[volume.restrict (ball x t)]
            fun y => Hw y - Qx :=
          ae_restrict_of_ae_restrict_of_subset ((ball_subset_ball htR).trans hballR_sub) hUx_grad
        have hHw_t : MemLp Hw 2 (volume.restrict (ball x t)) :=
          memLp_iteratedGradientChain_one_of_bound measurableSet_ball
            ((ball_subset_ball htR).trans (hballR_sub.trans hΩx_sub)) measure_ball_lt_top.ne
            hw (fun y hy => (hbound y hy).2.2)
        rw [colOsc_congr_ae hU_t]
        refine le_antisymm ?_ ?_
        · have : IsFiniteMeasure (volume.restrict (ball x t)) :=
            isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
          have h := colOsc_sub_const_le (H := fun y => Hw y - Qx) subset_rfl
            measure_ball_lt_top.ne (hHw_t.sub (memLp_const _)) (-Qx)
          simpa [colOsc, colOscH, htH, sub_neg_eq_add, sub_add_cancel] using h
        · simpa [colOsc, colOscH, htH] using
            colOsc_sub_const_le subset_rfl measure_ball_lt_top.ne hHw_t Qx
      rw [hcol_eq ρ hρ hle.le, hcol_eq R hR_pos le_rfl] at hUx_dec
      have hR_bound := hcase1 R le_rfl
      have hcancel : (ρ / R) ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) *
          R ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) = ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) := by
        rw [Real.div_rpow hρ.le hR_pos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR_pos _).ne']
      calc colOscH Hw x ρ
          ≤ C₁ * ((ρ / R) ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) *
              (C_case1 * (K : ℝ) ^ 2 * R ^ ((n : ℝ) + 1 + 2 * (α : ℝ))) +
              C₂ * (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ))) :=
            hUx_dec.trans (by gcongr)
        _ = C₁ * (C_case1 + C₂) * (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) := by
            have h1 : (ρ / R) ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) *
                (C_case1 * (K : ℝ) ^ 2 * R ^ ((n : ℝ) + 1 + 2 * (α : ℝ))) =
                C_case1 * (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) := by
              calc _ = C_case1 * (K : ℝ) ^ 2 * ((ρ / R) ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) *
                    R ^ ((n : ℝ) + 1 + 2 * (α : ℝ))) := by ring
                _ = _ := by rw [hcancel]
            rw [h1]; ring
        _ ≤ C_osc * (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) := by
            gcongr; exact le_max_right _ _

/-! ### Global homogeneous half-space Schauder estimate -/

/-- Global homogeneous half-space Schauder `C^{2,α}` estimate for the Laplacian. -/
theorem exists_holderOnWith_iteratedFDeriv_two_halfSpace_of_laplacian {n : ℕ}
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {R₀ B : ℝ} {K : ℝ≥0},
      0 < R₀ → 0 ≤ B →
      ContDiffOn ℝ 2 w (halfSpace n) → ContinuousOn w (closure (halfSpace n)) →
      (∀ x ∈ frontier (halfSpace n), w x = 0) →
      (∀ x ∈ closure (halfSpace n), x ∉ closedBall 0 R₀ → w x = 0) →
      (∀ x ∈ halfSpace n, |w x| ≤ B ∧ ‖fderiv ℝ w x‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ B) →
      HolderOnWith K α (Δ w) (halfSpace n) →
      HolderOnWith (C * (K : ℝ)).toNNReal α (iteratedFDeriv ℝ 2 w) (halfSpace n) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hdec⟩ := exists_colOsc_decay_of_laplacian_ae (n := n) hα1
  let volB1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hvolB1_pos : 0 < volB1 := by
    dsimp only [volB1]
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  let C_bdry : ℝ := C₁ * C₂
  let C_case1 : ℝ := C_bdry * (3 : ℝ) ^ ((n : ℝ) + 1 + 2 * (α : ℝ))
  let C_osc : ℝ := max C_case1 (C₁ * (C_case1 + C₂))
  let C_avg : ℝ := √(2 * ((n : ℝ) + 1) * C_osc / volB1)
  let C_camp : ℝ := 2 * (2 : ℝ) ^ (α : ℝ) *
    ((2 : ℝ) ^ (n + 1) / ((2⁻¹ : ℝ) * (1 - (2 : ℝ) ^ (-(α : ℝ)))))
  have hα_pos : (0 : ℝ) < α := hα
  have h1sub : 0 < 1 - (2 : ℝ) ^ (-(α : ℝ)) := by
    have : (2 : ℝ) ^ (-(α : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα_pos)
    linarith
  have hC_osc_pos : 0 < C_osc :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC_avg_pos : 0 < C_avg := Real.sqrt_pos.mpr (by positivity)
  have hC_camp_pos : 0 < C_camp := by positivity
  refine ⟨C_camp * C_avg, mul_pos hC_camp_pos hC_avg_pos,
    fun {w R₀ B K} hR₀ _ hw hcont hbdry hsupp hbound hΔ => ?_⟩
  let Hw := iteratedGradientChain w 1
  have hHw_norm : ∀ y ∈ halfSpace n, ‖Hw y‖ ≤ B := fun y hy => by
    dsimp only [Hw]
    rw [norm_iteratedGradientChain]
    exact (hbound y hy).2.2
  have hHw_cont : ContinuousOn Hw (halfSpace n) := fun y hy =>
    (contDiffAt_iteratedGradientChain (hw.contDiffAt ((isOpen_halfSpace n).mem_nhds hy)) 1
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hbdry_osc : ∀ z ∈ frontier (halfSpace n), ∀ ρ > 0,
      colOscH Hw z ρ ≤ (C₁ * C₂) * (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) :=
    fun _ hz _ hρ => colOscH_le_of_mem_frontier hα hC₁ hdec hR₀ hw hcont hbdry hsupp hbound
      hΔ hz hρ
  have hcol_all : ∀ x ∈ halfSpace n, ∀ ρ > 0,
      colOscH Hw x ρ ≤ C_osc * (K : ℝ) ^ 2 * ρ ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) :=
    fun _ hx _ hρ => colOscH_le_of_mem_halfSpace hC₁ hdec hw hbound hΔ hbdry_osc hx hρ
  -- Step 3: Convert `colOscH` to `L¹` mean oscillation and invoke Campanato on `halfSpace n`.
  let μH : Measure (EuclideanSpace ℝ (Fin (n + 1))) := volume.restrict (halfSpace n)
  have hHw_loc : LocallyIntegrable Hw μH := by
    rw [locallyIntegrable_iff]
    intro K_set hK_comp
    have hfin : μH K_set ≠ ⊤ :=
      (lt_of_le_of_lt (Measure.restrict_apply_le _ _) hK_comp.measure_lt_top).ne
    have hrest : μH.restrict K_set = volume.restrict (K_set ∩ halfSpace n) :=
      Measure.restrict_restrict hK_comp.measurableSet
    have hmeas : AEStronglyMeasurable Hw (μH.restrict K_set) := by
      rw [hrest]
      exact (hHw_cont.mono inter_subset_right).aestronglyMeasurable
        (hK_comp.measurableSet.inter (isOpen_halfSpace n).measurableSet)
    have hdom : IntegrableOn (K_set.indicator (fun _ => B)) K_set μH :=
      (integrableOn_const hfin).indicator hK_comp.measurableSet
    refine hdom.mono' hmeas ?_
    rw [hrest]
    filter_upwards [ae_restrict_mem
      (hK_comp.measurableSet.inter (isOpen_halfSpace n).measurableSet)] with y hy
    rw [indicator_of_mem hy.1]
    exact hHw_norm y hy.2
  have hosc_camp : ∀ x ∈ halfSpace n, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal r ≤ 2 * ediam (halfSpace n) →
      ⨍ y in closedBall x r, ‖Hw y - ⨍ z in closedBall x r, Hw z ∂μH‖ ∂μH ≤
        (C_avg * (K : ℝ)).toNNReal * r ^ (α : ℝ) := by
    intro x hx r hr _
    have hcl_eq_ball : μH.restrict (closedBall x r) = volume.restrict (ball x r ∩ halfSpace n) := by
      have h1 : μH.restrict (closedBall x r) = volume.restrict (closedBall x r ∩ halfSpace n) :=
        Measure.restrict_restrict measurableSet_closedBall
      rw [h1]
      refine Measure.restrict_congr_set ?_
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun y hy => ?_) (Measure.addHaar_sphere volume x r),
        measure_mono_null (fun y hy => by exact False.elim (hy.2 ⟨ball_subset_closedBall hy.1.1,
          hy.1.2⟩)) measure_empty⟩
      have hsp : y ∈ sphere x r := by
        rw [← closedBall_sdiff_ball]
        exact ⟨hy.1.1, fun hb => hy.2 ⟨hb, hy.1.2⟩⟩
      exact hsp
    have hmeas_pos : μH (closedBall x r) ≠ 0 := by
      have hdens := volume_closedBall_inter_halfSpace_ge hx (r := r)
      have hpos : (0 : ℝ≥0∞) < ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * volume (closedBall x r) :=
        ENNReal.mul_pos (by simp) (measure_closedBall_pos volume x hr).ne'
      have heq : μH (closedBall x r) = volume (closedBall x r ∩ halfSpace n) :=
        Measure.restrict_apply measurableSet_closedBall
      rw [heq]
      exact (hpos.trans_le hdens).ne'
    have hmeas_fin : μH (closedBall x r) ≠ ⊤ :=
      (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_closedBall_lt_top).ne
    have hmeas_ge : (2⁻¹ : ℝ) * (volB1 * r ^ (n + 1)) ≤ μH.real (closedBall x r) := by
      have hdens := volume_closedBall_inter_halfSpace_ge hx (r := r)
      have heq : μH (closedBall x r) = volume (closedBall x r ∩ halfSpace n) :=
        Measure.restrict_apply measurableSet_closedBall
      rw [measureReal_def, heq]
      have h1 := ENNReal.toReal_mono (ne_top_of_le_ne_top measure_closedBall_lt_top.ne
        (measure_mono inter_subset_left)) hdens
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat,
        Measure.addHaar_closedBall_eq_addHaar_ball] at h1
      simpa [← measureReal_def, volume_real_ball_eq x hr] using h1
    have hHw_ball : MemLp Hw 2 (volume.restrict (ball x r ∩ halfSpace n)) :=
      memLp_iteratedGradientChain_one_of_bound
        (measurableSet_ball.inter (isOpen_halfSpace n).measurableSet) inter_subset_right
        (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))
        hw (fun y hy => (hbound y hy).2.2)
    have hHw_cl : MemLp Hw 2 (μH.restrict (closedBall x r)) := by rwa [hcl_eq_ball]
    let m_avg := ⨍ z in closedBall x r, Hw z ∂μH
    have hsq := sq_setAverage_norm_le_setAverage_norm_sq hmeas_pos hmeas_fin
      ((hHw_cl.integrableOn_of_subset one_le_two subset_rfl hmeas_fin).sub
        (integrableOn_const (C := m_avg) hmeas_fin))
      (hHw_cl.integrableOn_norm_sub_sq_of_subset subset_rfl hmeas_fin m_avg)
    have havg_eq : ⨍ z in closedBall x r, Hw z ∂μH =
        ⨍ z in ball x r ∩ halfSpace n, Hw z ∂volume := by
      rw [average_eq, average_eq, hcl_eq_ball]
    have hint_eq : ∫ y in closedBall x r, ‖Hw y - ⨍ z in closedBall x r, Hw z ∂μH‖ ^ 2 ∂μH =
        ∫ y in ball x r ∩ halfSpace n,
          ‖Hw y - ⨍ z in ball x r ∩ halfSpace n, Hw z ∂volume‖ ^ 2 ∂volume := by
      rw [havg_eq, hcl_eq_ball]
    have hosc_sq : (⨍ y in closedBall x r, ‖Hw y - ⨍ z in closedBall x r, Hw z ∂μH‖ ∂μH) ^ 2 ≤
        (C_avg * (K : ℝ) * r ^ (α : ℝ)) ^ 2 := by
      calc (⨍ y in closedBall x r, ‖Hw y - ⨍ z in closedBall x r, Hw z ∂μH‖ ∂μH) ^ 2
          ≤ ⨍ y in closedBall x r, ‖Hw y - ⨍ z in closedBall x r, Hw z ∂μH‖ ^ 2 ∂μH := hsq
        _ = (μH.real (closedBall x r))⁻¹ *
              ∫ y in ball x r ∩ halfSpace n,
                ‖Hw y - ⨍ z in ball x r ∩ halfSpace n, Hw z ∂volume‖ ^ 2 ∂volume := by
            rw [setAverage_eq, smul_eq_mul, hint_eq]
        _ ≤ ((2⁻¹ : ℝ) * (volB1 * r ^ (n + 1)))⁻¹ * (((n : ℝ) + 1) * colOscH Hw x r) := by
            refine mul_le_mul (inv_anti₀ (by positivity) hmeas_ge) ?_
              (integral_nonneg fun _ => sq_nonneg _) (by positivity)
            exact opOsc_le_card_mul_colOsc
              (measurableSet_ball.inter (isOpen_halfSpace n).measurableSet)
              (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)) hHw_ball
        _ ≤ ((2⁻¹ : ℝ) * (volB1 * r ^ (n + 1)))⁻¹ *
              (((n : ℝ) + 1) * (C_osc * (K : ℝ) ^ 2 * r ^ ((n : ℝ) + 1 + 2 * (α : ℝ)))) := by
            gcongr
            exact hcol_all x hx r hr
        _ = (2 * ((n : ℝ) + 1) * C_osc / volB1) * (K : ℝ) ^ 2 * (r ^ (α : ℝ)) ^ 2 := by
            have hrpow : (r ^ (n + 1))⁻¹ * r ^ ((n : ℝ) + 1 + 2 * (α : ℝ)) = (r ^ (α : ℝ)) ^ 2 := by
              rw [← Real.rpow_natCast r (n + 1), ← Real.rpow_neg hr.le, ← Real.rpow_add hr,
                ← Real.rpow_natCast (r ^ (α : ℝ)) 2, ← Real.rpow_mul hr.le]
              congr 1; push_cast; ring
            calc ((2⁻¹ : ℝ) * (volB1 * r ^ (n + 1)))⁻¹ *
                  (((n : ℝ) + 1) * (C_osc * (K : ℝ) ^ 2 * r ^ ((n : ℝ) + 1 + 2 * (α : ℝ))))
                = (2 * ((n : ℝ) + 1) * C_osc / volB1) * (K : ℝ) ^ 2 *
                    ((r ^ (n + 1))⁻¹ * r ^ ((n : ℝ) + 1 + 2 * (α : ℝ))) := by field_simp
              _ = _ := by rw [hrpow]
        _ = (C_avg * (K : ℝ) * r ^ (α : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hnonneg : 0 ≤ C_avg * (K : ℝ) * r ^ (α : ℝ) := by positivity
    have hle := le_of_sq_le_sq hosc_sq hnonneg
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hle
  have hcamp := holderOnWith_preciseRepresentative_restrict_of_setAverage_norm_sub_le
    (μ := volume) (Ω := halfSpace n) (c := 2⁻¹) hα (by positivity) hHw_loc
    (fun x hx r _ _ => volume_closedBall_inter_halfSpace_ge hx) hosc_camp
  -- Step 4: Identify `preciseRepresentative μH Hw = Hw` on `halfSpace n` and pass to `D²w`.
  have hrep : ∀ x ∈ halfSpace n, preciseRepresentative μH Hw x = Hw x := fun x hx => by
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 (isOpen_halfSpace n) x hx
    have hcont_at : ContinuousAt Hw x := hHw_cont.continuousAt ((isOpen_halfSpace n).mem_nhds hx)
    refine preciseRepresentative_eq_of_tendsto (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.continuousAt_iff.1 hcont_at (ε / 2) (half_pos hε)
    let r₀ := min (δ / 2) (δ' / 2)
    have hr₀ : 0 < r₀ := lt_min (half_pos hδ) (half_pos hδ')
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    have hcl_sub : closedBall x r ⊆ halfSpace n := fun y hy =>
      hδ_sub (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy)
        (lt_of_lt_of_le hr.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)).le)))
    have hcl_ball : μH.restrict (closedBall x r) = volume.restrict (closedBall x r) := by
      rw [Measure.restrict_restrict measurableSet_closedBall, inter_eq_left.2 hcl_sub]
    have havg_eq : ⨍ y in closedBall x r, Hw y ∂μH = ⨍ y in closedBall x r, Hw y ∂volume := by
      rw [average_eq, average_eq, hcl_ball]
    rw [havg_eq, dist_eq_norm]
    have hpos_v : volume (closedBall x r) ≠ 0 := (measure_closedBall_pos volume x hr.1).ne'
    have hfin_v : volume (closedBall x r) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hHw_int : IntegrableOn Hw (closedBall x r) volume := by
      have h1 : IntegrableOn Hw (closedBall x r) μH :=
        hHw_loc.integrableOn_isCompact (isCompact_closedBall x r)
      simpa [IntegrableOn, hcl_ball] using h1
    have hvr_pos : 0 < volume.real (closedBall x r) := ENNReal.toReal_pos hpos_v hfin_v
    have hconst_int : IntegrableOn (fun _ => Hw x) (closedBall x r) volume :=
      integrableOn_const (C := Hw x) hfin_v
    have hsub_avg : (⨍ y in closedBall x r, Hw y ∂volume) - Hw x =
        ⨍ y in closedBall x r, (Hw y - Hw x) ∂volume := by
      rw [setAverage_eq, setAverage_eq, integral_sub hHw_int hconst_int, setIntegral_const,
        smul_sub, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hvr_pos.ne', one_smul]
    rw [hsub_avg, setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvr_pos.le)]
    calc (volume.real (closedBall x r))⁻¹ * ‖∫ y in closedBall x r, (Hw y - Hw x) ∂volume‖
        ≤ (volume.real (closedBall x r))⁻¹ * ∫ y in closedBall x r, ‖Hw y - Hw x‖ ∂volume :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.2 hvr_pos.le)
      _ ≤ (volume.real (closedBall x r))⁻¹ * ∫ _y in closedBall x r, (ε / 2) ∂volume := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hvr_pos.le)
          refine setIntegral_mono_on (hHw_int.sub hconst_int).norm
            (integrableOn_const (C := ε / 2) hfin_v) measurableSet_closedBall fun y hy => ?_
          have hdy : dist y x < δ' := lt_of_le_of_lt (mem_closedBall.1 hy)
            (lt_of_lt_of_le hr.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ')).le)
          simpa [dist_eq_norm] using (hδ'_sub hdy).le
      _ = ε / 2 := by
          rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hvr_pos.ne', one_mul]
      _ < ε := half_lt_self hε
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have hd := hcamp.dist_le hx hy
  rw [hrep x hx, hrep y hy, dist_eq_norm,
    norm_iteratedGradientChain_one_sub_eq_iteratedFDeriv_two
      (hw.contDiffAt ((isOpen_halfSpace n).mem_nhds hx))
      (hw.contDiffAt ((isOpen_halfSpace n).mem_nhds hy)),
    ← dist_eq_norm] at hd
  refine hd.trans_eq ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), finrank_euclideanSpace_fin]
  simp only [C_camp, NNReal.coe_inv, NNReal.coe_ofNat]
  ring

end PaperLib.PDE
