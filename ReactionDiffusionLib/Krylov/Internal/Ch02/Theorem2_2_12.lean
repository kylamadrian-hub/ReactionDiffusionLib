/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.DensityW12p
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_1_1
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Krylov, Theorem 2.2.12 (p. 56): the estimate (10), `k = 0`

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §2, p. 56:

"**12. Theorem.** Let `λ > 0` and let `L` be the operator from Section 1, `k ≥ 0`,
`f ∈ W^{0,k}_2(ℝ^{d+1}_T)`. Then there exists a unique solution `u ∈ W^{1,k+2}_2(ℝ^{d+1}_T)` of
equation (1.1). Furthermore, for any `u ∈ W^{1,k+2}_2(ℝ^{d+1}_T)` and `λ ≥ 0` we have
`‖u_t‖_{W^{0,k}_2(ℝ^{d+1}_T)} + ‖u_xx‖_{W^{0,k}_2(ℝ^{d+1}_T)} + λ‖u‖_{W^{0,k}_2(ℝ^{d+1}_T)}`
`≤ N(d, κ, k) ‖u_t + Lu − λu‖_{W^{0,k}_2(ℝ^{d+1}_T)}`. (10)"

Proof: "Estimate (10) follows immediately for `λ > 0` from Lemma 1.1 and the definition of
`W^{0,k}_2(ℝ^{d+1}_T)`. For `λ = 0` we get it by continuity."

This file proves the estimate (10) for `k = 0` (`krylov_thm_2_2_12_estimate`), by the density of
`C_0^{1,2}` (`IsW12pSobolev.exists_C0_seq`) and Lemma 2.1.1, then `λ ↓ 0`. The solvability part
is not proved here.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ}

theorem hessNorm_eq_norm {X : Type*} (v : Fin d → Fin d → X → ℂ) (z : X) :
    hessNorm v z = ‖WithLp.toLp 2 (fun p : Fin d × Fin d => v p.1 p.2 z)‖ := by
  rw [EuclideanSpace.norm_eq, hessNorm, ← Fintype.sum_prod_type']

theorem hessNorm_add_le {X : Type*} (v w : Fin d → Fin d → X → ℂ) (z : X) :
    hessNorm (v + w) z ≤ hessNorm v z + hessNorm w z := by
  rw [hessNorm_eq_norm, hessNorm_eq_norm, hessNorm_eq_norm]
  exact (norm_add_le _ _).trans_eq' (by congr 1)

theorem hessNorm_le_sum {X : Type*} (v : Fin d → Fin d → X → ℂ) (z : X) :
    hessNorm v z ≤ ∑ i, ∑ j, ‖v i j z‖ := by
  rw [hessNorm, Real.sqrt_le_left]
  · rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem modelOp_sub (a : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (v w : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    modelOp a (v - w) z = modelOp a v z - modelOp a w z := by
  simp [modelOp, mul_sub, Finset.sum_sub_distrib]

theorem aestronglyMeasurable_modelOp {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {T : WithBot ℝ} {v : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : ∀ i j, AEStronglyMeasurable (v i j) (volume.restrict (halfSpace d T))) :
    AEStronglyMeasurable (modelOp a v) (volume.restrict (halfSpace d T)) := by
  have haz : ∀ i j, AEMeasurable (fun z : ℝ × (Fin d → ℝ) => a z.1 i j)
      (volume.restrict (halfSpace d T)) := by
    intro i j
    rw [volume_restrict_halfSpace]
    exact ((ha.1 i j).mono_measure Measure.restrict_le_self).comp_fst
  unfold modelOp
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      (Complex.measurable_ofReal.comp_aemeasurable (haz i j)).aestronglyMeasurable.mul (hv i j)

theorem aestronglyMeasurable_hessNorm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : Fin d → Fin d → X → ℂ} (hv : ∀ i j, AEStronglyMeasurable (v i j) μ) :
    AEStronglyMeasurable (hessNorm v) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable (Finset.aestronglyMeasurable_fun_sum _
    fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ => ((hv i j).norm.pow 2))

/-- `‖|v_xx|‖_{L_p} ≤ Σ_{i,j} ‖v_{x^i x^j}‖_{L_p}`. -/
theorem eLpNorm_hessNorm_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {v : Fin d → Fin d → X → ℂ} (hv : ∀ i j, AEStronglyMeasurable (v i j) μ) :
    eLpNorm (hessNorm v) p μ ≤ ∑ i, ∑ j, eLpNorm (v i j) p μ := by
  refine (eLpNorm_mono_real (aestronglyMeasurable_hessNorm hv)
    (g := ∑ i, ∑ j, fun z => ‖v i j z‖) fun z => ?_).trans ?_
  · rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ hessNorm v z from Real.sqrt_nonneg _)]
    simpa using hessNorm_le_sum v z
  · refine (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (eLpNorm_norm _ (hv i j)).le

/-- The estimate (10) for `λ > 0`. -/
theorem estimate_2_2_12_pos {κ : ℝ} (hκ : 0 < κ) {N : ℝ≥0}
    (hN : ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 < lam →
      ∀ (T : WithBot ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
        (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
        IsC12Witness (halfSpace d T) u ut ux uxx →
        (∃ R : ℝ, ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → u z = 0) →
        eLpNorm ut 2 (volume.restrict (halfSpace d T)) +
            eLpNorm (hessNorm uxx) 2 (volume.restrict (halfSpace d T)) +
            ENNReal.ofReal (Real.sqrt lam) *
              eLpNorm (gradNorm ux) 2 (volume.restrict (halfSpace d T)) +
            ENNReal.ofReal lam * eLpNorm u 2 (volume.restrict (halfSpace d T)) ≤
          (N : ℝ≥0∞) * eLpNorm (fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z) 2
            (volume.restrict (halfSpace d T)))
    {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam)
    {T : WithBot ℝ} {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev 2 (halfSpace d T) u ut ux uxx) :
    eLpNorm ut 2 (volume.restrict (halfSpace d T)) +
        eLpNorm (hessNorm uxx) 2 (volume.restrict (halfSpace d T)) +
        ENNReal.ofReal lam * eLpNorm u 2 (volume.restrict (halfSpace d T)) ≤
      (N : ℝ≥0∞) * eLpNorm (fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z) 2
        (volume.restrict (halfSpace d T)) := by
  set ν := volume.restrict (halfSpace d T)
  have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hum := hu
  obtain ⟨hu1, hu2, hu3, hu4, -⟩ := hum
  obtain ⟨v, vt, vx, vxx, hv, hvR, hvL, hD⟩ := hu.exists_C0_seq hp1 (by norm_num)
  set D : ℕ → ℝ≥0∞ := fun n => w12pNorm 2 (halfSpace d T) (v n - u) (vt n - ut) (vx n - ux)
    (vxx n - uxx)
  have hdc := fun n => le_w12pNorm (p := 2) (Ω := halfSpace d T) (u := v n - u)
    (ut := vt n - ut) (ux := vx n - ux) (uxx := vxx n - uxx)
  have hsum : ∀ n, ∑ i, ∑ j, eLpNorm ((vxx n - uxx) i j) 2 ν ≤ D n := fun n => le_add_self
  set K : ℝ≥0∞ := ENNReal.ofReal (κ⁻¹ * d ^ 2)
  set f : ℝ × (Fin d → ℝ) → ℂ := fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z
  have hbound : ∀ n, eLpNorm ut 2 ν + eLpNorm (hessNorm uxx) 2 ν +
      ENNReal.ofReal lam * eLpNorm u 2 ν ≤ (N : ℝ≥0∞) * eLpNorm f 2 ν +
        ((N : ℝ≥0∞) * (1 + K + ENNReal.ofReal lam) + (2 + ENNReal.ofReal lam)) * D n := by
    intro n
    obtain ⟨hd1, hd2, -, -⟩ := hdc n
    have hL := hN a ha lam hlam T (v n) (vt n) (vx n) (vxx n) (IsC12BarWitness.isC12Witness (hv n))
      ⟨_, fun z _ hz => (hvR n).choose_spec z hz⟩
    -- the left-hand side
    have e1 : eLpNorm ut 2 ν ≤ eLpNorm (vt n) 2 ν + D n := by
      calc eLpNorm ut 2 ν = eLpNorm (vt n + (ut - vt n)) 2 ν := by rw [add_sub_cancel]
        _ ≤ eLpNorm (vt n) 2 ν + eLpNorm (ut - vt n) 2 ν := eLpNorm_add_le hp1
        _ ≤ _ := by rw [eLpNorm_sub_comm]; gcongr
    have e2 : eLpNorm (hessNorm uxx) 2 ν ≤ eLpNorm (hessNorm (vxx n)) 2 ν + D n := by
      have hm : ∀ i j, AEStronglyMeasurable ((uxx - vxx n) i j) ν := fun i j =>
        ((hu4 i j).aestronglyMeasurable.sub ((hvL n).2.2.2 i j).aestronglyMeasurable)
      calc eLpNorm (hessNorm uxx) 2 ν
          ≤ eLpNorm (hessNorm (vxx n) + hessNorm (uxx - vxx n)) 2 ν := by
            refine eLpNorm_mono_real (aestronglyMeasurable_hessNorm fun i j =>
              (hu4 i j).aestronglyMeasurable) fun z => ?_
            rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ hessNorm uxx z from Real.sqrt_nonneg _),
              Pi.add_apply]
            simpa using hessNorm_add_le (vxx n) (uxx - vxx n) z
        _ ≤ eLpNorm (hessNorm (vxx n)) 2 ν + eLpNorm (hessNorm (uxx - vxx n)) 2 ν :=
            eLpNorm_add_le hp1
        _ ≤ eLpNorm (hessNorm (vxx n)) 2 ν + D n := by
            gcongr
            refine (eLpNorm_hessNorm_le hp1 hm).trans ((Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum fun j _ => ?_).trans (hsum n))
            rw [Pi.sub_apply, Pi.sub_apply, eLpNorm_sub_comm]
            rfl
    have e3 : eLpNorm u 2 ν ≤ eLpNorm (v n) 2 ν + D n := by
      calc eLpNorm u 2 ν = eLpNorm (v n + (u - v n)) 2 ν := by rw [add_sub_cancel]
        _ ≤ eLpNorm (v n) 2 ν + eLpNorm (u - v n) 2 ν := eLpNorm_add_le hp1
        _ ≤ _ := by rw [eLpNorm_sub_comm]; gcongr
    -- the right-hand side
    have hfn : (fun z => vt n z + modelOp a (vxx n) z - (lam : ℂ) * v n z) =
        f + ((vt n - ut) + modelOp a (vxx n - uxx) - (lam : ℂ) • (v n - u)) := by
      funext z
      simp only [f, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, modelOp_sub]
      ring
    have hmx : AEStronglyMeasurable (modelOp a (vxx n - uxx)) ν :=
      aestronglyMeasurable_modelOp ha fun i j =>
        ((hvL n).2.2.2 i j).aestronglyMeasurable.sub (hu4 i j).aestronglyMeasurable
    have e4 : eLpNorm (modelOp a (vxx n - uxx)) 2 ν ≤ K * D n := by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := hessNorm (vxx n - uxx))
        (c := κ⁻¹ * d ^ 2) hmx
        (Eventually.of_forall fun z => ?_) 2).trans ?_
      · exact (norm_modelOp_le ha hκ _ z).trans_eq (by
          rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ hessNorm (vxx n - uxx) z from
            Real.sqrt_nonneg _)])
      · gcongr
        exact (eLpNorm_hessNorm_le hp1 fun i j => ((hvL n).2.2.2 i j).aestronglyMeasurable.sub
          (hu4 i j).aestronglyMeasurable).trans (hsum n)
    have e5 : eLpNorm (fun z => vt n z + modelOp a (vxx n) z - (lam : ℂ) * v n z) 2 ν ≤
        eLpNorm f 2 ν + (1 + K + ENNReal.ofReal lam) * D n := by
      rw [hfn]
      refine (eLpNorm_add_le hp1).trans (add_le_add le_rfl ?_)
      refine (eLpNorm_sub_le hp1).trans ?_
      rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      calc eLpNorm (vt n - ut + modelOp a (vxx n - uxx)) 2 ν +
            ENNReal.ofReal lam * eLpNorm (v n - u) 2 ν
          ≤ (eLpNorm (vt n - ut) 2 ν + eLpNorm (modelOp a (vxx n - uxx)) 2 ν) +
            ENNReal.ofReal lam * D n := by gcongr; exact eLpNorm_add_le hp1
        _ ≤ (D n + K * D n) + ENNReal.ofReal lam * D n := by gcongr
        _ = _ := by ring
    calc eLpNorm ut 2 ν + eLpNorm (hessNorm uxx) 2 ν + ENNReal.ofReal lam * eLpNorm u 2 ν
        ≤ (eLpNorm (vt n) 2 ν + D n) + (eLpNorm (hessNorm (vxx n)) 2 ν + D n) +
            ENNReal.ofReal lam * (eLpNorm (v n) 2 ν + D n) := by gcongr
      _ = (eLpNorm (vt n) 2 ν + eLpNorm (hessNorm (vxx n)) 2 ν +
            ENNReal.ofReal lam * eLpNorm (v n) 2 ν) + (2 + ENNReal.ofReal lam) * D n := by ring
      _ ≤ (N : ℝ≥0∞) * eLpNorm (fun z => vt n z + modelOp a (vxx n) z - (lam : ℂ) * v n z) 2 ν +
            (2 + ENNReal.ofReal lam) * D n := by
          gcongr
          exact (add_le_add (le_self_add : eLpNorm (vt n) 2 ν + eLpNorm (hessNorm (vxx n)) 2 ν ≤
            _ + ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm (vx n)) 2 ν) le_rfl).trans hL
      _ ≤ (N : ℝ≥0∞) * (eLpNorm f 2 ν + (1 + K + ENNReal.ofReal lam) * D n) +
            (2 + ENNReal.ofReal lam) * D n := by gcongr
      _ = _ := by ring
  have hC : (N : ℝ≥0∞) * (1 + K + ENNReal.ofReal lam) + (2 + ENNReal.ofReal lam) ≠ ⊤ := by
    finiteness
  have hT : Tendsto (fun n : ℕ => (N : ℝ≥0∞) * eLpNorm f 2 ν +
      ((N : ℝ≥0∞) * (1 + K + ENNReal.ofReal lam) + (2 + ENNReal.ofReal lam)) * D n) atTop
      (𝓝 ((N : ℝ≥0∞) * eLpNorm f 2 ν)) := by
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hD (Or.inr hC))
  exact ge_of_tendsto' hT hbound

/-- **Krylov, Theorem 2.2.12 (p. 56), estimate (10), `k = 0`.** Let `κ > 0`. There is
`N = N(d, κ)` such that for every coefficient `a` as in §2.1, every `λ ≥ 0`, `T ∈ [−∞, ∞)` and
`u ∈ W^{1,2}_2(ℝ^{d+1}_T)`:
`‖u_t‖ + ‖u_xx‖ + λ‖u‖ ≤ N ‖u_t + Lu − λu‖` in `L_2(ℝ^{d+1}_T)`. -/
theorem krylov_thm_2_2_12_estimate (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 ≤ lam →
      ∀ (T : WithBot ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
        (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
        IsW12pSobolev 2 (halfSpace d T) u ut ux uxx →
        eLpNorm ut 2 (volume.restrict (halfSpace d T)) +
            eLpNorm (hessNorm uxx) 2 (volume.restrict (halfSpace d T)) +
            ENNReal.ofReal lam * eLpNorm u 2 (volume.restrict (halfSpace d T)) ≤
          (N : ℝ≥0∞) * eLpNorm (fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z) 2
            (volume.restrict (halfSpace d T)) := by
  obtain ⟨N, hN⟩ := krylov_lemma_2_1_1_c12 d hκ
  refine ⟨N, fun a ha lam hlam T u ut ux uxx hu => ?_⟩
  rcases hlam.lt_or_eq with hlam | rfl
  · exact estimate_2_2_12_pos hκ hN ha hlam hu
  -- `λ = 0` by continuity
  set ν := volume.restrict (halfSpace d T)
  have hu1 : eLpNorm u 2 ν < ⊤ := hu.1
  simp only [ENNReal.ofReal_zero, zero_mul, add_zero, Complex.ofReal_zero, sub_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set c : ℝ := (ε : ℝ) / ((N : ℝ) * (eLpNorm u 2 ν).toReal + 1)
  have hc : 0 < c := by positivity
  have h := estimate_2_2_12_pos hκ hN ha hc hu
  have hsplit : (fun z => ut z + modelOp a uxx z - (c : ℂ) * u z) =
      (fun z => ut z + modelOp a uxx z) - (c : ℂ) • u := by
    funext z; simp
  rw [hsplit] at h
  refine (le_self_add.trans h).trans ?_
  refine (mul_le_mul_right (eLpNorm_sub_le (by norm_num)) _).trans ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_add]
  gcongr
  have hU : 0 ≤ (eLpNorm u 2 ν).toReal := ENNReal.toReal_nonneg
  calc (N : ℝ≥0∞) * (ENNReal.ofReal c * eLpNorm u 2 ν)
      = ENNReal.ofReal ((N : ℝ) * c * (eLpNorm u 2 ν).toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hu1.ne, mul_assoc]
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show (N : ℝ) * c * (eLpNorm u 2 ν).toReal = (ε : ℝ) *
          ((N : ℝ) * (eLpNorm u 2 ν).toReal / ((N : ℝ) * (eLpNorm u 2 ν).toReal + 1)) by
            simp only [c]; ring]
        exact mul_le_of_le_one_right ε.2 (div_le_one_of_le₀ (by linarith) (by positivity))
    _ = ε := ENNReal.ofReal_coe_nnreal

end ReactionDiffusionLib.Krylov

end
