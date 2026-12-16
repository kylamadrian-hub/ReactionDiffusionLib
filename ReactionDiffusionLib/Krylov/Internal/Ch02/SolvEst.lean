/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.SolvTest

/-!
# Estimates in `W^{1,2}_2(ℝ^{d+1}_T)` for the solvability of Theorem 2.2.12

Infrastructure for Krylov, GSM 96, Theorems 2.2.8 and 2.2.12 (pp. 54, 56).

* `IsW12pSobolev.congr_ae`: membership in `W^{1,2}_p(Ω)` only depends on the a.e. classes.
* `eLpNorm_heat_le`: `‖u_t + Lu − λu‖ ≤ (1 + κ⁻¹d² + |λ|) ‖u‖_{W^{1,2}_2}`.
* `eLpNorm_ux_le`: the term `√λ ‖u_x‖` of Lemma 2.1.1 for all `u ∈ W^{1,2}_2(ℝ^{d+1}_T)`,
  `λ > 0` (Krylov, Remark 2.2.9 drops it "only for brevity").
* `coeffHom`: the family `τ a + (1 − τ) δ` of the method of continuity (proof of Theorem 2.2.12).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `W^{1,2}_p(Ω)` membership only depends on the a.e. classes in `Ω`. -/
theorem IsW12pSobolev.congr_ae {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))}
    {u ut u' ut' : ℝ × (Fin d → ℝ) → ℂ} {ux ux' : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx uxx' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    (h1 : u =ᵐ[volume.restrict Ω] u') (h2 : ut =ᵐ[volume.restrict Ω] ut')
    (h3 : ∀ i, ux i =ᵐ[volume.restrict Ω] ux' i)
    (h4 : ∀ i j, uxx i j =ᵐ[volume.restrict Ω] uxx' i j) :
    IsW12pSobolev p Ω u' ut' ux' uxx' := by
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, hc1, hc2, hc3, hc4⟩ := hu
  have e : ∀ {f F F' : ℝ × (Fin d → ℝ) → ℂ}, F =ᵐ[volume.restrict Ω] F' →
      eLpNorm (f - F) p (volume.restrict Ω) = eLpNorm (f - F') p (volume.restrict Ω) :=
    fun h => eLpNorm_congr_ae (h.mono fun z hz => by simp [hz])
  exact ⟨hu1.ae_eq h1, hu2.ae_eq h2, fun i => (hu3 i).ae_eq (h3 i),
    fun i j => (hu4 i j).ae_eq (h4 i j), v, vt, vx, vxx, hv, hvL, by simpa [e h1] using hc1,
    by simpa [e h2] using hc2, fun i => by simpa [e (h3 i)] using hc3 i,
    fun i j => by simpa [e (h4 i j)] using hc4 i j⟩

section Bounds

variable {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {T : WithBot ℝ}

/-- The operator bound `‖u_t + Lu − λu‖ ≤ (1 + κ⁻¹d² + |λ|) ‖u‖_{W^{1,2}_2}`. -/
theorem eLpNorm_heat_le (ha : IsCh4Coeff κ a) (hκ : 0 < κ) (lam : ℝ)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (huxx : ∀ i j, AEStronglyMeasurable (uxx i j) (volume.restrict (halfSpace d T))) :
    eLpNorm (fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z) 2
        (volume.restrict (halfSpace d T)) ≤
      (1 + ENNReal.ofReal (κ⁻¹ * d ^ 2) + ‖(lam : ℂ)‖ₑ) *
        w12pNorm 2 (halfSpace d T) u ut ux uxx := by
  set ν := volume.restrict (halfSpace d T)
  set W := w12pNorm 2 (halfSpace d T) u ut ux uxx
  obtain ⟨hW1, hW2, -, hW4⟩ := le_w12pNorm (p := 2) (Ω := halfSpace d T) (u := u) (ut := ut)
    (ux := ux) (uxx := uxx)
  have hsum : ∑ i, ∑ j, eLpNorm (uxx i j) 2 ν ≤ W := le_add_self
  have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hL : eLpNorm (modelOp a uxx) 2 ν ≤ ENNReal.ofReal (κ⁻¹ * d ^ 2) * W := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := hessNorm uxx) (c := κ⁻¹ * d ^ 2)
      (aestronglyMeasurable_modelOp ha huxx) (Eventually.of_forall fun z => ?_) 2).trans ?_
    · exact (norm_modelOp_le ha hκ _ z).trans_eq (by
        rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ hessNorm uxx z from Real.sqrt_nonneg _)])
    · gcongr
      exact (eLpNorm_hessNorm_le hp1 huxx).trans hsum
  have hsplit : (fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z) =
      ut + modelOp a uxx - (lam : ℂ) • u := by
    funext z; simp
  rw [hsplit]
  refine (eLpNorm_sub_le hp1).trans ?_
  rw [eLpNorm_const_smul]
  calc eLpNorm (ut + modelOp a uxx) 2 ν + ‖(lam : ℂ)‖ₑ * eLpNorm u 2 ν
      ≤ (eLpNorm ut 2 ν + eLpNorm (modelOp a uxx) 2 ν) + ‖(lam : ℂ)‖ₑ * W := by
        gcongr
        exact eLpNorm_add_le hp1
    _ ≤ (W + ENNReal.ofReal (κ⁻¹ * d ^ 2) * W) + ‖(lam : ℂ)‖ₑ * W := by gcongr
    _ = _ := by ring

theorem modelOp_sub' (b : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (v w : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    modelOp b (v - w) = fun z => modelOp b v z - modelOp b w z :=
  funext fun z => modelOp_sub b v w z

/-- **The `√λ ‖u_x‖` term of Lemma 2.1.1 on `W^{1,2}_2(ℝ^{d+1}_T)`**, `λ > 0`. -/
theorem eLpNorm_ux_le (hκ : 0 < κ) {N : ℝ≥0}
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
    (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev 2 (halfSpace d T) u ut ux uxx) (i : Fin d) :
    ENNReal.ofReal (Real.sqrt lam) * eLpNorm (ux i) 2 (volume.restrict (halfSpace d T)) ≤
      (N : ℝ≥0∞) * eLpNorm (fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z) 2
        (volume.restrict (halfSpace d T)) := by
  set ν := volume.restrict (halfSpace d T)
  have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hu4 := hu.2.2.2.1
  obtain ⟨v, vt, vx, vxx, hv, hvR, hvL, hD⟩ := hu.exists_C0_seq hp1 (by norm_num)
  set D : ℕ → ℝ≥0∞ := fun n => w12pNorm 2 (halfSpace d T) (v n - u) (vt n - ut) (vx n - ux)
    (vxx n - uxx)
  set C : ℝ≥0∞ := 1 + ENNReal.ofReal (κ⁻¹ * d ^ 2) + ‖(lam : ℂ)‖ₑ
  set s : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt lam)
  set f := fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z
  have hbound : ∀ n, s * eLpNorm (ux i) 2 ν ≤ (N : ℝ≥0∞) * eLpNorm f 2 ν +
      ((N : ℝ≥0∞) * C + s) * D n := by
    intro n
    have hL := hN a ha lam hlam T (v n) (vt n) (vx n) (vxx n)
      (IsC12BarWitness.isC12Witness (hv n)) ⟨_, fun z _ hz => (hvR n).choose_spec z hz⟩
    have hgx : eLpNorm (vx n i) 2 ν ≤ eLpNorm (gradNorm (vx n)) 2 ν := by
      refine eLpNorm_mono_real ((hvL n).2.2.1 i).aestronglyMeasurable fun z => ?_
      refine Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum (f := fun k => ‖vx n k z‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    have e1 : eLpNorm (ux i) 2 ν ≤ eLpNorm (vx n i) 2 ν + D n := by
      calc eLpNorm (ux i) 2 ν = eLpNorm (vx n i + (ux i - vx n i)) 2 ν := by
            rw [add_sub_cancel]
        _ ≤ eLpNorm (vx n i) 2 ν + eLpNorm (ux i - vx n i) 2 ν := eLpNorm_add_le hp1
        _ ≤ _ := by
            rw [eLpNorm_sub_comm]
            gcongr
            exact (le_w12pNorm (p := 2) (Ω := halfSpace d T) (u := v n - u) (ut := vt n - ut)
              (ux := vx n - ux) (uxx := vxx n - uxx)).2.2.1 i
    have hfn : (fun z => vt n z + modelOp a (vxx n) z - (lam : ℂ) * v n z) =
        f + fun z => (vt n - ut) z + modelOp a (vxx n - uxx) z - (lam : ℂ) * (v n - u) z := by
      funext z
      simp only [f, Pi.add_apply, Pi.sub_apply, modelOp_sub]
      ring
    have e2 : eLpNorm (fun z => vt n z + modelOp a (vxx n) z - (lam : ℂ) * v n z) 2 ν ≤
        eLpNorm f 2 ν + C * D n := by
      rw [hfn]
      exact (eLpNorm_add_le hp1).trans (add_le_add le_rfl (eLpNorm_heat_le ha hκ lam fun i j =>
        ((hvL n).2.2.2 i j).aestronglyMeasurable.sub (hu4 i j).aestronglyMeasurable))
    have e3 : s * eLpNorm (vx n i) 2 ν ≤ (N : ℝ≥0∞) *
        eLpNorm (fun z => vt n z + modelOp a (vxx n) z - (lam : ℂ) * v n z) 2 ν :=
      (mul_le_mul_right hgx s).trans (le_add_self.trans (le_self_add.trans hL))
    calc s * eLpNorm (ux i) 2 ν ≤ s * eLpNorm (vx n i) 2 ν + s * D n := by
          rw [← mul_add]; gcongr
      _ ≤ (N : ℝ≥0∞) * (eLpNorm f 2 ν + C * D n) + s * D n :=
          add_le_add_left (e3.trans (mul_le_mul_right e2 _)) _
      _ = _ := by ring
  have hC : (N : ℝ≥0∞) * C + s ≠ ⊤ := by finiteness
  have hT : Tendsto (fun n : ℕ => (N : ℝ≥0∞) * eLpNorm f 2 ν + ((N : ℝ≥0∞) * C + s) * D n)
      atTop (𝓝 ((N : ℝ≥0∞) * eLpNorm f 2 ν)) := by
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hD (Or.inr hC))
  exact ge_of_tendsto' hT hbound

end Bounds

/-! ### The homotopy `τ a + (1 − τ) δ` -/

/-- `a_τ(t) = (1 − τ) I + τ a(t)`. -/
def coeffHom (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - τ) • (1 : Matrix (Fin d) (Fin d) ℝ) + τ • a t

theorem modelOp_coeffHom (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    modelOp (coeffHom a τ) uxx z = (1 - τ : ℂ) * ∑ i, uxx i i z + (τ : ℂ) * modelOp a uxx z := by
  simp only [modelOp, coeffHom, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- For `τ ∈ [0, 1]`, `a_τ` satisfies the conditions of §2.1 with `min κ 1`. -/
theorem isCh4Coeff_coeffHom {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (hκ : 0 < κ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : IsCh4Coeff (min κ 1) (coeffHom a τ) := by
  obtain ⟨h1, h2, h3⟩ := ha
  refine ⟨fun i j => ?_, fun t i j => ?_, fun t ξ => ?_⟩
  · simp only [coeffHom, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact aemeasurable_const.add ((h1 i j).const_mul τ)
  · simp only [coeffHom, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h2 t i j,
      Matrix.one_apply, eq_comm]
  · have hs : ∑ i, ∑ j, coeffHom a τ t i j * ξ i * ξ j =
        (1 - τ) * ∑ i, ξ i ^ 2 + τ * ∑ i, ∑ j, a t i j * ξ i * ξ j := by
      simp only [coeffHom, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    obtain ⟨hl, hu⟩ := h3 t ξ
    have h0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hm1 : min κ 1 ≤ κ := min_le_left _ _
    have hm2 : min κ 1 ≤ 1 := min_le_right _ _
    have hm0 : 0 < min κ 1 := lt_min hκ one_pos
    have hi1 : 1 ≤ (min κ 1)⁻¹ := one_le_inv₀ hm0 |>.2 hm2
    have hi2 : κ⁻¹ ≤ (min κ 1)⁻¹ := inv_anti₀ hm0 hm1
    obtain ⟨hτ0, hτ1⟩ := hτ
    rw [hs]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hl hτ0,
        mul_nonneg (mul_nonneg (sub_nonneg.2 hm1) h0) hτ0,
        mul_nonneg (mul_nonneg (sub_nonneg.2 hm2) h0) (sub_nonneg.2 hτ1)]
    · nlinarith [mul_le_mul_of_nonneg_left hu hτ0,
        mul_nonneg (mul_nonneg (sub_nonneg.2 hi1) h0) (sub_nonneg.2 hτ1),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hi2) h0) hτ0]

end ReactionDiffusionLib.Krylov

end
