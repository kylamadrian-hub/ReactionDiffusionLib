/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.SpaceP
public import ReactionDiffusionLib.Krylov.Internal.Ch04b.SharpLp

/-!
# The a priori estimate (7) for `u ∈ C_0^∞(ℝ^{d+1})`

Krylov, GSM 96, Theorem 4.3.7 (p. 107) and the proof of Theorem 4.3.8 (pp. 109–110). The
property `TestEst d κ p` is the estimate `‖u_xx‖_{L_p} ≤ N ‖Lu + u_t‖_{L_p}` for
`u ∈ C_0^∞(ℝ^{d+1})` with `N = N(d, κ, p)` (Theorem 4.3.7(i) for test functions). It holds for
`p > 2` (`testEst_of_two_lt`, the sharp function argument) and for `p = 2` (`testEst_two`,
Theorem 2.2.12: "if `p = 2`, the result is known from before"). Given `TestEst`, the
dissipativity estimate (9) and the interpolation inequality bound every component of
`(u, u_t, u_x, u_xx)` by `C ‖Lu + u_t − λu‖_{L_p}`, `λ > 0` (`test_bound`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A complex `C_0^∞(ℝ^{d+1})` function is in `W^{1,2}_p(Ω)` with its classical derivatives. -/
theorem _root_.ReactionDiffusionLib.Krylov.IsTestC.isW12pSobolevP
    {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (p : ℝ≥0∞)
    (Ω : Set (ℝ × (Fin d → ℝ))) : IsW12pSobolev p Ω φ (dTcF φ) (dXcF φ) (dXXcF φ) := by
  have hL := fun ψ (hψ : IsTestC ψ) => hψ.memLp p (volume.restrict Ω)
  have h1 := hL _ (hφ.fderiv_apply dirT)
  have h2 := fun i => hL _ (hφ.fderiv_apply (dirX i))
  have h3 := fun i j => hL _ ((hφ.fderiv_apply (dirX i)).fderiv_apply (dirX j))
  refine ⟨hL _ hφ, h1, h2, h3, fun _ => φ, fun _ => dTcF φ, fun _ => dXcF φ, fun _ => dXXcF φ,
    fun _ => hφ.isC12BarWitness Ω, fun _ => ⟨hL _ hφ, h1, h2, h3⟩, ?_, ?_, fun i => ?_,
    fun i j => ?_⟩ <;> simp

theorem volume_restrict_halfSpace_bot :
    (volume.restrict (halfSpace d ⊥) : Measure (ℝ × (Fin d → ℝ))) = volume := by
  rw [halfSpace_bot, Measure.restrict_univ]

/-- **Theorem 4.3.7(i) for test functions**: `‖u_xx‖_{L_p} ≤ N ‖Lu + u_t‖_{L_p}` for all
coefficients `a` with constant `κ` and all `u ∈ C_0^∞(ℝ^{d+1})`. -/
def TestEst (d : ℕ) (κ : ℝ) (p : ℝ≥0∞) : Prop :=
  ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
    ∀ u : ℝ × (Fin d → ℝ) → ℂ, IsTestC u →
      eLpNorm (hessNorm (dXXcF u)) p volume ≤ N * eLpNorm (heatF a u) p volume

theorem testEst_of_two_lt {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 2 < p)
    (hpt : p ≠ ∞) : TestEst d κ p :=
  hess_lp_le_test hκ hp hpt

theorem testEst_two {κ : ℝ} (hκ : 0 < κ) : TestEst d κ 2 := by
  obtain ⟨N, hN⟩ := krylov_thm_2_2_12_estimate d hκ
  refine ⟨N, fun a ha u hu => ?_⟩
  have h := hN a ha 0 le_rfl ⊥ _ _ _ _ (hu.isW12pSobolevP 2 (halfSpace d ⊥))
  simp only [volume_restrict_halfSpace_bot, ENNReal.ofReal_zero, zero_mul, add_zero,
    Complex.ofReal_zero, sub_zero] at h
  refine le_add_self.trans (h.trans (le_of_eq ?_))
  congr 1
  congr 1
  funext z
  simp only [heatF]
  ring

/-- **The full estimate for test functions.** Given `TestEst d κ p`, for `λ > 0` there is `C`
such that every component of `(u, u_t, u_x, u_xx)`, `u ∈ C_0^∞`, has `L_p`-norm at most
`C ‖Lu + u_t − λu‖_{L_p}`. -/
theorem test_bound {κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞)
    (hT : TestEst d κ p) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ≥0, ∀ b : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ b →
      ∀ φ : ℝ × (Fin d → ℝ) → ℂ, IsTestC φ →
        let G := eLpNorm (fun z => modelOp b (dXXcF φ) z + dTcF φ z - (lam : ℂ) * φ z) p volume
        eLpNorm φ p volume ≤ C * G ∧ eLpNorm (dTcF φ) p volume ≤ C * G ∧
          (∀ i, eLpNorm (dXcF φ i) p volume ≤ C * G) ∧
          ∀ i j, eLpNorm (dXXcF φ i j) p volume ≤ C * G := by
  obtain ⟨N, hN⟩ := hT
  set K := ENNReal.ofReal (κ⁻¹ * d ^ 2)
  set cE : ℝ≥0∞ := 2 * ENNReal.ofReal lam⁻¹ + 2 + (2 + K * 2) * N
  have hcE : cE ≠ ∞ := by simp only [cE, K]; finiteness
  refine ⟨cE.toNNReal, fun b hb φ hφ => ?_⟩
  intro G
  rw [ENNReal.coe_toNNReal hcE]
  have hφW := hφ.isW12pSobolevP p (halfSpace d ⊥)
  -- `λ‖φ‖ ≤ G`
  have E0 : ENNReal.ofReal lam * eLpNorm φ p volume ≤ G := by
    have h := dissip_W12p hκ hb hlam hp hpt hφW
    simpa only [volume_restrict_halfSpace_bot] using h
  have hlamE : ‖(lam : ℂ)‖ₑ = ENNReal.ofReal lam := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  have E1 : eLpNorm φ p volume ≤ ENNReal.ofReal lam⁻¹ * G := by
    calc eLpNorm φ p volume = ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal lam * eLpNorm φ p volume) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hlam.le), inv_mul_cancel₀ hlam.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  -- the equation
  set g := fun z => modelOp b (dXXcF φ) z + dTcF φ z - (lam : ℂ) * φ z
  have hheat : heatF b φ = g + (lam : ℂ) • φ := by
    funext z; simp only [heatF, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have E2 : eLpNorm (heatF b φ) p volume ≤ 2 * G := by
    rw [hheat]
    refine (eLpNorm_add_le hp.le).trans ?_
    rw [eLpNorm_const_smul, hlamE, two_mul]
    exact add_le_add le_rfl E0
  have E3 : eLpNorm (hessNorm (dXXcF φ)) p volume ≤ 2 * N * G := by
    refine (hN b hb φ hφ).trans ?_
    calc (N : ℝ≥0∞) * eLpNorm (heatF b φ) p volume ≤ N * (2 * G) := by gcongr
      _ = 2 * N * G := by ring
  have E4 : ∀ i j, eLpNorm (dXXcF φ i j) p volume ≤ 2 * N * G := fun i j =>
    (eLpNorm_mono_real (g := hessNorm (dXXcF φ))
      ((hφ.hess i j).memLp p volume).aestronglyMeasurable fun z =>
        norm_entry_le_hessNorm _ z i j).trans E3
  have EL : eLpNorm (fun z => modelOp b (dXXcF φ) z) p volume ≤ K * (2 * N * G) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := hessNorm (dXXcF φ)) (c := κ⁻¹ * d ^ 2)
      (aestronglyMeasurable_modelOp_vol hb fun i j =>
        ((hφ.hess i j).memLp p volume).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_) p).trans ?_
    · exact (norm_modelOp_le hb hκ _ z).trans_eq (by
        rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ hessNorm (dXXcF φ) z from Real.sqrt_nonneg _)])
    · gcongr
  have E5 : eLpNorm (dTcF φ) p volume ≤ (2 + K * 2 * N) * G := by
    have e : dTcF φ = g - (fun z => modelOp b (dXXcF φ) z) + (lam : ℂ) • φ := by
      funext z; simp only [g, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    refine (eLpNorm_add_le hp.le).trans ?_
    rw [eLpNorm_const_smul, hlamE]
    refine (add_le_add (eLpNorm_sub_le hp.le) E0).trans ?_
    calc G + eLpNorm (fun z => modelOp b (dXXcF φ) z) p volume + G ≤ G + K * (2 * N * G) + G := by
          gcongr
      _ = (2 + K * 2 * N) * G := by ring
  have E6 : ∀ i, eLpNorm (dXcF φ i) p volume ≤ (2 * ENNReal.ofReal lam⁻¹ + 2 * N) * G := by
    intro i
    have h := eLpNorm_ux_le_W12p hp hpt (hφ.isW12pSobolevP p univ) i
    refine h.trans ?_
    calc 2 * eLpNorm φ p volume + eLpNorm (dXXcF φ i i) p volume ≤
          2 * (ENNReal.ofReal lam⁻¹ * G) + 2 * N * G := by gcongr; exact E4 i i
      _ = _ := by ring
  have le1 : ENNReal.ofReal lam⁻¹ ≤ cE := by
    simp only [cE]
    exact le_add_right (le_add_right (le_mul_of_one_le_left' (by norm_num)))
  have le2 : 2 * (N : ℝ≥0∞) ≤ cE := by
    simp only [cE]
    exact (mul_le_mul' le_self_add le_rfl).trans le_add_self
  have le3 : 2 + K * 2 * N ≤ cE := by
    simp only [cE]
    calc 2 + K * 2 * N ≤ 2 + (2 + K * 2) * N := by
          gcongr; exact le_add_self
      _ ≤ _ := by rw [add_assoc]; exact le_add_self
  have le4 : 2 * ENNReal.ofReal lam⁻¹ + 2 * N ≤ cE := by
    simp only [cE]
    rw [add_assoc]
    gcongr
    calc 2 * (N : ℝ≥0∞) ≤ (2 + K * 2) * N := by gcongr; exact le_self_add
      _ ≤ _ := le_add_self
  refine ⟨E1.trans (by gcongr), E5.trans (by gcongr), fun i => (E6 i).trans (by gcongr),
    fun i j => (E4 i j).trans (by gcongr)⟩

end ReactionDiffusionLib.Krylov.Ch04b

end
