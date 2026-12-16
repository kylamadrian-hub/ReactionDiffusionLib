/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.DualIBP

/-!
# Theorem 4.3.8, case `1 < p < 2`: the duality argument

Krylov, GSM 96, proof of Theorem 4.3.8 (p. 110): "Case `1 < p < 2`. Here we are going to use a
duality argument. [...] Changing the variable `t → −t` shows that the result of case `p > 2` is
applicable to the operator `L − ∂_t − λ` in place of `L + ∂_t − λ`. Therefore, for
`u, v ∈ C_0^∞(ℝ^{d+1})` by integrating by parts we find `∫ u_xx (Lv − v_t − λv) dxdt =
∫ v_xx (Lu + u_t − λu) dxdt ≤ ‖v_xx‖_{𝓛_q}‖f‖_{𝓛_p} ≤ N‖Lv − v_t − λv‖_{𝓛_q}‖f‖_{𝓛_p}` [...]
Since `(L − ∂_t − λ)C_0^∞(ℝ^{d+1})` is dense in `𝓛_q(ℝ^{d+1})`, we conclude that for any
`g ∈ 𝓛_q(ℝ^{d+1})`, `∫ u_xx g dxdt ≤ N_1‖g‖_{𝓛_q}‖f‖_{𝓛_p}`. By a well-known fact from
integration theory we infer `‖u_xx‖_{𝓛_p} ≤ N_1‖f‖_{𝓛_p}`."

Here: the time reflection `reflE`, the density of `(L − ∂_t − λ)C_0^∞` in `L_q` (from the
solvability for `q > 2` and the density of test functions, `adj_dense`), the estimate for the
adjoint (`adj_est`), and the duality step with `g = ū|u|^{p−2}`; letting `λ ↓ 0` gives
`TestEst d κ p` (`testEst_of_lt_two`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate

variable {d : ℕ} {κ : ℝ}

/-- The time reflection `(t, x) ↦ (−t, x)`. -/
noncomputable def reflE (d : ℕ) : (ℝ × (Fin d → ℝ)) ≃L[ℝ] (ℝ × (Fin d → ℝ)) :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ _)

@[simp] theorem reflE_apply (z : ℝ × (Fin d → ℝ)) : reflE d z = (-z.1, z.2) := rfl

theorem reflE_reflE (z : ℝ × (Fin d → ℝ)) : reflE d (reflE d z) = z := by simp

theorem measurePreserving_reflE : MeasurePreserving (reflE d) volume volume :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)

theorem _root_.ReactionDiffusionLib.Krylov.IsTestC.comp_reflE
    {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) :
    IsTestC (φ ∘ reflE d) :=
  ⟨hφ.1.comp (reflE d).contDiff, hφ.2.comp_homeomorph (reflE d).toHomeomorph⟩

theorem dd_comp_reflE (φ : ℝ × (Fin d → ℝ) → ℂ) (v : ℝ × (Fin d → ℝ)) :
    dd v (φ ∘ reflE d) = dd (reflE d v) φ ∘ reflE d := by
  funext z
  simp only [dd, Function.comp_apply]
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  rfl

theorem dXXc_comp_reflE (φ : ℝ × (Fin d → ℝ) → ℂ) (i j : Fin d) :
    dXXcF (φ ∘ reflE d) i j = dXXcF φ i j ∘ reflE d := by
  have hx : ∀ k : Fin d, reflE d (dirX k) = dirX k := fun k => by ext <;> simp [dirX]
  rw [dXXc_eq, dXXc_eq, dd_comp_reflE, hx, dd_comp_reflE, hx]

theorem dTc_comp_reflE (φ : ℝ × (Fin d → ℝ) → ℂ) :
    dTcF (φ ∘ reflE d) = fun z => -dTcF φ (reflE d z) := by
  have ht : reflE d (dirT : ℝ × (Fin d → ℝ)) = -dirT := by ext <;> simp [dirT]
  have h := dd_comp_reflE φ dirT
  rw [ht] at h
  funext z
  change dd dirT (φ ∘ reflE d) z = _
  rw [h]
  simp [dd, dTcF]

theorem isCh4Coeff_neg {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a) :
    IsCh4Coeff κ fun t => a (-t) :=
  ⟨fun i j => (ha.1 i j).comp_quasiMeasurePreserving
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving,
    fun t => ha.2.1 (-t), fun t => ha.2.2 (-t)⟩

/-- `(L − ∂_t − λ)(φ ∘ R) = ((L̃ + ∂_t − λ)φ) ∘ R`, `R(t, x) = (−t, x)`, `ã(t) = a(−t)`. -/
theorem adj_reflE (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (φ : ℝ × (Fin d → ℝ) → ℂ) :
    (fun z => modelOp a (dXXcF (φ ∘ reflE d)) z - dTcF (φ ∘ reflE d) z -
        (lam : ℂ) * (φ ∘ reflE d) z) =
      (fun z => modelOp (fun t => a (-t)) (dXXcF φ) z + dTcF φ z - (lam : ℂ) * φ z) ∘ reflE d := by
  funext z
  simp only [dXXc_comp_reflE, dTc_comp_reflE, modelOp, Function.comp_apply, reflE_apply, neg_neg]
  ring

theorem eLpNorm_comp_reflE {F : ℝ × (Fin d → ℝ) → ℂ} (hF : AEStronglyMeasurable F volume)
    (p : ℝ≥0∞) : eLpNorm (F ∘ reflE d) p volume = eLpNorm F p volume :=
  eLpNorm_comp_measurePreserving hF measurePreserving_reflE

/-- **The estimate for the adjoint**, from `TestEst d κ q` by the time reflection:
`‖D_jD_i(φ ∘ R)‖_{L_q} ≤ N ‖(L − ∂_t − λ)(φ ∘ R)‖_{L_q}`, `N` independent of `λ`. -/
theorem adj_est (hκ : 0 < κ) {q : ℝ≥0∞} (hq : 1 < q) (hqt : q ≠ ∞) (hT : TestEst d κ q) :
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 < lam →
      ∀ φ : ℝ × (Fin d → ℝ) → ℂ, IsTestC φ → ∀ i j,
        eLpNorm (dXXcF (φ ∘ reflE d) i j) q volume ≤
          N * eLpNorm (fun z => modelOp a (dXXcF (φ ∘ reflE d)) z - dTcF (φ ∘ reflE d) z -
            (lam : ℂ) * (φ ∘ reflE d) z) q volume := by
  obtain ⟨N, hN⟩ := test_est7 hκ hq hqt hT
  refine ⟨N, fun a ha lam hlam φ hφ i j => ?_⟩
  have h := hN _ (isCh4Coeff_neg ha) lam hlam φ hφ
  have hH : AEStronglyMeasurable (fun z => modelOp (fun t => a (-t)) (dXXcF φ) z + dTcF φ z -
      (lam : ℂ) * φ z) volume :=
    (((memLp_modelOp_of hκ (isCh4Coeff_neg ha) le_rfl fun i j =>
      (hφ.hess i j).memLp 1 volume).add ((hφ.ddir dirT).memLp 1 volume)).sub
      ((hφ.memLp 1 volume).const_mul (lam : ℂ))).aestronglyMeasurable
  rw [adj_reflE, eLpNorm_comp_reflE hH, dXXc_comp_reflE,
    eLpNorm_comp_reflE ((hφ.hess i j).1.continuous.aestronglyMeasurable)]
  calc eLpNorm (dXXcF φ i j) q volume ≤ ∑ i, ∑ j, eLpNorm (dXXcF φ i j) q volume :=
        (Finset.single_le_sum (f := fun j => eLpNorm (dXXcF φ i j) q volume)
          (fun _ _ => zero_le) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, eLpNorm (dXXcF φ i j) q volume)
            (fun _ _ => zero_le) (Finset.mem_univ i))
    _ ≤ _ := le_add_self.trans le_self_add
    _ ≤ _ := h

end ReactionDiffusionLib.Krylov.Ch04b

end
