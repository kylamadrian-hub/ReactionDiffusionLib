/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.SolvTest
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Krylov, Theorem 2.1.6 (p. 50) for `p = 2`

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, p. 50:

"**6. Theorem.** The set `(∂_t + Δ − λ)C_0^∞(ℝ^{d+1})` is dense in `L_p(ℝ^{d+1})` for any
`p ∈ [1, ∞)`."

Here `λ > 0` (the standing assumption of §2.1, p. 45). The case `p = 2` is proved
(`krylov_thm_2_1_6_two`). Krylov sets the proof as an exercise, modelled on Theorem 1.1.6 and
the maximum principle (Lemma 2.1.7). In `L_2` we argue by duality: if `g ∈ L_2` is orthogonal
to `(∂_t + Δ − λ)φ` for all `φ ∈ C_0^∞`, then for each real `ψ ∈ C_0^∞` the correlation
`V(y) = ∫ g(w) ψ(w + y) dw` lies in `W^{1,2}_2(ℝ^{d+1})` (Young's inequality) and solves
`V_t + ΔV − λV = 0`; the a priori estimate (10) of Theorem 2.2.12 (with `L = Δ`) gives `V = 0`,
so `∫ g ψ = V(0) = 0` for all `ψ`, and `g = 0`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal ComplexConjugate InnerProductSpace ContDiff

variable {d : ℕ}

theorem halfSpace_bot (d : ℕ) : halfSpace d ⊥ = univ := by
  ext z
  simp [halfSpace]

/-- **The adjoint equation has only the trivial solution in `L_2`.** If `g ∈ L_2(ℝ^{d+1})`
satisfies `∫ ((∂_t + Δ − λ)ψ) g = 0` for every real `ψ ∈ C_0^∞(ℝ^{d+1})` and `λ > 0`, then
`g = 0` almost everywhere. -/
theorem ae_eq_zero_of_heatR_orthogonal {lam : ℝ} (hlam : 0 < lam) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : MemLp g 2 volume)
    (horth : ∀ ψ, IsTestR ψ → ∫ w, (heatR lam ψ w : ℂ) * g w = 0) : g =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.locallyIntegrable one_le_two)
    fun ψ hψ hψs => ?_
  have hT : IsTestR ψ := ⟨hψ, hψs⟩
  have hzero : ∀ y, corr volume g (dT ψ) y + ∑ i, corr volume g (dXX ψ i i) y -
      (lam : ℂ) * corr volume g ψ y = 0 := by
    intro y
    rw [corr_heatR hg hT lam y]
    have h1 := horth _ (hT.comp_add y)
    rw [heatR_comp_add] at h1
    unfold corr
    simpa only [mul_comm] using h1
  obtain ⟨N, hN⟩ := krylov_thm_2_2_12_estimate d (by norm_num : (0 : ℝ) < 1 / 2)
  have hE := hN _ isCh4Coeff_one lam hlam.le ⊥ _ _ _ _ (isW12pSobolev_corr hg hT (halfSpace d ⊥))
  have hrhs : (fun z => corr volume g (dT ψ) z +
      modelOp (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ)) (fun i j => corr volume g (dXX ψ i j)) z -
        (lam : ℂ) * corr volume g ψ z) = 0 := by
    funext z
    rw [modelOp_one]
    exact hzero z
  rw [hrhs, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero, add_eq_zero] at hE
  have hV : eLpNorm (corr volume g ψ) 2 volume = 0 := by
    have h2 := hE.2
    rw [halfSpace_bot, Measure.restrict_univ, mul_eq_zero] at h2
    exact h2.resolve_left (by simpa using hlam)
  rw [eLpNorm_eq_zero_iff two_ne_zero] at hV
  have hV0 := congrFun ((continuous_corr hg hT.continuous hT.2).ae_eq_iff_eq volume
    continuous_const |>.1 hV) 0
  simp only [corr, add_zero] at hV0
  simp only [Complex.real_smul, mul_comm (ψ _ : ℂ)]
  exact hV0

/-- `(∂_t + Δ − λ)φ ∈ L_2` for `φ ∈ C_0^∞`. -/
theorem IsTestC.memLp_heatOpC {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (lam : ℝ)
    (μ : Measure (ℝ × (Fin d → ℝ))) [IsFiniteMeasureOnCompacts μ] :
    MemLp (heatOpC lam φ) 2 μ := by
  have he : heatOpC lam φ = dTcF φ + (∑ i, dXXcF φ i i) - (lam : ℂ) • φ := by
    funext z
    simp [heatOpC, Finset.sum_apply]
  rw [he]
  exact (((hφ.fderiv_apply dirT).memLp 2 μ).add (memLp_finsetSum' _ fun i _ =>
    ((hφ.fderiv_apply (dirX i)).fderiv_apply (dirX i)).memLp 2 μ)).sub
    ((hφ.memLp 2 μ).const_smul _)

theorem heatOpC_zero (lam : ℝ) : heatOpC lam (0 : ℝ × (Fin d → ℝ) → ℂ) = 0 := by
  simpa using heatOpC_smul lam (IsTestC.zero (d := d)) 0

/-- The subspace `(∂_t + Δ − λ)C_0^∞(ℝ^{d+1})` of `L_2(ℝ^{d+1})`. -/
noncomputable def heatRange (d : ℕ) (lam : ℝ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (ℝ × (Fin d → ℝ)))) where
  carrier := {F | ∃ φ, IsTestC φ ∧ (F : ℝ × (Fin d → ℝ) → ℂ) =ᵐ[volume] heatOpC lam φ}
  zero_mem' := ⟨0, IsTestC.zero, by rw [heatOpC_zero]; exact Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro F G ⟨φ, hφ, hF⟩ ⟨ψ, hψ, hG⟩
    refine ⟨φ + ψ, hφ.add hψ, ?_⟩
    rw [heatOpC_add lam hφ hψ]
    filter_upwards [Lp.coeFn_add F G, hF, hG] with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.add_apply]
  smul_mem' := by
    rintro c F ⟨φ, hφ, hF⟩
    refine ⟨c • φ, hφ.const_smul c, ?_⟩
    rw [heatOpC_smul lam hφ c]
    filter_upwards [Lp.coeFn_smul c F, hF] with z h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.smul_apply]

/-- `(heatRange d λ)ᗮ = 0` for `λ > 0`. -/
theorem heatRange_orthogonal_eq_bot {lam : ℝ} (hlam : 0 < lam) : (heatRange d lam)ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun g hg => ?_
  rw [Submodule.mem_orthogonal] at hg
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ae_eq_zero_of_heatR_orthogonal hlam (Lp.memLp g) fun ψ hψ => ?_
  have hm := hψ.ofReal.memLp_heatOpC lam volume
  have hu : hm.toLp _ ∈ heatRange d lam := ⟨_, hψ.ofReal, hm.coeFn_toLp⟩
  have h0 := hg _ hu
  rw [L2.inner_def] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with z hz
  rw [RCLike.inner_apply, hz, heatOpC_ofReal lam hψ, Complex.conj_ofReal, mul_comm]

/-- **Krylov, Theorem 2.1.6 (p. 50), `p = 2`.** For `λ > 0`, the set
`(∂_t + Δ − λ)C_0^∞(ℝ^{d+1})` is dense in `L_2(ℝ^{d+1})`. Here `C_0^∞(ℝ^{d+1})` consists of the
infinitely differentiable complex functions with compact support, and
`(∂_t + Δ − λ)φ = ∂_t φ + Σ_i D_i D_i φ − λφ` (derivatives along `(1, 0)` and `(0, e_i)`). -/
theorem krylov_thm_2_1_6_two (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Dense {F : Lp ℂ 2 (volume : Measure (ℝ × (Fin d → ℝ))) | ∃ φ : ℝ × (Fin d → ℝ) → ℂ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (F : ℝ × (Fin d → ℝ) → ℂ) =ᵐ[volume] fun z => fderiv ℝ φ z ((1 : ℝ), 0) +
        ∑ i, fderiv ℝ (fun w => fderiv ℝ φ w ((0 : ℝ), Pi.single i 1)) z
          ((0 : ℝ), Pi.single i 1) - (lam : ℂ) * φ z} := by
  have h : (heatRange d lam).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.2 (heatRange_orthogonal_eq_bot hlam)
  have hd := (Submodule.dense_iff_topologicalClosure_eq_top).2 h
  convert hd using 2 with F
  simp only [heatRange, Submodule.coe_set_mk, AddSubmonoid.coe_set_mk,
    AddSubsemigroup.coe_set_mk, IsTestC, and_assoc]
  rfl

/-- The approximation form of Theorem 2.1.6 used below: every `f ∈ L_2(ℝ^{d+1})` is approximated
by `(∂_t + Δ − λ)φ`, `φ ∈ C_0^∞`. -/
theorem exists_isTestC_heatOpC_near {lam : ℝ} (hlam : 0 < lam) {f : ℝ × (Fin d → ℝ) → ℂ}
    (hf : MemLp f 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ, IsTestC φ ∧ eLpNorm (heatOpC lam φ - f) 2 volume < ENNReal.ofReal ε := by
  have h : (heatRange d lam).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.2 (heatRange_orthogonal_eq_bot hlam)
  have hd := (Submodule.dense_iff_topologicalClosure_eq_top).2 h
  obtain ⟨F, ⟨φ, hφ, hF⟩, hdist⟩ := Metric.mem_closure_iff.1 (hd (hf.toLp f)) ε hε
  refine ⟨φ, hφ, ?_⟩
  rw [Lp.dist_def] at hdist
  have hfin : eLpNorm (⇑(hf.toLp f) - ⇑F) 2 volume ≠ ⊤ :=
    ((Lp.memLp _).sub (Lp.memLp _)).eLpNorm_ne_top
  have hlt := (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hdist
  refine (le_of_eq ?_).trans_lt hlt
  rw [← eLpNorm_neg]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hF] with z h1 h2
  simp [h1, h2]

end ReactionDiffusionLib.Krylov

end
