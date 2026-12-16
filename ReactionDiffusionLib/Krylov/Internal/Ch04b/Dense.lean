/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.EstTest

/-!
# Test functions in `W^{1,2}_p(ℝ^{d+1})`: uniqueness and density

Krylov, GSM 96, proof of Theorem 4.3.8 (p. 109): "By Theorem 2.1.6 the set
`(∂_t + Δ − λ)C_0^∞(ℝ^{d+1})` is dense in `𝓛_p(ℝ^{d+1})`. Therefore, if we knew that the a
priori estimate (7) holds, we could first conclude that equation (6) is solvable for `L = Δ`
[...]". Here, on the Banach space `WSubP d p T`:

* `testElemP`: a test function as an element, with `opXP` acting classically;
* `eq_zero_of_opXP_eq_zero`: uniqueness, from the dissipativity estimate (9) and the uniqueness of
  Sobolev derivatives;
* `exists_tendsto_testElemP`: given the estimate for test functions (`TestEst`), every element of
  `W^{1,2}_p(ℝ^{d+1})` is a limit of test functions (Theorem 2.1.6, completeness, uniqueness).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A test function `φ ∈ C_0^∞(ℝ^{d+1})` as an element of `W^{1,2}_p(ℝ^{d+1}_T)`. -/
noncomputable def testElemP {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (T : WithBot ℝ) :
    WSubP d p T :=
  ⟨((hφ.memLp p _).toLp φ, ((hφ.fderiv_apply dirT).memLp p _).toLp _,
    fun i => ((hφ.fderiv_apply (dirX i)).memLp p _).toLp _,
    fun i j => (((hφ.fderiv_apply (dirX i)).fderiv_apply (dirX j)).memLp p _).toLp _),
    (hφ.isW12pSobolevP p (halfSpace d T)).congr_ae (MemLp.coeFn_toLp (hφ.memLp p _)).symm
      (MemLp.coeFn_toLp ((hφ.fderiv_apply dirT).memLp p _)).symm
      (fun i => (MemLp.coeFn_toLp ((hφ.fderiv_apply (dirX i)).memLp p _)).symm)
      (fun i j => (MemLp.coeFn_toLp
        (((hφ.fderiv_apply (dirX i)).fderiv_apply (dirX j)).memLp p _)).symm)⟩

theorem testElemP_sub {φ ψ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (hψ : IsTestC ψ)
    (T : WithBot ℝ) :
    (testElemP (p := p) (hφ.sub hψ) T) = testElemP hφ T - testElemP hψ T := by
  have hd : ∀ e : ℝ × (Fin d → ℝ), (fun z => fderiv ℝ (φ - ψ) z e) =
      fun z => fderiv ℝ φ z e - fderiv ℝ ψ z e := fun e =>
    dd_sub' hφ.differentiable hψ.differentiable e
  have hdd : ∀ i j, (fun z => fderiv ℝ (fun w => fderiv ℝ (φ - ψ) w (dirX i)) z (dirX j)) =
      fun z => fderiv ℝ (fun w => fderiv ℝ φ w (dirX i)) z (dirX j) -
        fderiv ℝ (fun w => fderiv ℝ ψ w (dirX i)) z (dirX j) := fun i j => by
    have := dXXc_sub hφ hψ i j
    funext z
    exact congrFun this z
  refine Subtype.ext ?_
  simp only [testElemP, Submodule.coe_sub]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun i => ?_)
    (funext fun i => funext fun j => ?_)))
  · simp only [Prod.fst_sub]
    rw [← MemLp.toLp_sub]
  · simp only [Prod.snd_sub, Prod.fst_sub]
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (ae_of_all _ (congrFun (hd dirT)))
  · simp only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply]
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (ae_of_all _ (congrFun (hd (dirX i))))
  · simp only [Prod.snd_sub, Pi.sub_apply]
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (ae_of_all _ (congrFun (hdd i j)))

variable {κ : ℝ} {b : ℝ → Matrix (Fin d) (Fin d) ℝ}

theorem coeFn_opXP_testElemP (hb : IsCh4Coeff κ b) (hκ : 0 < κ) (lam : ℝ)
    {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (T : WithBot ℝ) :
    ⇑(opXP (p := p) hb hκ lam (testElemP hφ T)) =ᵐ[volume.restrict (halfSpace d T)]
      fun z => modelOp b (dXXcF φ) z + dTcF φ z - (lam : ℂ) * φ z := by
  have h4 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => MemLp.coeFn_toLp
    (((hφ.fderiv_apply (dirX i)).fderiv_apply (dirX j)).memLp p (volume.restrict
      (halfSpace d T)))
  filter_upwards [coeFn_opLP (p := p) (T := T) hb hκ lam (testElemP hφ T).1,
    MemLp.coeFn_toLp (hφ.memLp p (volume.restrict (halfSpace d T))),
    MemLp.coeFn_toLp ((hφ.fderiv_apply dirT).memLp p (volume.restrict (halfSpace d T))), h4]
    with z h1 h2 h3 h4
  simp only [opXP, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [h1]
  simp only [heatExprP, testElemP]
  rw [h2, h3]
  simp only [modelOp, h4]
  rfl

omit [Fact (1 ≤ p)] in
/-- `‖F‖ ≤ r` from `‖F‖_{L_p} ≤ r`. -/
theorem norm_le_of_eLpNormP {T : WithBot ℝ} {F : LpT d p T} {r : ℝ} (hr : 0 ≤ r)
    (h : eLpNorm (F : ℝ × (Fin d → ℝ) → ℂ) p (volume.restrict (halfSpace d T)) ≤
      ENNReal.ofReal r) : ‖F‖ ≤ r := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal hr h

theorem norm_le_of_components {T : WithBot ℝ} (x : WAmbP d p T) {r : ℝ} (hr : 0 ≤ r)
    (h1 : ‖x.1‖ ≤ r) (h2 : ‖x.2.1‖ ≤ r) (h3 : ∀ i, ‖x.2.2.1 i‖ ≤ r)
    (h4 : ∀ i j, ‖x.2.2.2 i j‖ ≤ r) : ‖x‖ ≤ r :=
  norm_prod_le_iff.2 ⟨h1, norm_prod_le_iff.2 ⟨h2, norm_prod_le_iff.2
    ⟨(pi_norm_le_iff_of_nonneg hr).2 h3, (pi_norm_le_iff_of_nonneg hr).2 fun i =>
      (pi_norm_le_iff_of_nonneg hr).2 (h4 i)⟩⟩⟩

omit [Fact (1 ≤ p)] in
theorem eLpNorm_eq_ofReal_norm {T : WithBot ℝ} (F : LpT d p T) :
    eLpNorm (F : ℝ × (Fin d → ℝ) → ℂ) p (volume.restrict (halfSpace d T)) = ENNReal.ofReal ‖F‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F)]

/-- **The bound for test elements.** -/
theorem exists_norm_testElemP_le (hκ : 0 < κ) (hp : 1 < p) (hpt : p ≠ ∞) (hT : TestEst d κ p)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ → Matrix (Fin d) (Fin d) ℝ) (hb : IsCh4Coeff κ b)
      (φ : ℝ × (Fin d → ℝ) → ℂ) (hφ : IsTestC φ),
      ‖(testElemP (p := p) hφ ⊥ : WAmbP d p ⊥)‖ ≤
        C * ‖opXP hb hκ lam (testElemP (p := p) hφ ⊥)‖ := by
  obtain ⟨C0, hC0⟩ := test_bound hκ hp hpt hT hlam
  refine ⟨(C0 : ℝ) + 1, by positivity, fun b hb φ hφ => ?_⟩
  set R := ‖opXP hb hκ lam (testElemP (p := p) hφ ⊥)‖
  have hG : eLpNorm (fun z => modelOp b (dXXcF φ) z + dTcF φ z - (lam : ℂ) * φ z) p volume =
      ENNReal.ofReal R := by
    have e1 : eLpNorm (fun z => modelOp b (dXXcF φ) z + dTcF φ z - (lam : ℂ) * φ z) p volume =
        eLpNorm (fun z => modelOp b (dXXcF φ) z + dTcF φ z - (lam : ℂ) * φ z) p
          (volume.restrict (halfSpace d ⊥)) := by rw [volume_restrict_halfSpace_bot]
    rw [e1, ← eLpNorm_eq_ofReal_norm]
    exact (eLpNorm_congr_ae (coeFn_opXP_testElemP hb hκ lam hφ ⊥)).symm
  obtain ⟨b1, b2, b3, b4⟩ := hC0 b hb φ hφ
  simp only [hG] at b1 b2 b3 b4
  have hR : 0 ≤ R := norm_nonneg _
  have conv : ∀ {F : ℝ × (Fin d → ℝ) → ℂ} (hF : MemLp F p (volume.restrict (halfSpace d ⊥))),
      eLpNorm F p volume ≤ C0 * ENNReal.ofReal R → ‖hF.toLp F‖ ≤ (C0 + 1) * R := by
    intro F hF h
    refine norm_le_of_eLpNormP (by positivity) ?_
    rw [eLpNorm_congr_ae hF.coeFn_toLp, volume_restrict_halfSpace_bot]
    refine h.trans (le_of_eq_of_le (by rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C0),
      ENNReal.ofReal_coe_nnreal]) (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by linarith) hR)))
  exact norm_le_of_components _ (by positivity) (conv (hφ.memLp p _) b1)
    (conv ((hφ.fderiv_apply dirT).memLp p _) b2)
    (fun i => conv ((hφ.fderiv_apply (dirX i)).memLp p _) (b3 i))
    fun i j => conv (((hφ.fderiv_apply (dirX i)).fderiv_apply (dirX j)).memLp p _) (b4 i j)

/-- **Uniqueness in `W^{1,2}_p(ℝ^{d+1}_T)`**: `Lu + u_t − λu = 0`, `λ > 0`, implies `u = 0` (with
all its Sobolev derivatives). -/
theorem eq_zero_of_opXP_eq_zero (hκ : 0 < κ) (hb : IsCh4Coeff κ b) {lam : ℝ} (hlam : 0 < lam)
    (hp : 1 < p) (hpt : p ≠ ∞) {T : WithBot ℝ} (x : WSubP d p T)
    (hx : opXP hb hκ lam x = 0) : x = 0 := by
  set μ := volume.restrict (halfSpace d T)
  obtain ⟨⟨u, ut, ux, uxx⟩, hxW⟩ := x
  change IsW12pSobolev p (halfSpace d T) _ _ _ _ at hxW
  have h0 : eLpNorm (heatExprP b lam (u, ut, ux, uxx)) p μ = 0 := by
    have := coeFn_opLP (p := p) (T := T) hb hκ lam (u, ut, ux, uxx)
    simp only [opXP, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hx
    rw [← eLpNorm_congr_ae this, hx]
    exact eLpNorm_congr_ae (Lp.coeFn_zero _ _ _) |>.trans (by simp)
  have hd := dissip_W12p hκ hb hlam hp hpt hxW
  have hu0 : eLpNorm (u : ℝ × (Fin d → ℝ) → ℂ) p μ = 0 := by
    have : ENNReal.ofReal lam * eLpNorm (u : ℝ × (Fin d → ℝ) → ℂ) p μ = 0 :=
      le_antisymm (hd.trans (le_of_eq h0)) zero_le
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (ENNReal.ofReal_pos.2 hlam).ne'
    · exact h
  have hu : (u : ℝ × (Fin d → ℝ) → ℂ) =ᵐ[μ] 0 :=
    (eLpNorm_eq_zero_iff (zero_lt_one.trans hp).ne').1 hu0
  have hz : IsW12pSobolev p (halfSpace d T) (u : ℝ × (Fin d → ℝ) → ℂ) 0 0 0 :=
    (IsW12pSobolev.zero p _).congr_ae hu.symm EventuallyEq.rfl (fun _ => EventuallyEq.rfl)
      fun _ _ => EventuallyEq.rfl
  obtain ⟨e2, e3, e4⟩ := IsW12pSobolev.ae_eq hp.le (isOpen_halfSpace d T) hxW hz
  have L : ∀ F : LpT d p T, (F : ℝ × (Fin d → ℝ) → ℂ) =ᵐ[μ] 0 → F = 0 := fun F hF =>
    Lp.ext (hF.trans (Lp.coeFn_zero _ _ _).symm)
  refine Subtype.ext (Prod.ext (L _ hu) (Prod.ext (L _ e2) (Prod.ext (funext fun i => L _ (e3 i))
    (funext fun i => funext fun j => L _ (e4 i j)))))

end ReactionDiffusionLib.Krylov.Ch04b

end
