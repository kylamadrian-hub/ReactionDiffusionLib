/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueSolvNorm
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueSolvBase
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueEstimateConstUnif
public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Surj
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Existence for the oblique model by the method of continuity (`T = −∞`)

Our own result. For a constant Chapter 4 coefficient `A`, a constant direction `ℓ` with
`ℓ^k ≠ 0` and `λ > 0`, the problem `u_t + A^{ij} D_{ij} u − λu = f` in `Q = {x^k > 0}`,
`D_ℓ u = 0` on `{x^k = 0}` (`u ∈ W^{1,2}_p(ℝ × ℝ^{d+1})` invariant under `R_ℓ`) has a solution for
every `f ∈ L_p(Q)` (`oblique_solv_const_bot`).

Method of continuity (Krylov's route, PaperLib's `TauCeti.PDE.method_of_continuity`) on the
closed subspace `invSub` of `R_ℓ`-invariant elements of `W^{1,2}_p` (`Ch04b.WSubP`), with
`opQ A = (A^{ij} D_{ij} + ∂_t − λ)` followed by restriction to `Q`, along
`A_τ = (1 − τ) A₀ + τ A` from the conormal coefficient `A₀ = conormalBase k ℓ` (solved by
`halfSpaceConormal_W12p`); the bound `‖x‖ ≤ C ‖opQ A_τ x‖` uniform in `τ` comes from
`oblique_estimate_const_bot_unif` and `eLpNorm_whole_le_of_inv`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov ReactionDiffusionLib.Krylov.Ch04b
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

theorem restrict_halfSpace_bot' (n : ℕ) :
    volume.restrict (halfSpace n (⊥ : WithBot ℝ)) = volume := by
  rw [halfSpace_bot, Measure.restrict_univ]

theorem restrict_restrict_neumannCyl (k : Fin d) (T : WithBot ℝ) :
    (volume.restrict (halfSpace d T)).restrict (neumannCyl k T) =
      volume.restrict (neumannCyl k T) := by
  rw [Measure.restrict_restrict (measurableSet_neumannCyl k T),
    inter_eq_left.2 (neumannCyl_subset k T)]

theorem measurePreserving_obliqueRefl_bot {k : Fin d} {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0) :
    MeasurePreserving (linX (obliqueRefl k ℓ)) (volume.restrict (halfSpace d ⊥))
      (volume.restrict (halfSpace d ⊥)) := by
  rw [restrict_halfSpace_bot']
  exact measurePreserving_linX (abs_det_obliqueRefl hℓ)

section Space

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : Fin d} {ℓ : Fin d → ℝ}

/-- Composition with `R_ℓ` on `L_p(ℝ^{d+1})`. -/
noncomputable def compRL (hℓ : ℓ k ≠ 0) : LpT d p ⊥ →L[ℝ] LpT d p ⊥ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (linX (obliqueRefl k ℓ))
    (measurePreserving_obliqueRefl_bot hℓ)).toContinuousLinearMap

/-- `x ↦ u ∘ R_ℓ − u`. -/
noncomputable def invDefect (hℓ : ℓ k ≠ 0) : WAmbP d p ⊥ →L[ℝ] LpT d p ⊥ :=
  (compRL (p := p) hℓ - ContinuousLinearMap.id ℝ _).comp (ContinuousLinearMap.fst ℝ _ _)

/-- **The `R_ℓ`-invariant elements of `W^{1,2}_p(ℝ^{d+1})`.** -/
noncomputable def invSub (hℓ : ℓ k ≠ 0) : Submodule ℝ (WAmbP d p ⊥) :=
  WSubP d p ⊥ ⊓ LinearMap.ker (invDefect (p := p) hℓ : WAmbP d p ⊥ →ₗ[ℝ] LpT d p ⊥)

theorem isClosed_invSub (hpt : p ≠ ⊤) (hℓ : ℓ k ≠ 0) :
    IsClosed (invSub (p := p) hℓ : Set (WAmbP d p ⊥)) := by
  rw [invSub, Submodule.coe_inf]
  exact (isClosed_WSubP hpt).inter (ContinuousLinearMap.isClosed_ker (invDefect hℓ))

theorem completeSpace_invSub (hpt : p ≠ ⊤) (hℓ : ℓ k ≠ 0) : CompleteSpace (invSub (p := p) hℓ) :=
  (isClosed_invSub hpt hℓ).completeSpace_coe

theorem compRL_apply (hℓ : ℓ k ≠ 0) (F : LpT d p ⊥) :
    compRL hℓ F = Lp.compMeasurePreserving (linX (obliqueRefl k ℓ))
      (measurePreserving_obliqueRefl_bot hℓ) F := rfl

theorem inv_of_mem_invSub (hℓ : ℓ k ≠ 0) {x : WAmbP d p ⊥} (hx : x ∈ invSub (p := p) hℓ) :
    (fun z => (x.1 : ℝ × (Fin d → ℝ) → ℂ) (linX (obliqueRefl k ℓ) z))
      =ᵐ[volume.restrict (halfSpace d ⊥)] x.1 := by
  have h : invDefect (p := p) hℓ x = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hx).2
  have h' : compRL hℓ x.1 = x.1 := by
    simpa [invDefect, sub_eq_zero] using h
  have hc := Lp.coeFn_compMeasurePreserving x.1 (measurePreserving_obliqueRefl_bot hℓ)
  rw [← compRL_apply hℓ, h'] at hc
  exact hc.symm

theorem mem_invSub_of (hℓ : ℓ k ≠ 0) {x : WAmbP d p ⊥} (hW : IsW12TupleP x)
    (hinv : (fun z => (x.1 : ℝ × (Fin d → ℝ) → ℂ) (linX (obliqueRefl k ℓ) z))
      =ᵐ[volume.restrict (halfSpace d ⊥)] x.1) : x ∈ invSub (p := p) hℓ := by
  refine Submodule.mem_inf.2 ⟨hW, LinearMap.mem_ker.2 ?_⟩
  change invDefect (p := p) hℓ x = 0
  simp only [invDefect, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.coe_id', id_eq, sub_eq_zero]
  refine Lp.ext ?_
  rw [compRL_apply]
  exact (Lp.coeFn_compMeasurePreserving x.1 (measurePreserving_obliqueRefl_bot hℓ)).trans hinv

/-- `L_p(Q)`, written as `L_p` of the restriction of `vol|_{ℝ^{d+1}}`. -/
abbrev LpQ (d : ℕ) (p : ℝ≥0∞) (k : Fin d) : Type :=
  Lp ℂ p ((volume.restrict (halfSpace d ⊥)).restrict (neumannCyl k ⊥))

/-- Restriction to `Q`. -/
noncomputable def resQ (k : Fin d) : LpT d p ⊥ →L[ℝ] LpQ d p k :=
  LpToLpRestrictCLM (ℝ × (Fin d → ℝ)) ℂ ℝ _ p (neumannCyl k ⊥)

/-- **The operator `A^{ij} D_{ij} + ∂_t − λ`, restricted to `Q`, on `R_ℓ`-invariant elements.** -/
noncomputable def opQ (hℓ : ℓ k ≠ 0) {κ : ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsCh4Coeff κ (fun _ => A)) (hκ : 0 < κ) (lam : ℝ) :
    invSub (p := p) hℓ →L[ℝ] LpQ d p k :=
  (resQ k).comp ((opLP hA hκ lam).comp (invSub (p := p) hℓ).subtypeL)

theorem coeFn_opQ (hℓ : ℓ k ≠ 0) {κ : ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsCh4Coeff κ (fun _ => A)) (hκ : 0 < κ) (lam : ℝ) (x : invSub (p := p) hℓ) :
    ⇑(opQ hℓ hA hκ lam x) =ᵐ[(volume.restrict (halfSpace d ⊥)).restrict (neumannCyl k ⊥)]
      heatExprP (fun _ => A) lam (x : WAmbP d p ⊥) := by
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (neumannCyl k ⊥) (opLP hA hκ lam (x : WAmbP d p ⊥)),
    ae_restrict_of_ae (coeFn_opLP hA hκ lam (x : WAmbP d p ⊥))] with z h1 h2
  rw [← h2, ← h1]
  rfl

omit [Fact (1 ≤ p)] in
theorem heatExprP_combo (A₀ A : Matrix (Fin d) (Fin d) ℝ) (lam τ : ℝ) (x : WAmbP d p ⊥)
    (z : ℝ × (Fin d → ℝ)) :
    heatExprP (fun _ => (1 - τ) • A₀ + τ • A) lam x z =
      ((1 - τ : ℝ) : ℂ) * heatExprP (fun _ => A₀) lam x z +
        (τ : ℂ) * heatExprP (fun _ => A) lam x z := by
  have hm : modelOp (fun _ => (1 - τ) • A₀ + τ • A)
      (fun i j => (x.2.2.2 i j : ℝ × (Fin d → ℝ) → ℂ)) z =
      ((1 - τ : ℝ) : ℂ) * modelOp (fun _ => A₀) (fun i j => (x.2.2.2 i j : _ → ℂ)) z +
        (τ : ℂ) * modelOp (fun _ => A) (fun i j => (x.2.2.2 i j : _ → ℂ)) z := by
    unfold modelOp
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  simp only [heatExprP]
  rw [hm]
  push_cast
  ring

theorem opQ_combo (hℓ : ℓ k ≠ 0) {κ₀ κ κ' : ℝ} {A₀ A : Matrix (Fin d) (Fin d) ℝ}
    (h₀ : IsCh4Coeff κ₀ (fun _ => A₀)) (hκ₀ : 0 < κ₀) (h₁ : IsCh4Coeff κ (fun _ => A))
    (hκ : 0 < κ) {τ : ℝ} (hτ : IsCh4Coeff κ' (fun _ => (1 - τ) • A₀ + τ • A)) (hκ' : 0 < κ')
    (lam : ℝ) (x : invSub (p := p) hℓ) :
    ((1 - τ) • opQ hℓ h₀ hκ₀ lam + τ • opQ hℓ h₁ hκ lam : invSub (p := p) hℓ →L[ℝ] LpQ d p k) x =
      opQ hℓ hτ hκ' lam x := by
  refine Lp.ext ?_
  simp only [add_apply, smul_apply]
  filter_upwards [Lp.coeFn_add ((1 - τ) • opQ hℓ h₀ hκ₀ lam x) (τ • opQ hℓ h₁ hκ lam x),
    Lp.coeFn_smul (1 - τ) (opQ hℓ h₀ hκ₀ lam x), Lp.coeFn_smul τ (opQ hℓ h₁ hκ lam x),
    coeFn_opQ hℓ h₀ hκ₀ lam x, coeFn_opQ hℓ h₁ hκ lam x, coeFn_opQ hℓ hτ hκ' lam x]
    with z e1 e2 e3 e4 e5 e6
  rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply, Pi.smul_apply, e4, e5, e6, heatExprP_combo]
  simp only [Complex.real_smul]

end Space

section Solv

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : Fin (d + 1)} {ℓ : Fin (d + 1) → ℝ}

theorem eLpNorm_opQ (hℓ : ℓ k ≠ 0) {κ : ℝ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : IsCh4Coeff κ (fun _ => A)) (hκ : 0 < κ) (lam : ℝ) (x : invSub (p := p) hℓ) :
    ENNReal.ofReal ‖opQ hℓ hA hκ lam x‖ =
      eLpNorm (heatExprP (fun _ => A) lam (x : WAmbP (d + 1) p ⊥)) p
        (volume.restrict (neumannCyl k ⊥)) := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
    eLpNorm_congr_ae (coeFn_opQ hℓ hA hκ lam x), restrict_restrict_neumannCyl]

/-- **The bound `‖x‖ ≤ K ‖(A^{ij} D_{ij} + ∂_t − λ) x‖_{L_p(Q)}` for invariant tuples**, `K`
uniform in `A`. -/
theorem exists_norm_le_heat {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hp : 1 < p) (hpt : p ≠ ⊤)
    (hℓ : ℓ k ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
      IsCh4Coeff κ (fun _ => A) → ∀ xv : WAmbP (d + 1) p ⊥, IsW12TupleP xv →
      (fun z => (xv.1 : ℝ × (Fin (d + 1) → ℝ) → ℂ) (linX (obliqueRefl k ℓ) z))
        =ᵐ[volume.restrict (halfSpace (d + 1) ⊥)] xv.1 →
      ‖xv‖ ≤ K.toReal *
        (eLpNorm (heatExprP (fun _ => A) lam xv) p (volume.restrict (neumannCyl k ⊥))).toReal := by
  obtain ⟨N, hNt, hN⟩ := oblique_estimate_const_bot_unif hκ hp (lt_top_iff_ne_top.2 hpt) k hℓ
  set CR : ℝ≥0∞ := 1 + ENNReal.ofReal ((d + 1 : ℕ) * absSum (obliqueRefl k ℓ) ^ 2)
  have hCR : CR ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
  refine ⟨(4 + CR) * ((1 + ENNReal.ofReal lam⁻¹) * N), ENNReal.mul_ne_top
    (ENNReal.add_ne_top.2 ⟨by norm_num, hCR⟩)
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩) hNt),
    fun A hA xv hW hinv => ?_⟩
  have hE : eLpNorm (heatExprP (fun _ => A) lam xv) p (volume.restrict (neumannCyl k ⊥)) ≠ ⊤ :=
    ((memLp_heatExprP hA hκ.1 lam xv).restrict (neumannCyl k ⊥) |> fun h => by
      rw [restrict_restrict_neumannCyl] at h; exact h.eLpNorm_ne_top)
  have est : eLpNorm (xv.2.1 : ℝ × (Fin (d + 1) → ℝ) → ℂ) p (volume.restrict (neumannCyl k ⊥)) +
      eLpNorm (hessNorm fun i j => (xv.2.2.2 i j : ℝ × (Fin (d + 1) → ℝ) → ℂ)) p
        (volume.restrict (neumannCyl k ⊥)) +
      ENNReal.ofReal lam * eLpNorm (xv.1 : ℝ × (Fin (d + 1) → ℝ) → ℂ) p
        (volume.restrict (neumannCyl k ⊥)) ≤
      N * eLpNorm (heatExprP (fun _ => A) lam xv) p (volume.restrict (neumannCyl k ⊥)) :=
    hN A hA lam hlam _ _ _ _ hW hinv
  obtain ⟨b1, b2, b3, b4⟩ := eLpNorm_whole_le_of_inv hp hpt k hℓ hW hinv
  generalize eLpNorm (xv.2.1 : ℝ × (Fin (d + 1) → ℝ) → ℂ) p
    (volume.restrict (neumannCyl k ⊥)) = a at est b1 b2 b3 b4
  generalize eLpNorm (hessNorm fun i j => (xv.2.2.2 i j : ℝ × (Fin (d + 1) → ℝ) → ℂ)) p
    (volume.restrict (neumannCyl k ⊥)) = b at est b1 b2 b3 b4
  generalize eLpNorm (xv.1 : ℝ × (Fin (d + 1) → ℝ) → ℂ) p
    (volume.restrict (neumannCyl k ⊥)) = c at est b1 b2 b3 b4
  generalize eLpNorm (heatExprP (fun _ => A) lam xv) p (volume.restrict (neumannCyl k ⊥)) = E
    at est hE ⊢
  have hc : c = ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal lam * c) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hlam.le), inv_mul_cancel₀ hlam.ne',
      ENNReal.ofReal_one, one_mul]
  have hS : a + b + c ≤ (1 + ENNReal.ofReal lam⁻¹) * N * E := by
    calc a + b + c = a + b + ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal lam * c) := by rw [← hc]
      _ ≤ (a + b + ENNReal.ofReal lam * c) +
            ENNReal.ofReal lam⁻¹ * (a + b + ENNReal.ofReal lam * c) :=
          add_le_add le_self_add (mul_le_mul_of_nonneg_left (le_add_left le_rfl) zero_le)
      _ = (1 + ENNReal.ofReal lam⁻¹) * (a + b + ENNReal.ofReal lam * c) := by ring
      _ ≤ (1 + ENNReal.ofReal lam⁻¹) * (N * E) := by gcongr
      _ = (1 + ENNReal.ofReal lam⁻¹) * N * E := by ring
  set K := (4 + CR) * ((1 + ENNReal.ofReal lam⁻¹) * N)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨by norm_num, hCR⟩)
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩) hNt)
  have hfin : ∀ {e : ℝ≥0∞}, e ≤ (4 + CR) * (a + b + c) →
      e ≤ ENNReal.ofReal (K.toReal * E.toReal) := fun {e} he => by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK,
      ENNReal.ofReal_toReal hE]
    refine he.trans ?_
    calc (4 + CR) * (a + b + c) ≤ (4 + CR) * ((1 + ENNReal.ofReal lam⁻¹) * N * E) := by gcongr
      _ = K * E := by simp only [K]; ring
  have h2 : ∀ {e : ℝ≥0∞}, e ≤ 2 * (a + b + c) → e ≤ (4 + CR) * (a + b + c) :=
    fun he => he.trans (by gcongr; exact le_add_right (by norm_num))
  have hC' : ∀ {e : ℝ≥0∞}, e ≤ CR * (a + b + c) → e ≤ (4 + CR) * (a + b + c) :=
    fun he => he.trans (by gcongr; exact le_add_self)
  have hr : 0 ≤ K.toReal * E.toReal := by positivity
  exact norm_le_of_components xv hr
    (norm_le_of_eLpNormP hr (hfin (h2 b1)))
    (norm_le_of_eLpNormP hr (hfin (h2 b2)))
    (fun i => norm_le_of_eLpNormP hr (hfin (b4 i)))
    (fun i j => norm_le_of_eLpNormP hr (hfin (hC' (b3 i j))))

/-- **The bound `‖x‖ ≤ C ‖opQ A x‖`, uniform in `A`.** -/
theorem exists_norm_le_opQ {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hp : 1 < p) (hpt : p ≠ ⊤)
    (hℓ : ℓ k ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (hA : IsCh4Coeff κ (fun _ => A)) (x : invSub (p := p) hℓ),
      ‖x‖ ≤ C * ‖opQ hℓ hA hκ.1 lam x‖ := by
  obtain ⟨K, hK, hb⟩ := exists_norm_le_heat (p := p) hκ hp hpt hℓ hlam
  refine ⟨K.toReal + 1, by positivity, fun A hA x => ?_⟩
  have h := hb A hA x (Submodule.mem_inf.1 x.2).1 (inv_of_mem_invSub hℓ x.2)
  have hn : (eLpNorm (heatExprP (fun _ => A) lam (x : WAmbP (d + 1) p ⊥)) p
      (volume.restrict (neumannCyl k ⊥))).toReal = ‖opQ hℓ hA hκ.1 lam x‖ := by
    rw [← eLpNorm_opQ, ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [hn] at h
  have h0 : 0 ≤ ‖opQ hℓ hA hκ.1 lam x‖ := norm_nonneg _
  calc ‖x‖ = ‖(x : WAmbP (d + 1) p ⊥)‖ := rfl
    _ ≤ K.toReal * ‖opQ hℓ hA hκ.1 lam x‖ := h
    _ ≤ (K.toReal + 1) * ‖opQ hℓ hA hκ.1 lam x‖ := by nlinarith

/-- The conormal coefficient is solvable: `opQ (conormalBase k ℓ)` is onto. -/
theorem surjective_opQ_base (hp : 1 < p) (hpt : p ≠ ⊤) (hℓ : ℓ k ≠ 0) {lam : ℝ}
    (hlam : 0 < lam) :
    Function.Surjective (opQ (p := p) hℓ (isCh4Coeff_conormalBase k ℓ)
      (conormalBase_kappa k ℓ).1 lam) := by
  intro y
  obtain ⟨N₀, hN₀⟩ := halfSpaceConormal_W12p (d + 1) (conormalBase_kappa k ℓ) hp
    (lt_top_iff_ne_top.2 hpt) k
  have hC := hN₀ ℓ hℓ (fun _ => conormalBase k ℓ) (isCh4Coeff_conormalBase k ℓ)
    (fun _ => isConormalDir_conormalBase hℓ) lam hlam ⊥
  have hf : MemLp (y : ℝ × (Fin (d + 1) → ℝ) → ℂ) p (volume.restrict (neumannCyl k ⊥)) := by
    rw [← restrict_restrict_neumannCyl]; exact Lp.memLp y
  obtain ⟨u, ut, ux, uxx, hu, hinv, hres, -⟩ := hC.1 _ hf
  set xv : WAmbP (d + 1) p ⊥ := (hu.1.toLp u, hu.2.1.toLp ut, fun i => (hu.2.2.1 i).toLp (ux i),
    fun i j => (hu.2.2.2.1 i j).toLp (uxx i j))
  have e1 : (xv.1 : ℝ × (Fin (d + 1) → ℝ) → ℂ) =ᵐ[volume.restrict (halfSpace (d + 1) ⊥)] u :=
    hu.1.coeFn_toLp
  have hW : IsW12TupleP xv :=
    Krylov.IsW12pSobolev.congr_ae hu hu.1.coeFn_toLp.symm hu.2.1.coeFn_toLp.symm
      (fun i => (hu.2.2.1 i).coeFn_toLp.symm) (fun i j => (hu.2.2.2.1 i j).coeFn_toLp.symm)
  have hRR := obliqueRefl_mul_self hℓ
  have hinvx : (fun z => (xv.1 : ℝ × (Fin (d + 1) → ℝ) → ℂ) (linX (obliqueRefl k ℓ) z))
      =ᵐ[volume.restrict (halfSpace (d + 1) ⊥)] xv.1 := by
    have h := ae_comp_linX hRR hRR (abs_det_obliqueRefl hℓ) (halfSpace (d + 1) ⊥) e1
    rw [preimage_obliqueRefl_halfSpace] at h
    filter_upwards [h, hinv, e1] with z h1 h2 h3
    rw [h1, h2, h3]
  have hx := mem_invSub_of (p := p) hℓ hW hinvx
  refine ⟨⟨xv, hx⟩, Lp.ext ?_⟩
  have hres' := hres
  rw [← restrict_restrict_neumannCyl] at hres'
  filter_upwards [coeFn_opQ hℓ (isCh4Coeff_conormalBase k ℓ) (conormalBase_kappa k ℓ).1 lam
      ⟨xv, hx⟩, hres', ae_restrict_of_ae e1, ae_restrict_of_ae hu.2.1.coeFn_toLp,
      ae_restrict_of_ae (ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
        (hu.2.2.2.1 i j).coeFn_toLp)] with z h1 h2 h3 h4 h5
  rw [h1, ← h2]
  simp only [heatExprP, modelOp]
  rw [h3, h4]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h5 i j]

/-- **Solvability by the method of continuity**: `opQ A` is onto. -/
theorem surjective_opQ {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hp : 1 < p) (hpt : p ≠ ⊤)
    (hℓ : ℓ k ≠ 0) {lam : ℝ} (hlam : 0 < lam) {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : IsCh4Coeff κ (fun _ => A)) :
    Function.Surjective (opQ (p := p) hℓ hA hκ.1 lam) := by
  have := completeSpace_invSub (p := p) hpt hℓ
  set κ₀ := (1 / 2) / shearEllK k (flipTan k ℓ)
  have hκ₀ := conormalBase_kappa k ℓ
  have hm : 0 < min κ₀ κ ∧ min κ₀ κ < 1 :=
    ⟨lt_min hκ₀.1 hκ.1, (min_le_right _ _).trans_lt hκ.2⟩
  obtain ⟨C, hC, hbd⟩ := exists_norm_le_opQ (p := p) hm hp hpt hℓ hlam
  refine TauCeti.PDE.method_of_continuity _ _ hC (fun τ hτ x => ?_)
    (surjective_opQ_base hp hpt hℓ hlam)
  have hτc := isCh4Coeff_combo hκ₀.1 hκ.1 (isCh4Coeff_conormalBase k ℓ) hA hτ
  rw [opQ_combo hℓ (isCh4Coeff_conormalBase k ℓ) hκ₀.1 hA hκ.1 hτc hm.1 lam x]
  exact hbd _ hτc x

/-- **Existence for the oblique model** (constant coefficients, any direction, `T = −∞`). -/
theorem oblique_solv_const_bot {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hp : 1 < p) (hpt : p ≠ ⊤)
    (hℓ : ℓ k ≠ 0) {lam : ℝ} (hlam : 0 < lam) {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : IsCh4Coeff κ (fun _ => A)) {f : ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hf : MemLp f p (volume.restrict (neumannCyl k ⊥))) :
    ∃ u ut ux uxx, IsW12pSobolev p (halfSpace (d + 1) ⊥) u ut ux uxx ∧
      (fun z => u (linX (obliqueRefl k ℓ) z)) =ᵐ[volume.restrict (halfSpace (d + 1) ⊥)] u ∧
      ∀ᵐ z ∂volume.restrict (neumannCyl k ⊥),
        modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z = f z := by
  have hf' : MemLp f p ((volume.restrict (halfSpace (d + 1) ⊥)).restrict (neumannCyl k ⊥)) := by
    rw [restrict_restrict_neumannCyl]; exact hf
  obtain ⟨⟨xv, hx⟩, hxf⟩ := surjective_opQ (p := p) hκ hp hpt hℓ hlam hA (hf'.toLp f)
  refine ⟨_, _, _, _, (Submodule.mem_inf.1 hx).1, inv_of_mem_invSub hℓ hx, ?_⟩
  have h := coeFn_opQ hℓ hA hκ.1 lam ⟨xv, hx⟩
  rw [hxf] at h
  rw [← restrict_restrict_neumannCyl]
  filter_upwards [h, hf'.coeFn_toLp] with z h1 h2
  rw [← h2, h1]
  rfl

end Solv

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
