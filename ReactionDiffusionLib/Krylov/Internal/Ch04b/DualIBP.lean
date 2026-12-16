/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Half

/-!
# The duality identity `∫ u_xx (Lv − v_t − λv) = ∫ v_xx (Lu + u_t − λu)`

Krylov, GSM 96, proof of Theorem 4.3.8, case `1 < p < 2` (p. 110): "for `u, v ∈ C_0^∞(ℝ^{d+1})`
by integrating by parts we find `∫ u_xx (Lv − v_t − λv) dxdt = ∫ v_xx (Lu + u_t − λu) dxdt`".
Here entrywise: `∫ D_jD_i u · (Lψ − ψ_t − λψ) = ∫ D_jD_i ψ · (Lu + u_t − λu)` for complex
`u, ψ ∈ C_0^∞` and measurable bounded `a(t)` (`adjoint_identity`). The integrations by parts are
along lines in the directions `(0, e_k)` (on which `a(t)` is constant) and `(1, 0)`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

variable {d : ℕ}

theorem _root_.ReactionDiffusionLib.Krylov.IsTestC.mul
    {φ ψ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (hψ : IsTestC ψ) :
    IsTestC fun z => φ z * ψ z :=
  ⟨hφ.1.mul hψ.1, hφ.2.mul_right⟩

/-- **Integration by parts along `v`** with a bounded weight `C` constant along `v`. -/
theorem integral_mul_dd_eq_neg {C : ℝ × (Fin d → ℝ) → ℂ}
    (hC : AEStronglyMeasurable C volume) {M : ℝ} (hM : ∀ z, ‖C z‖ ≤ M)
    {v : ℝ × (Fin d → ℝ)} (hCv : ∀ z (s : ℝ), C (z + s • v) = C z)
    {F G : ℝ × (Fin d → ℝ) → ℂ} (hF : IsTestC F) (hG : IsTestC G) :
    ∫ z, C z * (dd v F z * G z) = -∫ z, C z * (F z * dd v G z) := by
  have := volume_isAddHaarMeasure_prod d
  have hint : ∀ H : ℝ × (Fin d → ℝ) → ℂ, IsTestC H → Integrable (fun z => C z * H z) volume :=
    fun H hH => (hH.1.continuous.integrable_of_hasCompactSupport hH.2).bdd_mul hC
      (Eventually.of_forall hM)
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (v := v) (μ := volume)
    (f := fun z => C z * F z) (f' := fun z => C z * dd v F z) (g := G) (g' := dd v G)
    (by simpa only [ContinuousLinearMap.mul_apply', mul_assoc] using
      hint _ ((hF.ddir v).mul hG))
    (by simpa only [ContinuousLinearMap.mul_apply', mul_assoc] using hint _ (hF.mul (hG.ddir v)))
    (by simpa only [ContinuousLinearMap.mul_apply', mul_assoc] using hint _ (hF.mul hG))
    (fun z _ => by
      have h1 := (hasDerivAt_dd hF.differentiable z v 0).const_mul (C z)
      simp only [zero_smul, add_zero] at h1
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [hCv])
    (fun z _ => by
      have h1 := hasDerivAt_dd hG.differentiable z v 0
      simp only [zero_smul, add_zero] at h1
      exact h1)
  simp only [ContinuousLinearMap.mul_apply', mul_assoc] at h
  rw [h, neg_neg]

/-- **Two integrations by parts**: `∫ C (D_{e₂} D_{e₁} F) G = ∫ C F (D_{e₁} D_{e₂} G)`. -/
theorem integral_mul_dd2 {C : ℝ × (Fin d → ℝ) → ℂ} (hC : AEStronglyMeasurable C volume)
    {M : ℝ} (hM : ∀ z, ‖C z‖ ≤ M) {e₁ e₂ : ℝ × (Fin d → ℝ)}
    (h₁ : ∀ z (s : ℝ), C (z + s • e₁) = C z) (h₂ : ∀ z (s : ℝ), C (z + s • e₂) = C z)
    {F G : ℝ × (Fin d → ℝ) → ℂ} (hF : IsTestC F) (hG : IsTestC G) :
    ∫ z, C z * (dd e₂ (dd e₁ F) z * G z) = ∫ z, C z * (F z * dd e₁ (dd e₂ G) z) := by
  rw [integral_mul_dd_eq_neg hC hM h₂ (hF.ddir e₁) hG,
    integral_mul_dd_eq_neg hC hM h₁ hF (hG.ddir e₂), neg_neg]

/-- Swapping two blocks of two derivatives of a smooth function. -/
theorem dd_block_swap {F : ℝ × (Fin d → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (a b c e : ℝ × (Fin d → ℝ)) :
    dd a (dd b (dd c (dd e F))) = dd c (dd e (dd a (dd b F))) := by
  have h1 := contDiff_dd hF
  have h2 := fun x y => contDiff_dd (contDiff_dd hF x) y
  rw [dd_comm (h1 e) b c, dd_comm hF b e, dd_comm (h2 b e) a c, dd_comm (h1 b) a e]

variable {κ : ℝ}

theorem dirX_fst (i : Fin d) (z : ℝ × (Fin d → ℝ)) (s : ℝ) : (z + s • dirX i).1 = z.1 := by
  simp [dirX]

theorem dXXc_eq (φ : ℝ × (Fin d → ℝ) → ℂ) (i j : Fin d) :
    dXXcF φ i j = dd (dirX j) (dd (dirX i) φ) := rfl

/-- **The duality identity** (Krylov, p. 110), entrywise, for `u, ψ ∈ C_0^∞(ℝ^{d+1})`. -/
theorem adjoint_identity (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (lam : ℝ) {u ψ : ℝ × (Fin d → ℝ) → ℂ} (hu : IsTestC u) (hψ : IsTestC ψ) (i j : Fin d) :
    ∫ z, dXXcF u i j z * (modelOp a (dXXcF ψ) z - dTcF ψ z - (lam : ℂ) * ψ z) =
      ∫ z, dXXcF ψ i j z * (modelOp a (dXXcF u) z + dTcF u z - (lam : ℂ) * u z) := by
  set A : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun k l z => (a z.1 k l : ℂ)
  have mA : ∀ k l, AEStronglyMeasurable (A k l) volume :=
    fun k l => (Complex.measurable_ofReal.comp_aemeasurable
      ((ha.1 k l).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)).aestronglyMeasurable
  have bA : ∀ k l z, ‖A k l z‖ ≤ κ⁻¹ := fun k l z => by
    simp only [A]; rw [Complex.norm_real, Real.norm_eq_abs]; exact ha.abs_entry_le hκ z.1 k l
  have iA : ∀ k l m, ∀ z (s : ℝ), A k l (z + s • dirX m) = A k l z := fun k l m z s => by
    simp only [A, dirX_fst]
  set I1 : ℝ × (Fin d → ℝ) → ℂ := fun _ => 1
  have m1 : AEStronglyMeasurable I1 volume := aestronglyMeasurable_const
  have b1 : ∀ z, ‖I1 z‖ ≤ 1 := fun _ => by simp [I1]
  have i1 : ∀ (v : ℝ × (Fin d → ℝ)) z (s : ℝ), I1 (z + s • v) = I1 z := fun _ _ _ => rfl
  have hI : ∀ (C : ℝ × (Fin d → ℝ) → ℂ), AEStronglyMeasurable C volume → ∀ M : ℝ,
      (∀ z, ‖C z‖ ≤ M) → ∀ H : ℝ × (Fin d → ℝ) → ℂ, IsTestC H →
      Integrable (fun z => C z * H z) volume :=
    fun C hC M hb H hH => (hH.1.continuous.integrable_of_hasCompactSupport hH.2).bdd_mul hC
      (Eventually.of_forall hb)
  have c0 := hψ.1
  -- (A) the coefficient terms
  have hAt : ∀ k l, ∫ z, A k l z * (dXXcF u i j z * dXXcF ψ k l z) =
      ∫ z, A k l z * (dXXcF u k l z * dXXcF ψ i j z) := by
    intro k l
    rw [dXXc_eq u i j, dXXc_eq u k l,
      integral_mul_dd2 (mA k l) (bA k l) (iA k l i) (iA k l j) hu (hψ.hess k l),
      integral_mul_dd2 (mA k l) (bA k l) (iA k l k) (iA k l l) hu (hψ.hess i j)]
    congr 1; funext z; congr 2
    rw [dXXc_eq, dXXc_eq, dd_block_swap c0, dd_comm c0 (dirX j) (dirX i),
      dd_comm (contDiff_dd (contDiff_dd c0 (dirX j)) (dirX i)) (dirX l) (dirX k)]
  -- (B) the time terms
  have hBt : ∫ z, I1 z * (dXXcF u i j z * dTcF ψ z) = -∫ z, I1 z * (dTcF u z * dXXcF ψ i j z) := by
    have hd : dTcF u = dd dirT u := rfl
    have hd' : dTcF ψ = dd dirT ψ := rfl
    rw [hd, hd', dXXc_eq u i j,
      integral_mul_dd2 m1 b1 (i1 (dirX i)) (i1 (dirX j)) hu (hψ.ddir dirT),
      integral_mul_dd_eq_neg m1 b1 (i1 dirT) hu (hψ.hess i j), neg_neg]
    congr 1; funext z; congr 2
    rw [dXXc_eq, dd_comm c0 (dirX j) dirT, dd_comm (contDiff_dd c0 (dirX j)) (dirX i) dirT,
      dd_comm c0 (dirX i) (dirX j)]
  -- (C) the zero order terms
  have hCt : ∫ z, I1 z * (dXXcF u i j z * ψ z) = ∫ z, I1 z * (u z * dXXcF ψ i j z) := by
    rw [dXXc_eq u i j, integral_mul_dd2 m1 b1 (i1 (dirX i)) (i1 (dirX j)) hu hψ]
    congr 1; funext z; congr 2
    rw [dXXc_eq, dd_comm c0 (dirX i) (dirX j)]
  -- assembling
  have sL : ∀ z, dXXcF u i j z * modelOp a (dXXcF ψ) z =
      ∑ k, ∑ l, A k l z * (dXXcF u i j z * dXXcF ψ k l z) := fun z => by
    simp only [modelOp, Finset.mul_sum, A]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have sR : ∀ z, dXXcF ψ i j z * modelOp a (dXXcF u) z =
      ∑ k, ∑ l, A k l z * (dXXcF u k l z * dXXcF ψ i j z) := fun z => by
    simp only [modelOp, Finset.mul_sum, A]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  obtain ⟨S1, hS1⟩ : ∃ F : ℝ × (Fin d → ℝ) → ℂ,
      F = fun z => ∑ k, ∑ l, A k l z * (dXXcF u i j z * dXXcF ψ k l z) := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ F : ℝ × (Fin d → ℝ) → ℂ,
      F = fun z => ∑ k, ∑ l, A k l z * (dXXcF u k l z * dXXcF ψ i j z) := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ F : ℝ × (Fin d → ℝ) → ℂ,
      F = fun z => I1 z * (dXXcF u i j z * dTcF ψ z) := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ F : ℝ × (Fin d → ℝ) → ℂ,
      F = fun z => I1 z * (dTcF u z * dXXcF ψ i j z) := ⟨_, rfl⟩
  obtain ⟨Z1, hZ1⟩ : ∃ F : ℝ × (Fin d → ℝ) → ℂ, F = fun z => I1 z * (dXXcF u i j z * ψ z) :=
    ⟨_, rfl⟩
  obtain ⟨Z2, hZ2⟩ : ∃ F : ℝ × (Fin d → ℝ) → ℂ, F = fun z => I1 z * (u z * dXXcF ψ i j z) :=
    ⟨_, rfl⟩
  have eL : (fun z => dXXcF u i j z * (modelOp a (dXXcF ψ) z - dTcF ψ z - (lam : ℂ) * ψ z)) =
      fun z => S1 z - T1 z - (lam : ℂ) * Z1 z := funext fun z => by
    simp only [hS1, hT1, hZ1, I1, ← sL z]; ring
  have eR : (fun z => dXXcF ψ i j z * (modelOp a (dXXcF u) z + dTcF u z - (lam : ℂ) * u z)) =
      fun z => S2 z + T2 z - (lam : ℂ) * Z2 z := funext fun z => by
    simp only [hS2, hT2, hZ2, I1, ← sR z]; ring
  have iS1 : Integrable S1 volume := hS1 ▸
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      hI _ (mA k l) _ (bA k l) _ ((hu.hess i j).mul (hψ.hess k l))
  have iS2 : Integrable S2 volume := hS2 ▸
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      hI _ (mA k l) _ (bA k l) _ ((hu.hess k l).mul (hψ.hess i j))
  have iT1 : Integrable T1 volume := hT1 ▸ hI _ m1 _ b1 _ ((hu.hess i j).mul (hψ.ddir dirT))
  have iT2 : Integrable T2 volume := hT2 ▸ hI _ m1 _ b1 _ ((hu.ddir dirT).mul (hψ.hess i j))
  have iZ1 : Integrable Z1 volume := hZ1 ▸ hI _ m1 _ b1 _ ((hu.hess i j).mul hψ)
  have iZ2 : Integrable Z2 volume := hZ2 ▸ hI _ m1 _ b1 _ (hu.mul (hψ.hess i j))
  have hS : ∫ z, S1 z = ∫ z, S2 z := by
    rw [hS1, hS2]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        hI _ (mA k l) _ (bA k l) _ ((hu.hess i j).mul (hψ.hess k l)),
      integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        hI _ (mA k l) _ (bA k l) _ ((hu.hess k l).mul (hψ.hess i j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => hI _ (mA k l) _ (bA k l) _
        ((hu.hess i j).mul (hψ.hess k l)),
      integral_finsetSum _ fun l _ => hI _ (mA k l) _ (bA k l) _
        ((hu.hess k l).mul (hψ.hess i j))]
    exact Finset.sum_congr rfl fun l _ => hAt k l
  have hB' : ∫ z, T1 z = -∫ z, T2 z := by rw [hT1, hT2]; exact hBt
  have hC' : ∫ z, Z1 z = ∫ z, Z2 z := by rw [hZ1, hZ2]; exact hCt
  rw [eL, eR, integral_sub (f := fun z => S1 z - T1 z) (g := fun z => (lam : ℂ) * Z1 z)
      (iS1.sub iT1) (iZ1.const_mul _), integral_sub iS1 iT1,
    integral_sub (f := fun z => S2 z + T2 z) (g := fun z => (lam : ℂ) * Z2 z)
      (iS2.add iT2) (iZ2.const_mul _), integral_add iS2 iT2, integral_const_mul (lam : ℂ) Z1,
    integral_const_mul (lam : ℂ) Z2, hS, hB', hC']
  ring

end ReactionDiffusionLib.Krylov.Ch04b

end
