/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Statement
import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Stages
import ReactionDiffusionLib.ObliqueProblem.Internal.BoundaryNormal.SignedCoefficients
import ReactionDiffusionLib.ObliqueProblem.Internal.BoundaryNormal.SignExtension
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.GTForm
import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Helpers

/-!
# Gilbarg–Trudinger Theorem 6.31 from Theorem 6.30 and the base problem

GT's proof (pp. 128–130): normalise `γ > 0`, `β · ν > 0` (multiply `N` and `φ` by the sign of
`β · ν`, `ReactionDiffusionLib.ObliqueProblem.exists_sign_normalization`); solve by the method of
continuity (here in two steps, `ReactionDiffusionLib.ObliqueProblem.Thm631.exists_surjective_shift`
and `ReactionDiffusionLib.ObliqueProblem.Thm631.surjective_unshift`) from the base problem;
uniqueness from GT's `sup |u|` bound applied to the difference of two solutions
(`ReactionDiffusionLib.ObliqueProblem.exists_abs_le_of_gamma_pos_of_isC2AlphaDomain` with
`F = Φ = 0`; no connectedness is needed).

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Thm631.statement631_of_base`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm631

open Set Filter Topology Metric TauCeti TauCeti.PDE
open scoped NNReal InnerProductSpace

/-- **Gilbarg–Trudinger Theorem 6.31**, assuming Theorem 6.30 and the base problem. -/
theorem statement631_of_base (h630 : Statement630) (hbase : BaseProblem) : Statement631 := by
  intro n hn α hα hα1 Ω hΩ a b β c γ f φ lam hlam hell ha hb hc hc0 hβ hγ hobl hf hφ
  have hΩo := hΩ.isOpen
  -- sign normalisation
  have hobl' : ∀ z ∈ frontier Ω, ⟪β z, -inwardUnitNormal Ω z⟫_ℝ ≠ 0 := fun z hz h ↦ by
    simpa [h] using hobl z hz
  obtain ⟨σ, hσ, ⟨β', Kβ, hβ'eq, hβ'c, hβ'1, hβ'b, hβ'h⟩,
    ⟨γ', Kγ, hγ'eq, hγ'c, hγ'1, hγ'b, hγ'h⟩, ⟨φ', Kφ, hφ'eq, hφ'c, hφ'1, hφ'b, hφ'h⟩⟩ :=
    exists_sign_normalization hΩ hα1.le hβ hγ hφ hobl'
  have hσν : ∀ z ∈ frontier Ω, 0 < σ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ := fun z hz ↦ by
    simpa [real_inner_smul_left] using (hσ z hz).2
  have hσ0 : ∀ z ∈ frontier Ω, σ z ≠ 0 := fun z hz h ↦ by simpa [h] using hσν z hz
  have hβ'ν : ∀ z ∈ frontier Ω, 0 < ⟪β' z, -inwardUnitNormal Ω z⟫_ℝ := fun z hz ↦ by
    rw [hβ'eq hz]; simpa [real_inner_smul_left] using hσν z hz
  have hγ'pos : ∀ z ∈ frontier Ω, 0 < γ' z := fun z hz ↦ by
    rw [hγ'eq hz]; exact mul_pos_of_mul_inner_pos (hσν z hz) (hobl z hz)
  obtain ⟨κ, hκ, hκle⟩ := exists_pos_le_abs_inner_inwardUnitNormal hΩ
    (hβ'c.mono frontier_subset_closure) fun z hz ↦ (hβ'ν z hz).ne'
  have hκ' : ∀ z ∈ frontier Ω, κ ≤ ⟪β' z, -inwardUnitNormal Ω z⟫_ℝ := fun z hz ↦
    (hκle z hz).trans (abs_of_pos (hβ'ν z hz)).le
  obtain ⟨γ₀, hγ₀, hγ₀le⟩ := exists_pos_le_abs_of_mul_inner_pos hΩ
    (hγ'c.mono frontier_subset_closure) (β := β')
    fun z hz ↦ mul_pos (hγ'pos z hz) (hβ'ν z hz)
  have hγ₀' : ∀ z ∈ frontier Ω, γ₀ ≤ γ' z := fun z hz ↦
    (hγ₀le z hz).trans (abs_of_pos (hγ'pos z hz)).le
  -- a common bound `K` for the coefficients
  choose Ka hKa using ha
  choose Kb hKb using hb
  obtain ⟨Kc, hKc⟩ := hc
  obtain ⟨Kf, hKf⟩ := hf
  set Aa : ℝ := ∑ i, ∑ j, (Ka i j : ℝ)
  set Ab : ℝ := ∑ i, (Kb i : ℝ)
  have hKaA : ∀ i j, (Ka i j : ℝ) ≤ Aa := fun i j ↦
    (Finset.single_le_sum (f := fun j ↦ (Ka i j : ℝ)) (fun _ _ ↦ NNReal.coe_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, (Ka i j : ℝ))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ i))
  have hKbA : ∀ i, (Kb i : ℝ) ≤ Ab := fun i ↦
    Finset.single_le_sum (f := fun i ↦ (Kb i : ℝ)) (fun _ _ ↦ NNReal.coe_nonneg _)
      (Finset.mem_univ i)
  have hAa : 0 ≤ Aa := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    NNReal.coe_nonneg _
  have hAb : 0 ≤ Ab := Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  obtain ⟨hbn, hbh⟩ := Thm630.norm_holder_of_components (α := α) (b := b) (s := Ω) hAb
    fun i ↦ ⟨fun x hx ↦ ((hKb i).1 x hx).trans (hKbA i),
      (hKb i).2.mono_const (by rw [← Real.toNNReal_coe (r := Kb i)]; exact
        Real.toNNReal_le_toNNReal (hKbA i))⟩
  set K : ℝ := Aa + n * Ab + Kc + Kβ + Kγ with hKdef
  have hK : 0 ≤ K := by positivity
  -- the two steps of the method of continuity
  obtain ⟨μ, M₀, hμ, hstep⟩ := exists_surjective_shift h630 hbase hα hα1 hΩ hK hlam hκ
  set M : ℝ := |M₀| + μ + K with hMdef
  have hM : 0 ≤ M := by positivity
  have hKM : K ≤ M := by simp only [M]; linarith [abs_nonneg M₀]
  have hKμM : K + μ ≤ M := by simp only [M]; linarith [abs_nonneg M₀]
  have hKaK : ∀ i j, (Ka i j : ℝ) ≤ K := fun i j ↦ (hKaA i j).trans (by
    simp only [K]; nlinarith [NNReal.coe_nonneg Kc, NNReal.coe_nonneg Kβ, NNReal.coe_nonneg Kγ,
      Nat.cast_nonneg (α := ℝ) n])
  have hAbK : (n : ℝ) * Ab ≤ K := by
    simp only [K]; nlinarith [NNReal.coe_nonneg Kc, NNReal.coe_nonneg Kβ, NNReal.coe_nonneg Kγ]
  have hKcK : (Kc : ℝ) ≤ K := by
    simp only [K]; nlinarith [NNReal.coe_nonneg Kβ, NNReal.coe_nonneg Kγ,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hAb]
  have hKβK : (Kβ : ℝ) ≤ K := by
    simp only [K]; nlinarith [NNReal.coe_nonneg Kc, NNReal.coe_nonneg Kγ,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hAb]
  have hKγK : (Kγ : ℝ) ≤ K := by
    simp only [K]; nlinarith [NNReal.coe_nonneg Kc, NNReal.coe_nonneg Kβ,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hAb]
  have hmono : ∀ {s : ℝ≥0} {r : ℝ}, (s : ℝ) ≤ r → s ≤ r.toNNReal := fun {s} _ h ↦ by
    rw [← Real.toNNReal_coe (r := s)]; exact Real.toNNReal_le_toNNReal h
  have hmonoR : ∀ {r r' : ℝ}, r ≤ r' → r.toNNReal ≤ r'.toNNReal := Real.toNNReal_le_toNNReal
  let dT : Coeffs Ω α M :=
    { a := a, b := b, c := c, β := β', γ := γ'
      ha := fun i j ↦ ⟨fun x hx ↦ ((hKa i j).1 x hx).trans ((hKaK i j).trans hKM),
        (hKa i j).2.mono_const (hmono ((hKaK i j).trans hKM))⟩
      hb := ⟨fun x hx ↦ (hbn x hx).trans (hAbK.trans hKM),
        hbh.mono_const (hmonoR (hAbK.trans hKM))⟩
      hc := ⟨fun x hx ↦ (hKc.1 x hx).trans (hKcK.trans hKM),
        hKc.2.mono_const (hmono (hKcK.trans hKM))⟩
      hβc := hβ'c
      hβ := ⟨hβ'1, fun x hx ↦ (hβ'b x hx).1.trans (hKβK.trans hKM),
        fun x hx ↦ (hβ'b x hx).2.trans (hKβK.trans hKM), hβ'h.mono_const (hmono (hKβK.trans hKM))⟩
      hγc := hγ'c
      hγ := ⟨hγ'1, fun x hx ↦ by rw [Real.norm_eq_abs]; exact (hγ'b x hx).1.trans (hKγK.trans hKM),
        fun x hx ↦ (hγ'b x hx).2.trans (hKγK.trans hKM), hγ'h.mono_const (hmono (hKγK.trans hKM))⟩ }
  let dS : Coeffs Ω α M :=
    { dT with
      c := fun x ↦ c x - μ
      hc := ⟨fun x hx ↦ by
          have h1 := abs_le.1 (hKc.1 x hx)
          rw [abs_le]; constructor <;> linarith,
        HolderOnWith.of_dist_le fun x hx y hy ↦ by
          rw [show dist (c x - μ) (c y - μ) = dist (c x) (c y) by simp [Real.dist_eq]]
          exact (hKc.2.mono_const (hmono (hKcK.trans hKM))).dist_le hx hy⟩ }
  -- step 1: from the base problem to `(L - μ, N)`
  have hγ'K : ∀ z ∈ frontier Ω, |γ' z| ≤ K := fun z hz ↦ by
    have h := norm_le_on_closure hγ'c (fun x hx ↦ by rw [Real.norm_eq_abs]; exact (hγ'b x hx).1)
      z (frontier_subset_closure hz)
    rw [Real.norm_eq_abs] at h
    exact h.trans hKγK
  have hsurjS : Function.Surjective (obliquePairL hα hα1 hΩ hM dS) :=
    hstep μ le_rfl hM dS (by simp only [M]; linarith [le_abs_self M₀]) hell
      (fun x hx i j ↦ ((hKa i j).1 x hx).trans (hKaK i j))
      (fun x hx ↦ (hbn x hx).trans hAbK)
      (fun x hx ↦ by
        change c x - μ + μ ≤ K
        linarith [(abs_le.1 (hKc.1 x hx)).2, hKcK])
      hγ'K hκ'
  -- step 2: from `(L - μ, N)` to `(L, N)`
  have hsurjT : Function.Surjective (obliquePairL hα hα1 hΩ hM dT) :=
    surjective_unshift h630 hα hα1 hΩ hM hlam hκ hγ₀ hμ dS dT rfl rfl rfl (fun _ ↦ rfl) hc0
      hell hκ' hγ₀' hsurjS
  -- existence
  have hφcl : ∀ x ∈ closure Ω, |φ' x| ≤ Kφ := fun x hx ↦ by
    have h := norm_le_on_closure hφ'c (fun y hy ↦ by rw [Real.norm_eq_abs]; exact (hφ'b y hy).1)
      x hx
    rwa [Real.norm_eq_abs] at h
  let g : HolderSpace α Ω ℝ := holderSpaceOfHolderOnWith hα f
    (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hKf.1 x hx) hKf.2
  let ψ : C1AlphaSpace α Ω :=
    C1AlphaSpace.mk' hα hΩo hφ'c hφ'1 hφcl (fun x hx ↦ (hφ'b x hx).2) hφ'h
  obtain ⟨u, hu⟩ := hsurjT (g, Submodule.Quotient.mk ψ)
  have hLu : ∀ x ∈ Ω, nonDivergenceOp a b c u.toFun x = f x := fun x hx ↦ by
    have h := congrArg (fun w ↦ w.1 ⟨x, hx⟩) hu
    simp only at h
    rw [obliquePairL_fst] at h
    rw [h]
    exact holderSpaceOfHolderOnWith_apply hα _ _ _ _
  obtain ⟨ψT, hψT, hψTb⟩ := obliquePairL_snd hα hα1 hΩ hM dT u
  have hNu : ∀ z ∈ frontier Ω, γ z * u.toFun z + u.gradExt z (β z) = φ z := fun z hz ↦ by
    have hz' := frontier_subset_closure hz
    have h1 := (mk_eq_mk_iff.1 (hψT.symm.trans (congrArg Prod.snd hu))) z hz
    rw [hψTb z hz', C1AlphaSpace.mk'_toFun _ _ _ _ _ _ _ hz'] at h1
    change γ' z * u.toFun z + u.gradExt z (β' z) = φ' z at h1
    rw [hγ'eq hz, hβ'eq hz, hφ'eq hz] at h1
    exact (boundaryCondition_smul_iff _ (hσ0 z hz)).1 h1
  refine ⟨u.toFun, u.gradExt, ⟨u.continuousOn_toFun, u.contDiffOn_two, u.continuousOn_gradExt,
    u.eqOn_gradExt_fderiv, ⟨‖u‖, fun x hx ↦ ⟨u.abs_le_norm (subset_closure hx),
      u.norm_fderiv_le_norm hx, u.norm_iteratedFDeriv_two_le_norm hx⟩⟩,
    ⟨_, u.holderOnWith_iteratedFDeriv_two⟩, hLu, hNu⟩, ?_⟩
  -- uniqueness: GT's `sup |u|` bound for the difference, with `F = Φ = 0`
  intro v Dv hv hv2 hDv hDvEq hLv hNv
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall 0
  obtain ⟨C, hC, hmp⟩ := exists_abs_le_of_gamma_pos_of_isC2AlphaDomain hn (α := α) hlam hM hM
    hγ₀ (R := R)
  have hw := hmp (a := a) (b := b) (c := c) (β := β') (γ := γ') (u := v - u.toFun)
    (Du := Dv - u.gradExt) (F := 0) (Φ := 0) hΩ (fun x hx ↦ by simpa using hR hx) hell
    dT.hb.1 hc0
    (fun z hz ↦ norm_le_on_closure hβ'c dT.hβ.2.1 z (frontier_subset_closure hz)) hγ₀' hβ'ν
    (hv.sub u.continuousOn_toFun) (hv2.sub u.contDiffOn_two) (hDv.sub u.continuousOn_gradExt)
    (fun x hx ↦ by
      have hvd := (hv2.contDiffAt (hΩo.mem_nhds hx)).differentiableAt two_ne_zero
      rw [fderiv_sub hvd (u.hasFDerivAt hx).differentiableAt, Pi.sub_apply, hDvEq hx,
        u.fderiv_eq hx])
    le_rfl le_rfl
    (fun x hx ↦ by
      rw [nonDivergenceOp_sub a b c (hv2.contDiffAt (hΩo.mem_nhds hx))
        (u.contDiffOn_two.contDiffAt (hΩo.mem_nhds hx)), hLv x hx, hLu x hx]
      simp)
    (fun z hz ↦ by
      have e1 := hNv z hz
      have e2 := hNu z hz
      have h0 : γ' z * (v - u.toFun) z + (Dv - u.gradExt) z (β' z) = 0 := by
        rw [hγ'eq hz, hβ'eq hz]
        simp only [Pi.sub_apply, _root_.sub_apply, map_smul, smul_eq_mul]
        linear_combination σ z * e1 - σ z * e2
      rw [h0]; simp)
  intro x hx
  have h := hw x hx
  simp only [add_zero, mul_zero, Pi.sub_apply] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

end ReactionDiffusionLib.ObliqueProblem.Thm631
