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
import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Helpers
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.Uniqueness
import ReactionDiffusionLib.ObliqueProblem.Internal.Remark631.Steps

/-!
# Gilbarg–Trudinger, remark after Theorem 6.31, from Theorem 6.30 and the base problem

Gilbarg–Trudinger, p. 130: "an immediate consequence of the alternative is solvability when
`c ≤ 0`, `γ ≥ 0` and either `c ≢ 0` or `γ ≢ 0`, since uniqueness holds under these conditions";
the alternative is obtained "as in Theorem 6.15" (Riesz–Schauder theory).

Proof (route: Fredholm alternative). Normalise `β · ν > 0` by the sign `σ` of `β · ν`
(`ReactionDiffusionLib.ObliqueProblem.exists_sign_normalization`). For a large shift `μ > 0` the
map `𝔏_μ = (L - μ, N) : C^{2,α}(Ω̄) → C^α(Ω̄) × C^{1,α}(∂Ω)` is onto
(`ReactionDiffusionLib.ObliqueProblem.Thm631.exists_surjective_shift`) and one-to-one, and
`𝔏 = (L, N) = 𝔏_μ + μ (u ↦ (u, 0))` with `u ↦ u` compact from `C^{2,α}(Ω̄)` into `C^α(Ω̄)`
(`ReactionDiffusionLib.ObliqueProblem.Remark631.isCompactOperator_valueCompactL`). Both
injectivities are the uniqueness lemma
`ReactionDiffusionLib.ObliqueProblem.eqOn_zero_of_oblique_of_isC2AlphaDomain` (with `c - μ`,
resp. `c`), so `𝔏` is onto by the Fredholm alternative
`ReactionDiffusionLib.ObliqueProblem.Remark631.surjective_add_of_injective`. Uniqueness in the
larger class of the statement is the uniqueness lemma applied to the difference of two solutions.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Remark631.gt_thm_6_31_remark_of_base`: the type of the
  statement `ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_31_remark` (binders and
  conclusion copied by script), with the statement of Theorem 6.30 and the base problem as
  hypotheses.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Remark631

open Set Filter Topology TauCeti TauCeti.PDE Thm631
open scoped NNReal InnerProductSpace

/-- **Gilbarg–Trudinger, remark after Theorem 6.31** (p. 130), assuming Theorem 6.30 and the base
problem. -/
theorem gt_thm_6_31_remark_of_base (h630 : Statement630) (hbase : BaseProblem)
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩconn : IsPreconnected Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c γ f φ : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (ha : ∀ i j, ∃ K : ℝ≥0, (∀ x ∈ Ω, |a x i j| ≤ K) ∧ HolderOnWith K α (fun x ↦ a x i j) Ω)
    (hb : ∀ i, ∃ K : ℝ≥0, (∀ x ∈ Ω, |b x i| ≤ K) ∧ HolderOnWith K α (fun x ↦ b x i) Ω)
    (hc : ∃ K : ℝ≥0, (∀ x ∈ Ω, |c x| ≤ K) ∧ HolderOnWith K α c Ω)
    (hc_nonpos : ∀ x ∈ Ω, c x ≤ 0)
    (hβ : ∃ (β' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
      EqOn β' β (frontier Ω) ∧ ContinuousOn β' (closure Ω) ∧ ContDiffOn ℝ 1 β' Ω ∧
        (∀ x ∈ Ω, ‖β' x‖ ≤ K ∧ ‖fderiv ℝ β' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ β') Ω)
    (hγ : ∃ (γ' : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      EqOn γ' γ (frontier Ω) ∧ ContinuousOn γ' (closure Ω) ∧ ContDiffOn ℝ 1 γ' Ω ∧
        (∀ x ∈ Ω, |γ' x| ≤ K ∧ ‖fderiv ℝ γ' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ γ') Ω)
    (hobl : ∀ z ∈ frontier Ω, ⟪β z, -inwardUnitNormal Ω z⟫_ℝ ≠ 0)
    (hγ_sign : ∀ z ∈ frontier Ω, 0 ≤ γ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ)
    (hnondeg : (∃ x ∈ Ω, c x ≠ 0) ∨ (∃ z ∈ frontier Ω, γ z ≠ 0))
    (hf : ∃ K : ℝ≥0, (∀ x ∈ Ω, |f x| ≤ K) ∧ HolderOnWith K α f Ω)
    (hφ : ∃ (φ' : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      EqOn φ' φ (frontier Ω) ∧ ContinuousOn φ' (closure Ω) ∧ ContDiffOn ℝ 1 φ' Ω ∧
        (∀ x ∈ Ω, |φ' x| ≤ K ∧ ‖fderiv ℝ φ' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ φ') Ω) :
    ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      (ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
        ContinuousOn Du (closure Ω) ∧ EqOn Du (fderiv ℝ u) Ω ∧
        (∃ M_u : ℝ, ∀ x ∈ Ω, |u x| ≤ M_u ∧ ‖fderiv ℝ u x‖ ≤ M_u ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_u) ∧
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) ∧
        (∀ x ∈ Ω, nonDivergenceOp a b c u x = f x) ∧
        (∀ z ∈ frontier Ω, γ z * u z + Du z (β z) = φ z)) ∧
      ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ)
        (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
        ContinuousOn Dv (closure Ω) → EqOn Dv (fderiv ℝ v) Ω →
        (∀ x ∈ Ω, nonDivergenceOp a b c v x = f x) →
        (∀ z ∈ frontier Ω, γ z * v z + Dv z (β z) = φ z) →
        EqOn v u (closure Ω) := by
  have hΩo := hΩ.isOpen
  -- sign normalisation `β · ν > 0`
  obtain ⟨σ, hσ, ⟨β', Kβ, hβ'eq, hβ'c, hβ'1, hβ'b, hβ'h⟩,
    ⟨γ', Kγ, hγ'eq, hγ'c, hγ'1, hγ'b, hγ'h⟩, ⟨φ', Kφ, hφ'eq, hφ'c, hφ'1, hφ'b, hφ'h⟩⟩ :=
    exists_sign_normalization hΩ hα1.le hβ hγ hφ hobl
  have hσν : ∀ z ∈ frontier Ω, 0 < σ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ := fun z hz ↦ by
    simpa [real_inner_smul_left] using (hσ z hz).2
  have hσ0 : ∀ z ∈ frontier Ω, σ z ≠ 0 := fun z hz h ↦ by simpa [h] using hσν z hz
  have hβ'ν : ∀ z ∈ frontier Ω, 0 < ⟪β' z, -inwardUnitNormal Ω z⟫_ℝ := fun z hz ↦ by
    rw [hβ'eq hz]; simpa [real_inner_smul_left] using hσν z hz
  obtain ⟨κ, hκ, hκle⟩ := exists_pos_le_abs_inner_inwardUnitNormal hΩ
    (hβ'c.mono frontier_subset_closure) fun z hz ↦ (hβ'ν z hz).ne'
  have hκ' : ∀ z ∈ frontier Ω, κ ≤ ⟪β' z, -inwardUnitNormal Ω z⟫_ℝ := fun z hz ↦
    (hκle z hz).trans (abs_of_pos (hβ'ν z hz)).le
  -- `Ω` is nonempty
  obtain ⟨x₀, hx₀⟩ : Ω.Nonempty := by
    rcases hnondeg with ⟨x, hx, -⟩ | ⟨z, hz, -⟩
    · exact ⟨x, hx⟩
    · exact closure_nonempty_iff.1 ⟨z, frontier_subset_closure hz⟩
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
  -- the large shift `μ`: `(L - μ, N)` is onto
  obtain ⟨μ₀, M₀, hμ₀, hstep⟩ := exists_surjective_shift h630 hbase hα hα1 hΩ hK hlam hκ
  set μ : ℝ := μ₀ + 1 with hμdef
  have hμ : 0 < μ := by linarith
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
  have hγ'K : ∀ z ∈ frontier Ω, |γ' z| ≤ K := fun z hz ↦ by
    have h := norm_le_on_closure hγ'c (fun x hx ↦ by rw [Real.norm_eq_abs]; exact (hγ'b x hx).1)
      z (frontier_subset_closure hz)
    rw [Real.norm_eq_abs] at h
    exact h.trans hKγK
  have hsurjS : Function.Surjective (obliquePairL hα hα1 hΩ hM dS) :=
    hstep μ (by linarith) hM dS (by simp only [M]; linarith [le_abs_self M₀]) hell
      (fun x hx i j ↦ ((hKa i j).1 x hx).trans (hKaK i j))
      (fun x hx ↦ (hbn x hx).trans hAbK)
      (fun x hx ↦ by
        change c x - μ + μ ≤ K
        linarith [(abs_le.1 (hKc.1 x hx)).2, hKcK])
      hγ'K hκ'
  -- injectivity: uniqueness for `L u = 0`, `N u = 0` (GT: "uniqueness holds")
  have hdγ : ∀ z ∈ frontier Ω, γ' z = σ z * γ z := fun z hz ↦ hγ'eq hz
  have hdβ : ∀ z ∈ frontier Ω, β' z = σ z • β z := fun z hz ↦ hβ'eq hz
  have hinjS : Function.Injective (obliquePairL hα hα1 hΩ hM dS) :=
    injective_obliquePairL hα hα1 hΩ hΩconn hM hlam dS hell
      (fun x hx ↦ by
        change c x - μ ≤ 0
        linarith [hc_nonpos x hx])
      hobl hγ_sign (Or.inl ⟨x₀, hx₀, by
        change c x₀ - μ ≠ 0
        linarith [hc_nonpos x₀ hx₀]⟩) hσ0 hdγ hdβ
  have hinjT : Function.Injective (obliquePairL hα hα1 hΩ hM dT) :=
    injective_obliquePairL hα hα1 hΩ hΩconn hM hlam dT hell hc_nonpos hobl hγ_sign hnondeg
      hσ0 hdγ hdβ
  -- `(L, N) = (L - μ, N) + μ (embedding)`, a compact perturbation (Riesz–Schauder)
  have hsurjT : Function.Surjective (obliquePairL hα hα1 hΩ hM dT) :=
    surjective_of_shift hα hα1 hΩ hM dS dT rfl rfl rfl rfl (fun _ ↦ rfl) ⟨hinjS, hsurjS⟩ hinjT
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
  -- uniqueness: the uniqueness lemma applied to the difference of two solutions
  intro v Dv hv hv2 hDv hDvEq hLv hNv
  have hw := eqOn_zero_of_oblique_of_isC2AlphaDomain (u := v - u.toFun)
    (Du := Dv - u.gradExt) hΩ hΩconn hlam hell (fun x hx i j ↦ (dT.ha i j).1 x hx) dT.hb.1
    hc_nonpos (fun x hx ↦ (abs_le.1 (dT.hc.1 x hx)).1) hobl hγ_sign hnondeg
    (hv.sub u.continuousOn_toFun) (hv2.sub u.contDiffOn_two) (hDv.sub u.continuousOn_gradExt)
    (fun x hx ↦ by
      have hvd := (hv2.contDiffAt (hΩo.mem_nhds hx)).differentiableAt two_ne_zero
      rw [fderiv_sub hvd (u.hasFDerivAt hx).differentiableAt, Pi.sub_apply, hDvEq hx,
        u.fderiv_eq hx])
    (fun x hx ↦ by
      rw [nonDivergenceOp_sub a b c (hv2.contDiffAt (hΩo.mem_nhds hx))
        (u.contDiffOn_two.contDiffAt (hΩo.mem_nhds hx)), hLv x hx, hLu x hx]
      simp)
    (fun z hz ↦ by
      simp only [Pi.sub_apply, _root_.sub_apply]
      linear_combination hNv z hz - hNu z hz)
  intro x hx
  exact sub_eq_zero.1 (by simpa using hw hx)

end ReactionDiffusionLib.ObliqueProblem.Remark631
