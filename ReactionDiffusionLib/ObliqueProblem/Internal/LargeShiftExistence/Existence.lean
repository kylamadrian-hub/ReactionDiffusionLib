/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Statement
import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Stages
import ReactionDiffusionLib.ObliqueProblem.Internal.BoundaryNormal.SignedCoefficients
import ReactionDiffusionLib.ObliqueProblem.Internal.LargeShift.SupBound
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.Weighted

/-!
# Existence for the oblique derivative problem with a large shift

For `μ ≥ μ₀` (`μ₀` depending only on `n, α, Ω, λ, M_coeff, κ`) the problem
`(L - μ) u = f` in `Ω`, `γ u + β · Du = φ` on `∂Ω` has a `C^{2,α}(Ω̄)` solution, under the
hypotheses of `ReactionDiffusionLib.ObliqueProblem.exists_unique_of_large_shift`. This is the
first stage of the proof of Gilbarg–Trudinger Theorem 6.31 (pp. 128–130): after multiplying `β`,
`γ`, `φ` by the sign of `β · ν` (`ReactionDiffusionLib.ObliqueProblem.exists_sign_normalization`),
the map `u ↦ ((L - μ) u, [γ u + β · Du])` is onto by
`ReactionDiffusionLib.ObliqueProblem.Thm631.exists_surjective_shift`, whose constant `μ₀` depends
only on a bound `K = M_coeff` for `|aⁱʲ|`, `‖b‖`, `c` and `|γ|` on `∂Ω`, on `λ` and on `κ`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.LargeShiftExistence.exists_solution_of_large_shift`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.LargeShiftExistence

open Set TauCeti TauCeti.PDE Thm631
open scoped NNReal InnerProductSpace

/-- **Existence for a large shift**, assuming Theorem 6.30 and the base problem. There is `μ₀`,
depending only on `n, α, Ω, λ, M_coeff, κ`, such that for `μ ≥ μ₀` the problem
`(L - μ) u = f` in `Ω`, `β · Du + γ u = φ` on `∂Ω` has a solution `u ∈ C^{2,α}(Ω̄)`. -/
theorem exists_solution_of_large_shift (h630 : Statement630) (hbase : BaseProblem)
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {lam Lam M_coeff κ : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M_coeff) (hκ : 0 < κ) :
    ∃ μ₀ : ℝ, ∀ μ : ℝ, μ₀ ≤ μ →
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c γ f φ : EuclideanSpace ℝ (Fin n) → ℝ} {Mf Mφ : ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω) →
        ((∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω) →
        ((∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω) →
        ContinuousOn β (closure Ω) → ContDiffOn ℝ 1 β Ω →
        (∀ x ∈ Ω, ‖β x‖ ≤ M_coeff ∧ ‖fderiv ℝ β x‖ ≤ M_coeff) →
        HolderOnWith M_coeff.toNNReal α (fderiv ℝ β) Ω →
        ContinuousOn γ (closure Ω) → ContDiffOn ℝ 1 γ Ω →
        (∀ x ∈ Ω, |γ x| ≤ M_coeff ∧ ‖fderiv ℝ γ x‖ ≤ M_coeff) →
        HolderOnWith M_coeff.toNNReal α (fderiv ℝ γ) Ω →
        (∀ z ∈ frontier Ω, κ ≤ |⟪β z, -inwardUnitNormal Ω z⟫_ℝ|) →
        0 ≤ Mf → 0 ≤ Mφ →
        (∀ x ∈ Ω, |f x| ≤ Mf) → HolderOnWith Mf.toNNReal α f Ω →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 1 φ Ω →
        (∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ) →
        HolderOnWith Mφ.toNNReal α (fderiv ℝ φ) Ω →
        ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
          (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
          ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
            ContinuousOn Du (closure Ω) ∧ EqOn Du (fderiv ℝ u) Ω ∧
            (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) ∧
            (∀ x ∈ Ω, nonDivergenceOp a b (fun y ↦ c y - μ) u x = f x) ∧
            (∀ z ∈ frontier Ω, Du z (β z) + γ z * u z = φ z) := by
  obtain ⟨μ₀, M₀, -, hstep⟩ := exists_surjective_shift h630 hbase hα hα1 hΩ hM hlam hκ
  refine ⟨μ₀, fun μ hμ ↦ ?_⟩
  intro a b β c γ f φ Mf Mφ hell ha hb hc hβc hβ1 hβb hβh hγc hγ1 hγb hγh hobl hMf hMφ
    hf hfh hφc hφ1 hφb hφh
  have hΩo := hΩ.isOpen
  have hlb : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j := fun x hx ξ ↦ by
    rw [← toQuadraticForm'_eq_sum]; exact ((uniformlyEllipticOn_iff.1 hell).2.2 hx).1 ξ
  -- sign normalisation
  have hobl' : ∀ z ∈ frontier Ω, ⟪β z, -inwardUnitNormal Ω z⟫_ℝ ≠ 0 := fun z hz h ↦ by
    have h1 := hobl z hz
    rw [h, abs_zero] at h1
    linarith
  have hMc : ((M_coeff.toNNReal : ℝ≥0) : ℝ) = M_coeff := Real.coe_toNNReal _ hM
  have hMφc : ((Mφ.toNNReal : ℝ≥0) : ℝ) = Mφ := Real.coe_toNNReal _ hMφ
  obtain ⟨σ, hσ, ⟨β', Kβ, hβ'eq, hβ'c, hβ'1, hβ'b, hβ'h⟩,
    ⟨γ', Kγ, hγ'eq, hγ'c, hγ'1, hγ'b, hγ'h⟩, ⟨φ', Kφ, hφ'eq, hφ'c, hφ'1, hφ'b, hφ'h⟩⟩ :=
    exists_sign_normalization hΩ hα1.le
      ⟨β, M_coeff.toNNReal, fun _ _ ↦ rfl, hβc, hβ1, fun x hx ↦ by rw [hMc]; exact hβb x hx,
        hβh⟩
      ⟨γ, M_coeff.toNNReal, fun _ _ ↦ rfl, hγc, hγ1, fun x hx ↦ by rw [hMc]; exact hγb x hx,
        hγh⟩
      ⟨φ, Mφ.toNNReal, fun _ _ ↦ rfl, hφc, hφ1, fun x hx ↦ by rw [hMφc]; exact hφb x hx, hφh⟩
      hobl'
  have hσ0 : ∀ z ∈ frontier Ω, σ z ≠ 0 := fun z hz h ↦ by
    rcases (hσ z hz).1 with h1 | h1 <;> rw [h1] at h <;> norm_num at h
  have hκ' : ∀ z ∈ frontier Ω, κ ≤ ⟪β' z, -inwardUnitNormal Ω z⟫_ℝ := fun z hz ↦ by
    have h1 := (hσ z hz).2
    have h2 := hobl z hz
    rw [hβ'eq hz]
    simp only [real_inner_smul_left] at h1 ⊢
    rcases (hσ z hz).1 with hs | hs <;> rw [hs] at h1 ⊢
    · rw [one_mul] at h1 ⊢
      rwa [abs_of_pos h1] at h2
    · rw [abs_of_neg (by linarith)] at h2
      linarith
  have hγcl := LargeShift.abs_le_of_continuousOn_closure hγc (fun x hx ↦ (hγb x hx).1)
  have hγ'K : ∀ z ∈ frontier Ω, |γ' z| ≤ M_coeff := fun z hz ↦ by
    have h := hγcl z (frontier_subset_closure hz)
    rw [hγ'eq hz]
    rcases (hσ z hz).1 with hs | hs <;> simpa [hs, abs_mul] using h
  -- the coefficients `(L - μ, σ N)` with a common bound `M`
  set M : ℝ := |M₀| + |μ| + M_coeff + Kβ + Kγ with hMdef
  have hKβ : (0 : ℝ) ≤ Kβ := Kβ.2
  have hKγ : (0 : ℝ) ≤ Kγ := Kγ.2
  have hM0 : 0 ≤ M := by positivity
  have hCM : M_coeff ≤ M := by
    simp only [M]; linarith [abs_nonneg M₀, abs_nonneg μ]
  have hCμM : M_coeff + |μ| ≤ M := by
    simp only [M]; linarith [abs_nonneg M₀]
  have hβM : (Kβ : ℝ) ≤ M := by
    simp only [M]; linarith [abs_nonneg M₀, abs_nonneg μ]
  have hγM : (Kγ : ℝ) ≤ M := by
    simp only [M]; linarith [abs_nonneg M₀, abs_nonneg μ]
  have hMμ : M₀ + μ ≤ M := by
    simp only [M]; linarith [le_abs_self M₀, le_abs_self μ]
  have hmono : ∀ {r r' : ℝ}, r ≤ r' → r.toNNReal ≤ r'.toNNReal := Real.toNNReal_le_toNNReal
  have hmonoK : ∀ {s : ℝ≥0} {r : ℝ}, (s : ℝ) ≤ r → s ≤ r.toNNReal := fun {s} _ h ↦ by
    rw [← Real.toNNReal_coe (r := s)]; exact Real.toNNReal_le_toNNReal h
  let dS : Coeffs Ω α M :=
    { a := a, b := b, c := fun x ↦ c x - μ, β := β', γ := γ'
      ha := fun i j ↦ ⟨fun x hx ↦ ((ha i j).1 x hx).trans hCM,
        (ha i j).2.mono_const (hmono hCM)⟩
      hb := ⟨fun x hx ↦ (hb.1 x hx).trans hCM, hb.2.mono_const (hmono hCM)⟩
      hc := ⟨fun x hx ↦ by
          have h1 := abs_sub (c x) μ
          linarith [hc.1 x hx],
        HolderOnWith.of_dist_le fun x hx y hy ↦ by
          rw [show dist (c x - μ) (c y - μ) = dist (c x) (c y) by simp [Real.dist_eq]]
          exact (hc.2.mono_const (hmono hCM)).dist_le hx hy⟩
      hβc := hβ'c
      hβ := ⟨hβ'1, fun x hx ↦ (hβ'b x hx).1.trans hβM, fun x hx ↦ (hβ'b x hx).2.trans hβM,
        hβ'h.mono_const (hmonoK hβM)⟩
      hγc := hγ'c
      hγ := ⟨hγ'1, fun x hx ↦ by rw [Real.norm_eq_abs]; exact (hγ'b x hx).1.trans hγM,
        fun x hx ↦ (hγ'b x hx).2.trans hγM, hγ'h.mono_const (hmonoK hγM)⟩ }
  have hsurj : Function.Surjective (obliquePairL hα hα1 hΩ hM0 dS) :=
    hstep μ hμ hM0 dS hMμ hlb (fun x hx i j ↦ (ha i j).1 x hx) (fun x hx ↦ hb.1 x hx)
      (fun x hx ↦ by
        change c x - μ + μ ≤ M_coeff
        linarith [(abs_le.1 (hc.1 x hx)).2])
      hγ'K hκ'
  -- the data `(f, [σ φ])` and its preimage
  have hφcl : ∀ x ∈ closure Ω, |φ' x| ≤ Kφ := fun x hx ↦ by
    have h := norm_le_on_closure hφ'c
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact (hφ'b y hy).1) x hx
    rwa [Real.norm_eq_abs] at h
  let g : HolderSpace α Ω ℝ := holderSpaceOfHolderOnWith hα f
    (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hf x hx) hfh
  let ψ : C1AlphaSpace α Ω :=
    C1AlphaSpace.mk' hα hΩo hφ'c hφ'1 hφcl (fun x hx ↦ (hφ'b x hx).2) hφ'h
  obtain ⟨u, hu⟩ := hsurj (g, Submodule.Quotient.mk ψ)
  have hLu : ∀ x ∈ Ω, nonDivergenceOp a b (fun y ↦ c y - μ) u.toFun x = f x := fun x hx ↦ by
    have h := congrArg (fun w ↦ w.1 ⟨x, hx⟩) hu
    simp only at h
    rw [obliquePairL_fst] at h
    rw [h]
    exact holderSpaceOfHolderOnWith_apply hα _ _ _ _
  obtain ⟨ψS, hψS, hψSb⟩ := obliquePairL_snd hα hα1 hΩ hM0 dS u
  have hNu : ∀ z ∈ frontier Ω, u.gradExt z (β z) + γ z * u.toFun z = φ z := fun z hz ↦ by
    have hz' := frontier_subset_closure hz
    have h1 := (mk_eq_mk_iff.1 (hψS.symm.trans (congrArg Prod.snd hu))) z hz
    rw [hψSb z hz', C1AlphaSpace.mk'_toFun _ _ _ _ _ _ _ hz'] at h1
    change γ' z * u.toFun z + u.gradExt z (β' z) = φ' z at h1
    rw [hγ'eq hz, hβ'eq hz, hφ'eq hz] at h1
    rw [add_comm]
    exact (boundaryCondition_smul_iff _ (hσ0 z hz)).1 h1
  exact ⟨u.toFun, u.gradExt, u.continuousOn_toFun, u.contDiffOn_two, u.continuousOn_gradExt,
    u.eqOn_gradExt_fderiv, ⟨_, u.holderOnWith_iteratedFDeriv_two⟩, hLu, hNu⟩

end ReactionDiffusionLib.ObliqueProblem.LargeShiftExistence
