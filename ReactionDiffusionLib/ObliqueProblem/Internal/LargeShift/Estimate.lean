/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.LargeShift.Statement
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import ReactionDiffusionLib.ObliqueProblem.Internal.LargeShift.SupBound
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.Weighted
import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Entries
import TauCeti.Topology.MetricSpace.Holder

/-!
# The `C^{2,α}` a-priori estimate for a large shift, from Theorem 6.30

For `μ ≥ μ₀` (`μ₀` from the `sup |u|` bound
`ReactionDiffusionLib.ObliqueProblem.LargeShift.exists_abs_le_of_abs_inner`, depending only on
`Ω`, `M_coeff` and `κ`) there is `C` (depending also on `μ`) such that every
`u ∈ C^{2,α}(Ω̄)` solving `(L - μ) u = f` in `Ω`, `γ u + β · Du = φ` on `∂Ω` satisfies
`|u|₀ + ‖Du‖₀ + ‖D²u‖₀ + [D²u]_α ≲ C (|f|_{0,α} + |φ|_{1,α})`. The `sup |u|` bound controls
`|u|₀`, and GT Theorem 6.30 (taken as the hypothesis `h630`), applied with zero-order
coefficient `c - μ` and constant `Λ = M_coeff + |μ|`, controls the coordinate entries of `Du`,
`D²u` and `[D²u]_α`; the operator norms are at most sums of the entries.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.LargeShift.exists_estimate_of_thm_6_30`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.LargeShift

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace

variable {n : ℕ}

/-- A Hölder bound passes to any function whose increments are at most those of `g`. -/
theorem holderOnWith_of_dist_le_dist {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {K α : ℝ≥0} {g : X → Y} {T : X → Z} {s : Set X}
    (hg : HolderOnWith K α g s) (hT : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ dist (g x) (g y)) :
    HolderOnWith K α T s :=
  HolderOnWith.of_dist_le fun x hx y hy ↦ (hT x hx y hy).trans (hg.dist_le hx hy)

/-- A coordinate of a vector of `ℝⁿ` is bounded by its norm. -/
theorem abs_apply_le_norm (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) : |w i| ≤ ‖w‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i

/-- The entries `(A eⱼ)ᵢ` of a linear map of `ℝⁿ` are bounded by its norm. -/
theorem abs_apply_single_apply_le (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (i j : Fin n) : |A (EuclideanSpace.single j 1) i| ≤ ‖A‖ :=
  (abs_apply_le_norm _ i).trans ((A.le_opNorm _).trans (by simp))

/-- The derivative of a coordinate of `β` is the coordinate of the derivative. -/
theorem fderiv_apply_coord {β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hβ : DifferentiableAt ℝ β x) (i j : Fin n) :
    fderiv ℝ (fun y ↦ β y i) x (EuclideanSpace.single j 1) =
      fderiv ℝ β x (EuclideanSpace.single j 1) i := by
  have h := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x
    hβ.hasFDerivAt
  rw [show (fun y ↦ β y i) = (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∘ β
    from rfl, h.fderiv]
  simp

/-- **The `C^{2,α}` estimate for a large shift, from GT Theorem 6.30.** There is `μ₀`, depending
only on `Ω`, `M_coeff` and `κ`, such that for `μ ≥ μ₀` some `C > 0` bounds every
`u ∈ C^{2,α}(Ω̄)` solving `(L - μ) u = f`, `γ u + β · Du = φ` with the data of
`ReactionDiffusionLib.ObliqueProblem.exists_unique_of_large_shift`. -/
theorem exists_estimate_of_thm_6_30 (h630 : Thm630Statement)
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {lam Lam M_coeff κ : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M_coeff) (hκ : 0 < κ) :
    ∃ μ₀ : ℝ, ∀ μ : ℝ, μ₀ ≤ μ → ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c γ f φ u : EuclideanSpace ℝ (Fin n) → ℝ}
        {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {Mf Mφ : ℝ},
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
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) →
        ContinuousOn Du (closure Ω) → EqOn Du (fderiv ℝ u) Ω →
        (∀ x ∈ Ω, nonDivergenceOp a b (fun y ↦ c y - μ) u x = f x) →
        (∀ z ∈ frontier Ω, Du z (β z) + γ z * u z = φ z) →
        (∀ x ∈ Ω, |u x| ≤ C * (Mf + Mφ) ∧ ‖fderiv ℝ u x‖ ≤ C * (Mf + Mφ) ∧
            ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (Mf + Mφ)) ∧
          HolderOnWith (C * (Mf + Mφ)).toNNReal α (iteratedFDeriv ℝ 2 u) Ω := by
  unfold Thm630Statement at h630
  obtain ⟨μ₀, C₁, hC₁, hsup⟩ := exists_abs_le_of_abs_inner hΩ hM hκ
  refine ⟨μ₀, fun μ hμ ↦ ?_⟩
  have hL'0 : 0 ≤ M_coeff + |μ| := by positivity
  have hML' : M_coeff ≤ M_coeff + |μ| := le_add_of_nonneg_right (abs_nonneg μ)
  have hML'nn : M_coeff.toNNReal ≤ (M_coeff + |μ|).toNNReal := Real.toNNReal_le_toNNReal hML'
  obtain ⟨C₂, hC₂, h2⟩ := h630 hn hα hα1 hΩ hlam hL'0 hκ
  set K : ℝ := C₂ * (C₁ + 1) with hK
  have hK0 : 0 ≤ K := mul_nonneg hC₂.le (by linarith)
  refine ⟨C₁ + ((n : ℝ) + 1) ^ 2 * K, by positivity, ?_⟩
  intro a b β c γ f φ u Du Mf Mφ hell ha hb hc hβc hβ1 hβb hβh hγc hγ1 hγb hγh hobl hMf hMφ
    hf hfh hφc hφ1 hφb hφh hu hu2 hKu hDu hDuEq hLu hNu
  have hΩo := hΩ.isOpen
  have hlb : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j := fun x hx ξ ↦ by
    rw [← toQuadraticForm'_eq_sum]; exact ((uniformlyEllipticOn_iff.1 hell).2.2 hx).1 ξ
  have hγcl := abs_le_of_continuousOn_closure hγc (fun x hx ↦ (hγb x hx).1)
  have hφcl := abs_le_of_continuousOn_closure hφc (fun x hx ↦ (hφb x hx).1)
  have hS : 0 ≤ Mf + Mφ := add_nonneg hMf hMφ
  have hsupu : ∀ x ∈ closure Ω, |u x| ≤ C₁ * (Mf + Mφ) :=
    hsup hμ (fun x hx ξ ↦ (mul_nonneg hlam.le (sq_nonneg _)).trans (hlb x hx ξ))
      (fun x hx i j ↦ (ha i j).1 x hx) (fun x hx ↦ hb.1 x hx)
      (fun x hx ↦ (abs_le.1 (hc.1 x hx)).2)
      (fun z hz ↦ hγcl z (frontier_subset_closure hz)) hobl hu hu2 hDu hDuEq hMf hMφ
      (fun x hx ↦ by rw [hLu x hx]; exact hf x hx)
      (fun z hz ↦ by rw [add_comm, hNu z hz]; exact hφcl z (frontier_subset_closure hz))
  have hdβ : ∀ x ∈ Ω, DifferentiableAt ℝ β x := fun x hx ↦
    (hβ1.differentiableOn (by norm_num)).differentiableAt (hΩo.mem_nhds hx)
  have hβcoord : ∀ i j, EqOn (fun x ↦ fderiv ℝ β x (EuclideanSpace.single j 1) i)
      (fun x ↦ fderiv ℝ (fun y ↦ β y i) x (EuclideanSpace.single j 1)) Ω :=
    fun i j x hx ↦ (fderiv_apply_coord (hdβ x hx) i j).symm
  obtain ⟨hD1, hD2⟩ := h2 (a := a) (b := b) (β := β) (c := fun y ↦ c y - μ) (γ := γ) (u := u)
    (φ := φ) (Du := Du) (M₀ := C₁ * (Mf + Mφ)) (Mφ := Mφ) (Mf := Mf) hlb
    (fun i j ↦ ⟨fun x hx ↦ ((ha i j).1 x hx).trans hML', (ha i j).2.mono_const hML'nn⟩)
    (fun i ↦ ⟨fun x hx ↦ (abs_apply_le_norm _ i).trans ((hb.1 x hx).trans hML'),
      (holderOnWith_of_dist_le_dist hb.2 fun x _ y _ ↦ by
        rw [Real.dist_eq, dist_eq_norm, ← PiLp.sub_apply]
        exact abs_apply_le_norm _ _).mono_const hML'nn⟩)
    ⟨fun x hx ↦ by
      have := abs_sub (c x) μ
      linarith [hc.1 x hx],
      (holderOnWith_of_dist_le_dist hc.2 fun x _ y _ ↦ by
        rw [dist_sub_right]).mono_const hML'nn⟩
    hβc hβ1
    (fun i ↦ ⟨fun x hx ↦ (abs_apply_le_norm _ i).trans ((hβb x hx).1.trans hML'), fun j ↦
      ⟨fun x hx ↦ by
        rw [fderiv_apply_coord (hdβ x hx)]
        exact (abs_apply_single_apply_le _ i j).trans ((hβb x hx).2.trans hML'),
       ((holderOnWith_of_dist_le_dist hβh fun x _ y _ ↦ by
        rw [Real.dist_eq, dist_eq_norm, ← PiLp.sub_apply, ← sub_apply]
        exact abs_apply_single_apply_le _ i j).congr (hβcoord i j)).mono_const hML'nn⟩⟩)
    hγc hγ1 (fun x hx ↦ (hγb x hx).1.trans hML')
    (fun j ↦ ⟨fun x hx ↦ (Thm630.abs_apply_single_le_norm _ j).trans ((hγb x hx).2.trans hML'),
      (holderOnWith_of_dist_le_dist hγh fun x _ y _ ↦ by
        rw [Real.dist_eq, dist_eq_norm, ← sub_apply]
        exact Thm630.abs_apply_single_le_norm _ j).mono_const hML'nn⟩)
    hobl (mul_nonneg hC₁.le hS) hMφ hMf hu hu2 hKu hDu hDuEq
    (fun x hx ↦ hsupu x (subset_closure hx)) hφc hφ1 (fun x hx ↦ (hφb x hx).1)
    (fun j ↦ ⟨fun x hx ↦ (Thm630.abs_apply_single_le_norm _ j).trans (hφb x hx).2,
      holderOnWith_of_dist_le_dist hφh fun x _ y _ ↦ by
        rw [Real.dist_eq, dist_eq_norm, ← sub_apply]
        exact Thm630.abs_apply_single_le_norm _ j⟩)
    (fun z hz ↦ by rw [add_comm]; exact hNu z hz)
    (fun x hx ↦ by rw [hLu x hx]; exact hf x hx)
    (hfh.congr fun x hx ↦ (hLu x hx).symm)
  have hKS : C₂ * (C₁ * (Mf + Mφ) + Mφ + Mf) = K * (Mf + Mφ) := by rw [hK]; ring
  rw [hKS] at hD1 hD2
  have hKS0 : 0 ≤ K * (Mf + Mφ) := mul_nonneg hK0 hS
  have hn1 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hn2 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hfin : ∀ {t : ℝ}, t ≤ ((n : ℝ) + 1) ^ 2 → t * (K * (Mf + Mφ)) ≤
      (C₁ + ((n : ℝ) + 1) ^ 2 * K) * (Mf + Mφ) := fun {t} ht ↦ by
    have h1 := mul_le_mul_of_nonneg_right ht hKS0
    have h2 := mul_nonneg hC₁.le hS
    nlinarith
  -- the second derivative, entrywise
  have hD2sum : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ (n : ℝ) ^ 2 * (K * (Mf + Mφ)) := by
    intro x hx
    refine (Thm630.norm_le_sum_abs_apply_vec _).trans ?_
    calc ∑ i, ∑ j, |iteratedFDeriv ℝ 2 u x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]|
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, K * (Mf + Mφ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hD2 i j).1 x hx
      _ = (n : ℝ) ^ 2 * (K * (Mf + Mφ)) := by simp [sq, mul_assoc]
  refine ⟨fun x hx ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · refine (hsupu x (subset_closure hx)).trans ?_
    have : 0 ≤ ((n : ℝ) + 1) ^ 2 * K * (Mf + Mφ) := by positivity
    nlinarith
  · refine (Thm630.norm_le_sum_norm_apply_single _).trans ?_
    calc ∑ j, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖
        ≤ ∑ _j : Fin n, K * (Mf + Mφ) := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs]; exact hD1 j x hx
      _ = (n : ℝ) * (K * (Mf + Mφ)) := by simp
      _ ≤ _ := hfin hn1
  · exact (hD2sum x hx).trans (hfin hn2)
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ (mul_nonneg (by positivity) hS), dist_eq_norm]
    refine (Thm630.norm_le_sum_abs_apply_vec _).trans ?_
    have hdα : 0 ≤ dist x y ^ (α : ℝ) := by positivity
    calc ∑ i, ∑ j, |(iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y)
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]|
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, K * (Mf + Mφ) * dist x y ^ (α : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have h := ((hD2 i j).2).dist_le hx hy
          rw [Real.coe_toNNReal _ hKS0, Real.dist_eq] at h
          simpa using h
      _ = (n : ℝ) ^ 2 * (K * (Mf + Mφ)) * dist x y ^ (α : ℝ) := by simp [sq, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hfin hn2) hdα

end ReactionDiffusionLib.ObliqueProblem.LargeShift
