/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import PaperLib.Analysis.EllipticPDE.SchauderBoundaryEstimate
import PaperLib.Analysis.EllipticPDE.DirichletHolderSpace
import PaperLib.Analysis.EllipticPDE.DirichletLaplacian
import PaperLib.Analysis.EllipticPDE.DomainGeometry
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Topology.MetricSpace.Holder

/-!
# Global `C^{2,α}` Dirichlet Existence via the Method of Continuity

Proves global `C^{2,α}` Dirichlet solvability for uniformly elliptic non-divergence operators
`ℒ_{a,b,c} u = f` in `Ω`, `u = φ` on `frontier Ω` on any bounded `C^{2,α}` domain `Ω ⊆ ℝⁿ`
(`n ≥ 1`, `0 < α < 1`) with `C^{0,α}(Ω)` coefficients and `c ≤ 0`:

1. Realizes `ℒ_{a,b,c}` as a bounded linear operator
   `DirichletC2AlphaSpace α hΩ.isOpen →L[ℝ] HolderSpace α Ω ℝ`.
2. Connects `ℒ₀ = Δ` (surjective by `exists_dirichlet_laplacian_solution`) to `ℒ₁ = ℒ_{a,b,c}`
   along the convex homotopy `ℒ_t = (1 - t) • ℒ₀ + t • ℒ₁` (`t ∈ [0, 1]`), using the uniform
   coercive a priori estimate `exists_global_dirichlet_c2alpha_estimate` and the Banach-space
   method of continuity (`method_of_continuity`) to obtain homogeneous solvability.
3. Reduces general `C(closure Ω) ∩ C^{2,α}(Ω)` boundary data `φ` to homogeneous boundary data
   by solving `ℒ_{a,b,c} u₀ = f - ℒ_{a,b,c} φ` and setting `u = u₀ + φ`.

## Main declarations

* `TauCeti.PDE.schauder_boundary_dirichlet_exists_aux`: complete proof under standard Lean axioms
  of the global
  `C^{2,α}` Dirichlet existence theorem.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Metric Set Filter Topology Matrix
open scoped NNReal

/-! ### Bounded linear realization of `ℒ_{a,b,c}` on `DirichletC2AlphaSpace` -/

private def valueHolderL {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α) :
    DirichletC2AlphaSpace α hΩ.isOpen →L[ℝ] HolderSpace α Ω ℝ :=
  let hEx := exists_holderOnWith_of_contDiffOn_one hα1.le hΩ
  let C_hol : ℝ := hEx.choose
  have hC_spec := hEx.choose_spec
  LinearMap.mkContinuous
    { toFun := fun u ↦
        holderSpaceOfHolderOnWith hα (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (M := ‖u‖)
          (K := (C_hol * ‖u‖).toNNReal)
          (fun x hx ↦ by rw [Real.norm_eq_abs]; exact u.abs_le_norm (subset_closure hx))
          (hC_spec.2 (norm_nonneg u) (u.contDiffOn_two.of_le (by norm_num))
            (fun x hx ↦ by rw [Real.norm_eq_abs]; exact u.abs_le_norm (subset_closure hx))
            (fun x hx ↦ u.norm_fderiv_le_norm hx))
      map_add' := fun u v ↦ HolderSpace.ext fun x ↦ by
        simp [holderSpaceOfHolderOnWith_apply, DirichletC2AlphaSpace.add_apply]
      map_smul' := fun c u ↦ HolderSpace.ext fun x ↦ by
        simp [holderSpaceOfHolderOnWith_apply, DirichletC2AlphaSpace.smul_apply] }
    (1 + C_hol) fun u ↦ by
      refine (norm_holderSpaceOfHolderOnWith_le hα _ (norm_nonneg u) _ _).trans ?_
      rw [Real.coe_toNNReal _ (mul_nonneg hC_spec.1.le (norm_nonneg u))]
      linarith

private lemma valueHolderL_apply {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    (u : DirichletC2AlphaSpace α hΩ.isOpen) (x : Ω) :
    valueHolderL hα hα1 hΩ u x = u x.1 :=
  holderSpaceOfHolderOnWith_apply hα _ _ _ x

private def gradHolderL {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α) :
    DirichletC2AlphaSpace α hΩ.isOpen →L[ℝ]
      HolderSpace α Ω (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :=
  let hEx := exists_holderOnWith_of_contDiffOn_one hα1.le hΩ
  let C_hol : ℝ := hEx.choose
  have hC_spec := hEx.choose_spec
  LinearMap.mkContinuous
    { toFun := fun u ↦
        holderSpaceOfHolderOnWith hα (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ))
          (M := ‖u‖) (K := (C_hol * ‖u‖).toNNReal)
          (fun x hx ↦ u.norm_fderiv_le_norm hx)
          (hC_spec.2 (norm_nonneg u)
            (u.contDiffOn_two.fderiv_of_isOpen hΩ.isOpen (m := 1) le_rfl)
            (fun x hx ↦ u.norm_fderiv_le_norm hx)
            (fun x hx ↦ by
              rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
                LinearIsometryEquiv.norm_map]
              exact u.norm_iteratedFDeriv_two_le_norm hx))
      map_add' := fun u v ↦ HolderSpace.ext fun x ↦ by
        rw [holderSpaceOfHolderOnWith_apply, HolderSpace.add_apply,
          holderSpaceOfHolderOnWith_apply, holderSpaceOfHolderOnWith_apply,
          u.fderiv_eq x.2, v.fderiv_eq x.2, (u + v).fderiv_eq x.2,
          DirichletC2AlphaSpace.grad_add]
        rfl
      map_smul' := fun c u ↦ HolderSpace.ext fun x ↦ by
        rw [holderSpaceOfHolderOnWith_apply, HolderSpace.smul_apply,
          holderSpaceOfHolderOnWith_apply, u.fderiv_eq x.2, (c • u).fderiv_eq x.2,
          DirichletC2AlphaSpace.grad_smul]
        rfl }
    (1 + C_hol) fun u ↦ by
      refine (norm_holderSpaceOfHolderOnWith_le hα _ (norm_nonneg u) _ _).trans ?_
      rw [Real.coe_toNNReal _ (mul_nonneg hC_spec.1.le (norm_nonneg u))]
      linarith

private lemma gradHolderL_apply {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    (u : DirichletC2AlphaSpace α hΩ.isOpen) (x : Ω) :
    gradHolderL hα hα1 hΩ u x = fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x.1 :=
  holderSpaceOfHolderOnWith_apply hα _ _ _ x

private def nonDivergenceOpL {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M_coeff : ℝ}
    (ha : ∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω)
    (hb : (∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω)
    (hc : (∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω) :
    DirichletC2AlphaSpace α hΩ.isOpen →L[ℝ] HolderSpace α Ω ℝ :=
  let a_hol : Fin (m + 1) → Fin (m + 1) → HolderSpace α Ω ℝ := fun i j ↦
    holderSpaceOfHolderOnWith hα (fun x ↦ a x i j)
      (fun x hx ↦ by rw [Real.norm_eq_abs]; exact (ha i j).1 x hx) (ha i j).2
  let b_hol : HolderSpace α Ω (EuclideanSpace ℝ (Fin (m + 1))) :=
    holderSpaceOfHolderOnWith hα b hb.1 hb.2
  let c_hol : HolderSpace α Ω ℝ :=
    holderSpaceOfHolderOnWith hα c
      (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hc.1 x hx) hc.2
  let mulB : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let evalB : (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
  (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (mulB.compHolder₂ (a_hol i j)).comp (DirichletC2AlphaSpace.secondPartialHolderL i j)) +
    (evalB.compHolder₂.flip b_hol).comp (gradHolderL hα hα1 hΩ) +
    (mulB.compHolder₂ c_hol).comp (valueHolderL hα hα1 hΩ)

private lemma nonDivergenceOpL_apply {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M_coeff : ℝ}
    (ha : ∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω)
    (hb : (∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω)
    (hc : (∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω)
    (u : DirichletC2AlphaSpace α hΩ.isOpen) (x : Ω) :
    nonDivergenceOpL hα hα1 hΩ ha hb hc u x = nonDivergenceOp a b c u x.1 := by
  simp only [nonDivergenceOpL, nonDivergenceOp_apply, add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, HolderSpace.add_apply,
    HolderSpace.sum_apply, ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.id_apply, holderSpaceOfHolderOnWith_apply,
    DirichletC2AlphaSpace.secondPartialHolderL_apply, gradHolderL_apply, valueHolderL_apply]

/-! ### Convex homotopy and Method of Continuity -/

private lemma uniformlyEllipticOn_convex_one {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam Lam t : ℝ} (hEll : UniformlyEllipticOn Ω a lam Lam) (ht : t ∈ Icc (0 : ℝ) 1) :
    UniformlyEllipticOn Ω
      (fun x ↦ (1 - t) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) + t • a x)
      (min 1 lam) (max 1 Lam) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine UniformlyEllipticOn.of_bounds (lt_min zero_lt_one hEll.pos)
    ((min_le_left _ _).trans (le_max_left _ _)) (fun x hx ξ ↦ ?_) (fun x hx η ξ ↦ ?_)
  · rw [Matrix.toQuadraticForm'_apply, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hξ2 : ξ ⬝ᵥ ξ = ‖ξ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp
    have hlow : lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ) := by
      simpa only [Matrix.toQuadraticForm'_apply] using hEll.lower_bound hx ξ
    have h1 : (1 - t) * (min 1 lam * ‖ξ‖ ^ 2) ≤ (1 - t) * (ξ ⬝ᵥ ξ) := by
      rw [hξ2]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (min_le_left 1 lam) (sq_nonneg ‖ξ‖)) h1t
    have h2 : t * (min 1 lam * ‖ξ‖ ^ 2) ≤ t * (ξ ⬝ᵥ (a x *ᵥ ξ)) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (min_le_right 1 lam) (sq_nonneg ‖ξ‖)).trans hlow) ht.1
    linarith
  · rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hcs : |η ⬝ᵥ ξ| ≤ ‖η‖ * ‖ξ‖ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        abs_real_inner_le_norm η ξ
    have hup := hEll.upper_bound hx η ξ
    have hnn : 0 ≤ ‖η‖ * ‖ξ‖ := mul_nonneg (norm_nonneg η) (norm_nonneg ξ)
    calc |(1 - t) * (η ⬝ᵥ ξ) + t * (η ⬝ᵥ (a x *ᵥ ξ))|
        ≤ |(1 - t) * (η ⬝ᵥ ξ)| + |t * (η ⬝ᵥ (a x *ᵥ ξ))| := abs_add_le _ _
      _ = (1 - t) * |η ⬝ᵥ ξ| + t * |η ⬝ᵥ (a x *ᵥ ξ)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht.1]
      _ ≤ (1 - t) * (1 * (‖η‖ * ‖ξ‖)) + t * (Lam * (‖η‖ * ‖ξ‖)) := by
            refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) h1t)
              (mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hup) ht.1)
      _ ≤ (1 - t) * (max 1 Lam * (‖η‖ * ‖ξ‖)) + t * (max 1 Lam * (‖η‖ * ‖ξ‖)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (le_max_left 1 Lam) hnn) h1t)
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (le_max_right 1 Lam) hnn) ht.1)
      _ = max 1 Lam * ‖η‖ * ‖ξ‖ := by ring

private lemma exists_homogeneous_dirichlet_solution {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {lam Lam M_coeff : ℝ}
    (hEll : UniformlyEllipticOn Ω a lam Lam) (hM : 0 ≤ M_coeff)
    (ha : ∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω)
    (hb : (∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω)
    (hc : (∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω)
    (hc_nonpos : ∀ x ∈ Ω, c x ≤ 0)
    (g : HolderSpace α Ω ℝ) :
    ∃ u : DirichletC2AlphaSpace α hΩ.isOpen,
      ∀ x : Ω, nonDivergenceOp a b c u x.1 = g x := by
  have ha₀ : ∀ i j : Fin (m + 1),
      (∀ _ ∈ Ω, |(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j| ≤ (1 : ℝ)) ∧
      HolderOnWith (1 : ℝ).toNNReal α
        (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j) Ω := fun i j ↦
    ⟨fun _ _ ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij],
      fun _ _ _ _ ↦ by simp⟩
  have hb₀ : (∀ _ ∈ Ω, ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ (1 : ℝ)) ∧
      HolderOnWith (1 : ℝ).toNNReal α
        (0 : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) Ω :=
    ⟨fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  have hc₀ : (∀ _ ∈ Ω, |(0 : ℝ)| ≤ (1 : ℝ)) ∧
      HolderOnWith (1 : ℝ).toNNReal α (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) Ω :=
    ⟨fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  let L₀ : DirichletC2AlphaSpace α hΩ.isOpen →L[ℝ] HolderSpace α Ω ℝ :=
    nonDivergenceOpL hα hα1 hΩ ha₀ hb₀ hc₀
  let L₁ : DirichletC2AlphaSpace α hΩ.isOpen →L[ℝ] HolderSpace α Ω ℝ :=
    nonDivergenceOpL hα hα1 hΩ ha hb hc
  set M_eff : ℝ := max 1 M_coeff
  have hM_eff : 0 ≤ M_eff := le_trans zero_le_one (le_max_left 1 M_coeff)
  obtain ⟨C, hC, hest_raw⟩ := exists_global_dirichlet_c2alpha_estimate hα hα1 hΩ
    (lam := min 1 lam) (Lam := max 1 Lam) (M_coeff := M_eff)
    (lt_min zero_lt_one hEll.pos) hM_eff
  have hest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : DirichletC2AlphaSpace α hΩ.isOpen,
      ‖u‖ ≤ C * ‖((1 - t) • L₀ + t • L₁) u‖ := fun t ht u ↦ by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    let a_t : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      fun x ↦ (1 - t) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) + t • a x
    let b_t : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun x ↦ t • b x
    let c_t : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ t * c x
    have hLt_eq : ∀ x (hx : x ∈ Ω),
        nonDivergenceOp a_t b_t c_t u x = ((1 - t) • L₀ + t • L₁) u ⟨x, hx⟩ := fun x hx ↦ by
      rw [add_apply, smul_apply, smul_apply, HolderSpace.add_apply, HolderSpace.smul_apply,
        HolderSpace.smul_apply, nonDivergenceOpL_apply, nonDivergenceOpL_apply,
        nonDivergenceOp_apply, nonDivergenceOp_apply, nonDivergenceOp_apply]
      have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a_t x i j *
            fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          (1 - t) * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j *
                fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            t * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              a x i j *
                fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        simp only [a_t, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      simp only [b_t, c_t, map_smul, map_zero, smul_eq_mul, zero_mul, add_zero]
      ring
    have ha_t : ∀ i j, (∀ x ∈ Ω, |a_t x i j| ≤ M_eff) ∧
        HolderOnWith M_eff.toNNReal α (fun x ↦ a_t x i j) Ω := fun i j ↦ by
      refine ⟨fun x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
      · simp only [a_t, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have h1 : |(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j| ≤ 1 := (ha₀ i j).1 x hx
        have h2 : |a x i j| ≤ M_coeff := (ha i j).1 x hx
        calc |(1 - t) * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j + t * a x i j|
            ≤ |(1 - t) * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j| + |t * a x i j| :=
                abs_add_le _ _
          _ = (1 - t) * |(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j| + t * |a x i j| := by
                rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht.1]
          _ ≤ (1 - t) * M_eff + t * M_eff :=
                add_le_add (mul_le_mul_of_nonneg_left (h1.trans (le_max_left 1 M_coeff)) h1t)
                  (mul_le_mul_of_nonneg_left (h2.trans (le_max_right 1 M_coeff)) ht.1)
          _ = M_eff := by ring
      · rw [Real.dist_eq, Real.coe_toNNReal _ hM_eff]
        have hdiff : a_t x i j - a_t y i j = t * (a x i j - a y i j) := by
          simp only [a_t, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hdiff, abs_mul, abs_of_nonneg ht.1]
        have hha := (ha i j).2.dist_le hx hy
        rw [Real.dist_eq, Real.coe_toNNReal _ hM] at hha
        calc t * |a x i j - a y i j|
            ≤ 1 * (M_coeff * dist x y ^ (α : ℝ)) :=
                mul_le_mul ht.2 hha (abs_nonneg _) zero_le_one
          _ ≤ M_eff * dist x y ^ (α : ℝ) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right (le_max_right 1 M_coeff)
                  (Real.rpow_nonneg dist_nonneg _)
    have hb_t : (∀ x ∈ Ω, ‖b_t x‖ ≤ M_eff) ∧ HolderOnWith M_eff.toNNReal α b_t Ω := by
      refine ⟨fun x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
      · simp only [b_t, norm_smul, Real.norm_of_nonneg ht.1]
        calc t * ‖b x‖ ≤ 1 * M_coeff := mul_le_mul ht.2 (hb.1 x hx) (norm_nonneg _) zero_le_one
          _ ≤ M_eff := by rw [one_mul]; exact le_max_right 1 M_coeff
      · rw [dist_eq_norm, Real.coe_toNNReal _ hM_eff]
        simp only [b_t, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.1]
        have hhb := hb.2.dist_le hx hy
        rw [dist_eq_norm, Real.coe_toNNReal _ hM] at hhb
        calc t * ‖b x - b y‖
            ≤ 1 * (M_coeff * dist x y ^ (α : ℝ)) :=
                mul_le_mul ht.2 hhb (norm_nonneg _) zero_le_one
          _ ≤ M_eff * dist x y ^ (α : ℝ) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right (le_max_right 1 M_coeff)
                  (Real.rpow_nonneg dist_nonneg _)
    have hc_t : (∀ x ∈ Ω, |c_t x| ≤ M_eff) ∧ HolderOnWith M_eff.toNNReal α c_t Ω := by
      refine ⟨fun x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
      · simp only [c_t, abs_mul, abs_of_nonneg ht.1]
        calc t * |c x| ≤ 1 * M_coeff := mul_le_mul ht.2 (hc.1 x hx) (abs_nonneg _) zero_le_one
          _ ≤ M_eff := by rw [one_mul]; exact le_max_right 1 M_coeff
      · rw [Real.dist_eq, Real.coe_toNNReal _ hM_eff]
        have hdiff : c_t x - c_t y = t * (c x - c y) := by simp only [c_t]; ring
        rw [hdiff, abs_mul, abs_of_nonneg ht.1]
        have hhc := hc.2.dist_le hx hy
        rw [Real.dist_eq, Real.coe_toNNReal _ hM] at hhc
        calc t * |c x - c y|
            ≤ 1 * (M_coeff * dist x y ^ (α : ℝ)) :=
                mul_le_mul ht.2 hhc (abs_nonneg _) zero_le_one
          _ ≤ M_eff * dist x y ^ (α : ℝ) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right (le_max_right 1 M_coeff)
                  (Real.rpow_nonneg dist_nonneg _)
    have hc_t_nonpos : ∀ x ∈ Ω, c_t x ≤ 0 := fun x hx ↦
      mul_nonpos_of_nonneg_of_nonpos ht.1 (hc_nonpos x hx)
    let rhs : HolderSpace α Ω ℝ := ((1 - t) • L₀ + t • L₁) u
    exact hest_raw u (Mf := ‖rhs‖) (uniformlyEllipticOn_convex_one hEll ht) ha_t hb_t hc_t
      hc_t_nonpos (norm_nonneg rhs)
      (fun x hx ↦ by rw [hLt_eq x hx, ← Real.norm_eq_abs]; exact rhs.norm_apply_le ⟨x, hx⟩)
      (HolderOnWith.of_dist_le fun x hx y hy ↦ by
        rw [hLt_eq x hx, hLt_eq y hy, Real.coe_toNNReal _ (norm_nonneg rhs)]
        exact rhs.holderWith_nnnorm.dist_le ⟨x, hx⟩ ⟨y, hy⟩)
  have hsurj₀ : Function.Surjective L₀ := fun f ↦ by
    obtain ⟨u, hu⟩ := exists_dirichlet_laplacian_solution hα hα1 hΩ f
    refine ⟨u, HolderSpace.ext fun x ↦ ?_⟩
    rw [nonDivergenceOpL_apply]
    change nonDivergenceOp (fun _ ↦ 1) 0 0 u x.1 = f x
    rw [nonDivergenceOp_one_zero_zero_eq_laplacian, hu x]
  obtain ⟨u, hu⟩ := method_of_continuity L₀ L₁ hC hest hsurj₀ g
  exact ⟨u, fun x ↦ by rw [← nonDivergenceOpL_apply hα hα1 hΩ ha hb hc u x, hu]⟩

/-! ### Inhomogeneous Dirichlet existence theorem -/

/-- Complete proof under standard Lean axioms of `TauCeti.PDE.schauder_boundary_dirichlet_exists`.
-/
theorem schauder_boundary_dirichlet_exists_aux
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c f φ : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam M_coeff Mf Mφ : ℝ}
    (hEll : UniformlyEllipticOn Ω a lam Lam) (hM : 0 ≤ M_coeff) (hMf : 0 ≤ Mf) (hMφ : 0 ≤ Mφ)
    (ha : ∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω)
    (hb : (∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω)
    (hc : (∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω)
    (hc_nonpos : ∀ x ∈ Ω, c x ≤ 0)
    (hf : (∀ x ∈ Ω, |f x| ≤ Mf) ∧ HolderOnWith Mf.toNNReal α f Ω)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 2 φ Ω)
    (hφ_bdd : ∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ ∧ ‖iteratedFDeriv ℝ 2 φ x‖ ≤ Mφ)
    (hφ_hol : HolderOnWith Mφ.toNNReal α (iteratedFDeriv ℝ 2 φ) Ω) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
      (∃ M_u : ℝ, ∀ x ∈ Ω, |u x| ≤ M_u ∧ ‖fderiv ℝ u x‖ ≤ M_u ∧
        ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_u) ∧
      (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) ∧
      (∀ x ∈ Ω, nonDivergenceOp a b c u x = f x) ∧
      (∀ z ∈ frontier Ω, u z = φ z) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨C_hol, -, hhol1⟩ := exists_holderOnWith_of_contDiffOn_one hα1.le hΩ
  -- Package `f` and `ℒ_{a,b,c} φ` as elements of `HolderSpace α Ω ℝ`.
  let f_hol : HolderSpace α Ω ℝ :=
    holderSpaceOfHolderOnWith hα f (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hf.1 x hx) hf.2
  let a_hol : Fin (m + 1) → Fin (m + 1) → HolderSpace α Ω ℝ := fun i j ↦
    holderSpaceOfHolderOnWith hα (fun x ↦ a x i j)
      (fun x hx ↦ by rw [Real.norm_eq_abs]; exact (ha i j).1 x hx) (ha i j).2
  let b_hol : HolderSpace α Ω (EuclideanSpace ℝ (Fin (m + 1))) :=
    holderSpaceOfHolderOnWith hα b hb.1 hb.2
  let c_hol : HolderSpace α Ω ℝ :=
    holderSpaceOfHolderOnWith hα c (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hc.1 x hx) hc.2
  let φ_hol : HolderSpace α Ω ℝ :=
    holderSpaceOfHolderOnWith hα φ
      (fun x hx ↦ by rw [Real.norm_eq_abs]; exact (hφ_bdd x hx).1)
      (hhol1 hMφ (hφ_cd.of_le (by norm_num))
        (fun x hx ↦ by rw [Real.norm_eq_abs]; exact (hφ_bdd x hx).1)
        (fun x hx ↦ (hφ_bdd x hx).2.1))
  let dφ_hol : HolderSpace α Ω (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :=
    holderSpaceOfHolderOnWith hα (fderiv ℝ φ)
      (fun x hx ↦ (hφ_bdd x hx).2.1)
      (hhol1 hMφ (hφ_cd.fderiv_of_isOpen hΩ.isOpen (m := 1) le_rfl)
        (fun x hx ↦ (hφ_bdd x hx).2.1)
        (fun x hx ↦ by
          rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
            LinearIsometryEquiv.norm_map]
          exact (hφ_bdd x hx).2.2))
  let d2φ_hol : HolderSpace α Ω
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :=
    holderSpaceOfHolderOnWith hα (fderiv ℝ (fderiv ℝ φ))
      (fun x hx ↦ by
        rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
          LinearIsometryEquiv.norm_map]
        exact (hφ_bdd x hx).2.2)
      ((holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two φ).mpr hφ_hol)
  let evalPart : Fin (m + 1) → Fin (m + 1) →
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun i j ↦
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
          (EuclideanSpace.single i (1 : ℝ)))
  let mulB : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let evalB : (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
  let Lφ_hol : HolderSpace α Ω ℝ :=
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        mulB.compHolder₂ (a_hol i j) (HolderSpace.compLeftL (evalPart i j) d2φ_hol)) +
      evalB.compHolder₂ dφ_hol b_hol + mulB.compHolder₂ c_hol φ_hol
  have hLφ_eq : ∀ x : Ω, Lφ_hol x = nonDivergenceOp a b c φ x.1 := fun x ↦ by
    simp only [Lφ_hol, mulB, evalB, a_hol, b_hol, c_hol, φ_hol, dφ_hol, d2φ_hol,
      nonDivergenceOp_apply, HolderSpace.add_apply, HolderSpace.sum_apply,
      ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.id_apply, HolderSpace.compLeftL_apply, evalPart,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      holderSpaceOfHolderOnWith_apply]
  -- Solve homogeneous Dirichlet problem `ℒ_{a,b,c} u₀ = f - ℒ_{a,b,c} φ` and set `u = u₀ + φ`.
  obtain ⟨u₀, hu₀⟩ := exists_homogeneous_dirichlet_solution hα hα1 hΩ hEll hM ha hb hc hc_nonpos
    (f_hol - Lφ_hol)
  refine ⟨(u₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) + φ,
    u₀.continuousOn_closure.add hφ_cont, u₀.contDiffOn_two.add hφ_cd, ?_, ?_, ?_, ?_⟩
  · refine ⟨‖u₀‖ + Mφ + Mf, fun x hx ↦ ?_⟩
    have hu₀_at : ContDiffAt ℝ 2 (u₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x :=
      u₀.contDiffOn_two.contDiffAt (hΩ.isOpen.mem_nhds hx)
    have hφ_at : ContDiffAt ℝ 2 φ x := hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)
    refine ⟨?_, ?_, ?_⟩
    · rw [Pi.add_apply]
      exact ((abs_add_le _ _).trans (add_le_add (u₀.abs_le_norm (subset_closure hx))
        (hφ_bdd x hx).1)).trans (le_add_of_nonneg_right hMf)
    · rw [fderiv_add (hu₀_at.differentiableAt two_ne_zero) (hφ_at.differentiableAt two_ne_zero)]
      exact ((norm_add_le _ _).trans (add_le_add (u₀.norm_fderiv_le_norm hx)
        (hφ_bdd x hx).2.1)).trans (le_add_of_nonneg_right hMf)
    · rw [iteratedFDeriv_add_apply hu₀_at hφ_at]
      exact ((norm_add_le _ _).trans
        (add_le_add (u₀.norm_iteratedFDeriv_two_le_norm hx) (hφ_bdd x hx).2.2)).trans
        (le_add_of_nonneg_right hMf)
  · refine ⟨‖u₀.hess‖₊ + Mφ.toNNReal, fun x hx y hy ↦ ?_⟩
    rw [iteratedFDeriv_add_apply (u₀.contDiffOn_two.contDiffAt (hΩ.isOpen.mem_nhds hx))
        (hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)),
      iteratedFDeriv_add_apply (u₀.contDiffOn_two.contDiffAt (hΩ.isOpen.mem_nhds hy))
        (hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hy))]
    exact (u₀.holderOnWith_iteratedFDeriv_two.add hφ_hol) x hx y hy
  · intro x hx
    rw [nonDivergenceOp_add a b c
        (u₀.contDiffOn_two.contDiffAt (hΩ.isOpen.mem_nhds hx))
        (hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)),
      hu₀ ⟨x, hx⟩, HolderSpace.sub_apply, holderSpaceOfHolderOnWith_apply, hLφ_eq ⟨x, hx⟩,
      sub_add_cancel]
  · intro z hz
    rw [Pi.add_apply, u₀.eq_zero_of_mem_frontier hz, zero_add]

end TauCeti.PDE

end
end
