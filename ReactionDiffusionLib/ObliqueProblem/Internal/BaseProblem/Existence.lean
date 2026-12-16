/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Bridge
public import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Statement
import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Encoding
import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Uniqueness
import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Entries
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauder
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ParabolicDomainBridge

/-!
# The base Neumann problem in dimension `n ≥ 2`, from the domain bridge and the normal lift

Let `Ω ⊆ ℝⁿ`, `n ≥ 2`, be a `C^{2,α}` domain and `μ > 0`. Given `f` bounded and `α`-Hölder in
`Ω` and `φ ∈ C^{1,α}(Ω̄)`, take the normal lift `w` of `φ` (`NormalLiftStatement`: `Dw · ν = φ` on
`∂Ω`) and the extension `F` of `f` to `Ω̄`, and solve with PaperLib's screened Neumann theorem
(`TauCeti.PDE.screenedElliptic_neumann_existsUnique`, on the Gauss–Green bundle of `Ω`, available
by `DomainBridgeStatement`)
`-ΔV + μV = g := Δw - μw - F` in `Ω`, `DV · ν = 0` on `∂Ω`.
Then `u = w + V` solves `Δu - μu = f` in `Ω`, `Du · ν = φ` on `∂Ω`, and the Schauder estimate
for `V` with the bounds of the lift give `|u|_{2,α} ≤ C (M_f + M_φ)`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.BaseProblem.exists_neumann_solution_of_bridge_of_lift`.
* `ReactionDiffusionLib.ObliqueProblem.BaseProblem.baseProblemOn_of_bridge_of_lift`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.BaseProblem

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace Laplacian Gradient

variable {n : ℕ}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

/-- A Lipschitz bound `d ≤ B t` and a sup bound `d ≤ 2B` give `d ≤ 2B tᶿ` for `0 ≤ θ ≤ 1`. -/
theorem le_two_mul_rpow_of_le {d B t θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (h1 : d ≤ B * t) (h2 : d ≤ 2 * B) : d ≤ 2 * B * t ^ θ := by
  rcases le_total t 1 with h | h
  · rcases ht.eq_or_lt with h0 | h0
    · subst h0
      rw [mul_zero] at h1
      exact h1.trans (by positivity)
    · have h3 : t ≤ t ^ θ := by
        simpa using Real.rpow_le_rpow_of_exponent_ge h0 h hθ1
      nlinarith [Real.rpow_nonneg ht θ]
  · have h3 : 1 ≤ t ^ θ := Real.one_le_rpow h hθ0
    nlinarith

/-- The Laplacian as the sum of the diagonal entries of `iteratedFDeriv ℝ 2`. -/
theorem laplacian_eq_sum (v : Eₙ → ℝ) (x : Eₙ) :
    Δ v x = ∑ i, iteratedFDeriv ℝ 2 v x
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp

/-- `|Δv| ≤ n ‖D²v‖` and `|Δv(x) - Δv(y)| ≤ n ‖D²v(x) - D²v(y)‖`. -/
theorem abs_laplacian_le (v : Eₙ → ℝ) (x : Eₙ) :
    |Δ v x| ≤ n * ‖iteratedFDeriv ℝ 2 v x‖ := by
  rw [laplacian_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i : Fin n, ‖iteratedFDeriv ℝ 2 v x‖ :=
        Finset.sum_le_sum fun i _ ↦ Thm630.abs_apply_vec_le_norm _ i i
    _ = _ := by simp

theorem abs_laplacian_sub_le (v : Eₙ → ℝ) (x y : Eₙ) :
    |Δ v x - Δ v y| ≤ n * ‖iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 v y‖ := by
  rw [laplacian_eq_sum, laplacian_eq_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i : Fin n, ‖iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 v y‖ :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [← sub_apply]
          exact Thm630.abs_apply_vec_le_norm _ i i
    _ = _ := by simp

/-- **Existence for the base Neumann problem, `n ≥ 2`**, given the domain bridge and the normal
lift: for every `μ > 0` there is `C > 0` such that `Δu - μu = f` in `Ω`, `Du · ν = φ` on `∂Ω` has
a solution `u ∈ C²(ℝⁿ)` with `|u|, ‖Du‖, ‖D²u‖, [D²u]_α ≤ C (M_f + M_φ)` in `Ω`. -/
theorem exists_neumann_solution_of_bridge_of_lift (hB : DomainBridgeStatement)
    (hL : NormalLiftStatement) (hn : 0 < n) (h2 : 2 ≤ n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set Eₙ} (hΩ : IsC2AlphaDomain hn Ω α) {μ : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f φ : Eₙ → ℝ} {Mf Mφ : ℝ}, 0 ≤ Mf → 0 ≤ Mφ →
        (∀ x ∈ Ω, |f x| ≤ Mf) → HolderOnWith Mf.toNNReal α f Ω →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 1 φ Ω →
        (∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ) →
        HolderOnWith Mφ.toNNReal α (fderiv ℝ φ) Ω →
        ∃ u : Eₙ → ℝ, ContDiff ℝ 2 u ∧
          (∀ x ∈ Ω, |u x| ≤ C * (Mf + Mφ) ∧ ‖fderiv ℝ u x‖ ≤ C * (Mf + Mφ) ∧
            ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (Mf + Mφ)) ∧
          HolderOnWith (C * (Mf + Mφ)).toNNReal α (iteratedFDeriv ℝ 2 u) Ω ∧
          (∀ x ∈ Ω, nonDivergenceOp (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -μ) u x = f x) ∧
          (∀ z ∈ frontier Ω, fderiv ℝ u z (-inwardUnitNormal Ω z) = φ z) := by
  obtain ⟨hCk, hnorm⟩ := hB hn h2 hα hα1 hΩ
  have hα0' : (0 : ℝ) < α := hα
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hD :=
    PaperLib.Analysis.PDE.SchauderLayerFoundation.isSmoothNeumannDomain_ckHolderGaussGreenBundle
      hα0' hα1' hCk
  obtain ⟨Ce, hCe0, hsol⟩ := screenedElliptic_neumann_existsUnique hD hμ
  obtain ⟨Cw, hCw0, hlift⟩ := hL hn h2 hα hα1 hΩ
  set P : ℝ := 2 * n * Cw + 3 * μ * Cw with hP
  set Q : ℝ := Ce * (P + 2) with hQ
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  set C : ℝ := Cw + (n ^ 2 + n + 1) * Q + 1 with hC
  refine ⟨C, by positivity, ?_⟩
  intro f φ Mf Mφ hMf hMφ hfb hfH hφc hφ1 hφb hφH
  obtain ⟨w, hw2, hwb, hwH, hwbd⟩ := hlift hMφ hφc hφ1 hφb hφH
  obtain ⟨F, hFf, -, hFb, hFH⟩ := exists_holder_extension_closure hα (K := Mf.toNNReal)
    (fun x hx ↦ by rw [Real.coe_toNNReal _ hMf]; exact hfb x hx) hfH
  rw [Real.coe_toNNReal _ hMf] at hFb
  set B : ℝ := Cw * Mφ with hBdef
  have hB0 : 0 ≤ B := by positivity
  -- bounds for the lift
  have hwL : ∀ x y, |w x - w y| ≤ B * ‖x - y‖ := fun x y ↦ by
    rw [← Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hw2.differentiable (by norm_num)) z) (fun z _ ↦ (hwb z).2.1) (mem_univ y)
      (mem_univ x)
  have hwH' : ∀ x y, |w x - w y| ≤ 2 * B * ‖x - y‖ ^ (α : ℝ) := fun x y ↦
    le_two_mul_rpow_of_le α.coe_nonneg hα1'.le hB0 (norm_nonneg _) (hwL x y)
      ((abs_sub _ _).trans (by linarith [(hwb x).1, (hwb y).1]))
  have hD2 : ∀ x y, ‖iteratedFDeriv ℝ 2 w x - iteratedFDeriv ℝ 2 w y‖ ≤
      B * ‖x - y‖ ^ (α : ℝ) := fun x y ↦ by
    have h := hwH.dist_le x y
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hB0] at h
  -- the source `g = Δw - μw - F`
  set g : Eₙ → ℝ := fun x ↦ Δ w x - μ * w x - F x with hg
  set Mg : ℝ := n * B + μ * B + Mf with hMg
  set Kg : ℝ := n * B + μ * (2 * B) + Mf with hKg
  have hgb : ∀ x ∈ closure Ω, |g x| ≤ Mg := fun x hx ↦ by
    have h1 := (abs_laplacian_le w x).trans
      (mul_le_mul_of_nonneg_left (hwb x).2.2 (Nat.cast_nonneg n))
    have h2 : |μ * w x| ≤ μ * B := by
      rw [abs_mul, abs_of_pos hμ]
      exact mul_le_mul_of_nonneg_left (hwb x).1 hμ.le
    have h3 := hFb x hx
    calc |g x| ≤ |Δ w x - μ * w x| + |F x| := abs_sub _ _
      _ ≤ |Δ w x| + |μ * w x| + |F x| := by gcongr; exact abs_sub _ _
      _ ≤ Mg := by rw [hMg]; linarith
  have hgH : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |g x - g y| ≤ Kg * ‖x - y‖ ^ (α : ℝ) := fun x hx y hy ↦ by
    have hr : 0 ≤ ‖x - y‖ ^ (α : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have h1 := (abs_laplacian_sub_le w x y).trans
      (mul_le_mul_of_nonneg_left (hD2 x y) (Nat.cast_nonneg n))
    have h2 : |μ * w x - μ * w y| ≤ μ * (2 * B * ‖x - y‖ ^ (α : ℝ)) := by
      rw [← mul_sub, abs_mul, abs_of_pos hμ]
      exact mul_le_mul_of_nonneg_left (hwH' x y) hμ.le
    have h3 : |F x - F y| ≤ Mf * ‖x - y‖ ^ (α : ℝ) := by
      have h := hFH.dist_le hx hy
      rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hMf] at h
    have heq : g x - g y = (Δ w x - Δ w y) - (μ * w x - μ * w y) - (F x - F y) := by
      simp only [hg]
      ring
    rw [heq]
    calc _ ≤ |Δ w x - Δ w y| + |μ * w x - μ * w y| + |F x - F y| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ n * (B * ‖x - y‖ ^ (α : ℝ)) + μ * (2 * B * ‖x - y‖ ^ (α : ℝ)) +
          Mf * ‖x - y‖ ^ (α : ℝ) := by linarith
      _ = Kg * ‖x - y‖ ^ (α : ℝ) := by rw [hKg]; ring
  have hMg0 : 0 ≤ Mg := by positivity
  have hKg0 : 0 ≤ Kg := by positivity
  obtain ⟨hgm, hgn⟩ := memSpatialHolder_of_bounds (Ω := Ω) hα0' hα1' hMg0 hKg0 hgb hgH
  -- the screened Neumann solution
  simp only [PaperLib.Analysis.PDE.SchauderLayerFoundation.ckHolderGaussGreenBundle_interiorSet,
    isClassicalScreenedNeumannSolution_iff,
    PaperLib.Analysis.PDE.SchauderLayerFoundation.ckHolderGaussGreenBundle_boundarySet,
    PaperLib.Analysis.PDE.SchauderLayerFoundation.ckHolderGaussGreenBundle_outwardNormal] at hsol
  obtain ⟨V, hVm, hVsol, hVest, -⟩ := hsol g hgm
  set N : ℝ := Ce * (Mg + Kg) with hN
  have hVN : spatialC2HolderNorm α Ω V ≤ N :=
    hVest.trans (mul_le_mul_of_nonneg_left hgn hCe0)
  obtain ⟨hVb, hVH⟩ := bounds_of_memSpatialC2Holder (Ω := Ω) hVm hVN
  have hV2 : ContDiff ℝ 2 V := hVsol.1
  have hN0 : 0 ≤ N := by positivity
  -- constants
  set S : ℝ := Mf + Mφ with hS
  have hNQ : N ≤ Q * S := by
    have h1 : P * Mφ ≤ P * S := mul_le_mul_of_nonneg_left (by linarith) hP0
    have h2 : Mg + Kg = P * Mφ + 2 * Mf := by rw [hMg, hKg, hBdef, hP]; ring
    rw [hN, hQ, h2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hCe0
  have key : ∀ X : ℝ, 0 ≤ X → X ≤ n ^ 2 + n + 1 → B + X * N ≤ C * S := fun X hX hXle ↦ by
    have h1 : B ≤ Cw * S := mul_le_mul_of_nonneg_left (by linarith) hCw0.le
    have h2 : X * N ≤ X * (Q * S) := mul_le_mul_of_nonneg_left hNQ hX
    have h3 : X * (Q * S) ≤ (n ^ 2 + n + 1) * (Q * S) :=
      mul_le_mul_of_nonneg_right hXle (by positivity)
    have h4 : C * S = Cw * S + (n ^ 2 + n + 1) * (Q * S) + S := by rw [hC]; ring
    have h5 : 0 ≤ S := by positivity
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the solution `u = w + V`
  refine ⟨w + V, hw2.add hV2, fun x hx ↦ ⟨?_, ?_, ?_⟩, ?_, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · have h := (hVb x (subset_closure hx)).1
    calc |(w + V) x| ≤ |w x| + |V x| := abs_add_le _ _
      _ ≤ B + 1 * N := by linarith [(hwb x).1]
      _ ≤ C * S := key 1 zero_le_one (by nlinarith)
  · have h := (hVb x (subset_closure hx)).2.1
    rw [fderiv_add ((hw2.differentiable (by norm_num)) x) ((hV2.differentiable (by norm_num)) x)]
    calc _ ≤ ‖fderiv ℝ w x‖ + ‖fderiv ℝ V x‖ := norm_add_le _ _
      _ ≤ B + n * N := by linarith [(hwb x).2.1]
      _ ≤ C * S := key n hn0 (by nlinarith)
  · have h := (hVb x (subset_closure hx)).2.2
    rw [iteratedFDeriv_add_apply (hw2.contDiffAt) (hV2.contDiffAt)]
    calc _ ≤ ‖iteratedFDeriv ℝ 2 w x‖ + ‖iteratedFDeriv ℝ 2 V x‖ := norm_add_le _ _
      _ ≤ B + n ^ 2 * N := by linarith [(hwb x).2.2]
      _ ≤ C * S := key (n ^ 2) (by positivity) (by linarith)
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [iteratedFDeriv_add_apply (hw2.contDiffAt) (hV2.contDiffAt),
      iteratedFDeriv_add_apply (hw2.contDiffAt) (hV2.contDiffAt)]
    have hCS : 0 ≤ C * S := by positivity
    have h1 : dist (iteratedFDeriv ℝ 2 w x) (iteratedFDeriv ℝ 2 w y) ≤
        B * dist x y ^ (α : ℝ) := by
      rw [dist_eq_norm, dist_eq_norm]
      exact hD2 x y
    have h2 := (hVH.mono subset_closure).dist_le hx hy
    rw [Real.coe_toNNReal _ (by positivity)] at h2
    rw [Real.coe_toNNReal _ hCS]
    have hr : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    calc _ ≤ dist (iteratedFDeriv ℝ 2 w x) (iteratedFDeriv ℝ 2 w y) +
          dist (iteratedFDeriv ℝ 2 V x) (iteratedFDeriv ℝ 2 V y) := dist_add_add_le _ _ _ _
      _ ≤ B * dist x y ^ (α : ℝ) + n ^ 2 * N * dist x y ^ (α : ℝ) := add_le_add h1 h2
      _ = (B + n ^ 2 * N) * dist x y ^ (α : ℝ) := by ring
      _ ≤ C * S * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (key (n ^ 2) (by positivity) (by linarith)) hr
  · have hV := hVsol.2.1 x hx
    rw [nonDivergenceOp_add _ _ _ hw2.contDiffAt hV2.contDiffAt, nonDivergenceOp_laplace,
      nonDivergenceOp_laplace, ← hFf hx]
    simp only [hg] at hV
    linarith
  · have h0 := hVsol.2.2 z hz
    rw [hnorm z hz, inner_gradient_left] at h0
    rw [fderiv_add ((hw2.differentiable (by norm_num)) z) ((hV2.differentiable (by norm_num)) z),
      add_apply, hwbd z hz, h0, add_zero]

/-- **The base Neumann problem, `n ≥ 2`**, given the domain bridge and the normal lift. -/
theorem baseProblemOn_of_bridge_of_lift (hB : DomainBridgeStatement) (hL : NormalLiftStatement)
    (hn : 0 < n) (h2 : 2 ≤ n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω : Set Eₙ}
    (hΩ : IsC2AlphaDomain hn Ω α) : BaseProblemOn Ω α := by
  refine baseProblemOn_of_exists hΩ fun μ hμ ↦ ?_
  obtain ⟨C, hC, hsol⟩ := exists_neumann_solution_of_bridge_of_lift hB hL hn h2 hα hα1 hΩ hμ
  refine ⟨C, hC, fun hMf hMφ hfb hfH hφc hφ1 hφb hφH ↦ ?_⟩
  obtain ⟨u, hu2, hb, hH, hLu, hNu⟩ := hsol hMf hMφ hfb hfH hφc hφ1 hφb hφH
  exact ⟨u, fderiv ℝ u, hu2.continuous.continuousOn, hu2.contDiffOn,
    (hu2.continuous_fderiv (by norm_num)).continuousOn, fun _ _ ↦ rfl, hb, hH, hLu, hNu⟩

end ReactionDiffusionLib.ObliqueProblem.BaseProblem

end
