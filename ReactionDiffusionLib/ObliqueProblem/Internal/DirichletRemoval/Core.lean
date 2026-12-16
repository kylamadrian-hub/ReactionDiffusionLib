/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.DirichletRemoval.Extension
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import PaperLib.Analysis.EllipticPDE.DirichletHolderSpace
import PaperLib.Analysis.EllipticPDE.HalfSpaceResolvent
import PaperLib.Analysis.EllipticPDE.BoundarySchauder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Solving `Δ w = f` on a half-ball with `w = 0` on the flat part (normal coordinate `x 0`)

Let `0 < α < 1` and let `f` be bounded and `α`-Hölder on the unit half-ball
`B₁⁺ = B₁(0) ∩ {x 0 > 0}` of `ℝ^{m+1}`. We construct `w` with `Δ w = f` in `B₁⁺`, `w = 0` on the
flat part `{x 0 = 0}` of the closed unit ball, and `C^{2,α}` bounds on `B₁⁺` by `C(m, α)` times
the `C^α` bound of `f`.

Construction:
1. extend `f` to a bounded `α`-Hölder function `F` on the half-space `H = {x 0 > 0}`;
2. `w_H := (Δ - 1)⁻¹ F` on `H` with `w_H = 0` on `∂H` (`TauCeti.PDE.halfSpaceResolventL`), so
   `Δ w_H = F + w_H` in `H`;
3. `g := -(odd extension of w_H)`, which is Lipschitz, hence `α`-Hölder on `B₁(0)`;
4. `w_B` solves `Δ w_B = g` in `B₁(0)`, `w_B = 0` on the unit sphere
   (`TauCeti.PDE.schauder_boundary_dirichlet_ball`); since `g` is odd, uniqueness shows that
   `w_B` is odd, so `w_B = 0` on `{x 0 = 0}`;
5. `w := w_H + w_B`, so `Δ w = F + w_H - w_H = f` in `B₁⁺`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.DirichletRemoval.exists_dirichletRemoval_zero`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.DirichletRemoval

open Set Metric Filter Topology TauCeti.PDE InnerProductSpace
open scoped NNReal Laplacian

variable {m : ℕ}

/-- The ball problem `Δ w_B = g`, `w_B = 0` on the unit sphere, for an odd right-hand side `g`
bounded by `M` and `α`-Hölder with constant `M` on `B₁(0)`: the solution vanishes on
`{x 0 = 0}`, and its `C^{2,α}` norm on `B₁(0)` is at most `C M`. -/
theorem exists_ball_solution_of_odd {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M : ℝ}, 0 ≤ M →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, |g x| ≤ M) →
      HolderOnWith M.toNNReal α g (ball 0 1) →
      (∀ x, g (reflectZero m x) = -g x) →
      ∃ w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
        ContinuousOn w (closedBall 0 1) ∧ ContDiffOn ℝ 2 w (ball 0 1) ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, Δ w x = g x) ∧
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, x 0 = 0 → w x = 0) ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, |w x| ≤ C * M ∧
          ‖fderiv ℝ w x‖ ≤ C * M ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ C * M) ∧
        HolderOnWith (C * M).toNNReal α (iteratedFDeriv ℝ 2 w) (ball 0 1) := by
  have hn : 0 < m + 1 := m.succ_pos
  have hΩ := isC2AlphaDomain_ball hn (0 : EuclideanSpace ℝ (Fin (m + 1))) one_pos hα1.le
  obtain ⟨C, hC_pos, hC⟩ :=
    schauder_boundary_c2alpha_zero_boundary_estimate hn hα hα1 hΩ zero_lt_one le_rfl
      zero_le_one
  refine ⟨C, hC_pos, fun {g M} hM hg_bdd hg_hol hg_odd ↦ ?_⟩
  have hEll := uniformlyEllipticOn_const_one_one (n := Fin (m + 1))
    (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  have ha : ∀ i j : Fin (m + 1),
      (∀ _ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        |(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j| ≤ (1 : ℝ)) ∧
      HolderOnWith (1 : ℝ).toNNReal α
        (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j)
        (ball 0 1) := fun i j ↦
    ⟨fun _ _ ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij],
      HolderWith.const.holderOnWith _⟩
  have hb : (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ‖(0 : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) x‖ ≤ 1) ∧
      HolderOnWith (1 : ℝ).toNNReal α
        (0 : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) (ball 0 1) :=
    ⟨fun _ _ ↦ by simp, HolderWith.const.holderOnWith _⟩
  have hc : (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      |(0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x| ≤ 1) ∧
      HolderOnWith (1 : ℝ).toNNReal α (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (ball 0 1) :=
    ⟨fun _ _ ↦ by simp, HolderWith.const.holderOnWith _⟩
  have hφ0_iter : iteratedFDeriv ℝ 2 (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) = 0 := by
    ext x v; rw [iteratedFDeriv_two_apply, fderiv_zero, fderiv_zero]; simp
  obtain ⟨w, ⟨hw_cont, hw_cd, _, hw_hol, hw_pde, hw_bdry⟩, hw_uniq⟩ :=
    schauder_boundary_dirichlet_ball (φ := 0) hn hα hα1 (0 : EuclideanSpace ℝ (Fin (m + 1)))
      one_pos hEll zero_le_one hM le_rfl ha hb hc (fun _ _ ↦ le_rfl) ⟨hg_bdd, hg_hol⟩
      continuousOn_const contDiffOn_const (fun _ _ ↦ by simp [fderiv_zero, hφ0_iter])
      (by rw [hφ0_iter]; exact HolderWith.const.holderOnWith _)
  have hlap : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, Δ w x = g x := fun x hx ↦ by
    rw [← nonDivergenceOp_one_zero_zero_eq_laplacian]; exact hw_pde x hx
  have hcl : closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) = closedBall 0 1 :=
    closure_ball 0 one_ne_zero
  have hfr : frontier (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) = sphere 0 1 := by
    rw [frontier, hcl, isOpen_ball.interior_eq, closedBall_sdiff_ball]
  -- Oddness of `w` by uniqueness.
  let v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ -w (reflectZero m x)
  have hball_maps : MapsTo (reflectZero m) (ball 0 1) (ball 0 1) := fun x hx ↦ by
    simpa [mem_ball_zero_iff] using hx
  have hcball_maps : MapsTo (reflectZero m) (closedBall 0 1) (closedBall 0 1) := fun x hx ↦ by
    simpa [mem_closedBall_zero_iff] using hx
  have hv_eq : EqOn v w (closedBall 0 1) := by
    refine hw_uniq v ?_ ?_ ?_ ?_
    · exact (hw_cont.comp (reflectZero m).continuous.continuousOn hcball_maps).neg
    · exact (hw_cd.comp (reflectZero m).contDiff.contDiffOn hball_maps).neg
    · intro x hx
      rw [nonDivergenceOp_one_zero_zero_eq_laplacian]
      have h1 : v = -(w ∘ reflectZero m) := rfl
      rw [h1, InnerProductSpace.laplacian_neg, Pi.neg_apply,
        TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply,
        hlap _ (hball_maps hx), hg_odd, neg_neg]
    · intro z hz
      have hz' : reflectZero m z ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
        simpa [mem_sphere_zero_iff_norm] using hz
      simp only [v, hw_bdry _ hz', Pi.zero_apply, neg_zero]
  have hw_zero : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, x 0 = 0 → w x = 0 := by
    intro x hx hx0
    have h := hv_eq hx
    simp only [v, reflectZero_eq_self_of_zero hx0] at h
    linarith
  -- The estimate.
  obtain ⟨hest, hest_hol⟩ := hC (a := fun _ ↦ 1) (b := 0) (c := 0) (u := w) (Mf := M) hEll ha hb
    hc (fun _ _ ↦ le_rfl) hM (by rwa [hcl]) hw_cd hw_hol (by rwa [hfr])
    (fun x hx ↦ by rw [hw_pde x hx]; exact hg_bdd x hx)
    (hg_hol.congr fun x hx ↦ (hw_pde x hx).symm)
  exact ⟨w, hw_cont, hw_cd, hlap, hw_zero, hest, hest_hol⟩

/-- An element `u` of the half-space Dirichlet space `C₀^{2,α}` is Lipschitz on `{x 0 ≥ 0}` with
constant `‖u‖`. -/
theorem lipschitzOnWith_halfSpaceResolvent {α : ℝ≥0}
    (u : DirichletC2AlphaSpace α (isOpen_sdHalf m)) :
    LipschitzOnWith ‖u‖₊ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) {x | 0 ≤ x 0} := by
  have hH : LipschitzOnWith ‖u‖₊ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (HalfSpace m) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (u.hasFDerivAt_of_mem hx).differentiableAt)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
        exact u.norm_fderiv_le_norm hx)
      (convex_sdHalf m)
  rw [← closure_sdHalf]
  exact (lipschitzOnWith_closure_iff u.continuousOn_closure).mpr hH

/-- **Removing the right-hand side near the flat boundary (normal coordinate `x 0`).** For
`0 < α < 1` there is `C` such that every `f` bounded by `M` and `α`-Hölder with constant `M` on
`B₁⁺ = B₁(0) ∩ {x 0 > 0}` admits `w` with `Δ w = f` in `B₁⁺`, `w` continuous on
`B̄₁ ∩ {x 0 ≥ 0}`, `w = 0` on `B̄₁ ∩ {x 0 = 0}`, and `|w|, ‖Dw‖, ‖D²w‖ ≤ C M` on `B₁⁺` with
`D²w` `α`-Hölder with constant `C M` on `B₁⁺`. -/
theorem exists_dirichletRemoval_zero {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M : ℝ}, 0 ≤ M →
      (∀ x ∈ halfBallZero m, |f x| ≤ M) → HolderOnWith M.toNNReal α f (halfBallZero m) →
      ∃ w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
        ContinuousOn w (closedBall 0 1 ∩ {x | 0 ≤ x 0}) ∧ ContDiffOn ℝ 2 w (halfBallZero m) ∧
        (∀ x ∈ halfBallZero m, Δ w x = f x) ∧
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, x 0 = 0 → w x = 0) ∧
        (∀ x ∈ halfBallZero m, |w x| ≤ C * M ∧
          ‖fderiv ℝ w x‖ ≤ C * M ∧ ‖iteratedFDeriv ℝ 2 w x‖ ≤ C * M) ∧
        HolderOnWith (C * M).toNNReal α (iteratedFDeriv ℝ 2 w) (halfBallZero m) := by
  obtain ⟨C_B, hCB_pos, hCB⟩ := exists_ball_solution_of_odd hα hα1 m
  set R := halfSpaceResolventL (m := m) hα hα1
  set K := ‖R‖
  refine ⟨(1 + 3 * C_B) * (3 * K + 1), by positivity, fun {f M} hM hf_bdd hf_hol ↦ ?_⟩
  -- Step 1: extension to the half-space.
  obtain ⟨F, hF_eq, hF_bdd, hF_hol⟩ := exists_holder_extension_halfSpace hα hα1.le hf_bdd hf_hol
  let Fh : TauCeti.HolderSpace α (HalfSpace m) ℝ :=
    holderSpaceOfHolderOnWith hα F (M := M) (fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hF_bdd x hx) hF_hol
  have hFh_norm : ‖Fh‖ ≤ 3 * M := by
    have h := norm_holderSpaceOfHolderOnWith_le hα F hM (fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hF_bdd x hx) hF_hol
    rw [Real.coe_toNNReal _ (by positivity)] at h
    linarith
  -- Step 2: the half-space resolvent.
  set wH := R Fh
  set N := ‖wH‖
  have hN : N ≤ 3 * K * M := by
    calc N ≤ K * ‖Fh‖ := R.le_opNorm Fh
      _ ≤ K * (3 * M) := by gcongr
      _ = 3 * K * M := by ring
  have hN0 : 0 ≤ N := norm_nonneg _
  have hwH_front : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 = 0 → wH x = 0 := fun x hx ↦
    wH.eq_zero_of_mem_frontier (mem_frontier_halfSpace.mpr hx)
  -- Step 3: the odd extension.
  let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ -oddExt (wH : _ → ℝ) x
  have hg_lip : LipschitzWith ‖wH‖₊ g :=
    (lipschitzWith_oddExt (lipschitzOnWith_halfSpaceResolvent wH) hwH_front).neg
  have hg_bdd : ∀ x, |g x| ≤ N := fun x ↦ by
    simp only [g, abs_neg]
    exact abs_oddExt_le (fun y hy ↦ wH.abs_le_norm (mem_closure_halfSpace.mpr hy)) x
  have hg_hol : HolderOnWith (3 * N).toNNReal α g (ball 0 1) := by
    have h := (hg_lip.lipschitzOnWith (s := ball 0 1)).holderOnWith_of_norm_le
      (M := ‖wH‖₊) (fun x _ ↦ by
        rw [coe_nnNorm, Real.norm_eq_abs]; exact hg_bdd x)
      hα1.le
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    push_cast
    simp only [N]
    linarith
  have hg_odd : ∀ x, g (reflectZero m x) = -g x := fun x ↦ by
    simp only [g, oddExt_reflectZero hwH_front x]
  -- Step 4: the ball problem.
  obtain ⟨wB, hwB_cont, hwB_cd, hwB_lap, hwB_zero, hwB_est, hwB_hol⟩ :=
    hCB (by positivity) (fun x _ ↦ (hg_bdd x).trans (by linarith)) hg_hol hg_odd
  -- Step 5: the sum.
  have hU_H : halfBallZero m ⊆ HalfSpace m := halfBallZero_subset_halfSpace m
  have hU_B : halfBallZero m ⊆ ball 0 1 := halfBallZero_subset_ball m
  have hcdH : ∀ x ∈ halfBallZero m, ContDiffAt ℝ 2 (wH : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x :=
    fun x hx ↦ wH.contDiffOn_two.contDiffAt ((isOpen_sdHalf m).mem_nhds (hU_H hx))
  have hcdB : ∀ x ∈ halfBallZero m, ContDiffAt ℝ 2 wB x := fun x hx ↦
    hwB_cd.contDiffAt (isOpen_ball.mem_nhds (hU_B hx))
  have hkey : N + C_B * (3 * N) ≤ (1 + 3 * C_B) * (3 * K + 1) * M := by
    have h1 : 3 * K * M ≤ (3 * K + 1) * M := by nlinarith
    calc N + C_B * (3 * N) = (1 + 3 * C_B) * N := by ring
      _ ≤ (1 + 3 * C_B) * (3 * K * M) := by gcongr
      _ ≤ (1 + 3 * C_B) * ((3 * K + 1) * M) := by gcongr
      _ = (1 + 3 * C_B) * (3 * K + 1) * M := by ring
  refine ⟨(wH : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) + wB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsub : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ {x | 0 ≤ x 0} ⊆
        closure (HalfSpace m) := fun x hx ↦ mem_closure_halfSpace.mpr hx.2
    exact (wH.continuousOn_closure.mono hsub).add
      (hwB_cont.mono inter_subset_left)
  · exact (wH.contDiffOn_two.mono hU_H).add (hwB_cd.mono hU_B)
  · intro x hx
    rw [(hcdH x hx).laplacian_add (hcdB x hx), hwB_lap x (hU_B hx)]
    have hres := laplacian_sub_halfSpaceResolventL hα hα1 Fh (hU_H hx)
    have hFx : Fh ⟨x, hU_H hx⟩ = F x := holderSpaceOfHolderOnWith_apply _ _ _ _ _
    have hx0 : 0 ≤ x 0 := (mem_sdHalf.mp (hU_H hx)).le
    simp only [g, oddExt_of_nonneg _ hx0]
    rw [← hF_eq hx, ← hFx]
    linarith
  · intro x hx hx0
    simp [hwH_front x hx0, hwB_zero x hx hx0]
  · intro x hx
    obtain ⟨hB0, hB1, hB2⟩ := hwB_est x (hU_B hx)
    have hdH := (hcdH x hx).differentiableAt (by norm_num)
    have hdB := (hcdB x hx).differentiableAt (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · calc |((wH : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) + wB) x| ≤ |wH x| + |wB x| :=
            abs_add_le _ _
        _ ≤ N + C_B * (3 * N) := add_le_add (wH.abs_le_norm (subset_closure (hU_H hx))) hB0
        _ ≤ _ := hkey
    · rw [fderiv_add hdH hdB]
      calc _ ≤ ‖fderiv ℝ (wH : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ + ‖fderiv ℝ wB x‖ :=
            norm_add_le _ _
        _ ≤ N + C_B * (3 * N) := add_le_add (wH.norm_fderiv_le_norm (hU_H hx)) hB1
        _ ≤ _ := hkey
    · rw [iteratedFDeriv_add_apply (hcdH x hx) (hcdB x hx)]
      calc _ ≤ ‖iteratedFDeriv ℝ 2 (wH : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ +
            ‖iteratedFDeriv ℝ 2 wB x‖ := norm_add_le _ _
        _ ≤ N + C_B * (3 * N) :=
            add_le_add (wH.norm_iteratedFDeriv_two_le_norm (hU_H hx)) hB2
        _ ≤ _ := hkey
  · have h := ((wH.holderOnWith_iteratedFDeriv_two.mono hU_H).add (hwB_hol.mono hU_B)).congr
      (fun x hx ↦ (iteratedFDeriv_add_apply (hcdH x hx) (hcdB x hx)).symm)
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_add,
      Real.coe_toNNReal _ (by positivity), coe_nnNorm]
    have := wH.norm_hess_le
    calc ‖wH.hess‖ + C_B * (3 * N) ≤ N + C_B * (3 * N) := by gcongr
      _ ≤ _ := hkey

end ReactionDiffusionLib.ObliqueProblem.DirichletRemoval
