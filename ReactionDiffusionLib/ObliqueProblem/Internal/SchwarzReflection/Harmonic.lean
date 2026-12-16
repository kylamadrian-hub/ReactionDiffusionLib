/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.SchwarzReflection.OddExtension
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison

/-!
# The Schwarz reflection principle for harmonic functions

Let `B` be an open ball in `ℝ^{m+1}` centred on the hyperplane `{xₙ = 0}`, where
`xₙ = x (Fin.last m)`, and put `B⁺ = B ∩ {xₙ > 0}`, `T = B ∩ {xₙ = 0}`. If `V` is continuous
on `B⁺ ∪ T`, harmonic in `B⁺` and zero on `T`, then its odd extension
`Ṽ x = -V x*` (`xₙ < 0`), `Ṽ = V` (`xₙ ≥ 0`) is harmonic in `B`
(`harmonicOnNhd_oddExtension`). This holds in every dimension `n = m + 1 ≥ 1`.

## The argument

Off the hyperplane, `Ṽ` is locally `V` or `-V ∘ *`, and harmonicity is invariant under the
isometry `*`. Let `p ∈ T` and `0 < ρ` with `closedBall p ρ ⊆ B`. Since `Ṽ` is continuous
on `B`, the Dirichlet problem on `ball p ρ` with boundary data `Ṽ` has a solution `w`,
harmonic in the ball and continuous on its closure (the Poisson integral). The function
`x ↦ -w x*` solves the same problem, because `Ṽ` is odd and the ball is invariant under `*`;
by the maximum principle `w` is odd, hence zero on the hyperplane. On the upper half-ball, `w`
and `V` are harmonic, continuous up to the boundary, and agree on its boundary (on the sphere
both equal `V`, on the flat part both vanish); by the maximum principle `w = V` there. By
oddness `w = Ṽ` on the whole ball, so `Ṽ` is harmonic near `p`.

## Main declarations

* `harmonicOnNhd_oddExtension`: the Schwarz reflection principle.
-/

public section

open Set Metric InnerProductSpace Filter Topology

namespace ReactionDiffusionLib.ObliqueProblem

variable {m : ℕ}

/-- Harmonicity is preserved by composition with the reflection `x ↦ x*`. -/
theorem HarmonicOnNhd.comp_lastReflection {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hf : HarmonicOnNhd f s) :
    HarmonicOnNhd (fun x ↦ f (lastReflection m x)) (lastReflection m ⁻¹' s) :=
  (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff (lastReflection m)).2 hf

/-- The local step at a point of the hyperplane: on a ball `ball p ρ` centred on the
hyperplane, with `Ṽ` continuous on the closed ball, `V` harmonic in the upper half-ball and zero
on the flat part, `Ṽ` agrees on the ball with a function harmonic there. -/
private theorem exists_harmonicOnNhd_eqOn_oddExtension {V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {p : EuclideanSpace ℝ (Fin (m + 1))} {ρ : ℝ} (hρ : 0 < ρ) (hp : p (Fin.last m) = 0)
    (hc : ContinuousOn (oddExtension m V) (closedBall p ρ))
    (hh : HarmonicOnNhd V (ball p ρ ∩ {x | 0 < x (Fin.last m)}))
    (h0 : ∀ x ∈ closedBall p ρ, x (Fin.last m) = 0 → V x = 0) :
    ∃ w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, HarmonicOnNhd w (ball p ρ) ∧
      EqOn w (oddExtension m V) (ball p ρ) := by
  set σ := lastReflection m
  obtain ⟨w, hw, hwc, hwb⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (hc.mono sphere_subset_closedBall)
  have hint : interior (closedBall p ρ) = ball p ρ := interior_closedBall p hρ.ne'
  have hfr : frontier (closedBall p ρ) = sphere p ρ := frontier_closedBall p hρ.ne'
  -- Step 1: `w` is odd, by uniqueness for the Dirichlet problem.
  have hw' : HarmonicOnNhd (fun x ↦ -w (σ x)) (ball p ρ) := fun x hx ↦
    (HarmonicOnNhd.comp_lastReflection hw x ((lastReflection_mem_ball_iff hp).2 hx)).neg
  have hw'c : ContinuousOn (fun x ↦ -w (σ x)) (closedBall p ρ) :=
    (hwc.comp σ.continuous.continuousOn fun x hx ↦ (lastReflection_mem_closedBall_iff hp).2 hx).neg
  have hodd : EqOn (fun x ↦ -w (σ x)) w (closedBall p ρ) := by
    refine TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier (isCompact_closedBall p ρ) hw'c hwc
      (by rwa [hint]) (by rwa [hint]) fun x hx ↦ ?_
    rw [hfr] at hx
    have hσx : σ x ∈ sphere p ρ := (lastReflection_mem_sphere_iff hp).2 hx
    rw [hwb hσx, hwb hx, oddExtension_lastReflection (h0 x (sphere_subset_closedBall hx)),
      neg_neg]
  have hw0 : ∀ x ∈ closedBall p ρ, x (Fin.last m) = 0 → w x = 0 := fun x hx hx0 ↦ by
    have h := hodd hx
    simp only [σ, lastReflection_eq_self hx0] at h
    linarith
  -- Step 2: `w = V` on the upper half-ball, by the maximum principle.
  set U : Set (EuclideanSpace ℝ (Fin (m + 1))) := ball p ρ ∩ {x | 0 < x (Fin.last m)}
  set K : Set (EuclideanSpace ℝ (Fin (m + 1))) := closedBall p ρ ∩ {x | 0 ≤ x (Fin.last m)}
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_apply_last)
  have hUK : closure U ⊆ K :=
    closure_minimal (fun x hx ↦ ⟨ball_subset_closedBall hx.1,
      show 0 ≤ x (Fin.last m) from le_of_lt hx.2⟩)
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_apply_last))
  have hVK : ContinuousOn V K :=
    (hc.mono inter_subset_left).congr fun x hx ↦ (oddExtension_of_nonneg hx.2).symm
  have hwV : EqOn w V (closure U) := by
    refine TauCeti.eqOn_closure_of_laplacian_eq_of_eqOn_frontier hUo
      (isBounded_ball.subset inter_subset_left)
      (fun x hx ↦ (hw x hx.1).1.contDiffWithinAt) (fun x hx ↦ (hh x hx).1.contDiffWithinAt)
      (hwc.mono (hUK.trans inter_subset_left)) (hVK.mono hUK)
      (fun x hx ↦ by rw [(hw x hx.1).2.self_of_nhds, (hh x hx).2.self_of_nhds]) fun x hx ↦ ?_
    rw [hUo.frontier_eq] at hx
    obtain ⟨hxK, hxU⟩ := hx
    have hxK' := hUK hxK
    have hxn : 0 ≤ x (Fin.last m) := hxK'.2
    rcases hxn.lt_or_eq with hpos | hzero
    · -- A boundary point with `xₙ > 0` lies on the sphere.
      have hxs : x ∈ sphere p ρ := by
        refine mem_sphere.2 (le_antisymm (mem_closedBall.1 hxK'.1) (not_lt.1 fun h ↦ ?_))
        exact hxU ⟨mem_ball.2 h, hpos⟩
      rw [hwb hxs, oddExtension_of_nonneg hxn]
    · rw [hw0 x hxK'.1 hzero.symm, h0 x hxK'.1 hzero.symm]
  -- Step 3: `w = Ṽ` on the ball.
  refine ⟨w, hw, fun x hx ↦ ?_⟩
  rcases lt_trichotomy (x (Fin.last m)) 0 with hneg | hzero | hpos
  · have hσU : σ x ∈ U := ⟨(lastReflection_mem_ball_iff hp).2 hx, by simp [σ, hneg]⟩
    have h := hodd ((lastReflection_mem_closedBall_iff hp).2 (ball_subset_closedBall hx))
    simp only [σ, lastReflection_lastReflection] at h
    rw [oddExtension_of_neg hneg, ← hwV (subset_closure hσU), ← h, neg_neg]
  · rw [hw0 x (ball_subset_closedBall hx) hzero, oddExtension_of_nonneg hzero.ge,
      h0 x (ball_subset_closedBall hx) hzero]
  · rw [oddExtension_of_nonneg hpos.le, hwV (subset_closure ⟨hx, hpos⟩)]

/-- **Schwarz reflection principle.** Let `B = ball c r` in `ℝ^{m+1}` with centre on the
hyperplane `{xₙ = 0}`. Let `V` be continuous on `B ∩ {xₙ ≥ 0}`, harmonic in
`B⁺ = B ∩ {xₙ > 0}`, and zero on `T = B ∩ {xₙ = 0}`. Then the odd extension `Ṽ` of `V`
(`Ṽ = V` on `{xₙ ≥ 0}`, `Ṽ x = -V x*` on `{xₙ < 0}`) is harmonic in `B`. -/
theorem harmonicOnNhd_oddExtension {V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {c : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} (hc : c (Fin.last m) = 0)
    (hVc : ContinuousOn V (ball c r ∩ {x | 0 ≤ x (Fin.last m)}))
    (hVh : HarmonicOnNhd V (ball c r ∩ {x | 0 < x (Fin.last m)}))
    (hV0 : ∀ x ∈ ball c r, x (Fin.last m) = 0 → V x = 0) :
    HarmonicOnNhd (oddExtension m V) (ball c r) := by
  intro x hx
  rcases lt_trichotomy (x (Fin.last m)) 0 with hneg | hzero | hpos
  · -- Below the hyperplane, `Ṽ` is `-V ∘ *` near `x`.
    have hS : IsOpen (ball c r ∩ {y : EuclideanSpace ℝ (Fin (m + 1)) | y (Fin.last m) < 0}) :=
      isOpen_ball.inter (isOpen_lt continuous_apply_last continuous_const)
    have hev : oddExtension m V =ᶠ[𝓝 x] fun y ↦ -V (lastReflection m y) :=
      eventually_of_mem (hS.mem_nhds ⟨hx, hneg⟩) fun y hy ↦ oddExtension_of_neg hy.2
    refine (harmonicAt_congr_nhds hev).2 ?_
    refine (HarmonicOnNhd.comp_lastReflection hVh x ⟨(lastReflection_mem_ball_iff hc).2 hx, ?_⟩).neg
    simp [hneg]
  · -- On the hyperplane, use the local step on a small ball centred at `x`.
    obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
    have hsub : closedBall x (ε / 2) ⊆ ball c r :=
      (closedBall_subset_ball (half_lt_self hε)).trans hεB
    obtain ⟨w, hw, hwV⟩ := exists_harmonicOnNhd_eqOn_oddExtension (half_pos hε) hzero
      ((continuousOn_oddExtension hc hVc hV0).mono hsub)
      (hVh.mono (inter_subset_inter_left _ (ball_subset_closedBall.trans hsub)))
      fun y hy ↦ hV0 y (hsub hy)
    have hev : w =ᶠ[𝓝 x] oddExtension m V :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (half_pos hε))) hwV
    exact (harmonicAt_congr_nhds hev).1 (hw x (mem_ball_self (half_pos hε)))
  · -- Above the hyperplane, `Ṽ` is `V` near `x`.
    have hS : IsOpen (ball c r ∩ {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y (Fin.last m)}) :=
      isOpen_ball.inter (isOpen_lt continuous_const continuous_apply_last)
    have hev : oddExtension m V =ᶠ[𝓝 x] V :=
      eventually_of_mem (hS.mem_nhds ⟨hx, hpos⟩) fun y hy ↦ oddExtension_of_nonneg hy.2.le
    exact (harmonicAt_congr_nhds hev).2 (hVh x ⟨hx, hpos⟩)

end ReactionDiffusionLib.ObliqueProblem
