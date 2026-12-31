/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import Mathlib.Topology.UniformSpace.UniformConvergence
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.AverageCalc
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.AverageLimit
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.C21
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.DimZero
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Lam–Lou, Corollary 1.2.4 (second part) in dimension zero

For `N = 0` the space `EuclideanSpace ℝ (Fin 0)` is a point, the only domain is `Ω = {0}` and
`∂Ω = ∅`. The equation `u_t + L u = f(x, u, Du)` becomes the ODE `v' = c(0) v + f(0, v, 0)` for
`v(t) = u(0, t)`. By the first part of the corollary `v` is monotone, and it is bounded, so it
converges to some `u_∞(0)`; by the mean value theorem `c(0) u_∞(0) + f(0, u_∞(0), 0) = 0`, which
is the strong form of `L u_∞ = f(x, u_∞, Du_∞)` on the point.

## Main statements

* `lamlou_cor_1_2_4_ii_dim_zero`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open Filter Set Topology TauCeti.PDE

set_option hygiene false in
local notation "E0" => EuclideanSpace ℝ (Fin 0)

/-- **Lam–Lou, Corollary 1.2.4, second part, for `N = 0`** (conclusion as in
`lamlou_cor_1_2_4_ii`; the hypotheses used are a subset of the corollary's). -/
theorem lamlou_cor_1_2_4_ii_dim_zero {Ω : Set E0} {a : E0 → Matrix (Fin 0) (Fin 0) ℝ}
    {b p : E0 → E0} {c p0 : E0 → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {f : E0 → ℝ → E0 → ℝ}
    (hf_cont : ContinuousOn (fun z : E0 × ℝ × E0 => f z.1 z.2.1 z.2.2) (closure Ω ×ˢ univ))
    (hf_diff : ∀ x ∈ closure Ω, Differentiable ℝ (fun q : ℝ × E0 => f x q.1 q.2))
    (hf_s : ∀ M : ℝ, ∃ K : ℝ, ∀ x ∈ closure Ω, ∀ s ∈ Icc (-M) M,
      ∀ ξ : E0, deriv (fun σ => f x σ ξ) s ≤ K)
    {u : E0 × ℝ → ℝ} (hu_cont : ContinuousOn u (closure Ω ×ˢ Ici 0))
    (hu_sol : ∀ T : ℝ, 0 < T →
      IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T)
          (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
          (fun X s q => f X.1 s q) u ∧
        IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T)
          (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
          (fun X s q => f X.1 s q) u ∧
        IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T)
          (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) u ∧
        IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T)
          (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) u)
    (h0 : IsObliqueGenSubequilibrium Ω a b c p p0 f (fun x => u (x, 0)) ∨
      IsObliqueGenSuperequilibrium Ω a b c p p0 f (fun x => u (x, 0)))
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, |u (x, t)| ≤ M) :
    ∃ uinf : E0 → ℝ, ContinuousOn uinf (closure Ω) ∧
      TendstoUniformlyOn (fun t x => u (x, t)) uinf atTop (closure Ω) ∧
      (∀ x ∈ Ω, DifferentiableAt ℝ uinf x) ∧
      IsObliqueStrongSolution Ω a b c p p0 uinf
        (fun x => f x (uinf x) (gradient uinf x)) := by
  have hΩ : Ω = univ := PrincipalEigen.eq_univ_dim_zero
    (TauCeti.PDE.isSmoothConnectedDomain_iff.mp hset.1).2.nonempty
  have hΩo : IsOpen Ω := hΩ ▸ isOpen_univ
  obtain ⟨uinf, htend, -, -⟩ :=
    exists_limit_average hset hf_cont hf_diff hf_s hu_cont hu_sol h0 hbdd
  have h0mem : (0 : E0) ∈ closure Ω := by
    rw [hΩ, closure_univ]
    exact mem_univ _
  have hconst : ∀ v : E0 → ℝ, v = fun _ => v 0 := fun v =>
    funext fun x => by rw [PrincipalEigen.eq_zero_dim_zero x]
  refine ⟨uinf, ?_, ?_, fun x _ => ?_, ?_⟩
  · rw [hconst uinf]
    exact continuousOn_const
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (htend 0 h0mem) ε hε] with t ht x _
    rw [PrincipalEigen.eq_zero_dim_zero x, dist_comm]
    exact ht
  · rw [hconst uinf]
    exact differentiableAt_const _
  rw [PrincipalEigen.isObliqueStrongSolution_dim_zero_iff hΩ,
    show gradient uinf 0 = 0 from Subsingleton.elim _ _]
  -- the ODE `v' = φ(v)` for `v(t) = u(0, t)`
  set v : ℝ → ℝ := fun t => u (0, t) with hv
  set φ : ℝ → ℝ := fun s => c 0 * s + f 0 s 0 with hφ
  have hfc : Continuous fun s : ℝ => f 0 s 0 := by
    have h := hf_cont
    rw [hΩ, closure_univ, univ_prod_univ, continuousOn_univ] at h
    exact h.comp (by fun_prop : Continuous fun s : ℝ => ((0 : E0), s, (0 : E0)))
  have hφc : Continuous φ := (continuous_const.mul continuous_id).add hfc
  have hC21 : IsC21On (Ω ×ˢ Ioi 0) u := isC21On_of_classical hΩo fun T hT => (hu_sol T hT).1
  have hder : ∀ s : ℝ, 0 < s → HasDerivAt v (φ (v s)) s := by
    intro s hs
    have hX : ((0 : E0), s) ∈ Ω ×ˢ Ioi 0 := ⟨hΩ ▸ mem_univ _, hs⟩
    have hd := Ch01Gen.IsC21On.hasDerivAt_time hC21 hX
    have he := parabolicOp_eq_of_classical (a := fun X => a X.1) (b := fun X => b X.1)
      (c := fun X => c X.1) (f := fun X s q => f X.1 s q) hΩo (fun T hT => (hu_sol T hT).1)
      (fun T hT => (hu_sol T hT).2.1) hX
    rw [show gradient (fun y => u (y, ((0 : E0), s).2)) ((0 : E0), s).1 = 0 from
      Subsingleton.elim _ _] at he
    simp only [parabolicOp, nonDivergenceOp_apply, Finset.univ_eq_empty, Finset.sum_empty,
      show b 0 = 0 from Subsingleton.elim _ _, map_zero, zero_add] at he
    convert hd using 1
    simp only [hφ, hv]
    linarith
  -- the limit of `φ(v)` vanishes
  set L := uinf 0 with hL
  have hvL : Tendsto v atTop (𝓝 L) := htend 0 h0mem
  have hφL : Tendsto (fun s => φ (v s)) atTop (𝓝 (φ L)) := (hφc.tendsto L).comp hvL
  have hzero : φ L = 0 := by
    by_contra hne
    have hε : 0 < |φ L| / 3 := by positivity
    obtain ⟨S, hS⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hφL _ hε).and (Metric.tendsto_nhds.mp hvL _ hε))
    set s := max S 1 with hs
    have hs1 : 1 ≤ s := le_max_right _ _
    have hsS : S ≤ s := le_max_left _ _
    have hcont : ContinuousOn v (Icc s (s + 1)) := fun r hr =>
      (hder r (by linarith [hr.1])).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope v (fun r => φ (v r))
      (by linarith : s < s + 1) hcont fun r hr => hder r (by linarith [hr.1])
    rw [show s + 1 - s = 1 by ring, div_one] at hξeq
    have h1 := (hS ξ (by linarith [hξ.1])).1
    have h2 := (hS s hsS).2
    have h3 := (hS (s + 1) (by linarith)).2
    rw [Real.dist_eq] at h1 h2 h3
    rw [hξeq] at h1
    have h4 := abs_sub_lt_iff.mp h1
    have h5 := abs_sub_lt_iff.mp h2
    have h6 := abs_sub_lt_iff.mp h3
    rcases le_or_gt 0 (φ L) with h | h
    · rw [abs_of_nonneg h] at h4 h5 h6
      have : φ L ≠ 0 := hne
      have : 0 < φ L := lt_of_le_of_ne h (Ne.symm this)
      linarith
    · rw [abs_of_neg h] at h4 h5 h6
      linarith
  simp only [hφ] at hzero
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
