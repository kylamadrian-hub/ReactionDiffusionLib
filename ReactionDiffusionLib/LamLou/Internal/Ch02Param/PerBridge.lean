/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ResOp
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ConstRes
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicStrongSolution
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux

/-!
# Periodic Neumann solutions and Lam–Lou's periodic strong solutions (internal)

Bridges between the resolvent class `IsPerNeumannSol`
(exponent `q`, `u_t − dΔu + k u = F`) and Lam–Lou's `IsPeriodicParabolicStrongSolution` for
`a = d I`, `b = 0`, a potential `c'`, Neumann `p = −ν_in`, `p⁰ = 0`, `T = 1` (with
`F = f + (c' + k) u`):

* `strongSol_change_c`: moving a zeroth-order term to the right side;
* `isPerNeumannSol_of_periodic`: a Lam–Lou periodic strong solution is in the resolvent class
  for every `q > 1` (periodicity extended to `Ω̄` and the boundary condition to `t = 0` by
  continuity and periodicity);
* `strongSol_all_of_isPerNeumannSol` (bootstrap): a solution in the class with a right side in
  every `L_{q'}` is a strong solution for every `q' > 1` (the solution for `q' > N + 2` from
  `exists_periodic_resolvent_const` equals `u` by uniqueness);
* `periodic_of_isPerNeumannSol`: the converse bridge.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.isPerNeumannSol_of_periodic`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.strongSol_all_of_isPerNeumannSol`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.periodic_of_isPerNeumannSol`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ENNReal NNReal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- Moving a zeroth-order term to the right side of a strong solution. -/
theorem strongSol_change_c {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c c₂ f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : LamLou.IsParabolicStrongSolution q Q a b c f u) :
    LamLou.IsParabolicStrongSolution q Q a b c₂ (fun X => f X + (c X - c₂ X) * u X) u := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h
  refine ⟨ut, ux, uxx, hW, ?_⟩
  filter_upwards [heq] with X hX
  rw [← hX]
  ring

/-- **A Lam–Lou periodic strong solution is in the resolvent class.** -/
theorem isPerNeumannSol_of_periodic {d k q : ℝ} (hq : 1 < q)
    {c' f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hΩo : IsOpen Ω)
    (h : LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N d) 0 c'
      (fun X => -inwardUnitNormal Ω X.1) 0 u f) :
    IsPerNeumannSol Ω d k q (fun X => f X + (c' X - -k) * u X) u := by
  obtain ⟨hs, ⟨huc, Du, hDc, hDd, hsub⟩, ⟨-, Du', hDc', hDd', hsup⟩, hper⟩ := h
  set K := closure Ω ×ˢ Icc (0 : ℝ) 1 with hK
  have hclK : K ⊆ closure (Ω ×ˢ Icc (0 : ℝ) 1) := by
    rw [closure_prod_eq, closure_Icc]
  have hΩK : Ω ×ˢ Icc (0 : ℝ) 1 ⊆ K := prod_mono subset_closure subset_rfl
  -- the two gradients agree
  have hDD : EqOn Du Du' K := by
    refine EqOn.of_subset_closure (fun X hX => (hDd X hX).unique (hDd' X hX)) hDc hDc' hΩK hclK
  -- periodicity on `Ω̄`
  have hm0 : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (fun x => (x, t)) (closure Ω) K :=
    fun t ht x hx => ⟨hx, ht⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hpc : ∀ x ∈ closure Ω, u (x, 0) = u (x, 1) := by
    refine EqOn.of_subset_closure (fun x hx => hper x hx)
      (huc.comp (continuous_id.prodMk continuous_const).continuousOn (hm0 0 h0))
      (huc.comp (continuous_id.prodMk continuous_const).continuousOn (hm0 1 h1))
      subset_closure subset_rfl
  -- the gradient at `t = 0` and `t = 1`
  have hD01 : ∀ x ∈ closure Ω, Du (x, 0) = Du (x, 1) := by
    refine EqOn.of_subset_closure (fun x hx => ?_)
      (hDc.comp (continuous_id.prodMk continuous_const).continuousOn (hm0 0 h0))
      (hDc.comp (continuous_id.prodMk continuous_const).continuousOn (hm0 1 h1))
      subset_closure subset_rfl
    have e1 := hDd (x, 0) ⟨hx, h0⟩
    have e2 := hDd (x, 1) ⟨hx, h1⟩
    refine (e1.congr_of_eventuallyEq ?_).unique e2
    filter_upwards [hΩo.mem_nhds hx] with y hy
    exact (hper y hy).symm
  have hbc1 : ∀ X ∈ frontier Ω ×ˢ Ioc (0 : ℝ) 1, Du X (-inwardUnitNormal Ω X.1) = 0 := by
    intro X hX
    have a1 := hsub X hX
    have a2 := hsup X hX
    have hXK : X ∈ K := ⟨frontier_subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩
    rw [← hDD hXK] at a2
    simp only [Pi.zero_apply, zero_mul, add_zero] at a1 a2
    exact le_antisymm a1 a2
  refine ⟨huc, hpc, strongSol_change_c (hs q hq), Du, hDc, hDd, fun X hX => ?_⟩
  rcases eq_or_lt_of_le hX.2.1 with h0' | hpos
  · have hx := hX.1
    have e : X = (X.1, 0) := Prod.ext rfl h0'.symm
    rw [e, hD01 X.1 (frontier_subset_closure hx)]
    exact hbc1 (X.1, 1) ⟨hx, zero_lt_one, le_rfl⟩
  · exact hbc1 X ⟨hX.1, hpos, hX.2.2⟩

/-- **Bootstrap.** A solution in the resolvent class (exponent `q ≥ N + 1`) whose right side is
in every `L_r` is a strong solution for every exponent `q' > 1`. -/
theorem strongSol_all_of_isPerNeumannSol (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω)
    {d k q : ℝ} (hd : 0 < d) (hk : 0 < k) (hq : (N : ℝ) + 1 ≤ q)
    {F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (h : IsPerNeumannSol Ω d k q F u)
    (hF : AEStronglyMeasurable F (volume.restrict (Ω ×ˢ Ioc 0 1)))
    (hFq : ∀ r : ℝ, 1 ≤ r → MemLp F (ENNReal.ofReal r) (volume.restrict (Ω ×ˢ Ioc 0 1))) :
    ∀ q' : ℝ, 1 < q' →
      LamLou.IsParabolicStrongSolution q' (Ω ×ˢ Ioc 0 1) (constA N d) 0 (fun _ => -k) F u := by
  intro q' hq'
  obtain ⟨κ, K, δ, θ, lam, Λ, k', β, γ, -, -, -, hS⟩ := exists_evolSetting_const hN hΩ hd k
  have S := hS ((N : ℝ) + 3) 1 (by linarith) one_pos
  have hfin : volume (Ω ×ˢ Ioc (0 : ℝ) 1) ≠ ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top S.hΩb.measure_lt_top.ne (by simp)
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := S.hΩ.measurableSet.prod measurableSet_Ioc
  set r := max q' ((N : ℝ) + 3) with hr
  have hr2 : (N : ℝ) + 2 < r := by
    have := le_max_right q' ((N : ℝ) + 3); linarith
  have hfm : Measurable hF.mk := hF.stronglyMeasurable_mk.measurable
  have hfq : MemLp hF.mk (ENNReal.ofReal r) (volume.restrict (Ω ×ˢ Ioc 0 1)) :=
    (hFq r (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])).ae_eq hF.ae_eq_mk
  obtain ⟨C, -, hR⟩ := exists_periodic_resolvent_const hN hΩ hd hk hr2
  obtain ⟨v, hvc, hvp, hvs, hvg, -⟩ := hR hF.mk hfm hfq
  have hv : IsPerNeumannSol Ω d k r F v :=
    IsPerNeumannSol.congr_src ⟨hvc, hvp, hvs, hvg⟩ hF.ae_eq_mk.symm
  have hEq := h.eqOn hN hΩ hd hk hq (by linarith) hv EventuallyEq.rfl
  have hvu : v =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 1)] u := by
    filter_upwards [ae_restrict_mem hQm] with X hX
    exact (hEq X ⟨subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩).symm
  exact strongSol_restrict subset_rfl hfin (le_max_left _ _) (strongSol_congr_ae hv.2.2.1 hvu)

/-- **From the resolvent class to a Lam–Lou periodic strong solution.** -/
theorem periodic_of_isPerNeumannSol {d k q : ℝ} {c' f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : IsPerNeumannSol Ω d k q (fun X => f X + (c' X - -k) * u X) u)
    (hall : ∀ q' : ℝ, 1 < q' → LamLou.IsParabolicStrongSolution q' (Ω ×ˢ Ioc 0 1) (constA N d) 0
      (fun _ => -k) (fun X => f X + (c' X - -k) * u X) u) :
    LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N d) 0 c'
      (fun X => -inwardUnitNormal Ω X.1) 0 u f := by
  obtain ⟨huc, hper, -, Du, hDc, hDd, hbc⟩ := h
  have hbc' : ∀ X ∈ frontier Ω ×ˢ Ioc (0 : ℝ) 1,
      Du X (-inwardUnitNormal Ω X.1) + (0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) X * u X = 0 :=
    fun X hX => by
      rw [Pi.zero_apply, zero_mul, add_zero]
      exact hbc X ⟨hX.1, Ioc_subset_Icc_self hX.2⟩
  refine ⟨fun q' hq' => ?_, ⟨huc, Du, hDc, hDd, fun X hX => (hbc' X hX).le⟩,
    ⟨huc, Du, hDc, hDd, fun X hX => (hbc' X hX).ge⟩, fun x hx => hper x (subset_closure hx)⟩
  have h1 := strongSol_change_c (c₂ := c') (hall q' hq')
  have e : (fun X => (f X + (c' X - -k) * u X) + ((fun _ => -k) X - c' X) * u X) = f := by
    funext X; ring
  rwa [e] at h1

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
