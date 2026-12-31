/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.PeriodicRes
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ConstSetting
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux

/-!
# The periodic Neumann resolvent `(∂_t − d₀Δ + k)⁻¹` (internal)

The periodic resolvent for the constant coefficients
`a = d₀ I`, `b = 0`, `c = −k` and the Neumann boundary operator, for every `d₀ > 0`, `k > 0`
and every `q > N + 2` (`exists_periodic_resolvent_const`): every real measurable
`f ∈ L_q(Ω × (0, 1])` has a solution `u` of `u_t − d₀Δu + k u = f` in `W^{2,1}_q(Ω × (0, 1])`,
continuous on `Ω̄ × [0, 1]`, `u(·, 0) = u(·, 1)`, with a spatial gradient continuous on
`Ω̄ × [0, 1]`, `∂u/∂n = 0` on `∂Ω × [0, 1]`, and `|u| ≤ C ‖f‖_{L_q}`, `C` independent of `f`.
This is `exists_periodic_resolvent` with the setting of `exists_evolSetting_const`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.exists_periodic_resolvent_const`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.eqOn_periodic_const` (uniqueness)
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ENNReal NNReal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- **The periodic Neumann resolvent with constant coefficients.** See the module docstring. -/
theorem exists_periodic_resolvent_const (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω)
    {d₀ k q : ℝ} (hd₀ : 0 < d₀) (hk : 0 < k) (hq : (N : ℝ) + 2 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, Measurable f →
      MemLp f (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1)) →
      ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ContinuousOn u (closure Ω ×ˢ Icc 0 1) ∧
        (∀ x ∈ closure Ω, u (x, 0) = u (x, 1)) ∧
        LamLou.IsParabolicStrongSolution q (Ω ×ˢ Ioc 0 1) (constA N d₀) 0 (fun _ => -k) f u ∧
        (∃ Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
          ContinuousOn Du (closure Ω ×ˢ Icc 0 1) ∧
          (∀ X ∈ Ω ×ˢ Icc 0 1, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) ∧
          ∀ X ∈ frontier Ω ×ˢ Icc 0 1, Du X (-inwardUnitNormal Ω X.1) = 0) ∧
        ∀ X ∈ closure Ω ×ˢ Icc 0 1,
          |u X| ≤ C * (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal := by
  obtain ⟨κ, K, δ, θ, lam, Λ, k', β, γ, hβ, hγ, heq, hS⟩ := exists_evolSetting_const hN hΩ hd₀ k
  have S := hS q 1 hq one_pos
  have S₂ := hS q 2 hq two_pos
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 S.hΩb.isCompact_closure
  have hshift : ∀ X : EuclideanSpace ℝ (Fin N) × ℝ,
      toTimeFirst (X + tshift N) = ((toTimeFirst X).1 + 1, (toTimeFirst X).2) := fun X => by
    ext <;> simp [toTimeFirst]
  have hpb : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), ptOf β (X + tshift N) = ptOf β X ∧
      p0Of γ (X + tshift N) = p0Of γ X := fun X _ => by
    refine ⟨?_, ?_⟩
    · simp only [ptOf, hshift, hβ]
    · simp only [p0Of, hshift, hγ]
  obtain ⟨C, hC0, hR⟩ := exists_periodic_resolvent S S₂ hβ hγ
    (fun _ _ => ⟨rfl, rfl, rfl⟩) hpb hk (fun _ _ => le_rfl)
  refine ⟨C, hC0, fun f hf hfq => ?_⟩
  obtain ⟨u, hc, hper, hs, ⟨Du, hDc, hDd, hB⟩, hsup⟩ := hR f hf hfq
  refine ⟨u, hc, hper, hs, ⟨Du, hDc, hDd, fun X hX => ?_⟩, hsup⟩
  have h1 := hB X hX
  obtain ⟨hp, hp0⟩ := heq X ⟨hX.1, mem_univ _⟩
  rw [hp, hp0, zero_mul, add_zero] at h1
  exact h1

/-- **Uniqueness of the periodic Neumann solution** (constant coefficients, `k > 0`): two
solutions in the class of `exists_periodic_resolvent_const` (any exponents `≥ N + 1`) with
sources equal a.e. on `Ω × (0, 1]` agree on `Ω̄ × [0, 1]`. The difference is a class solution
(`isEvolSol_of_strong`) with equal values at `t = 0, 1`, hence `0`
(`eq_zero_of_periodic_decay`). -/
theorem eqOn_periodic_const (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω) {d₀ k q q' : ℝ}
    (hd₀ : 0 < d₀) (hk : 0 < k) (hq : (N : ℝ) + 1 ≤ q) (hq' : (N : ℝ) + 1 ≤ q')
    {f f' u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hff : f =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 1)] f')
    (huc : ContinuousOn u (closure Ω ×ˢ Icc 0 1)) (hup : ∀ x ∈ closure Ω, u (x, 0) = u (x, 1))
    (hus : LamLou.IsParabolicStrongSolution q (Ω ×ˢ Ioc 0 1) (constA N d₀) 0 (fun _ => -k) f u)
    (hug : ∃ Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
      ContinuousOn Du (closure Ω ×ˢ Icc 0 1) ∧
      (∀ X ∈ Ω ×ˢ Icc 0 1, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) ∧
      ∀ X ∈ frontier Ω ×ˢ Icc 0 1, Du X (-inwardUnitNormal Ω X.1) = 0)
    (hvc : ContinuousOn v (closure Ω ×ˢ Icc 0 1)) (hvp : ∀ x ∈ closure Ω, v (x, 0) = v (x, 1))
    (hvs : LamLou.IsParabolicStrongSolution q' (Ω ×ˢ Ioc 0 1) (constA N d₀) 0 (fun _ => -k) f'
      v)
    (hvg : ∃ Dv : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
      ContinuousOn Dv (closure Ω ×ˢ Icc 0 1) ∧
      (∀ X ∈ Ω ×ˢ Icc 0 1, HasFDerivAt (fun y => v (y, X.2)) (Dv X) X.1) ∧
      ∀ X ∈ frontier Ω ×ˢ Icc 0 1, Dv X (-inwardUnitNormal Ω X.1) = 0) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 1, u X = v X := by
  obtain ⟨κ, K, δ, θ, lam, Λ, k', β, γ, -, -, heq, hS⟩ := exists_evolSetting_const hN hΩ hd₀ k
  have S := hS ((N : ℝ) + 3) 1 (by linarith) one_pos
  have hΩo : IsOpen Ω := S.hΩ
  have hbd : Bornology.IsBounded (Ω ×ˢ Ioc (0 : ℝ) 1) :=
    S.hΩb.prod (Metric.isBounded_Icc 0 1 |>.subset Ioc_subset_Icc_self)
  have hfin : volume (Ω ×ˢ Ioc (0 : ℝ) 1) ≠ ∞ := hbd.measure_lt_top.ne
  -- both at the exponent `N + 1`
  have hus' := strongSol_restrict subset_rfl hfin hq hus
  have hvs' := strongSol_restrict subset_rfl hfin hq' hvs
  obtain ⟨Du, hDuc, hDud, hBu⟩ := hug
  obtain ⟨Dv, hDvc, hDvd, hBv⟩ := hvg
  have hsub : Ioc (0 : ℝ) 1 ⊆ Icc 0 1 := Ioc_subset_Icc_self
  have hsol : IsEvolSol Ω (constA N d₀) 0 (ptOf β) (fun _ => -k) (p0Of γ) 0 1
      (fun X => u X - v X) := by
    refine isEvolSol_of_strong le_rfl (huc.sub hvc) (strongSol_sub_rhs hus' hvs') ?_
      (Du := fun X => Du X - Dv X)
      ((hDuc.sub hDvc).mono (prod_mono subset_rfl hsub)) (fun X hX => ?_) (fun X hX => ?_)
    · filter_upwards [hff] with X hX
      rw [hX, sub_self]
    · exact (hDud X ⟨hX.1, hsub hX.2⟩).sub (hDvd X ⟨hX.1, hsub hX.2⟩)
    · obtain ⟨hp, hp0⟩ := heq X ⟨hX.1, mem_univ _⟩
      rw [hp, hp0, zero_mul, add_zero, sub_apply, hBu X ⟨hX.1, hsub hX.2⟩,
        hBv X ⟨hX.1, hsub hX.2⟩, sub_zero]
  have hz := eq_zero_of_periodic_decay S.evol hk (fun _ _ => le_rfl)
    S.hΩb.isCompact_closure one_pos hsol (fun x hx => by
      simp only [hup x hx, hvp x hx])
  intro X hX
  have := hz X.1 hX.1 X.2 hX.2
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Param
