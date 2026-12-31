/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.PeriodicResBd
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ConstSetting

/-!
# The periodic Neumann resolvent with `L_q` bounds of the derivatives (internal)

The `L_q` bounds of the derivatives for the constant coefficients `a = d₀ I`, `b = 0`,
`c = −k` and the Neumann boundary operator (`exists_periodic_resolvent_const_bd`):
`exists_periodic_resolvent_bd` with the setting of `exists_evolSetting_const`, as
`exists_periodic_resolvent_const` is `exists_periodic_resolvent`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.exists_periodic_resolvent_const_bd`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ENNReal NNReal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- **The periodic Neumann resolvent with constant coefficients, with the `L_q` bounds of the
derivatives.** `exists_periodic_resolvent_const` together with `‖u_t‖_q, ‖D_{ij}u‖_q ≤ D ‖f‖_q`
for every `W^{2,1}` tuple of `u`. -/
theorem exists_periodic_resolvent_const_bd (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω)
    {d₀ k q : ℝ} (hd₀ : 0 < d₀) (hk : 0 < k) (hq : (N : ℝ) + 2 < q) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, Measurable f →
      MemLp f (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1)) →
      ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ContinuousOn u (closure Ω ×ˢ Icc 0 1) ∧
        (∀ x ∈ closure Ω, u (x, 0) = u (x, 1)) ∧
        LamLou.IsParabolicStrongSolution q (Ω ×ˢ Ioc 0 1) (constA N d₀) 0 (fun _ => -k) f u ∧
        (∃ Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
          ContinuousOn Du (closure Ω ×ˢ Icc 0 1) ∧
          (∀ X ∈ Ω ×ˢ Icc 0 1, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) ∧
          ∀ X ∈ frontier Ω ×ˢ Icc 0 1, Du X (-inwardUnitNormal Ω X.1) = 0) ∧
        (∀ X ∈ closure Ω ×ˢ Icc 0 1,
          |u X| ≤ C * (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal) ∧
        ∀ (q' : ℝ) (ut : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
          (ux : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
          (uxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
          IsW21pSobolev q' (Ω ×ˢ Ioc 0 1) (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
            (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ)) →
          eLpNorm ut (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1)) ≤
            ENNReal.ofReal
              (D * (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal) ∧
          (∀ i, eLpNorm (ux i) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1)) ≤
            ENNReal.ofReal
              (D * (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal)) ∧
          ∀ i j, eLpNorm (uxx i j) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1)) ≤
            ENNReal.ofReal
              (D * (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal) := by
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
  obtain ⟨C, D, hC0, hD0, hR⟩ := exists_periodic_resolvent_bd S S₂ hβ hγ
    (fun _ _ => ⟨rfl, rfl, rfl⟩) hpb hk (fun _ _ => le_rfl)
  refine ⟨C, D, hC0, hD0, fun f hf hfq => ?_⟩
  obtain ⟨u, hc, hper, hs, ⟨Du, hDc, hDd, hB⟩, hsup, hder⟩ := hR f hf hfq
  refine ⟨u, hc, hper, hs, ⟨Du, hDc, hDd, fun X hX => ?_⟩, hsup, hder⟩
  have h1 := hB X hX
  obtain ⟨hp, hp0⟩ := heq X ⟨hX.1, mem_univ _⟩
  rw [hp, hp0, zero_mul, add_zero] at h1
  exact h1

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
