/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Harnack

/-!
# Provider of the uniform interior Harnack inequality (modelled on Húska 2006, Proposition 3.7)

Provider of the theorem `ReactionDiffusionLib.LamLou.huska_prop_3_7`.
Exports `ReactionDiffusionLib.Proof.huska_prop_3_7` with exactly the type of that statement.

Proof: `Ω^δ` lies in the compact set `K = {x ∈ Ω̄ : δ ≤ dist(x, ∂Ω)} ⊆ Ω`, and
`Internal.Ch01Huska.harnack_meas` (the Krylov–Safonov local Harnack inequality chained along a
compact set, with constants depending on the coefficients only through `λ₀, Λ`) applies with lag
`δ²`. For `N = 0` the boundary is empty and the statement is vacuous.

## References

* J. Húska, *Harnack inequality and exponential separation for oblique derivative problems on
  Lipschitz domains*, J. Differential Equations 226 (2006), Proposition 3.7, p. 553.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Metric MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Huska

/-- **Interior Harnack inequality on `Ω^δ` with lag `δ²`** (modelled on Húska 2006,
Proposition 3.7). -/
theorem huska_prop_3_7 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) (δ : ℝ) (hδ : 0 < δ) (T : ℝ) (lam0 Λ : ℝ)
    (hlam0 : 0 < lam0) :
    ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      (∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) →
      (∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      (∀ i j, AEStronglyMeasurable (fun X => a X i j) (volume.restrict (Ω ×ˢ Ioo 0 T))) →
      (∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (Ω ×ˢ Ioo 0 T))) →
      AEStronglyMeasurable c (volume.restrict (Ω ×ˢ Ioo 0 T)) →
      ∀ v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, ContinuousOn v (closure Ω ×ˢ Icc 0 T) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ Ω ×ˢ Ioo 0 T →
        IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) v) →
      (∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ v X) →
      ∀ s t : ℝ, δ ^ 2 ≤ s → δ ^ 2 ≤ t - s → t ≤ T →
      ∀ x ∈ Ω, δ < infDist x (frontier Ω) → ∀ y ∈ Ω, δ < infDist y (frontier Ω) →
        v (y, s) ≤ C₄ * v (x, t) := by
  obtain ⟨hΩb, hΩc⟩ := TauCeti.PDE.isSmoothConnectedDomain_iff.mp hΩ
  rcases Nat.eq_zero_or_pos N with hN | hN
  · -- `N = 0`: the boundary is empty, so `infDist · ∂Ω = 0` and the claim is vacuous
    refine ⟨1, one_pos, ?_⟩
    intro a b c _ _ _ _ _ v _ _ _ s t _ _ _ x hx hxd
    have hΩu : Ω = univ := eq_univ_of_forall fun z => by
      subst hN; rw [Subsingleton.elim z x]; exact hx
    rw [hΩu, frontier_univ, infDist_empty] at hxd
    exact absurd hxd (not_lt.mpr hδ.le)
  set K : Set (EuclideanSpace ℝ (Fin N)) :=
    closure Ω ∩ {x | δ ≤ infDist x (frontier Ω)} with hKdef
  have hKc : IsCompact K :=
    hΩb.isCompact_closure.inter_right
      (isClosed_le continuous_const (continuous_infDist_pt _))
  have hKΩ : K ⊆ Ω := by
    rintro x ⟨hxc, hxd⟩
    have hxf : x ∉ frontier Ω := fun hxf => by
      have := infDist_zero_of_mem hxf
      simp only [mem_ofPred_eq] at hxd
      linarith
    rw [frontier, hΩb.isOpen.interior_eq] at hxf
    by_contra hxΩ
    exact hxf ⟨hxc, hxΩ⟩
  obtain ⟨C₁, hC₁, hH⟩ := harnack_meas hN hΩb.isOpen hΩc.isPreconnected K hKc hKΩ (δ ^ 2)
    (by positivity) T lam0 Λ hlam0
  refine ⟨C₁, hC₁, ?_⟩
  intro a b c hell hbd ham hbm hcm v hv hW hpos s t hs hts htT x hx hxd y hy hyd
  exact hH a b c hell hbd ham hbm hcm v hv hW hpos s t hs hts htT y
    ⟨subset_closure hy, hyd.le⟩ x ⟨subset_closure hx, hxd.le⟩

end ReactionDiffusionLib.Proof

end
