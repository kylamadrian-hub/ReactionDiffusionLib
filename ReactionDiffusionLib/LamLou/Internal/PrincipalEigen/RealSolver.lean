/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import ReactionDiffusionLib.EllipticOblique.IsW2pSobolevOn
public import ReactionDiffusionLib.EllipticOblique.IsW1pZeroOn
public import Mathlib.Topology.EMetricSpace.Lipschitz
import ReactionDiffusionLib.EllipticOblique.ObliqueRobinW2pOfFrontier
import ReactionDiffusionLib.EllipticOblique.Internal.NonVacuity
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.KrylovRe
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.KrylovToGT
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv

/-!
# The `W^{2,q}` oblique problem for the operator of Lam–Lou, §1.1, in real form

Lam–Lou, proof of Theorem 1.3.6 (p. 16): "Given `f ∈ C(Ω̄)`, it is well-known that (1.25) has a
unique solution `v ∈ ∩_{p>1} W^{2,p}(Ω)`" ("[30, Theorem 6.30]"). This file applies the
`W^{2,q}` theory `EllipticOblique.elliptic_obliqueRobin_W2p_of_frontier` to the operator
`a^{ij} D_{ij} + b^i D_i + c` of the standing setting `IsObliqueEllipticSetting` (with the
symmetric part of `a`) and the boundary operator `p^i D_i + p_0`, with `p`, `p_0` Lipschitz on
`∂Ω`, and restates existence and uniqueness for real data and real solutions.

## Main statements

* `IsObliqueW2pSolution`: `u ∈ W^{2,q}(Ω)` (Krylov class) solves
  `a^{ij} D_{ij} u + b^i D_i u + c u − λ u = F` a.e. in `Ω`, `p^i D_i u + p_0 u ∈ W̊^1_q(Ω)`.
* `setting_exists_w2pSolver`: for `λ ≥ λ₀(q)` such solutions exist for `F ∈ L^q(Ω)` and are
  unique a.e.
* `IsObliqueW2pSolution.hasW2pWeakDerivs`, `IsObliqueW2pSolution.mono_exponent`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, proof of
  Theorem 1.3.6, p. 16.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Section 9.3.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

open ReactionDiffusionLib.GilbargTrudinger ReactionDiffusionLib.EllipticOblique

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- `u ∈ W^{2,q}(Ω)` (Krylov class, real-valued, with derivatives `Du`, `D2u`) solves
`a^{ij} D_{ij} u + b^i D_i u + c u − λ u = F` a.e. in `Ω`, and `β'^i D_i u + γ' u ∈ W̊^1_q(Ω)`
for some Lipschitz extension `(β', γ')` of `(p, p_0)` from `∂Ω` to `Ω̄`. -/
@[expose] def IsObliqueW2pSolution (q : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) → ℝ)
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (Du : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsW2pSobolevOn q Ω (fun x => (u x : ℂ)) (fun i x => (Du i x : ℂ))
      (fun i j x => (D2u i j x : ℂ)) ∧
    (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x - lam * u x = F x) ∧
    ∃ (β' : Fin N → EuclideanSpace ℝ (Fin N) → ℝ) (γ' : EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |β' i x - β' i y| ≤ L * dist x y) ∧
      (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) ∧
      (∀ x ∈ frontier Ω, (∀ i, β' i x = p x i) ∧ γ' x = p0 x) ∧
      IsW1pZeroOn q Ω (fun x => ((∑ i, β' i x * Du i x + γ' x * u x : ℝ) : ℂ))

/-- A real `W^{2,q}` solution has weak derivatives `Du`, `D2u` in the sense of
Gilbarg–Trudinger. -/
theorem IsObliqueW2pSolution.hasW2pWeakDerivs {q : ℝ≥0∞} {lam : ℝ}
    {u F : EuclideanSpace ℝ (Fin N) → ℝ} {Du : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (h : IsObliqueW2pSolution q Ω a b c p p0 lam u Du D2u F) (hΩb : Bornology.IsBounded Ω)
    (hq : 1 ≤ q) : HasW2pWeakDerivs Ω q u Du D2u := by
  simpa using hasW2pWeakDerivs_re_of_isW2pSobolevOn hΩb hq h.1

/-- A `W^{2,q}` solution is a `W^{2,q'}` solution for `1 ≤ q' ≤ q` (bounded `Ω`). -/
theorem IsObliqueW2pSolution.mono_exponent {q q' : ℝ≥0∞} {lam : ℝ}
    {u F : EuclideanSpace ℝ (Fin N) → ℝ} {Du : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (h : IsObliqueW2pSolution q Ω a b c p p0 lam u Du D2u F) (hΩ : volume Ω ≠ ∞)
    (hq' : 1 ≤ q') (hqq : q' ≤ q) (hq : q ≠ ∞) :
    IsObliqueW2pSolution q' Ω a b c p p0 lam u Du D2u F := by
  obtain ⟨hW, heq, β', γ', hβ, hγ, hag, hZ⟩ := h
  exact ⟨PrincipalEigen.IsW2pSobolevOn.mono_exponent hΩ hq' hqq hq hW, heq, β', γ', hβ, hγ,
    hag, PrincipalEigen.IsW1pZeroOn.mono_exponent hΩ hq' hqq hq hZ⟩

/-- **Existence and uniqueness for the oblique `W^{2,q}` problem** (from
`elliptic_obliqueRobin_W2p_of_frontier`, real form). In the setting of Lam–Lou, §1.1, with
`p`, `p_0` Lipschitz on `∂Ω` and `N ≥ 1`, for `1 < q < ∞` there is `λ₀ > 0` such that for every
`λ ≥ λ₀`, every `F ∈ L^q(Ω)` has a real `W^{2,q}` solution of
`a^{ij} D_{ij} u + b^i D_i u + c u − λ u = F`, `B u = 0`, unique a.e. -/
theorem setting_exists_w2pSolver (hset : IsObliqueEllipticSetting Ω a b c p p0) (hN : 0 < N)
    (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω)) {q : ℝ≥0∞} (hq : 1 < q)
    (hq' : q < ∞) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ lam : ℝ, lam0 ≤ lam →
      (∀ F : EuclideanSpace ℝ (Fin N) → ℝ, MemLp F q (volume.restrict Ω) →
        ∃ u Du D2u, IsObliqueW2pSolution q Ω a b c p p0 lam u Du D2u F) ∧
      ∀ u Du D2u u' Du' D2u' F, MemLp F q (volume.restrict Ω) →
        IsObliqueW2pSolution q Ω a b c p p0 lam u Du D2u F →
        IsObliqueW2pSolution q Ω a b c p p0 lam u' Du' D2u' F →
        u' =ᵐ[volume.restrict Ω] u := by
  have hΩo := setting_isOpen hset
  have hΩb := setting_isBounded hset
  have hΩ := setting_isC11Domain hset hN
  obtain ⟨κ, hκ, hell⟩ := setting_exists_symmPart_elliptic hset
  obtain ⟨K, hK, hKb⟩ := setting_exists_coeff_bound hset
  obtain ⟨Kp, hKp⟩ := hp
  obtain ⟨Kp0, hKp0⟩ := hp0
  obtain ⟨δ, hδ, hobl⟩ := setting_exists_oblique_lower hset hN hKp.continuousOn
  have hb_meas : ∀ i, AEMeasurable (fun x => b x i) (volume.restrict Ω) := fun i =>
    (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn
      (hset.2.2.1.mono subset_closure)).aemeasurable hΩo.measurableSet
  have hc_meas : AEMeasurable c (volume.restrict Ω) :=
    (hset.2.2.2.1.mono subset_closure).aemeasurable hΩo.measurableSet
  have hb_bdd : ∀ i, ∀ x ∈ Ω, |b x i| ≤ K := fun i x hx =>
    (PiLp.norm_apply_le (b x) i).trans (hKb x (subset_closure hx)).2.1
  have hc_bdd : ∀ x ∈ Ω, |c x| ≤ K := fun x hx => (hKb x (subset_closure hx)).2.2
  obtain ⟨lam0, hlam0, N0, hsol⟩ := elliptic_obliqueRobin_W2p_of_frontier N hN hq hq' hΩ hκ hK
    hδ (symmPart a) (fun i x => b x i) c (fun i x => p x i) p0
    (fun x _ i j => symmPart_symm x i j) hell (continuousOn_symmPart hset.2.1) hb_meas hb_bdd
    hc_meas hc_bdd (fun i => ⟨Kp, lipschitz_apply_of_lipschitzOnWith hKp i⟩)
    ⟨Kp0, lipschitz_of_lipschitzOnWith hKp0⟩ hobl
  -- Lipschitz extensions of `p`, `p_0` from `∂Ω`
  choose βh hβh using fun i => exists_lipschitz_extension_of_frontier Ω (fun x => p x i)
    ⟨Kp, lipschitz_apply_of_lipschitzOnWith hKp i⟩
  obtain ⟨γh, hγhL, hγeq⟩ := exists_lipschitz_extension_of_frontier Ω p0
    ⟨Kp0, lipschitz_of_lipschitzOnWith hKp0⟩
  have hβhL := fun i => (hβh i).1
  have hagree : ∀ x ∈ frontier Ω, (∀ i, βh i x = p x i) ∧ γh x = p0 x := fun x hx =>
    ⟨fun i => (hβh i).2 x hx, hγeq x hx⟩
  refine ⟨lam0, hlam0, fun lam hlam => ?_⟩
  obtain ⟨hex, -⟩ := hsol lam hlam
  -- a real solution satisfies the hypotheses of the solver's uniqueness clause
  have hto : ∀ {u Du D2u F}, IsObliqueW2pSolution q Ω a b c p p0 lam u Du D2u F →
      (∀ᵐ x ∂(volume.restrict Ω),
        ∑ i, ∑ j, ((symmPart a x i j : ℝ) : ℂ) * (D2u i j x : ℂ) +
          ∑ i, ((b x i : ℝ) : ℂ) * (Du i x : ℂ) + (c x : ℂ) * (u x : ℂ) -
            (lam : ℂ) * (u x : ℂ) = (F x : ℂ)) ∧
      ∃ (β' : Fin N → EuclideanSpace ℝ (Fin N) → ℝ) (γ' : EuclideanSpace ℝ (Fin N) → ℝ),
        (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
          |β' i x - β' i y| ≤ L * dist x y) ∧
        (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) ∧
        (∀ x ∈ frontier Ω, (∀ i, β' i x = p x i) ∧ γ' x = p0 x) ∧
        IsW1pZeroOn q Ω (fun x => ∑ i, (β' i x : ℂ) * (Du i x : ℂ) + (γ' x : ℂ) * (u x : ℂ) -
          (0 : EuclideanSpace ℝ (Fin N) → ℂ) x) := by
    intro u Du D2u F h
    have hW := h.hasW2pWeakDerivs hΩb hq.le
    have hs : ∀ᵐ x ∂(volume.restrict Ω), ∀ i j, D2u i j x = D2u j i x := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      exact HasW2pWeakDerivs.hess_symm hΩo hW i j
    obtain ⟨-, heq, β', γ', hβ, hγ, hag, hZ⟩ := h
    refine ⟨?_, β', γ', hβ, hγ, hag, ?_⟩
    · filter_upwards [heq, hs] with x hx hsx
      have hr : ∑ i, ∑ j, symmPart a x i j * D2u i j x + ∑ i, b x i * Du i x + c x * u x -
          lam * u x = F x := by
        rw [sum_symmPart_mul_of_symm x hsx]; exact hx
      exact_mod_cast hr
    · convert hZ using 2 with x
      push_cast; simp
  refine ⟨fun F hF => ?_, fun u Du D2u u' Du' D2u' F hF h h' => ?_⟩
  · obtain ⟨U, DU, D2U, hW, heq, hbc, -⟩ := hex (fun x => (F x : ℂ)) hF.ofReal 0 0
      (EllipticOblique.isW1pSobolevOn_zero q Ω)
    have hWr := hasW2pWeakDerivs_re_of_isW2pSobolevOn hΩb hq.le hW
    have hs : ∀ᵐ x ∂(volume.restrict Ω), ∀ i j, (D2U i j x).re = (D2U j i x).re := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      exact HasW2pWeakDerivs.hess_symm hΩo hWr i j
    refine ⟨fun x => (U x).re, fun i x => (DU i x).re, fun i j x => (D2U i j x).re,
      isW2pSobolevOn_re hW, ?_, βh, γh, hβhL, hγhL, hagree, ?_⟩
    · filter_upwards [heq, hs] with x hx hsx
      have hre := congrArg Complex.re hx
      simp only [Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul,
        Complex.ofReal_re] at hre
      rw [sum_symmPart_mul_of_symm x (M := fun i j => (D2U i j x).re) hsx] at hre
      simp only [strongOp]
      exact hre
    · convert isW1pZeroOn_re (hbc βh γh hβhL hγhL hagree) using 2 with x
      simp
  · obtain ⟨U, DU, D2U, -, -, -, huniq⟩ := hex (fun x => (F x : ℂ)) hF.ofReal 0 0
      (EllipticOblique.isW1pSobolevOn_zero q Ω)
    have e1 := huniq _ _ _ h.1 (hto h).1 (hto h).2
    have e2 := huniq _ _ _ h'.1 (hto h').1 (hto h').2
    filter_upwards [e1, e2] with x hx hx'
    exact_mod_cast hx'.trans hx.symm

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
