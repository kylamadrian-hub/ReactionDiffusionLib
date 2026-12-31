/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.RealSolver
import ReactionDiffusionLib.EllipticOblique.ObliqueRobinW2pOfFrontier
import ReactionDiffusionLib.EllipticOblique.Internal.NonVacuity
import ReactionDiffusionLib.EllipticOblique.Internal.Existence.Unique
import ReactionDiffusionLib.EllipticOblique.Internal.Frontier.ZeroClass
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.ClassicalStrong
import ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit.NeumannEstimate
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.KrylovRe
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.KrylovToGT
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.MaxPrinciple
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv

/-!
# The `W^{2,q}` estimate for the difference of a strong and a `W^{2,q}` solution

Lam–Lou, p. 16: "Given `f ∈ C(Ω̄)`, it is well-known that (1.25) has a unique solution
`v ∈ ∩_{p>1} W^{2,p}(Ω)`". For the limit `t → ∞` in Corollary 1.2.4 (second part), a strong
solution `w` of `L w = g`, `B w = 0` (for instance a classical one,
`Ch01Lim.isObliqueStrongSolution_of_classical`) is compared with a `W^{2,q}` solution `V` of
`(L + λ) V = -F`, `B V = 0` with `F ∈ L^q` only:
`‖D²w − D²V‖_q + ‖Dw − DV‖_q + ‖w − V‖_q ≤ C ‖(-(g + λw)) − F‖_q`
(`exists_w2p_estimate_sub`). Ingredients:

* (`exists_w2pSolver_forall_ext`) the `W^{2,q}` solutions given by the theorem
  `elliptic_obliqueRobin_W2p_of_frontier` satisfy the boundary condition
  `β'ⁱDᵢu + γ'u ∈ W̊^1_q(Ω)` for every Lipschitz extension `(β', γ')` of `(p, p_0)`; by
  uniqueness, so does every `W^{2,q}` solution (`forall_ext_of_isObliqueW2pSolution`);
* hence the difference of two `W^{2,q}` solutions is a `W^{2,q}` solution
  (`IsObliqueW2pSolution.sub_of_forall_ext`), and the estimate
  `EigenfunctionLimit.setting_exists_w2pEstimate` applies to it;
* the strong solution `w` agrees with the `W^{2,q}` solution of `(L + λ) z = -(g + λw)`
  (`EigenfunctionLimit.setting_exists_strong_of_w2p` and uniqueness of strong solutions).

## Main statements

* `exists_w2pSolver_forall_ext`, `forall_ext_of_isObliqueW2pSolution`
* `IsObliqueW2pSolution.sub_of_forall_ext`
* `exists_w2p_estimate_sub`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open MeasureTheory Set Filter ReactionDiffusionLib.GilbargTrudinger
  ReactionDiffusionLib.EllipticOblique PrincipalEigen
open scoped ENNReal NNReal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- **Solutions for every extension.** In the setting of Lam–Lou, Chapter 1, `N ≥ 1`, `p`, `p_0`
Lipschitz on `∂Ω`, `1 < q < ∞`: for `λ ≥ λ₀` and `F ∈ L^q(Ω)` there is a `W^{2,q}` solution `u` of
`a^{ij}D_{ij}u + b^iD_iu + cu − λu = F`, `B u = 0`, whose boundary condition
`β'ⁱDᵢu + γ'u ∈ W̊^1_q(Ω)` holds for every Lipschitz extension `(β', γ')` of `(p, p_0)`. -/
theorem exists_w2pSolver_forall_ext (hset : IsObliqueEllipticSetting Ω a b c p p0) (hN : 0 < N)
    (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω)) {q : ℝ≥0∞} (hq : 1 < q)
    (hq' : q < ∞) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ lam : ℝ, lam0 ≤ lam →
      ∀ F : EuclideanSpace ℝ (Fin N) → ℝ, MemLp F q (volume.restrict Ω) →
        ∃ u Du D2u, IsObliqueW2pSolution q Ω a b c p p0 lam u Du D2u F ∧
          ∀ (β' : Fin N → EuclideanSpace ℝ (Fin N) → ℝ) (γ' : EuclideanSpace ℝ (Fin N) → ℝ),
            (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
              |β' i x - β' i y| ≤ L * dist x y) →
            (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) →
            (∀ x ∈ frontier Ω, (∀ i, β' i x = p x i) ∧ γ' x = p0 x) →
            IsW1pZeroOn q Ω (fun x => ((∑ i, β' i x * Du i x + γ' x * u x : ℝ) : ℂ)) := by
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
  obtain ⟨lam0, hlam0, _N0, hsol⟩ := elliptic_obliqueRobin_W2p_of_frontier N hN hq hq' hΩ hκ hK
    hδ (symmPart a) (fun i x => b x i) c (fun i x => p x i) p0
    (fun x _ i j => symmPart_symm x i j) hell (continuousOn_symmPart hset.2.1) hb_meas hb_bdd
    hc_meas hc_bdd (fun i => ⟨Kp, lipschitz_apply_of_lipschitzOnWith hKp i⟩)
    ⟨Kp0, lipschitz_of_lipschitzOnWith hKp0⟩ hobl
  choose βh hβh using fun i => exists_lipschitz_extension_of_frontier Ω (fun x => p x i)
    ⟨Kp, lipschitz_apply_of_lipschitzOnWith hKp i⟩
  obtain ⟨γh, hγhL, hγeq⟩ := exists_lipschitz_extension_of_frontier Ω p0
    ⟨Kp0, lipschitz_of_lipschitzOnWith hKp0⟩
  have hagree : ∀ x ∈ frontier Ω, (∀ i, βh i x = p x i) ∧ γh x = p0 x := fun x hx =>
    ⟨fun i => (hβh i).2 x hx, hγeq x hx⟩
  refine ⟨lam0, hlam0, fun lam hlam F hF => ?_⟩
  obtain ⟨hex, -⟩ := hsol lam hlam
  obtain ⟨U, DU, D2U, hW, heq, hbc, -⟩ := hex (fun x => (F x : ℂ)) hF.ofReal 0 0
    (EllipticOblique.isW1pSobolevOn_zero q Ω)
  have hWr := hasW2pWeakDerivs_re_of_isW2pSobolevOn hΩb hq.le hW
  have hs : ∀ᵐ x ∂(volume.restrict Ω), ∀ i j, (D2U i j x).re = (D2U j i x).re := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    exact HasW2pWeakDerivs.hess_symm hΩo hWr i j
  have hall : ∀ (β' : Fin N → EuclideanSpace ℝ (Fin N) → ℝ) (γ' : EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |β' i x - β' i y| ≤ L * dist x y) →
      (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) →
      (∀ x ∈ frontier Ω, (∀ i, β' i x = p x i) ∧ γ' x = p0 x) →
      IsW1pZeroOn q Ω (fun x => ((∑ i, β' i x * (DU i x).re + γ' x * (U x).re : ℝ) : ℂ)) := by
    intro β' γ' hβ' hγ' hag
    convert isW1pZeroOn_re (hbc β' γ' hβ' hγ' hag) using 2 with x
    simp
  refine ⟨fun x => (U x).re, fun i x => (DU i x).re, fun i j x => (D2U i j x).re,
    ⟨isW2pSobolevOn_re hW, ?_, βh, γh, fun i => (hβh i).1, hγhL, hagree,
      hall βh γh (fun i => (hβh i).1) hγhL hagree⟩, hall⟩
  filter_upwards [heq, hs] with x hx hsx
  have hre := congrArg Complex.re hx
  simp only [Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul,
    Complex.ofReal_re] at hre
  rw [sum_symmPart_mul_of_symm x (M := fun i j => (D2U i j x).re) hsx] at hre
  simp only [strongOp]
  exact hre

/-- **The boundary condition of a `W^{2,q}` solution does not depend on the extension.** In the
setting of `exists_w2pSolver_forall_ext`, for `λ ≥ λ₀`, every `W^{2,q}` solution `u` with data
`F ∈ L^q(Ω)` satisfies `β'ⁱDᵢu + γ'u ∈ W̊^1_q(Ω)` for every Lipschitz extension `(β', γ')` of
`(p, p_0)`. -/
theorem forall_ext_of_isObliqueW2pSolution (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hN : 0 < N) (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω)) {q : ℝ≥0∞} (hq : 1 < q)
    (hq' : q < ∞) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ lam : ℝ, lam0 ≤ lam →
      ∀ u Du D2u (F : EuclideanSpace ℝ (Fin N) → ℝ), MemLp F q (volume.restrict Ω) →
        IsObliqueW2pSolution q Ω a b c p p0 lam u Du D2u F →
          ∀ (β' : Fin N → EuclideanSpace ℝ (Fin N) → ℝ) (γ' : EuclideanSpace ℝ (Fin N) → ℝ),
            (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
              |β' i x - β' i y| ≤ L * dist x y) →
            (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) →
            (∀ x ∈ frontier Ω, (∀ i, β' i x = p x i) ∧ γ' x = p0 x) →
            IsW1pZeroOn q Ω (fun x => ((∑ i, β' i x * Du i x + γ' x * u x : ℝ) : ℂ)) := by
  have hΩo := setting_isOpen hset
  have hΩb := setting_isBounded hset
  obtain ⟨l1, hl1, hE⟩ := exists_w2pSolver_forall_ext hset hN hp hp0 hq hq'
  obtain ⟨l2, -, hS⟩ := setting_exists_w2pSolver hset hN hp hp0 hq hq'
  refine ⟨max l1 l2, lt_max_of_lt_left hl1, fun lam hlam u Du D2u F hF h β' γ' hβ' hγ' hag => ?_⟩
  obtain ⟨U, DU, D2U, hU, hUall⟩ := hE lam ((le_max_left _ _).trans hlam) F hF
  have huU := (hS lam ((le_max_right _ _).trans hlam)).2 U DU D2U u Du D2u F hF hU h
  have hW := h.hasW2pWeakDerivs hΩb hq.le
  have hWU := hU.hasW2pWeakDerivs hΩb hq.le
  have hD : ∀ i, Du i =ᵐ[volume.restrict Ω] DU i := fun i =>
    HasW2pWeakDerivs.ae_eq_grad hΩo hW hWU huU i
  refine EllipticOblique.Internal.IsW1pZeroOn.congr_ae (hUall β' γ' hβ' hγ' hag) ?_
  filter_upwards [huU, ae_all_iff.2 hD] with x hx hDx
  simp only [hx, hDx]

/-- **Difference of two `W^{2,q}` solutions.** If `u₁`, `u₂` are `W^{2,q}` solutions with data
`F₁`, `F₂` (same `λ`), and the boundary condition of `u₂` holds for every Lipschitz extension of
`(p, p_0)`, then `u₁ − u₂` is a `W^{2,q}` solution with data `F₁ − F₂`. -/
theorem IsObliqueW2pSolution.sub_of_forall_ext {q : ℝ≥0∞} (hq : 1 ≤ q) {lam : ℝ}
    {u₁ u₂ F₁ F₂ : EuclideanSpace ℝ (Fin N) → ℝ} {Du₁ Du₂ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2u₁ D2u₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (h₁ : IsObliqueW2pSolution q Ω a b c p p0 lam u₁ Du₁ D2u₁ F₁)
    (h₂ : IsObliqueW2pSolution q Ω a b c p p0 lam u₂ Du₂ D2u₂ F₂)
    (h₂all : ∀ (β' : Fin N → EuclideanSpace ℝ (Fin N) → ℝ) (γ' : EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |β' i x - β' i y| ≤ L * dist x y) →
      (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) →
      (∀ x ∈ frontier Ω, (∀ i, β' i x = p x i) ∧ γ' x = p0 x) →
      IsW1pZeroOn q Ω (fun x => ((∑ i, β' i x * Du₂ i x + γ' x * u₂ x : ℝ) : ℂ))) :
    IsObliqueW2pSolution q Ω a b c p p0 lam (fun x => u₁ x - u₂ x)
      (fun i x => Du₁ i x - Du₂ i x) (fun i j x => D2u₁ i j x - D2u₂ i j x)
      (fun x => F₁ x - F₂ x) := by
  obtain ⟨hW₁, he₁, β', γ', hβ', hγ', hag, hZ₁⟩ := h₁
  obtain ⟨hW₂, he₂, -⟩ := h₂
  have hZ₂ := h₂all β' γ' hβ' hγ' hag
  refine ⟨?_, ?_, β', γ', hβ', hγ', hag, ?_⟩
  · have h := Existence.IsW2pSobolevOn.sub hq hW₁ hW₂
    convert h using 1
    · funext x; simp
    · funext i x; simp
    · funext i j x; simp
  · filter_upwards [he₁, he₂] with x h1 h2
    rw [← h1, ← h2]
    simp only [strongOp, Finset.sum_sub_distrib, mul_sub]
    ring
  · refine EllipticOblique.Internal.IsW1pZeroOn.congr_ae (Existence.IsW1pZeroOn.sub hq hZ₁ hZ₂)
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    push_cast
    ring

/-- **The `W^{2,q}` estimate for the difference of a strong and a `W^{2,q}` solution.** In the
setting of Lam–Lou, Chapter 1, `N ≥ 1`, with `p`, `p_0` agreeing on `∂Ω` with `C¹` functions on
`ℝ^N`, and `1 < q < ∞`, there are `λ₀` and `C < ∞` such that for `λ ≥ λ₀`: if `w` is a strong
solution of `L w = g`, `B w = 0` with `g ∈ C(Ω̄)` (weak derivatives `Dw`, `D2w` in `W^{2,q}`),
and `V` is a `W^{2,q}` solution of `a^{ij}D_{ij}V + b^iD_iV + cV − λV = F`, `B V = 0` with
`F ∈ L^q(Ω)`, then, with `F_w = -(g + λw)`,
`‖D_{ij}w − D_{ij}V‖_q, ‖D_iw − D_iV‖_q, ‖w − V‖_q ≤ C ‖F_w − F‖_q`. -/
theorem exists_w2p_estimate_sub (hset : IsObliqueEllipticSetting Ω a b c p p0) (hN : 0 < N)
    (hp_C1 : ∃ P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 1 P ∧ EqOn p P (frontier Ω))
    (hp0_C1 : ∃ P0 : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 P0 ∧ EqOn p0 P0 (frontier Ω))
    {q : ℝ≥0∞} (hq : 1 < q) (hq' : q < ∞) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ lam : ℝ, lam0 ≤ lam →
      ∀ (w g : EuclideanSpace ℝ (Fin N) → ℝ), ContinuousOn g (closure Ω) →
      IsObliqueStrongSolution Ω a b c p p0 w g →
      ∀ (Dw : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
        (D2w : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
        HasW2pWeakDerivs Ω q w Dw D2w →
      ∀ (V F : EuclideanSpace ℝ (Fin N) → ℝ) (DV : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
        (D2V : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ), MemLp F q (volume.restrict Ω) →
        IsObliqueW2pSolution q Ω a b c p p0 lam V DV D2V F →
        (∀ i j, eLpNorm (fun x => D2w i j x - D2V i j x) q (volume.restrict Ω) ≤
          C * eLpNorm (fun x => -(g x + lam * w x) - F x) q (volume.restrict Ω)) ∧
        (∀ i, eLpNorm (fun x => Dw i x - DV i x) q (volume.restrict Ω) ≤
          C * eLpNorm (fun x => -(g x + lam * w x) - F x) q (volume.restrict Ω)) ∧
        eLpNorm (fun x => w x - V x) q (volume.restrict Ω) ≤
          C * eLpNorm (fun x => -(g x + lam * w x) - F x) q (volume.restrict Ω) := by
  have hΩo := setting_isOpen hset
  have hΩb := setting_isBounded hset
  have hΩv : volume Ω ≠ ∞ := hΩb.measure_lt_top.ne
  have hp := exists_lipschitzOnWith_frontier_of_contDiff hΩb hp_C1
  have hp0 := exists_lipschitzOnWith_frontier_of_contDiff hΩb hp0_C1
  obtain ⟨K, -, hK⟩ := setting_exists_coeff_bound hset
  set r : ℝ := max ((N : ℝ) + 3) q.toReal with hr
  obtain ⟨l1, hl1, hS⟩ := EigenfunctionLimit.setting_exists_strong_of_w2p hset hN hp hp0
    (r := r) (le_max_left _ _)
  obtain ⟨l2, -, C0, hC0, hE⟩ :=
    EigenfunctionLimit.setting_exists_w2pEstimate hset hN hp hp0 hq hq'
  obtain ⟨l3, -, hX⟩ := forall_ext_of_isObliqueW2pSolution hset hN hp hp0 hq hq'
  refine ⟨max (max l1 l2) (max l3 (K + 1)),
    lt_max_of_lt_left (lt_max_of_lt_left hl1), C0, hC0, fun lam hlam w g hg hw Dw D2w hW
      V F DV D2V hF hV => ?_⟩
  have hl1' : l1 ≤ lam := ((le_max_left _ _).trans (le_max_left _ _)).trans hlam
  have hl2' : l2 ≤ lam := ((le_max_right _ _).trans (le_max_left _ _)).trans hlam
  have hl3' : l3 ≤ lam := ((le_max_left _ _).trans (le_max_right _ _)).trans hlam
  have hlK : K + 1 ≤ lam := ((le_max_right _ _).trans (le_max_right _ _)).trans hlam
  have hwc : ContinuousOn w (closure Ω) := hw.1
  obtain ⟨z, Dz, D2z, v, hz, hv, hzv⟩ := hS lam hl1' (fun x => g x + lam * w x)
    (hg.add (continuousOn_const.mul hwc))
  have hw' := (isObliqueStrongSolution_sub_const_iff lam).1 hw
  have hc : ∀ x ∈ Ω, c x - lam < 0 := fun x hx => by
    have := (hK x (subset_closure hx)).2.2
    linarith [le_abs_self (c x)]
  have heq := eqOn_closure_of_isObliqueStrongSolution (setting_sub_const hset lam) hc hw' hv
  have hzw : z =ᵐ[volume.restrict Ω] w := by
    refine hzv.trans ?_
    filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
    exact (heq (subset_closure hx)).symm
  have hqr : q ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hq'.ne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hzq := hz.mono_exponent hΩv hq.le hqr ENNReal.ofReal_ne_top
  have hD := IsObliqueW2pSolution.sub_of_forall_ext hq.le hzq hV (hX lam hl3' V DV D2V F hF hV)
  have hgm : AEStronglyMeasurable g (volume.restrict Ω) :=
    (hg.mono subset_closure).aestronglyMeasurable hΩo.measurableSet
  have hwm : AEStronglyMeasurable w (volume.restrict Ω) :=
    (hwc.mono subset_closure).aestronglyMeasurable hΩo.measurableSet
  have hFm : AEStronglyMeasurable (fun x => -(g x + lam * w x) - F x) (volume.restrict Ω) :=
    (hgm.add (hwm.const_mul lam)).neg.sub hF.aestronglyMeasurable
  obtain ⟨h1, h2, h3⟩ := hE lam hl2' _ _ _ _ hFm hD
  have hWz := hzq.hasW2pWeakDerivs hΩb hq.le
  refine ⟨fun i j => ?_, fun i => ?_, ?_⟩
  · refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (h1 i j)
    filter_upwards [HasW2pWeakDerivs.ae_eq_hess hΩo hW hWz hzw.symm i j] with x hx
    rw [hx]
  · refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (h2 i)
    filter_upwards [HasW2pWeakDerivs.ae_eq_grad hΩo hW hWz hzw.symm i] with x hx
    rw [hx]
  · refine le_of_eq_of_le (eLpNorm_congr_ae ?_) h3
    filter_upwards [hzw] with x hx
    rw [hx]

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
