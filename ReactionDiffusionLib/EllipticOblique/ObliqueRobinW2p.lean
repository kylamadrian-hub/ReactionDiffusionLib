/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
public import ReactionDiffusionLib.ParabolicOblique.GradNorm
public import ReactionDiffusionLib.EllipticOblique.IsW2pSobolevOn
public import ReactionDiffusionLib.EllipticOblique.IsW1pSobolevOn
public import ReactionDiffusionLib.EllipticOblique.IsW1pZeroOn
import ReactionDiffusionLib.Proof.ObliqueRobinW2p

/-!
# Elliptic oblique/Robin problem on a bounded `C^{1,1}` domain: `W^{2,p}` theory

Our own result, the elliptic counterpart of the parabolic oblique/Robin theorem
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p`: unique solvability in
`W^2_p(Ω)` and the a priori estimate for `a^{ij}D_{ij}u + b^iD_iu + cu − λu = f` in `Ω`,
`β^iD_iu + γu = g` on `∂Ω`, `λ ≥ λ₀`, on a bounded `C^{1,1}` domain `Ω`, with `β`, `γ`
Lipschitz on `Ω̄` and uniform obliqueness `|β·ν| ≥ δ` (as in Krylov, Theorem 9.3.5 and
Exercises 9.3.6–9.3.7, and Gilbarg–Trudinger §6.7).

## Main statements

* `ReactionDiffusionLib.EllipticOblique.elliptic_obliqueRobin_W2p`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 1.4.1, Section 9.3 (Theorem 9.3.5, estimate (9.3.10), Exercises 9.3.6–9.3.7),
  Exercise 5.2.3.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.7 (regular oblique derivative condition), §9.5–9.6 (`W^{2,p}` theory).
-/

public section

namespace ReactionDiffusionLib.EllipticOblique

open MeasureTheory Filter Topology TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped NNReal ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Elliptic oblique/Robin problem on a bounded `C^{1,1}` domain, `W^{2,p}` theory (our own
result; the elliptic counterpart of `ParabolicOblique.parabolic_obliqueRobin_W12p`).** Let
`d ≥ 1`, `p ∈ (1, ∞)`, `Ω ⊆ ℝ^d` a bounded `C^{1,1}` domain, `κ ∈ (0, 1)`, `K ≥ 0`, `δ > 0`. Let
`a = (a^{ij})` be real, symmetric and `κ`-elliptic on `Ω` and continuous on `Ω̄`; `b^i`, `c` real,
measurable, `|b^i|, |c| ≤ K` on `Ω`; `β = (β^i)` and `γ` real and Lipschitz on `Ω̄`, with
`|β·ν| ≥ δ` on `∂Ω` (`ν` the outward unit normal). Then there are `λ₀ > 0` and `N` such that for
every `λ ≥ λ₀`, with `Lu := a^{ij}D_{ij}u + b^iD_iu + cu`, `Bu := β^iD_iu + γu`:
(i) for every `f ∈ L_p(Ω)` and `g ∈ W^1_p(Ω)` there is a unique `u ∈ W^2_p(Ω)` with
`Lu − λu = f` a.e. in `Ω` and `Bu − g ∈ W̊^1_p(Ω)`;
(ii) every `u ∈ W^2_p(Ω)` with `Bu − g ∈ W̊^1_p(Ω)` for some `g ∈ W^1_p(Ω)` satisfies
`‖D²u‖ + √λ‖Du‖ + λ‖u‖ ≤ N(‖Lu − λu‖ + ‖Dg‖ + √λ‖g‖)` (norms in `L_p(Ω)`).
The term `√λ‖Du‖` is an addition to Krylov (9.3.10) (as in
`ParabolicOblique.parabolic_obliqueRobin_W12p`). The dependence of `λ₀` and `N` on the data is
not recorded (as in `ParabolicOblique.parabolic_obliqueRobin_W12p`): they are chosen after
`Ω`, `p`, `κ`, `K`, `δ`, `a`, `b`, `c`, `β`, `γ` and before `λ`, `f`, `g`, `u`. -/
theorem elliptic_obliqueRobin_W2p (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {κ K δ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hδ : 0 < δ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_symm : ∀ x ∈ Ω, ∀ i j, a x i j = a x j i)
    (ha_ell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_cont : ContinuousOn a (closure Ω))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict Ω))
    (hb_bdd : ∀ i, ∀ x ∈ Ω, |b i x| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict Ω))
    (hc_bdd : ∀ x ∈ Ω, |c x| ≤ K)
    (hβ_lip : ∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i x - β i y| ≤ L * dist x y)
    (hγ_lip : ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ x - γ y| ≤ L * dist x y)
    (hobl : ∀ x ∈ frontier Ω, δ ≤ |∑ i, β i x * c1OutwardNormal hd Ω x i|) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ lam : ℝ, lam0 ≤ lam →
      (∀ f : EuclideanSpace ℝ (Fin d) → ℂ, MemLp f p (volume.restrict Ω) →
        ∀ g Dg, IsW1pSobolevOn p Ω g Dg →
          ∃ u Du D2u, IsW2pSobolevOn p Ω u Du D2u ∧
            (∀ᵐ x ∂(volume.restrict Ω),
              ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x + ∑ i, (b i x : ℂ) * Du i x +
                (c x : ℂ) * u x - (lam : ℂ) * u x = f x) ∧
            IsW1pZeroOn p Ω (fun x => ∑ i, (β i x : ℂ) * Du i x + (γ x : ℂ) * u x - g x) ∧
            ∀ u' Du' D2u', IsW2pSobolevOn p Ω u' Du' D2u' →
              (∀ᵐ x ∂(volume.restrict Ω),
                ∑ i, ∑ j, (a x i j : ℂ) * D2u' i j x + ∑ i, (b i x : ℂ) * Du' i x +
                  (c x : ℂ) * u' x - (lam : ℂ) * u' x = f x) →
              IsW1pZeroOn p Ω
                (fun x => ∑ i, (β i x : ℂ) * Du' i x + (γ x : ℂ) * u' x - g x) →
              u' =ᵐ[volume.restrict Ω] u) ∧
      ∀ u Du D2u, IsW2pSobolevOn p Ω u Du D2u →
        ∀ g Dg, IsW1pSobolevOn p Ω g Dg →
          IsW1pZeroOn p Ω (fun x => ∑ i, (β i x : ℂ) * Du i x + (γ x : ℂ) * u x - g x) →
          eLpNorm (hessNorm D2u) p (volume.restrict Ω) +
              ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm Du) p (volume.restrict Ω) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω) ≤
            (N : ℝ≥0∞) *
              (eLpNorm (fun x => ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x +
                  ∑ i, (b i x : ℂ) * Du i x + (c x : ℂ) * u x - (lam : ℂ) * u x) p
                  (volume.restrict Ω) +
                eLpNorm (gradNorm Dg) p (volume.restrict Ω) +
                ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.elliptic_obliqueRobin_W2p
      d hd hp hp' hΩ hκ hK hδ a b c β γ ha_symm ha_ell ha_cont hb_meas hb_bdd hc_meas
      hc_bdd hβ_lip hγ_lip hobl
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.EllipticOblique

end
-- FROZEN_ANCHOR_SUFFIX_END
