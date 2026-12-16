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
import ReactionDiffusionLib.EllipticOblique.Internal.Existence.Main
import ReactionDiffusionLib.EllipticOblique.Internal.Existence.Unique

/-!
# Provider of the elliptic oblique/Robin `W^{2,p}` theorem on `C^{1,1}` domains

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.EllipticOblique.elliptic_obliqueRobin_W2p`; it exports
`ReactionDiffusionLib.Proof.elliptic_obliqueRobin_W2p` with exactly the type of that statement
(copied verbatim from the statement file).

The proof combines, for `λ ≥ max λ₀ᴱ λ₀ˣ`:
* the estimate (ii): `EllipticOblique.Internal.estimate_of_parabolic` (Krylov, Exercise 5.2.3:
  damping `e^{−εt}u(x)` on `T = 0`, `ε ↓ 0`);
* existence in (i): `EllipticOblique.Existence.exists_solution_of_parabolic` (by uniqueness, the
  parabolic solution `w` with data `e^{−t}f(x)`, `e^{−t}g(x)` satisfies
  `e^{s}w(t + s, x) = w(t, x)`, hence `w_t = −w`, and its time average solves the elliptic
  problem);
* uniqueness in (i): `EllipticOblique.Existence.ae_eq_of_estimate` (the estimate with `g = 0`).
Both derivations use only the theorem `ParabolicOblique.parabolic_obliqueRobin_W12p`.

## Main statements

* `ReactionDiffusionLib.Proof.elliptic_obliqueRobin_W2p`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Exercise 5.2.3, Section 9.3.
-/

public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory Filter Topology TauCeti.PDE ReactionDiffusionLib.ParabolicOblique
open ReactionDiffusionLib.Krylov hiding gradNorm
open ReactionDiffusionLib.EllipticOblique
open scoped NNReal ENNReal

/-- Provider of `ReactionDiffusionLib.EllipticOblique.elliptic_obliqueRobin_W2p`. -/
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
  by
  obtain ⟨l1, hl1, N, hE⟩ := EllipticOblique.Internal.estimate_of_parabolic d hd hp hp' hΩ hκ hK
    hδ a b c β γ ha_symm ha_ell ha_cont hb_meas hb_bdd hc_meas hc_bdd hβ_lip hγ_lip hobl
  obtain ⟨l2, -, hX⟩ := EllipticOblique.Existence.exists_solution_of_parabolic d hd hp hp' hΩ hκ
    hK hδ a b c β γ ha_symm ha_ell ha_cont hb_meas hb_bdd hc_meas hc_bdd hβ_lip hγ_lip hobl
  refine ⟨max l1 l2, lt_max_of_lt_left hl1, N, fun lam hlam =>
    ⟨fun f hf g Dg hg => ?_, hE lam (le_of_max_le_left hlam)⟩⟩
  obtain ⟨u, Du, D2u, hu, heq, hbc⟩ := hX lam (le_of_max_le_right hlam) f hf g Dg hg
  exact ⟨u, Du, D2u, hu, heq, hbc, fun u' Du' D2u' hu' heq' hbc' =>
    EllipticOblique.Existence.ae_eq_of_estimate hp.le a b c β γ
      (hl1.trans_le (le_of_max_le_left hlam)) (hE lam (le_of_max_le_left hlam)) hu heq hbc hu'
      heq' hbc'⟩

end ReactionDiffusionLib.Proof

end
