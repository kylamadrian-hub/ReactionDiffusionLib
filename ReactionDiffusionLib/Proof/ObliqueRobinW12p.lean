/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
public import ReactionDiffusionLib.ParabolicOblique.ParabolicCyl
public import ReactionDiffusionLib.ParabolicOblique.IsW01pZero
public import ReactionDiffusionLib.ParabolicOblique.IsLiftClassG
public import ReactionDiffusionLib.ParabolicOblique.GradNorm
import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.TheoremAssembly
import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.ChartCorrection
import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.BoxGeometry
import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Lift.MultipliedLift

/-!
# Provider of the parabolic oblique/Robin `W^{1,2}_p` theorem on `C^{1,1}` cylinders

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p`; it exports
`ReactionDiffusionLib.Proof.parabolic_obliqueRobin_W12p` with exactly the type of that statement
(copied verbatim from the statement file).

The proof is `parabolic_obliqueRobin_W12p_of_inputs` (`Internal/Assembly/TheoremAssembly`),
applied to its three inputs, each proved from the hypotheses of the theorem alone:
* the a-priori estimate: `obliqueEstimate_of_frozen` (`Internal/Assembly/Estimate/ChartCorrection`);
* the regulariser: `exists_obliqueRegulariser_of_frozen_bdry`
  (`Internal/Assembly/Regulariser/BoxGeometry`);
* the lift of the boundary data: `obliqueLift_of_frozen_flat`
  (`Internal/Assembly/Lift/MultipliedLift`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Theorem 4.3.8 and the localisation of Chapter 6).
-/

public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory TauCeti.PDE ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique
open scoped NNReal ENNReal

/-- **Parabolic oblique/Robin `W^{1,2}_p` estimate and unique solvability on `C^{1,1}`
cylinders** (provider). -/
theorem parabolic_obliqueRobin_W12p (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {κ K δ θ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hδ : 0 < δ) (hθ : 1 / 2 < θ ∧ θ ≤ 1)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    (hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * c1OutwardNormal hd Ω x i|) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ T : WithBot ℝ, ∀ lam : ℝ, lam0 ≤ lam →
      (∀ f : ℝ × (Fin d → ℝ) → ℂ, MemLp f p (volume.restrict (parabolicCyl Ω T)) →
        ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
          ∃ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx ∧
            (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
              ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
                (c z : ℂ) * u z - (lam : ℂ) * u z = f z) ∧
            IsW01pZero p (parabolicCyl Ω T)
              (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) ∧
            ∀ u' ut' ux' uxx', IsW12pSobolev p (parabolicCyl Ω T) u' ut' ux' uxx' →
              (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
                ut' z + ∑ i, ∑ j, (a z i j : ℂ) * uxx' i j z + ∑ i, (b i z : ℂ) * ux' i z +
                  (c z : ℂ) * u' z - (lam : ℂ) * u' z = f z) →
              IsW01pZero p (parabolicCyl Ω T)
                (fun z => ∑ i, (β i z : ℂ) * ux' i z + (γ z : ℂ) * u' z - g z) →
              u' =ᵐ[volume.restrict (parabolicCyl Ω T)] u) ∧
      ∀ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
        ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
          IsW01pZero p (parabolicCyl Ω T)
            (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
          eLpNorm ut p (volume.restrict (parabolicCyl Ω T)) +
              eLpNorm (hessNorm uxx) p (volume.restrict (parabolicCyl Ω T)) +
              ENNReal.ofReal (Real.sqrt lam) *
                eLpNorm (gradNorm ux) p (volume.restrict (parabolicCyl Ω T)) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict (parabolicCyl Ω T)) ≤
            (N : ℝ≥0∞) *
              (eLpNorm (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
                  ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) p
                  (volume.restrict (parabolicCyl Ω T)) +
                eLpNorm (gradNorm gx) p (volume.restrict (parabolicCyl Ω T)) +
                ENNReal.ofReal (Real.sqrt lam) *
                  eLpNorm g p (volume.restrict (parabolicCyl Ω T)) +
                ENNReal.ofReal (Real.sqrt lam)⁻¹ *
                  eLpNorm gt p (volume.restrict (parabolicCyl Ω T))) := by
  have hest := ReactionDiffusionLib.ParabolicOblique.Assembly.obliqueEstimate_of_frozen d hd hp
    hp' hΩ hκ hK hδ hθ a b c β γ ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd hβ_lipx
    hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hobl
  have hlift := ReactionDiffusionLib.ParabolicOblique.Assembly.obliqueLift_of_frozen_flat hp.le
    hp'.ne hd hΩ hK hδ hθ.1 hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hobl
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hreg :=
    ReactionDiffusionLib.ParabolicOblique.Assembly.exists_obliqueRegulariser_of_frozen_bdry hp
      hp' hΩ hκ hK hθ a b c β γ ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd hβ_lipx
      hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hδ hobl
  exact ReactionDiffusionLib.ParabolicOblique.Assembly.parabolic_obliqueRobin_W12p_of_inputs
    (n + 1) hd hp hp' hΩ hκ hK hδ hθ a b c β γ ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd
    hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hobl hest hreg hlift

end ReactionDiffusionLib.Proof

end
