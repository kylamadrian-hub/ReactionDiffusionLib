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
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.ParabolicOblique.IsW12pZeroInitial
import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.ZeroInitialMain

/-!
# Provider of the forward oblique/Robin problem with zero initial value

Registered in `frozen-manifest.json` as the provider of the frozen theorem
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_ivp_zeroInitial`; it exports
`ReactionDiffusionLib.Proof.parabolic_obliqueRobin_ivp_zeroInitial`
with exactly the type of that statement (copied verbatim from the statement file).
The proof is `IVP.obliqueRobin_ivp_zeroInitial` (`Internal/IVP/ZeroInitialMain`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS 2008, §2.5, Definition 2.5.1 and Theorem 2.5.3, pp. 67–70.
-/

public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory TauCeti.PDE ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique
open scoped NNReal ENNReal

/-- **The forward oblique/Robin problem with zero initial value** (provider). -/
theorem parabolic_obliqueRobin_ivp_zeroInitial
    (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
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
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * c1OutwardNormal hd Ω x i|)
    (T : ℝ) (hT : 0 < T) :
    ∃ N : ℝ≥0,
      (∀ f : ℝ × (Fin d → ℝ) → ℂ,
        MemLp f p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) →
        ∀ (g gt : ℝ × (Fin d → ℝ) → ℂ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ),
          IsLiftClassG p (parabolicCyl Ω ⊥ ∩ {z | z.1 < T})
            ((halfSpace d (0 : ℝ)).indicator g) ((halfSpace d (0 : ℝ)).indicator gt)
            (fun i => (halfSpace d (0 : ℝ)).indicator (gx i)) →
          ∃ u ut ux uxx, IsW12pZeroInitial p Ω T u ut ux uxx ∧
            (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
              ut z = ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
                (c z : ℂ) * u z + f z) ∧
            IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
              (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) ∧
            ∀ u' ut' ux' uxx', IsW12pZeroInitial p Ω T u' ut' ux' uxx' →
              (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
                ut' z = ∑ i, ∑ j, (a z i j : ℂ) * uxx' i j z + ∑ i, (b i z : ℂ) * ux' i z +
                  (c z : ℂ) * u' z + f z) →
              IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
                (fun z => ∑ i, (β i z : ℂ) * ux' i z + (γ z : ℂ) * u' z - g z) →
              u' =ᵐ[volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})] u) ∧
      ∀ u ut ux uxx, IsW12pZeroInitial p Ω T u ut ux uxx →
        ∀ (g gt : ℝ × (Fin d → ℝ) → ℂ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ),
          IsLiftClassG p (parabolicCyl Ω ⊥ ∩ {z | z.1 < T})
            ((halfSpace d (0 : ℝ)).indicator g) ((halfSpace d (0 : ℝ)).indicator gt)
            (fun i => (halfSpace d (0 : ℝ)).indicator (gx i)) →
          IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
            (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
          eLpNorm ut p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (hessNorm uxx) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (gradNorm ux) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm u p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤
            (N : ℝ≥0∞) *
              (eLpNorm (fun z => ut z - (∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
                  ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z)) p
                  (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
                eLpNorm (gradNorm gx) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
                eLpNorm g p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
                eLpNorm gt p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}))) :=
  ReactionDiffusionLib.ParabolicOblique.IVP.obliqueRobin_ivp_zeroInitial
    d hd hp hp' hΩ hκ hK hδ hθ a b c β γ ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas
    hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hobl T hT

end ReactionDiffusionLib.Proof

end
