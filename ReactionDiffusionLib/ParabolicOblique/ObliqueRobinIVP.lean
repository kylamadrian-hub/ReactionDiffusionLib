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
import ReactionDiffusionLib.Proof.ObliqueRobinIVP

/-!
# Forward parabolic oblique/Robin problem with initial value (Krylov's implicit form)

Our own result, obtained from
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p` by Krylov's reduction in
GSM 96, §2.5: the forward problem `u_t = a^{ij}D_{ij}u + b^iD_iu + cu + f` in `(0, T) × Ω`,
`β^iD_iu + γu = g` on `(0, T) × ∂Ω`, with the initial value carried by a given
`v ∈ W^{1,2}_p((0, T) × Ω)` through `u − v ∈ W̊^{1,2}_p` (Krylov's Definition 2.5.1,
`ReactionDiffusionLib.ParabolicOblique.IsW12pZeroInitial`). Krylov's Theorem 2.5.3 is the case
`p = 2` on `ℝ^d` with no boundary.

## Main statements

* `ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_ivp`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS 2008, §2.5, Definition 2.5.1 and Theorem 2.5.3, pp. 67–70.
-/

public section

namespace ReactionDiffusionLib.ParabolicOblique

open MeasureTheory TauCeti.PDE ReactionDiffusionLib.Krylov
open scoped NNReal ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **(B) Forward oblique/Robin problem with initial value, Krylov's implicit form** (our own
result; Krylov, Theorem 2.5.3, p. 68, is the case `p = 2` on `ℝ^d` with no boundary; here
`1 < p < ∞`, `(0, T) × Ω`, oblique/Robin condition).
Hypotheses as in `parabolic_obliqueRobin_W12p`. For every `T > 0` there is `N` such that for every
`f ∈ L_p(Q_T)`, every `g` and every `v ∈ W^{1,2}_p(Q_T)` with `Bv − g ∈ W̊^{0,1}_p(Q_T)` (`v`
carries the initial value `v(0)` and the boundary datum `g`) there is a unique
`u ∈ W^{1,2}_p(Q_T)` with `u_t = Au + f` a.e. in `Q_T`, `Bu − g ∈ W̊^{0,1}_p(Q_T)` and
`u − v ∈ W̊^{1,2}_p(Q_T)` ("`u(0) = v(0)`", Krylov (3)), and
`‖u_t‖ + ‖D²u‖ + ‖Du‖ + ‖u‖ ≤ N(‖f‖ + ‖v_t‖ + ‖D²v‖ + ‖Dv‖ + ‖v‖)` (Krylov (4)). -/
theorem parabolic_obliqueRobin_ivp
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
    ∃ N : ℝ≥0, ∀ f : ℝ × (Fin d → ℝ) → ℂ,
      MemLp f p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) →
      ∀ g : ℝ × (Fin d → ℝ) → ℂ, ∀ v vt vx vxx,
        IsW12pSobolev p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) v vt vx vxx →
        IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
          (fun z => ∑ i, (β i z : ℂ) * vx i z + (γ z : ℂ) * v z - g z) →
        ∃ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux uxx ∧
          (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
            ut z = ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
              (c z : ℂ) * u z + f z) ∧
          IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
            (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) ∧
          IsW12pZeroInitial p Ω T (u - v) (ut - vt) (ux - vx) (uxx - vxx) ∧
          eLpNorm ut p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (hessNorm uxx) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (gradNorm ux) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm u p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤
            (N : ℝ≥0∞) * (eLpNorm f p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm vt p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (hessNorm vxx) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (gradNorm vx) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm v p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}))) ∧
          ∀ u' ut' ux' uxx',
            IsW12pSobolev p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u' ut' ux' uxx' →
            (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
              ut' z = ∑ i, ∑ j, (a z i j : ℂ) * uxx' i j z + ∑ i, (b i z : ℂ) * ux' i z +
                (c z : ℂ) * u' z + f z) →
            IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
              (fun z => ∑ i, (β i z : ℂ) * ux' i z + (γ z : ℂ) * u' z - g z) →
            IsW12pZeroInitial p Ω T (u' - v) (ut' - vt) (ux' - vx) (uxx' - vxx) →
            u' =ᵐ[volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})] u :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.parabolic_obliqueRobin_ivp
      d hd hp hp' hΩ hκ hK hδ hθ a b c β γ ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas
      hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hobl T hT
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.ParabolicOblique

end
-- FROZEN_ANCHOR_SUFFIX_END
