/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.Internal.Frontier.LipschitzMul
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
public import ReactionDiffusionLib.ParabolicOblique.GradNorm
public import ReactionDiffusionLib.EllipticOblique.IsW1pSobolevOn

/-!
# The frontier corollary from the main elliptic oblique/Robin theorem

`EllipticOblique.Internal.MainStatement` is the statement of
`ReactionDiffusionLib.EllipticOblique.elliptic_obliqueRobin_W2p` (copied from its type), and
`EllipticOblique.Internal.of_frontier_of_main` derives from it the statement of
`ReactionDiffusionLib.EllipticOblique.elliptic_obliqueRobin_W2p_of_frontier` (with the same
binders and conclusion). The statement files themselves are not imported.

Proof: apply the main theorem to the McShane extensions `(β̂, γ̂)` of `(β, γ)` from `∂Ω`. For
two Lipschitz extensions `(β', γ')`, `(β'', γ'')` that agree on `∂Ω`,
`B''u − g = (B'u − g) + Σ (β''_i − β'_i) D_iu + (γ'' − γ') u`, and the last two terms lie in
`W̊^1_p(Ω)` by Lemma E (`isW1pZeroOn_lipschitzOn_mul_of_isW2pSobolevOn`), so the boundary
condition does not depend on the extension (`isW1pZeroOn_boundary_transfer`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Section 9.3 (Theorem 9.3.5, Exercises 9.3.6–9.3.7).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, §6.7,
  §7.5.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Internal

open MeasureTheory Filter Topology Set Metric TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped NNReal ENNReal

/-- The boundary condition `B u − g ∈ W̊^1_p(Ω)` does not depend on the Lipschitz extension of
the boundary coefficients from `∂Ω`. -/
theorem isW1pZeroOn_boundary_transfer {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩu : Ω ≠ univ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {u : EuclideanSpace ℝ (Fin d) → ℂ} {Du : Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    {D2u : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : IsW2pSobolevOn p Ω u Du D2u)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} {β₁ β₂ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {γ₁ γ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hβ₁ : ∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |β₁ i x - β₁ i y| ≤ L * dist x y)
    (hβ₂ : ∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |β₂ i x - β₂ i y| ≤ L * dist x y)
    (hγ₁ : ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ₁ x - γ₁ y| ≤ L * dist x y)
    (hγ₂ : ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ₂ x - γ₂ y| ≤ L * dist x y)
    (heq : ∀ x ∈ frontier Ω, (∀ i, β₂ i x = β₁ i x) ∧ γ₂ x = γ₁ x)
    (h1 : IsW1pZeroOn p Ω (fun x => ∑ i, (β₁ i x : ℂ) * Du i x + (γ₁ x : ℂ) * u x - g x)) :
    IsW1pZeroOn p Ω (fun x => ∑ i, (β₂ i x : ℂ) * Du i x + (γ₂ x : ℂ) * u x - g x) := by
  have hdiff : ∀ {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ},
      (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |f₁ x - f₁ y| ≤ L * dist x y) →
      (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |f₂ x - f₂ y| ≤ L * dist x y) →
      ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        |(f₂ x - f₁ x) - (f₂ y - f₁ y)| ≤ L * dist x y := by
    rintro f₁ f₂ ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
    refine ⟨L₂ + L₁, fun x hx y hy => ?_⟩
    have h := abs_sub (f₂ x - f₂ y) (f₁ x - f₁ y)
    calc |(f₂ x - f₁ x) - (f₂ y - f₁ y)| = |(f₂ x - f₂ y) - (f₁ x - f₁ y)| := by ring_nf
      _ ≤ L₂ * dist x y + L₁ * dist x y := h.trans (add_le_add (hL₂ x hx y hy) (hL₁ x hx y hy))
      _ = ((L₂ + L₁ : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
  have hβd : ∀ i, IsW1pZeroOn p Ω (fun x => ((β₂ i x - β₁ i x : ℝ) : ℂ) * Du i x) := fun i => by
    obtain ⟨L, hL⟩ := hdiff (hβ₁ i) (hβ₂ i)
    exact (isW1pZeroOn_lipschitzOn_mul_of_isW2pSobolevOn hΩ hΩb hΩu hp1 hp
      (φ := fun x => β₂ i x - β₁ i x) hL (fun x hx => by simp [(heq x hx).1 i]) hu).2 i
  have hγd : IsW1pZeroOn p Ω (fun x => ((γ₂ x - γ₁ x : ℝ) : ℂ) * u x) := by
    obtain ⟨L, hL⟩ := hdiff hγ₁ hγ₂
    exact (isW1pZeroOn_lipschitzOn_mul_of_isW2pSobolevOn hΩ hΩb hΩu hp1 hp
      (φ := fun x => γ₂ x - γ₁ x) hL (fun x hx => by simp [(heq x hx).2]) hu).1
  have hsum := IsW1pZeroOn.add hp1 h1 (IsW1pZeroOn.add hp1
    (isW1pZeroOn_finsetSum hp1 Finset.univ fun i _ => hβd i) hγd)
  refine (congrArg (IsW1pZeroOn p Ω) ?_).mp hsum
  funext x
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- The statement of `ReactionDiffusionLib.EllipticOblique.elliptic_obliqueRobin_W2p`, copied
from its type. -/
def MainStatement : Prop :=
  ∀ (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (_hp : 1 < p) (_hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (_hΩ : IsC11Domain hd Ω)
    {κ K δ : ℝ} (_hκ : 0 < κ ∧ κ < 1) (_hK : 0 ≤ K) (_hδ : 0 < δ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (_ha_symm : ∀ x ∈ Ω, ∀ i j, a x i j = a x j i)
    (_ha_ell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (_ha_cont : ContinuousOn a (closure Ω))
    (_hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict Ω))
    (_hb_bdd : ∀ i, ∀ x ∈ Ω, |b i x| ≤ K)
    (_hc_meas : AEMeasurable c (volume.restrict Ω))
    (_hc_bdd : ∀ x ∈ Ω, |c x| ≤ K)
    (_hβ_lip : ∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i x - β i y| ≤ L * dist x y)
    (_hγ_lip : ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ x - γ y| ≤ L * dist x y)
    (_hobl : ∀ x ∈ frontier Ω, δ ≤ |∑ i, β i x * c1OutwardNormal hd Ω x i|),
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
                ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Ω))

/-- **The frontier corollary from the main theorem.** The conclusion is the statement of
`ReactionDiffusionLib.EllipticOblique.elliptic_obliqueRobin_W2p_of_frontier`. -/
theorem of_frontier_of_main (hmain : MainStatement)
    (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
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
    (hβ_lip : ∀ i, ∃ L : ℝ≥0, ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |β i x - β i y| ≤ L * dist x y)
    (hγ_lip : ∃ L : ℝ≥0, ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |γ x - γ y| ≤ L * dist x y)
    (hobl : ∀ x ∈ frontier Ω, δ ≤ |∑ i, β i x * c1OutwardNormal hd Ω x i|) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ lam : ℝ, lam0 ≤ lam →
      (∀ f : EuclideanSpace ℝ (Fin d) → ℂ, MemLp f p (volume.restrict Ω) →
        ∀ g Dg, IsW1pSobolevOn p Ω g Dg →
          ∃ u Du D2u, IsW2pSobolevOn p Ω u Du D2u ∧
            (∀ᵐ x ∂(volume.restrict Ω),
              ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x + ∑ i, (b i x : ℂ) * Du i x +
                (c x : ℂ) * u x - (lam : ℂ) * u x = f x) ∧
            (∀ (β' : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ' : EuclideanSpace ℝ (Fin d) → ℝ),
              (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
                |β' i x - β' i y| ≤ L * dist x y) →
              (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) →
              (∀ x ∈ frontier Ω, (∀ i, β' i x = β i x) ∧ γ' x = γ x) →
              IsW1pZeroOn p Ω
                (fun x => ∑ i, (β' i x : ℂ) * Du i x + (γ' x : ℂ) * u x - g x)) ∧
            ∀ u' Du' D2u', IsW2pSobolevOn p Ω u' Du' D2u' →
              (∀ᵐ x ∂(volume.restrict Ω),
                ∑ i, ∑ j, (a x i j : ℂ) * D2u' i j x + ∑ i, (b i x : ℂ) * Du' i x +
                  (c x : ℂ) * u' x - (lam : ℂ) * u' x = f x) →
              (∃ (β' : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ' : EuclideanSpace ℝ (Fin d) → ℝ),
                (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
                  |β' i x - β' i y| ≤ L * dist x y) ∧
                (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) ∧
                (∀ x ∈ frontier Ω, (∀ i, β' i x = β i x) ∧ γ' x = γ x) ∧
                IsW1pZeroOn p Ω
                  (fun x => ∑ i, (β' i x : ℂ) * Du' i x + (γ' x : ℂ) * u' x - g x)) →
              u' =ᵐ[volume.restrict Ω] u) ∧
      ∀ u Du D2u, IsW2pSobolevOn p Ω u Du D2u →
        ∀ g Dg, IsW1pSobolevOn p Ω g Dg →
          (∃ (β' : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ' : EuclideanSpace ℝ (Fin d) → ℝ),
            (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
              |β' i x - β' i y| ≤ L * dist x y) ∧
            (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) ∧
            (∀ x ∈ frontier Ω, (∀ i, β' i x = β i x) ∧ γ' x = γ x) ∧
            IsW1pZeroOn p Ω
              (fun x => ∑ i, (β' i x : ℂ) * Du i x + (γ' x : ℂ) * u x - g x)) →
          eLpNorm (hessNorm D2u) p (volume.restrict Ω) +
              ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm Du) p (volume.restrict Ω) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω) ≤
            (N : ℝ≥0∞) *
              (eLpNorm (fun x => ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x +
                  ∑ i, (b i x : ℂ) * Du i x + (c x : ℂ) * u x - (lam : ℂ) * u x) p
                  (volume.restrict Ω) +
                eLpNorm (gradNorm Dg) p (volume.restrict Ω) +
                ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Ω)) := by
  have hΩo : IsOpen Ω := ((isC11Domain_iff hd Ω).1 hΩ).1
  have hΩb : Bornology.IsBounded Ω := ((isC11Domain_iff hd Ω).1 hΩ).2.1
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hΩu : Ω ≠ univ := fun h => NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin d))
    (h ▸ hΩb)
  have hp1 : 1 ≤ p := hp.le
  have hpt : p ≠ ∞ := hp'.ne
  -- McShane extensions of `β`, `γ` from `∂Ω`
  choose Lβ hLβ using hβ_lip
  obtain ⟨Lγ, hLγ⟩ := hγ_lip
  have hβext : ∀ i, ∃ e : EuclideanSpace ℝ (Fin d) → ℝ, LipschitzWith (Lβ i) e ∧
      EqOn (β i) e (frontier Ω) := fun i =>
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq]; exact hLβ i x hx y hy).extend_real
  choose βh hβh hβheq using hβext
  obtain ⟨γh, hγh, hγheq⟩ := (LipschitzOnWith.of_dist_le_mul (K := Lγ) (s := frontier Ω)
    (f := γ) fun x hx y hy => by rw [Real.dist_eq]; exact hLγ x hx y hy).extend_real
  have hβhL : ∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |βh i x - βh i y| ≤ L * dist x y := fun i =>
    ⟨Lβ i, fun x _ y _ => by rw [← Real.dist_eq]; exact (hβh i).dist_le_mul x y⟩
  have hγhL : ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γh x - γh y| ≤ L * dist x y :=
    ⟨Lγ, fun x _ y _ => by rw [← Real.dist_eq]; exact hγh.dist_le_mul x y⟩
  have hobl' : ∀ x ∈ frontier Ω, δ ≤ |∑ i, βh i x * c1OutwardNormal hd Ω x i| := fun x hx => by
    have : ∀ i, βh i x = β i x := fun i => (hβheq i hx).symm
    simpa only [this] using hobl x hx
  obtain ⟨lam0, hlam0, N, hN⟩ := hmain d hd hp hp' hΩ hκ hK hδ a b c βh γh ha_symm ha_ell
    ha_cont hb_meas hb_bdd hc_meas hc_bdd hβhL hγhL hobl'
  -- transfer of the boundary condition between admissible extensions
  have hto : ∀ {u Du D2u} (_ : IsW2pSobolevOn p Ω u Du D2u) (g : EuclideanSpace ℝ (Fin d) → ℂ)
      (β' : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ' : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |β' i x - β' i y| ≤ L * dist x y) →
      (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) →
      (∀ x ∈ frontier Ω, (∀ i, β' i x = β i x) ∧ γ' x = γ x) →
      (IsW1pZeroOn p Ω (fun x => ∑ i, (βh i x : ℂ) * Du i x + (γh x : ℂ) * u x - g x) ↔
        IsW1pZeroOn p Ω (fun x => ∑ i, (β' i x : ℂ) * Du i x + (γ' x : ℂ) * u x - g x)) := by
    intro u Du D2u hu g β' γ' hβ' hγ' hfr
    have hfr1 : ∀ x ∈ frontier Ω, (∀ i, β' i x = βh i x) ∧ γ' x = γh x := fun x hx =>
      ⟨fun i => ((hfr x hx).1 i).trans (hβheq i hx), (hfr x hx).2.trans (hγheq hx)⟩
    have hfr2 : ∀ x ∈ frontier Ω, (∀ i, βh i x = β' i x) ∧ γh x = γ' x := fun x hx =>
      ⟨fun i => ((hfr1 x hx).1 i).symm, (hfr1 x hx).2.symm⟩
    exact ⟨isW1pZeroOn_boundary_transfer hΩo hΩb hΩu hp1 hpt hu hβhL hβ' hγhL hγ' hfr1,
      isW1pZeroOn_boundary_transfer hΩo hΩb hΩu hp1 hpt hu hβ' hβhL hγ' hγhL hfr2⟩
  refine ⟨lam0, hlam0, N, fun lam hlam => ?_⟩
  obtain ⟨hi, hii⟩ := hN lam hlam
  refine ⟨fun f hf g Dg hg => ?_, fun u Du D2u hu g Dg hg hex => ?_⟩
  · obtain ⟨u, Du, D2u, hu, heq, hbc, huniq⟩ := hi f hf g Dg hg
    refine ⟨u, Du, D2u, hu, heq, fun β' γ' hβ' hγ' hfr => (hto hu g β' γ' hβ' hγ' hfr).1 hbc,
      fun u' Du' D2u' hu' heq' hex => ?_⟩
    obtain ⟨β', γ', hβ', hγ', hfr, hbc'⟩ := hex
    exact huniq u' Du' D2u' hu' heq' ((hto hu' g β' γ' hβ' hγ' hfr).2 hbc')
  · obtain ⟨β', γ', hβ', hγ', hfr, hbc'⟩ := hex
    exact hii u Du D2u hu g Dg hg ((hto hu g β' γ' hβ' hγ' hfr).2 hbc')

end ReactionDiffusionLib.EllipticOblique.Internal

end
