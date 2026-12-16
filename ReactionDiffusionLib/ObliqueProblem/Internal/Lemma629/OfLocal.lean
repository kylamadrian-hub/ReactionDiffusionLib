/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Defs
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Absorb

/-!
# Gilbarg–Trudinger Lemma 6.29 from the local estimate

The statement of `gt_lemma_6_29` (copied verbatim) follows from the local frozen-coefficient
estimate `Lemma629.LocalEst` by the weighted assembly `Lemma629.assembly`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.lemma_6_29_of_localEst`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set TauCeti.PDE
open scoped NNReal

/-- **GT Lemma 6.29 from the local estimate.** The conclusion is the body of the statement
of `gt_lemma_6_29` (copied verbatim). -/
theorem lemma_6_29_of_localEst
    {m : ℕ} {α : ℝ≥0} (hα1 : α < 1) {lam Lam κ d : ℝ} (hL : LocalEst m α lam Lam κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}
        {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
        {c u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {β : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))}
        {γ φ : EuclideanSpace ℝ (Fin m) → ℝ}
        {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
        {M₀ Mφ Mf : ℝ},
        let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
          fun x' ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)
        let δ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
          fun x ↦ Metric.infDist x (frontier Ω \ ι '' T)
        IsOpen Ω → Bornology.IsBounded Ω → Metric.diam Ω = d →
        Ω ⊆ {x | 0 < x (Fin.last m)} →
        IsOpen T → ι '' T ⊆ frontier Ω →
        (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ a x i j) Ω) →
        (∀ i, (∀ x ∈ Ω, |b x i| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ b x i) Ω) →
        ((∀ x ∈ Ω, |c x| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α c Ω) →
        ContDiffOn ℝ 1 β T →
        (∀ i, (∀ x' ∈ T, |β x' i| ≤ Lam) ∧
          ∀ j, (∀ x' ∈ T, |fderiv ℝ (fun y ↦ β y i) x' (EuclideanSpace.single j 1)| ≤ Lam) ∧
            HolderOnWith Lam.toNNReal α
              (fun x' ↦ fderiv ℝ (fun y ↦ β y i) x' (EuclideanSpace.single j 1)) T) →
        ContDiffOn ℝ 1 γ T → (∀ x' ∈ T, |γ x'| ≤ Lam) →
        (∀ j, (∀ x' ∈ T, |fderiv ℝ γ x' (EuclideanSpace.single j 1)| ≤ Lam) ∧
          HolderOnWith Lam.toNNReal α (fun x' ↦ fderiv ℝ γ x' (EuclideanSpace.single j 1)) T) →
        (∀ x' ∈ T, κ ≤ |β x' (Fin.last m)|) →
        0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
        ContinuousOn u (Ω ∪ ι '' T) → ContDiffOn ℝ 2 u Ω →
        (∀ K ⊆ Ω ∪ ι '' T, IsCompact K →
          ∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) (K ∩ Ω)) →
        ContinuousOn Du (Ω ∪ ι '' T) → EqOn Du (fderiv ℝ u) Ω →
        (∀ x ∈ Ω, |u x| ≤ M₀) →
        ContDiffOn ℝ 1 φ T → (∀ x' ∈ T, |φ x'| ≤ Mφ) →
        (∀ j, (∀ x' ∈ T, |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
          HolderOnWith Mφ.toNNReal α (fun x' ↦ fderiv ℝ φ x' (EuclideanSpace.single j 1)) T) →
        (∀ x' ∈ T, γ x' * u (ι x') + Du (ι x') (β x') = φ x') →
        (∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω →
        (∀ i, ∀ x ∈ Ω,
          δ x * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ C * (M₀ + Mφ + Mf)) ∧
          ∀ i j,
            (∀ x ∈ Ω, δ x ^ 2 * |iteratedFDeriv ℝ 2 u x
                ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ C * (M₀ + Mφ + Mf)) ∧
              ∀ x ∈ Ω, ∀ y ∈ Ω,
                min (δ x) (δ y) ^ (2 + (α : ℝ)) *
                    |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
                      - iteratedFDeriv ℝ 2 u y
                        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
                  C * (M₀ + Mφ + Mf) * dist x y ^ (α : ℝ) :=
  by
  obtain ⟨C, hC, H⟩ := assembly hL hα1 d
  refine ⟨C, hC, ?_⟩
  intro Ω T a b c u β γ φ Du M₀ Mφ Mf ι δ hΩo hΩb hdiam hΩH hTo hTf hell ha hb hc hβ1 hβ hγ1
    hγ0 hγ hκ' hM₀ hMφ hMf hcu hu hD2 hcDu hDu hu0 hφ1 hφ0 hφ hbc hf0 hfH
  exact H ⟨hΩo, hΩb, hΩH, hTo, hTf, hell, ha, hb, hc, hβ1, hβ, hγ1, hγ0, hγ, hκ', hM₀, hMφ,
    hMf, hcu, hu, hD2, hcDu, hDu, hu0, hφ1, hφ0, hφ, hbc, hf0, hfH⟩ hdiam

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
