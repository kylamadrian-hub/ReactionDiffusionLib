/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Thm9_20
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Cor9_21
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Eq9_51
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Thm9_22
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Lemma9_23
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Cor9_24
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Cor9_25

/-!
# Krylov–Safonov theory (Gilbarg–Trudinger §§9.7–9.8): proofs

Each theorem of `Palomar.KrylovSafonov.Challenge` is the sealed theorem of the same name in
`ReactionDiffusionLib.GilbargTrudinger`. The definitions `HasW2pWeakDerivs`, `strongOp` and
`Condition947` are imported from the library unchanged; Comparator checks that they are
identical to the Challenge's.
-/

public section

namespace KrylovSafonov

open MeasureTheory Metric ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal

theorem gt_thm_9_20 {n : ℕ} (hn : 0 < n) (γ K p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), f x ≤ strongOp a b c u Du D2u x) →
        MemLp f n (volume.restrict Ω) →
        ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K →
        ∀ᵐ x ∂(volume.restrict (ball y R)),
          ENNReal.ofReal (u x) ≤ ENNReal.ofReal C *
            (((volume (ball y (2 * R)))⁻¹ *
                ∫⁻ z in ball y (2 * R), ENNReal.ofReal (u z) ^ p) ^ p⁻¹ +
              ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) :=
  ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_20 hn γ K p hp

theorem gt_cor_9_21 {n : ℕ} (hn : 0 < n) (γ K p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x ≤ f x) →
        MemLp f n (volume.restrict Ω) →
        ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K →
        ∀ᵐ x ∂(volume.restrict (ball y R)),
          ENNReal.ofReal (-u x) ≤ ENNReal.ofReal C *
            (((volume (ball y (2 * R)))⁻¹ *
                ∫⁻ z in ball y (2 * R), ENNReal.ofReal (-u z) ^ p) ^ p⁻¹ +
              ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R))))) ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x = f x) →
        MemLp f n (volume.restrict Ω) →
        ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K →
        ∀ᵐ x ∂(volume.restrict (ball y R)),
          ENNReal.ofReal |u x| ≤ ENNReal.ofReal C *
            (((volume (ball y (2 * R)))⁻¹ *
                ∫⁻ z in ball y (2 * R), ENNReal.ofReal |u z| ^ p) ^ p⁻¹ +
              ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) :=
  ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_21 hn γ K p hp

theorem gt_eq_9_51 {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        0 < R → Condition947 (ball y R) a b c lam γ ν →
        HasW2pWeakDerivs (ball y R) n u Du D2u → ContinuousOn u (ball y R) →
        (∀ᵐ x ∂(volume.restrict (ball y R)), 0 ≤ strongOp a b c u Du D2u x) →
        (∀ᵐ x ∂(volume.restrict (ball y R)), 0 ≤ u x) →
        ν * R ^ 2 ≤ K →
        u y ≤ C / R ^ n * ∫ x in ball y R, u x :=
  ReactionDiffusionLib.GilbargTrudinger.gt_eq_9_51 hn γ K

theorem gt_thm_9_22 {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x ≤ f x) →
        MemLp f n (volume.restrict Ω) →
        ball y (2 * R) ⊆ Ω → (∀ᵐ x ∂(volume.restrict (ball y (2 * R))), 0 ≤ u x) →
        ν * R ^ 2 ≤ K →
        ∀ᵐ x' ∂(volume.restrict (ball y R)),
          ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal (u z) ^ p) ^ p⁻¹ ≤
            ENNReal.ofReal C *
              (ENNReal.ofReal (u x') +
                ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) :=
  ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_22 hn γ K

theorem gt_lemma_9_23 {n : ℕ} {z₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IntegrableOn w {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀})
    {δ C : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C)
    (h957 : ∀ (k : ℝ) (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < r} ⊆
          {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀} →
        ENNReal.ofReal δ * volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < r} ≤
            volume ({x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k} ∩
              {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < r}) →
          ∀ᵐ x ∂(volume.restrict
              ({x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀} ∩
                {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < 3 * r})),
            w x - k ≤ C)
    (k : ℝ)
    (hk : 0 < volume {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k}) :
    ∀ᵐ x ∂(volume.restrict {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀}),
      w x - k ≤ C * (1 +
        Real.log
            ((volume {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k}).toReal /
              (volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀}).toReal) /
          Real.log δ) :=
  ReactionDiffusionLib.GilbargTrudinger.gt_lemma_9_23 hr₀ hw hδ hδ1 hC h957 k hk

theorem gt_cor_9_24 {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R₀ R m M : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x = f x) →
        ball y R₀ ⊆ Ω → R ≤ R₀ → ν * R₀ ^ 2 ≤ K →
        (∀ᵐ x ∂(volume.restrict (ball y R₀)), m ≤ u x ∧ u x ≤ M) →
        ∀ᵐ x' ∂(volume.restrict (ball y R)), ∀ᵐ x ∂(volume.restrict (ball y R)),
          ENNReal.ofReal (u x - u x') ≤ ENNReal.ofReal (C * (R / R₀) ^ α) *
            (ENNReal.ofReal (M - m) + ENNReal.ofReal (R₀ / lam) *
              eLpNorm (fun z ↦ f z - c z * u z) n (volume.restrict (ball y R₀))) :=
  ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_24 hn γ K

theorem gt_cor_9_25 {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x = 0) →
        (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u x) →
        ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K →
        ∀ᵐ x' ∂(volume.restrict (ball y R)), ∀ᵐ x ∂(volume.restrict (ball y R)),
          u x ≤ C * u x' :=
  ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_25 hn γ K

end KrylovSafonov

end
