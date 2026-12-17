/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Krylov–Safonov theory for strong solutions (Gilbarg–Trudinger §§9.7–9.8)

Statements of D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second
Order*, 2nd ed., §9.7 (the local maximum principle) and §9.8 (the weak Harnack inequality, the
Hölder estimate and the Harnack inequality of Krylov and Safonov), for strong solutions
`u ∈ W^{2,n}(Ω)` of `Lu = aⁱʲDᵢⱼu + bⁱDᵢu + cu` with lower-order terms, under the standing
setting (9.47) of GT: `L` strictly elliptic with constant `λ > 0`, bounded coefficients, and
`Λ/λ ≤ γ`, `(|b|/λ)², |c|/λ ≤ ν`. Each constant depends only on `n`, `γ` and an upper bound
`K ≥ νR²` (and on `p` in 9.20, 9.21), as in GT.

The three definitions below are, name for name and body for body, the definitions of the
library ReactionDiffusionLib; Comparator checks that they are identical to the ones the proofs
use. Lebesgue measure on `ℝⁿ = EuclideanSpace ℝ (Fin n)` is `volume`.

Conventions used throughout (GT p. 150, p. 219): pointwise relations involving weak derivatives
hold almost everywhere; `sup`/`inf` over a ball are essential suprema/infima (for the continuous
representative of `u ∈ W^{2,n}`, GT Cor. 7.11, these are the pointwise ones); quantities that
may be infinite are compared in `[0, ∞]`. Deviations from the printed text: `n ≥ 1` (GT assumes
`n ≥ 2`); `Ω` is any open set (GT: a domain); symmetry and measurability of the coefficients
are not assumed. In Corollary 9.24, `k̄` is read as `λ⁻¹‖f − cu‖_{n;B₀}`: the normalisation
`λ = 1` of GT's proof (p. 246, "replacing `L, f` by `L/λ, f/λ`") made explicit.
-/

@[expose] public section

namespace ReactionDiffusionLib.GilbargTrudinger

open MeasureTheory
open scoped ENNReal

/-- `u ∈ W^{2,p}(Ω)` (GT §7.5, p. 153) with weak derivatives (7.16) `Dᵢu = Du i` and
`Dᵢⱼu = D2u i j`: `1 ≤ p`; `u`, every `Du i` and every `D2u i j` lie in `L^p(Ω)`; for every
`φ ∈ C₀¹(Ω)`, `∫_Ω φ Dᵢu = −∫_Ω u Dᵢφ`; and for every `φ ∈ C₀²(Ω)`, `∫_Ω φ Dᵢⱼu = ∫_Ω u Dᵢⱼφ`.
A test function is a `C^k` function on `ℝⁿ` with compact support contained in `Ω`. -/
def HasW2pWeakDerivs {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  1 ≤ p ∧ MemLp u p (volume.restrict Ω) ∧ (∀ i, MemLp (Du i) p (volume.restrict Ω)) ∧
    (∀ i j, MemLp (D2u i j) p (volume.restrict Ω)) ∧
    (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → ∀ i,
        ∫ x in Ω, φ x * Du i x =
          -∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → ∀ i j,
        ∫ x in Ω, φ x * D2u i j x =
          ∫ x in Ω, u x *
            iteratedFDeriv ℝ 2 φ x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

/-- The operator (9.1) of GT (p. 219), `Lu = aⁱʲ Dᵢⱼ u + bⁱ Dᵢ u + c u`, evaluated at `x` with the
weak derivatives `Dᵢ u = Du i`, `Dᵢⱼ u = D2u i j`. -/
def strongOp {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c u : EuclideanSpace ℝ (Fin n) → ℝ) (Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, ∑ j, a x i j * D2u i j x + ∑ i, b x i * Du i x + c x * u x

/-- The standing setting (9.47) of GT §9.7 (p. 244): `L` is strictly elliptic in `Ω` with
constant `lam > 0` (`lam |ξ|² ≤ aⁱʲξᵢξⱼ`), has bounded coefficients in `Ω`, and `Λ/λ ≤ γ`,
`(|b|/λ)² ≤ ν`, `|c|/λ ≤ ν` in `Ω`. The eigenvalues `λ(x) ≤ Λ(x)` of `[aⁱʲ(x)]` are encoded by
any pointwise ellipticity bounds `l ≤ L` (for symmetric `[aⁱʲ(x)]` this is equivalent). -/
def Condition947 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (lam γ ν : ℝ) : Prop :=
  0 < lam ∧
    (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) ∧
    (∃ K : ℝ, ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K) ∧
    ∀ x ∈ Ω, ∃ l L : ℝ, 0 < l ∧
      (∀ ξ : EuclideanSpace ℝ (Fin n),
        l * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
          ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ L * ‖ξ‖ ^ 2) ∧
      L / l ≤ γ ∧ (‖b x‖ / l) ^ 2 ≤ ν ∧ |c x| / l ≤ ν

end ReactionDiffusionLib.GilbargTrudinger

namespace KrylovSafonov

open MeasureTheory Metric ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal

/-- **GT Theorem 9.20** (local maximum principle, p. 244). Let `u ∈ W^{2,n}(Ω)` and `Lu ≥ f`
with `f ∈ Lⁿ(Ω)`. For any ball `B = B_{2R}(y) ⊂ Ω` and `p > 0`,
`sup_{B_R(y)} u ≤ C{((1/|B|) ∫_B (u⁺)^p)^{1/p} + (R/λ)‖f‖_{Lⁿ(B)}}`, `C = C(n, γ, νR², p)`. -/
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
              ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) := by
  sorry

/-- **GT Corollary 9.21** (p. 246). If `Lu ≤ f` (resp. `Lu = f`), `f ∈ Lⁿ(Ω)`, then for any ball
`B = B_{2R}(y) ⊂ Ω` and `p > 0`, `sup_{B_R(y)} (−u)` (resp. `sup_{B_R(y)} |u|`) is at most
`C{((1/|B|) ∫_B (u⁻)^p)^{1/p} + (R/λ)‖f‖_{Lⁿ(B)}}` (resp. with `|u|^p`), `C = C(n, γ, νR², p)`. -/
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
              ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) := by
  sorry

/-- **GT (9.51)** (p. 246), the mean value inequality: `u(y) ≤ (C/Rⁿ) ∫_{B_R(y)} u` if `Lu ≥ 0`
and `u ≥ 0` in `B_R(y)`, `C = C(n, γ, νR²)`; `u ∈ W^{2,n}(B_R(y))` is continuous there. -/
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
        u y ≤ C / R ^ n * ∫ x in ball y R, u x := by
  sorry

/-- **GT Theorem 9.22** (weak Harnack inequality, p. 246). Let `u ∈ W^{2,n}(Ω)`, `Lu ≤ f`,
`f ∈ Lⁿ(Ω)`, and `u ≥ 0` in `B = B_{2R}(y) ⊂ Ω`. Then
`((1/|B_R|) ∫_{B_R} u^p)^{1/p} ≤ C(inf_{B_R} u + (R/λ)‖f‖_{Lⁿ(B)})`, `p, C` positive constants
depending only on `n, γ, νR²`. -/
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
                ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) := by
  sorry

/-- **GT Lemma 9.23** (p. 248), with `K_r(z) = {x | ∀ i, |xᵢ − zᵢ| < r}` the open cube of side
`2r`. Let `w ∈ L¹(K₀)`, `Γ_k = {x ∈ K₀ | w(x) ≤ k}`, `0 < δ < 1`, `C > 0`, and suppose
`sup_{K₀ ∩ K_{3r}(z)} (w − k) ≤ C` whenever `K_r(z) ⊂ K₀` and `|Γ_k ∩ K_r(z)| ≥ δ|K_r(z)|`. Then
`sup_{K₀} (w − k) ≤ C(1 + log(|Γ_k|/|K₀|)/log δ)` for every `k` with `|Γ_k| > 0` (if
`|Γ_k| = 0` the printed bound is `+∞`). -/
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
          Real.log δ) := by
  sorry

/-- **GT Corollary 9.24** (Krylov–Safonov Hölder estimate, p. 250). Let `u ∈ W^{2,n}(Ω)`,
`Lu = f`. For any ball `B₀ = B_{R₀}(y) ⊂ Ω` and `R ≤ R₀`,
`osc_{B_R(y)} u ≤ C (R/R₀)^α (osc_{B₀} u + R₀ k̄)`, `k̄ = λ⁻¹‖f − cu‖_{n;B₀}`, with positive
`C, α` depending only on `n, γ, νR₀²`. `osc_{B₀} u` enters through any a.e. bounds
`m ≤ u ≤ M` on `B₀`; `osc_{B_R(y)} u ≤ X` is stated as `u(x) − u(x') ≤ X` for a.e. `x, x'`. -/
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
              eLpNorm (fun z ↦ f z - c z * u z) n (volume.restrict (ball y R₀))) := by
  sorry

/-- **GT Corollary 9.25** (Krylov–Safonov Harnack inequality, p. 250). Let `u ∈ W^{2,n}(Ω)`
satisfy `Lu = 0`, `u ≥ 0` in `Ω`. Then for any ball `B_{2R}(y) ⊂ Ω`,
`sup_{B_R(y)} u ≤ C inf_{B_R(y)} u` with `C = C(n, γ, νR²)`. -/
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
          u x ≤ C * u x' := by
  sorry

end KrylovSafonov

end
