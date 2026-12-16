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
import ReactionDiffusionLib.Proof.ObliqueRobinW12p

/-!
# Parabolic oblique/Robin problem on a bounded `C^{1,1}` domain: `W^{1,2}_p` theory

Our own result, not a book theorem: it extends Krylov, GSM 96, Theorem 4.3.8 (whole space,
`a = a(t)`) and the elliptic oblique theory of Krylov §9.3 to the backward parabolic
oblique/Robin problem `u_t + a^{ij}D_{ij}u + b^iD_iu + cu − λu = f` in `(T, ∞) × Ω`,
`β^iD_iu + γu = g` on `(T, ∞) × ∂Ω`, for `λ ≥ λ₀`, on a bounded `C^{1,1}` domain `Ω`, with
`β`, `γ` Lipschitz in `x` and Hölder of order `θ ∈ (1/2, 1]` in `t`, and uniform obliqueness
`|β·ν| ≥ δ` (as in Gilbarg–Trudinger (6.76)).

## Main statements

* `ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p`.
-/

public section

namespace ReactionDiffusionLib.ParabolicOblique

open MeasureTheory TauCeti.PDE ReactionDiffusionLib.Krylov
open scoped NNReal ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Parabolic oblique/Robin problem on a bounded `C^{1,1}` domain, `W^{1,2}_p` theory (our own
result, not from a book).** Let `d ≥ 1`, `p ∈ (1, ∞)`, `Ω ⊆ ℝ^d` a bounded `C^{1,1}` domain,
`κ ∈ (0, 1)`, `K ≥ 0`, `δ > 0`, `θ ∈ (1/2, 1]`. Let `a = (a^{ij})` be real, symmetric,
`κ`-elliptic and uniformly continuous on `ℝ × Ω`; `b^i`, `c` real, measurable, `|b^i|, |c| ≤ K`
on `ℝ × Ω`; `β = (β^i)` and `γ` real and bounded by `K` on `ℝ × Ω̄`, Lipschitz in `x` uniformly
in `t` and Hölder of order `θ` in `t` uniformly in `x` on `ℝ × Ω̄`, with `|β·ν| ≥ δ` on
`ℝ × ∂Ω` (`ν` the outward unit normal). Then there are `λ₀ > 0` and `N` such that for every
`T ∈ [−∞, ∞)` and `λ ≥ λ₀`, with `Q = (T, ∞) × Ω`,
`Lu := u_t + a^{ij}D_{ij}u + b^iD_iu + cu − λu`, `Bu := β^iD_iu + γu`:
(i) for every `f ∈ L_p(Q)` and `g ∈ G(Q)` there is a unique `u ∈ W^{1,2}_p(Q)` with `Lu = f`
a.e. in `Q` and `Bu − g ∈ W̊^{0,1}_p(Q)`;
(ii) every `u ∈ W^{1,2}_p(Q)` with `Bu − g ∈ W̊^{0,1}_p(Q)` for some `g ∈ G(Q)` satisfies
`‖u_t‖ + ‖D²u‖ + √λ‖Du‖ + λ‖u‖ ≤ N(‖Lu‖ + ‖Dg‖ + √λ‖g‖ + λ^{-1/2}‖g_t‖)` (norms in `L_p(Q)`).

The term `√λ‖Du‖` on the left adds nothing in substance to Krylov's form
`‖u_t‖ + ‖D²u‖ + λ‖u‖`: on the bounded `C^{1,1}` (hence Lipschitz) domain `Ω`, the interpolation
inequality `‖Dv‖_{L_p(Ω)} ≤ ε‖D²v‖_{L_p(Ω)} + Cε⁻¹‖v‖_{L_p(Ω)}` (`0 < ε ≤ ε₀`), applied to
`v = u(t, ·)` with `ε = λ^{-1/2}` and integrated in `t`, gives
`√λ‖Du‖ ≤ ‖D²u‖ + Cλ‖u‖` for `λ ≥ ε₀^{-2}`.

Hypotheses and why:
* `IsC11Domain hd Ω` (`C^{1,1}`): flattening needs `C^{1,1}` so that the flattened
  operator has bounded first-order terms and the normal is Lipschitz.
* `1 < p < ∞`: the range of Krylov T 4.3.8, the base of every half-space model.
* `a` uniformly continuous in `(t, x)`. The half-space model problems are
  reduced to the whole space by a linear change of variables and an even reflection in the
  normal variable; reflection turns a coefficient `a^{1j}(t)`, `j ≠ 1`, into
  `sgn(x^1) a^{1j}(t)`, which is no longer of Krylov's form `a = a(t)`. The proof therefore
  freezes the principal coefficients in both `t` and `x` and uses constant-coefficient
  half-space models only, which needs continuity in `(t, x)`.
* `b`, `c` bounded measurable: lower-order terms, absorbed for `λ ≥ λ₀`.
* `β`, `γ` Lipschitz in `x`: then `Bu ∈ L_p(T, ∞; W¹_p(Ω))` for `u ∈ W^{1,2}_p(Q)`, so the
  boundary condition `Bu − g ∈ W̊^{0,1}_p(Q)` is meaningful; moreover `mh ∈ W̊^{0,1}_p(Q)`
  whenever `h, Dh ∈ L_p(Q)` and
  `m` is measurable, bounded, Lipschitz in `x` and zero on `ℝ × ∂Ω`, which is
  how the changes of variables below act on the boundary condition. Bounded measurable `γ`
  would not suffice for this.
* `β`, `γ` Hölder of order `θ ∈ (1/2, 1]` in `t`: `β` is never frozen (the error
  `(β − β₀)·Du` of freezing it is not in `G`, since its time derivative involves `Du_t`).
  Instead, after flattening the boundary (locally `Ω = {x¹ > 0}`, `β¹ ≥ δ' > 0` after a sign
  change), the change of variables `Φ(t, x) = x + x¹ EV(t, x)`, which preserves the time slices,
  straightens `β` to `e₁` on the boundary: `V = (e₁ − β)/β¹` on `x¹ = 0`, and `E` is a
  mollification in `(t, x′)` at scale `(x¹)²` in time and `x¹` in space. The gauge `e^φ`,
  `φ = x¹ Eγ`, then removes `γ`. The transformed problem has a uniformly continuous principal
  part, boundary condition `D_1v − ĝ ∈ W̊^{0,1}_p` with `ĝ ∈ G`, and bounded drift and
  lower-order terms, which are absorbed for `λ ≥ λ₀`. This is where the Hölder exponent enters:
  `|∂_tΦ| ≤ C(x¹)^{2θ−1}` is bounded for `θ ≥ 1/2`, hence for every `θ ∈ (1/2, 1]`, and so are
  `D²Φ`, `∂_tφ`, `D²φ`. The method also works for `θ = 1/2`, so that case is a candidate for a
  later strengthening. Lipschitz in `t` is the case `θ = 1`.
* `β`, `γ` bounded by `K`: needed separately, because `t` ranges over an unbounded interval.
* `|β·ν| ≥ δ`: uniform obliqueness (the form of Gilbarg–Trudinger (6.76)),
  needed for the straightening above (division by `β¹`) and for the half-space analogue of
  Krylov's Lemma 9.3.4. By continuity of `β` and `ν` the
  sign of `β·ν` is constant on each `ℝ × Γ`, `Γ` a component of `∂Ω`.
* `λ ≥ λ₀`: no sign condition on `c` or `γ`; small `λ` would need a maximum principle.

Encoding choices: the backward equation on `(T, ∞) × Ω` with no condition at `t = T` is
Krylov's form of T 4.3.8 (`T` ranges over `[−∞, ∞)`; zero terminal data on a finite interval
follow by extending `f` by zero, as in Krylov §2.5), so no initial-trace space (`B^{2−2/p}_p`,
compatibility conditions) is needed. Coefficient hypotheses are imposed for all `t ∈ ℝ`, so that
`λ₀` and `N` do not depend on `T`. The regularity of `β`, `γ` is stated with `x, y ∈ Ω̄` in
`EuclideanSpace ℝ (Fin d)` (Euclidean distance) and `(t, WithLp.ofLp x) ∈ ℝ × Ω̄`, which is
exactly `closure (parabolicCyl Ω ⊥)`. `θ` is a theorem argument, equivalent to "there is a
`θ ∈ (1/2, 1]`" since the conclusion does not mention it. `λ₀` and `N` are chosen after the
coefficients; the dependence on
`(d, p, κ, K, δ, θ, Ω, modulus of a, Lipschitz and Hölder constants)` only is not stated. -/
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
                  eLpNorm gt p (volume.restrict (parabolicCyl Ω T))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.parabolic_obliqueRobin_W12p
      d hd hp hp' hΩ hκ hK hδ hθ a b c β γ ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas
      hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hobl
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.ParabolicOblique

end
-- FROZEN_ANCHOR_SUFFIX_END
