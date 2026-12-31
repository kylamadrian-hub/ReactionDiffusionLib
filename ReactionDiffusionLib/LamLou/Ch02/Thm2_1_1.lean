/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_2_1_1

/-!
# Existence of the periodic-parabolic principal eigenvalue (Lam–Lou, Theorem 2.1.1, p. 33)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
2.1.1. In the book: when `a^{ij}, b^i, c, p^i, p^0` are continuous and `T`-periodic, the
periodic-parabolic eigenvalue problem (2.1) `φ_t + L φ = λ φ` in `Ω_T`, `B φ = 0` on `SΩ_T`,
`φ(x, 0) = φ(x, T)` for `x ∈ Ω` has a principal eigenvalue `λ_1`, meaning:
1. `λ_1` is a real, simple eigenvalue of (2.1);
2. `λ_1 < inf_{λ≠λ_1} Re λ`, the infimum over all eigenvalues `λ ≠ λ_1` of (2.1);
3. an eigenfunction for `λ_1` can be taken strictly positive in `Ω̄_T`;
4. every eigenvalue `λ` of (2.1) with a nonnegative eigenfunction equals `λ_1`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_2_1_1`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  2.1.1, pp. 33–34.
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 2.1.1** (pp. 33–34). In the book: when `a^{ij}, b^i, c, p^i, p^0` are
continuous and `T`-periodic, the periodic-parabolic eigenvalue problem (2.1) has a principal
eigenvalue `λ_1`: 1. `λ_1` is a real, simple eigenvalue of (2.1); 2. `λ_1 < inf_{λ≠λ_1} Re λ`
over the other eigenvalues; 3. an eigenfunction for `λ_1` can be taken strictly positive in
`Ω̄_T`; 4. every eigenvalue of (2.1) with a nonnegative eigenfunction equals `λ_1`.

Encoding.
* The standing setting of Chapter 1 (§1.1) is `IsParabolicObliqueSetting` (`a, b, c` continuous
  on `Ω̄_T`, uniform ellipticity, `p^i n_i > 0`, `p^0 ≥ 0`); `T`-periodicity of `a, b, c` on
  `Ω̄ × ℝ` and of `p, p^0` on `∂Ω × ℝ` (with continuity on `Ω̄_T`, this is "continuous and
  `T`-periodic").
* Items 1–4 are `IsPeriodicParabolicPrincipalEigenvalue` (eigenfunctions in the strong sense,
  `∩_{p>1} W^{2,1}_p(Ω_T)`, p. 33; complex eigenvalues through real and imaginary parts; item 2
  for the eigenvalues outside `λ_1 + (2π i / T) ℤ`).
* `p` and `p^0` are assumed Lipschitz in `x` and Hölder of some order `θ ∈ (1/2, 1]` in `t` on
  `∂Ω × ℝ` (the regularity under which the `W^{2,1}_p` theory of oblique problems used in the
  proof, p. 34, "the parabolic `L^p` estimate", is available here, as for
  `ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_ivp`); the book states
  continuity. -/
theorem lamlou_thm_2_1_1 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + T) = a (x, t) ∧ b (x, t + T) = b (x, t) ∧ c (x, t + T) = c (x, t))
    (hpper : ∀ x ∈ frontier Ω, ∀ t : ℝ, p (x, t + T) = p (x, t) ∧ p0 (x, t + T) = p0 (x, t))
    (hp : ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p (x, t) - p (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 (x, t) - p0 (y, s)| ≤ L * (dist x y + |t - s| ^ θ)) :
    ∃ lam1 : ℝ, IsPeriodicParabolicPrincipalEigenvalue Ω T a b c p p0 lam1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_2_1_1 hset hper hpper hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
