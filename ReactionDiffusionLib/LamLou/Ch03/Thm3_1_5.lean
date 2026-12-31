/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySupersolution
import ReactionDiffusionLib.Proof.LamLou_3_1_5

/-!
# Comparison principle for cooperative systems (Lam–Lou, Theorem 3.1.5, p. 61)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Theorem 3.1.5 (p. 61). In the book: if `(u_k)` is a subsolution and `(v_k)` a supersolution of
(3.7) (PDE and BC in the generalized sense, IC in the classical sense), then `u_k ≤ v_k` for
every `k` and every `(x, t) ∈ Ω_T`. Here (3.7) is `(u_k)_t + L_k u_k = f_k(x, t, u)` in `Ω_T`,
`B_k u_k = g(x, t)` on `SΩ_T`, `u_k(x, 0) = u_{k,0}(x)` on `BΩ_T`, with each `f_k(x, t, u)`
assumed nondecreasing in `u_ℓ` for `ℓ ∈ {1, …, K} \ {k}`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_3_1_5`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1,
  pp. 59–62; Definition 1.1.1, pp. 4–5.
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 3.1.5** (p. 61). In the book: if `(u_k)` is a subsolution and `(v_k)` a
supersolution of (3.7) (PDE and BC in the generalized sense, IC in the classical sense), then
`u_k ≤ v_k` for every `k` and every `(x, t) ∈ Ω_T`. Here (3.7) is
`(u_k)_t + L_k u_k = f_k(x, t, u)` in `Ω_T`, `B_k u_k = g(x, t)` on `SΩ_T`,
`u_k(x, 0) = u_{k,0}(x)` on `BΩ_T`, with each `f_k(x, t, u)` assumed nondecreasing in `u_ℓ` for
`ℓ ∈ {1, …, K} \ {k}`.

Encoding.
* Standing setting of §3.1 for each `k` (`IsParabolicObliqueSetting`, `c = 0`).
* `f_k : Ω̄_T × ℝ^K → ℝ` differentiable in `u` with derivative continuous on `Ω̄_T × ℝ^K` (the
  proof, p. 62, uses `D_ℓ f_k`; no regularity is printed), nondecreasing in `u_ℓ` (`ℓ ≠ k`) at every
  point of `Ω_T`. The boundary datum `g` is allowed to depend on `k` (`g_k`; the printed `g` is the
  case of equal data).
* `u_k, v_k ∈ C(Ω̄_T)`; PDE and BC in the generalized sense of Definition 1.1.1(5)–(6) with
  `f(x, t, s, ξ) = f_k(x, t, u(x, t))` (resp. `v`); IC classically:
  `u_k(x, 0) ≤ u_{k,0}(x) ≤ v_k(x, 0)` for `x ∈ Ω` ("`BΩ_T`" read as `Ω × {0}`). Definition 3.1.1
  (pp. 59–60) is the generalized sense of Chapter 1 ("We recall the notion of a generalized
  subsolution, as introduced in Chapter 1"), used through `IsParabolicGenSubsolution` (touching from
  below, `θ ≤ u`, as in Definition 1.1.1(3); the printed "`ũ ≥ u` in `U`" is read as `ũ ≤ u`, the
  Chapter 1 convention) with the above `f` for the `k`-th equation. -/
theorem lamlou_thm_3_1_5 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    {f : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → (Fin K → ℝ) → ℝ}
    (hf_diff : ∀ k, ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, Differentiable ℝ (f k X))
    (hf_C1 : ∀ k, ContinuousOn
      (fun z : (EuclideanSpace ℝ (Fin N) × ℝ) × (Fin K → ℝ) => fderiv ℝ (f k z.1) z.2)
      ((closure Ω ×ˢ Set.Icc 0 T) ×ˢ Set.univ))
    (hf_coop : ∀ k l, l ≠ k → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, ∀ w : Fin K → ℝ,
      Monotone (fun s => f k X (Function.update w l s)))
    {g : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {u0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {u v : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Set.Icc 0 T))
    (hv_cont : ∀ k, ContinuousOn (v k) (closure Ω ×ˢ Set.Icc 0 T))
    (hu : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Set.Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => f k X (fun l => u l X)) (u k))
    (huB : ∀ k, IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p k) (p0 k) (g k) (u k))
    (hv : ∀ k, IsParabolicGenSupersolution (Ω ×ˢ Set.Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => f k X (fun l => v l X)) (v k))
    (hvB : ∀ k, IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p k) (p0 k) (g k) (v k))
    (hu0 : ∀ k, ∀ x ∈ Ω, u k (x, 0) ≤ u0 k x) (hv0 : ∀ k, ∀ x ∈ Ω, u0 k x ≤ v k (x, 0)) :
    ∀ k, ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, u k X ≤ v k X :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_3_1_5
      hset hf_diff hf_C1 hf_coop hu_cont hv_cont hu huB hv hvB hu0 hv0
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
