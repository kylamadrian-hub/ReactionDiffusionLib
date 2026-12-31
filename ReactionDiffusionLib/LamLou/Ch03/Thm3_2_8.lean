/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.Basic
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsObliqueSystemWeakPrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch03.IsPerronFrobeniusEigenvalue
import ReactionDiffusionLib.Proof.LamLou_3_2_8

/-!
# Small-diffusion limit of the principal eigenvalue of cooperative systems (Lam–Lou, Thm 3.2.8)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 3.2.8
(p. 65). In the book: if `c_{kℓ} ≥ 0` for `k ≠ ℓ`, the principal eigenvalue `λ_1` of (3.13)
satisfies (3.14) `lim_{max{d_k}→0} λ_1 = − max_{x∈Ω̄} Λ_1(c(x))`, with `Λ_1(c(x))` the
Perron–Frobenius eigenvalue of the matrix `c(x) := (c_{kℓ}(x))` for each `x ∈ Ω̄`. Here (3.13) is
`−d_k Δφ_k = c_{kℓ} φ_ℓ + λ φ_k` in `Ω`, `B_k φ_k = 0` on `∂Ω` ((3.11) with `L_k = −d_k Δ`).

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_8`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1, p. 59;
  §3.2.2, pp. 65–67.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter Topology
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 3.2.8** (p. 65). In the book: if `c_{kℓ} ≥ 0` for `k ≠ ℓ`, the principal
eigenvalue `λ_1` of (3.13) satisfies (3.14) `lim_{max{d_k}→0} λ_1 = − max_{x∈Ω̄} Λ_1(c(x))`, with
`Λ_1(c(x))` the Perron–Frobenius eigenvalue of the matrix `c(x) := (c_{kℓ}(x))` for each `x ∈ Ω̄`.
Here (3.13) is `−d_k Δφ_k = c_{kℓ} φ_ℓ + λ φ_k` in `Ω`, `B_k φ_k = 0` on `∂Ω` (p. 65: "we set
`L_k = −d_k Δ`, then (3.11) becomes (3.13)").

Encoding.
* Standing setting of §3.1, time-independent, for each `k`: `IsObliqueEllipticSetting` with
  `a = I`, `b = 0`, `c = 0` (domain, `p_k · n > 0`, `p_k^0 ≥ 0` on `∂Ω`; the operator
  `−d_k Δ` is uniformly elliptic for every `d_k > 0`); `c_{kℓ} ∈ C(Ω̄)`, `c_{kℓ} ≥ 0` in `Ω`
  for `k ≠ ℓ`.
* `p_k`, `p_k^0` Lipschitz on `∂Ω`, as in `lamlou_thm_3_2_4`, which gives the
  principal eigenvalue (as in `ReactionDiffusionLib.LamLou.lamlou_thm_1_3_6`).
* "The principal eigenvalue `λ_1` of (3.13)" as a function of `d = (d_k) ∈ (0, ∞)^K`: any
  `lam1 : (Fin K → ℝ) → ℝ` with `IsObliqueSystemWeakPrincipalEigenvalue` (the sense of
  Theorem 3.2.4; it determines `λ_1(d)` uniquely) at every `d` with all `d_k > 0`, for the
  operators `L_k = −d_k Δ` (`a_k = d_k I`, `b_k = 0`).
* `max{d_k} → 0` is the filter `𝓝[(0, ∞)^K] 0` on `ℝ^K` (for positive `d`, `max_k d_k → 0` iff
  `d → 0`).
* `Λ_1(c(x))`: any `Λ : Ω̄ → ℝ` with `IsPerronFrobeniusEigenvalue (c(x)) (Λ x)` for `x ∈ Ω̄`
  (exists and is unique by Theorem 3.2.6, as `c_{kℓ} ≥ 0` on `Ω̄` for `k ≠ ℓ` by continuity).
* `max_{x∈Ω̄} Λ_1(c(x))` is any `M` with `IsLUB (Λ '' Ω̄) M` (no `sSup`); the maximum exists
  (`Λ_1` is continuous on cooperative matrices, `Ω̄` compact) and equals this least upper bound.
-/
theorem lamlou_thm_3_2_8 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}
    (hset : ∀ k, IsObliqueEllipticSetting Ω (fun _ => 1) 0 (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∀ x ∈ Ω, 0 ≤ C x k l) {lam1 : (Fin K → ℝ) → ℝ}
    (hlam1 : ∀ d : Fin K → ℝ, (∀ k, 0 < d k) →
      IsObliqueSystemWeakPrincipalEigenvalue Ω
        (fun k _ => d k • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 C p p0 (lam1 d))
    {Λ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΛ : ∀ x ∈ closure Ω, IsPerronFrobeniusEigenvalue (C x) (Λ x)) {M : ℝ}
    (hM : IsLUB (Λ '' closure Ω) M) :
    Tendsto lam1 (𝓝[{d | ∀ k, 0 < d k}] 0) (𝓝 (-M)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_3_2_8 hset hC hp hp0 hcoop hlam1 hΛ hM
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
