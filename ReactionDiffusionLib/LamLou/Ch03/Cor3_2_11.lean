/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.Order.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch03.IsObliqueSystemWeakPrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch03.IsPerronFrobeniusEigenvalue
import ReactionDiffusionLib.Proof.LamLou_3_2_11

/-!
# Small-diffusion limit with varying coefficients (Lam–Lou, Corollary 3.2.11, p. 68)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Corollary
3.2.11 (p. 68). In the book, in the setting below,
`lim_{n→∞} λ_1(n) = − max_{x∈Ω̄} Λ_1(c^*(x))`, where `Λ_1(c^*(x))` denotes, for each `x ∈ Ω̄`,
the (real) Perron–Frobenius eigenvalue of the matrix `c^*(x) := (c^*_{kℓ}(x))`. The setting
(pp. 67–68): for each `n ∈ ℕ` there are diffusion rates `{d^n_k}_k` and coefficients
`(c^n_{kℓ})_{k,ℓ}` with `c^n_{kℓ} ≥ 0` for `k ≠ ℓ`; `max_k{d^n_k} → 0+` and
`c^n_{kℓ} → c^*_{kℓ}` in `C(Ω̄)` as `n → ∞`; `λ_1(n)` is the principal eigenvalue of (3.17)
`d^n_k Δφ_k + c^n_{kℓ} φ_ℓ + λ_1(n) φ_k = 0` in `Ω`, `n · ∇φ_k = 0` on `∂Ω`, `1 ≤ k ≤ K`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_cor_3_2_11`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.2.2,
  pp. 67–68.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter Topology TauCeti.PDE

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Corollary 3.2.11** (p. 68). In the book, in the setting below,
`lim_{n→∞} λ_1(n) = − max_{x∈Ω̄} Λ_1(c^*(x))`, where `Λ_1(c^*(x))` denotes, for each `x ∈ Ω̄`,
the (real) Perron–Frobenius eigenvalue of the matrix `c^*(x) := (c^*_{kℓ}(x))`. The setting
(pp. 67–68): for each `n ∈ ℕ` there are diffusion rates `{d^n_k}_k` and coefficients
`(c^n_{kℓ})_{k,ℓ}` with `c^n_{kℓ} ≥ 0` for `k ≠ ℓ`; `max_k{d^n_k} → 0+` and
`c^n_{kℓ} → c^*_{kℓ}` in `C(Ω̄)` as `n → ∞`; `λ_1(n)` is the principal eigenvalue of (3.17)
`d^n_k Δφ_k + c^n_{kℓ} φ_ℓ + λ_1(n) φ_k = 0` in `Ω`, `n · ∇φ_k = 0` on `∂Ω`, `1 ≤ k ≤ K`.

Encoding.
* `Ω` a bounded domain with smooth boundary (`IsSmoothConnectedDomain`, §3.1); `d^n_k > 0`;
  `max_k{d^n_k} → 0+` as `d^n → 0` in `ℝ^K`.
* `c^n_{kℓ} ∈ C(Ω̄)` with `c^n_{kℓ} ≥ 0` in `Ω` for `k ≠ ℓ`; "`c^n_{kℓ} → c^*_{kℓ}` in `C(Ω̄)`" as
  uniform convergence on `Ω̄` for every `k, ℓ` (then `c^*_{kℓ} ∈ C(Ω̄)`).
* (3.17) is (3.11) with `L_k = −d^n_k Δ` (`a_k = d^n_k I`, `b_k = 0`) and the Neumann operator
  `B_k = n · ∇` (`p_k = n = −inwardUnitNormal Ω`, `p_k^0 = 0`), as in
  `lamlou_prop_1_3_19`. "The principal eigenvalue `λ_1(n)`": any `lam1 : ℕ → ℝ` with
  `IsObliqueSystemWeakPrincipalEigenvalue` at every `n` (the sense of Theorem 3.2.4, as in
  `lamlou_thm_3_2_8`; unique).
* `Λ_1(c^*(x))` and `max_{x∈Ω̄}` as in `lamlou_thm_3_2_8` (`IsPerronFrobeniusEigenvalue`,
  `IsLUB`). -/
theorem lamlou_cor_3_2_11 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {d : ℕ → Fin K → ℝ} (hd_pos : ∀ n k, 0 < d n k)
    (hd : Tendsto d atTop (𝓝 0)) {c : ℕ → EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}
    {cstar : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}
    (hc : ∀ n, ContinuousOn (c n) (closure Ω))
    (hcoop : ∀ n k l, k ≠ l → ∀ x ∈ Ω, 0 ≤ c n x k l)
    (hcstar : ∀ k l, TendstoUniformlyOn (fun n x => c n x k l) (fun x => cstar x k l) atTop
      (closure Ω))
    {lam1 : ℕ → ℝ}
    (hlam1 : ∀ n, IsObliqueSystemWeakPrincipalEigenvalue Ω
      (fun k _ => d n k • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (c n)
      (fun _ x => -inwardUnitNormal Ω x) 0 (lam1 n))
    {Λ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΛ : ∀ x ∈ closure Ω, IsPerronFrobeniusEigenvalue (cstar x) (Λ x)) {M : ℝ}
    (hM : IsLUB (Λ '' closure Ω) M) :
    Tendsto lam1 atTop (𝓝 (-M)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_cor_3_2_11 hΩ hd_pos hd hc hcoop hcstar hlam1 hΛ hM
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
