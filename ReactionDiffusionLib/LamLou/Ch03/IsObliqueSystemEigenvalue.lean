/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution

/-!
# Eigenvalues of the cooperative elliptic system (3.11) (Lam–Lou, §3.2.1)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
3.2.4 (p. 63): the elliptic eigenvalue problem (3.11) `L_k φ_k = c_{kℓ} φ_ℓ + λ φ_k` in `Ω`,
`B_k φ_k = 0` on `∂Ω` (`k = 1, …, K`, summation over `ℓ`), with time-independent coefficients,
`L_k = −a_k^{ij} D_{ij} − b_k^j D_j` and `B_k = p_k^i D_i + p_k^0` (§3.1, p. 59).

## Main definitions

* `ReactionDiffusionLib.LamLou.IsObliqueSystemEigenvalue`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1,
  p. 59; (3.11), Theorems 3.2.4–3.2.5, pp. 63–64.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, (3.11) (p. 63).** `μ ∈ ℂ` is an eigenvalue of the system
`L_k φ_k = ∑_ℓ c_{kℓ} φ_ℓ + μ φ_k` in `Ω`, `B_k φ_k = 0` on `∂Ω`, `k = 1, …, K` (components
indexed by `Fin K`; `C x k ℓ = c_{kℓ}(x)`): there is a complex eigenfunction `φ = u + i v ≢ 0`
(`u k x ≠ 0` or `v k x ≠ 0` for some `k` and `x ∈ Ω`) whose components are strong solutions
(`IsObliqueStrongSolution`, eigenfunctions in `∩_{p>1} W^{2,p}(Ω)` as on p. 33, with the
operator `L_k`, which has no zero-order term, `c = 0`) of
`L_k u_k = ∑_ℓ c_{kℓ} u_ℓ + (Re μ) u_k − (Im μ) v_k` and
`L_k v_k = ∑_ℓ c_{kℓ} v_ℓ + (Im μ) u_k + (Re μ) v_k`, with `B_k u_k = B_k v_k = 0`. -/
def IsObliqueSystemEigenvalue {N K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ)
    (p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (μ : ℂ) : Prop :=
  ∃ u v : Fin K → EuclideanSpace ℝ (Fin N) → ℝ, (∃ k, ∃ x ∈ Ω, u k x ≠ 0 ∨ v k x ≠ 0) ∧
    ∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (u k)
        (fun x => ∑ l, C x k l * u l x + (μ.re * u k x - μ.im * v k x)) ∧
      IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (v k)
        (fun x => ∑ l, C x k l * v l x + (μ.im * u k x + μ.re * v k x))

end ReactionDiffusionLib.LamLou

end
