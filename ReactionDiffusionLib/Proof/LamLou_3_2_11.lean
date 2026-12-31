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
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.SmallDiffusionLimit

/-!
# Provider of the small-diffusion limit with varying coefficients (Lam–Lou, Cor 3.2.11)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_cor_3_2_11`. Exports
`ReactionDiffusionLib.Proof.lamlou_cor_3_2_11` with exactly the type of that statement.

Proof: `LamLou.Internal.Ch03Sys.sys_cor_3_2_11`, from the uniform lower and upper bounds
`sys_lower_bound`, `sys_upper_bound`; uniformity in the coupling replaces the monotone envelopes
of (3.18).

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Corollary 3.2.11, p. 68.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou
open Filter Topology TauCeti.PDE

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_cor_3_2_11`. -/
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
  LamLou.Internal.Ch03Sys.sys_cor_3_2_11 hΩ hd_pos hd hc hcoop hcstar hlam1 hΛ hM

end ReactionDiffusionLib.Proof

end
