/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.Proof.LamLou_1_2_8

/-!
# Local maximum principle up to a Neumann boundary (Lam–Lou, Corollary 1.2.8)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Corollary
1.2.8 (p. 13). In the book: let `u ∈ W^{2,1}_{N+1}(Ω_T)` satisfy `u_t − Δu + b^i D_i u + c u ≤ f`
in `Ω_T` in the strong sense and the Neumann condition `n_i D_i u = 0` on `SΩ_T` in the
classical sense. Then for any `p > 0` and `t_0 ∈ (0, T)` there is a constant `C`, depending only
on `p`, the domain `Ω_T` and bounds of the coefficients, with
`sup_{Ω×(t_0,T]} u ≤ C [‖u⁺‖_{L^p(Ω_T)} + ‖f‖_{L^{N+1}(Ω_T)}]`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_cor_1_2_8`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Corollary 1.2.8, p. 13.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set MeasureTheory TauCeti.PDE

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Corollary 1.2.8** (p. 13). `Ω` as in §1.1, `T > 0`. `C` is chosen after `p`, `t_0`
and a bound `Λ` of `|b|`, `|c|`, uniformly in `b`, `c`, `f`, `u`; `C` depends on `t_0` (a
reading: the printed order "for any `p > 0` and `t_0 ∈ (0, T)`, there is a constant `C`"
already lets `C` depend on `t_0`, and it must as `t_0 → 0`). Operator: `a = I`,
coefficients `−b`, `−c` in the convention `u_t − a^{ij} D_{ij} u − b^i D_i u − c u`; `b`, `c`
continuous on `Ω̄_T` (standing assumption). Neumann condition in the classical sense: `B u = 0`
with `p = n = −inwardUnitNormal Ω`, `p^0 = 0` (Definition 1.1.1(2), `u ∈ C^{1,0}(Ω̄_T)`). `sup` is
the essential supremum; the right side is in `[0, ∞]`. The content is the
case of a finite right side; if `f` has no a.e.-measurable representative, then `eLpNorm f = ∞`
and the inequality is trivially true for that `f`. No measurability hypothesis is added: the
measurable function `f' = u_t − Δu + b^i D_i u + c u` (in `L^{N+1}`) also satisfies the inequality,
and the statement applied to `f'` gives a finite bound for every admissible `u`. -/
theorem lamlou_cor_1_2_8 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {T : ℝ} (hT : 0 < T) (p : ℝ) (hp : 0 < p) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Ioo 0 T) (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      ContinuousOn b (closure Ω ×ˢ Icc 0 T) → ContinuousOn c (closure Ω ×ˢ Icc 0 T) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      IsParabolicStrongSubsolution ((N : ℝ) + 1) (Ω ×ˢ Ioc 0 T) (fun _ => 1) (fun X => -b X)
        (fun X => -c X) f u →
      IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T)
        (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u →
      IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T)
        (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u →
      ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc t₀ T)),
        ENNReal.ofReal (u X) ≤ ENNReal.ofReal C *
          (eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p)
              (volume.restrict (Ω ×ˢ Ioc 0 T)) +
            eLpNorm f (ENNReal.ofReal ((N : ℝ) + 1)) (volume.restrict (Ω ×ˢ Ioc 0 T))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_cor_1_2_8 hΩ hT p hp t₀ ht₀ Λ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
