/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_1_3_19

/-!
# Bounds and limits of the Neumann principal eigenvalue (Lam–Lou, Proposition 1.3.19)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Proposition
1.3.19 (p. 26). In the book: for the principal eigenvalue `μ_1` and positive eigenfunction
`φ_1` of (1.37) with `p^0 ≡ 0`, (1.49) `− max_{Ω̄} c ≤ μ_1 ≤ −(1/|Ω|) ∫_Ω c`; moreover (1.50)
`lim_{d→0+} μ_1 = − max_{Ω̄} c`, (1.51) `lim_{d→∞} μ_1 = −(1/|Ω|) ∫_Ω c`, and `φ_1 → 1` as
`d → ∞`, weakly in `W^{2,p}(Ω)` and strongly in `C^1(Ω̄)`. In the proof (p. 26) `φ_1` is
normalized by `sup_Ω φ_1 = 1`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_prop_1_3_19`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (1.37), p. 20;
  Proposition 1.3.19, p. 26.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter MeasureTheory TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal ENNReal Topology

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Proposition 1.3.19** (p. 26). In the book: for the principal eigenvalue `μ_1` and
positive eigenfunction `φ_1` of (1.37) with `p^0 ≡ 0`, (1.49)
`− max_{Ω̄} c ≤ μ_1 ≤ −(1/|Ω|) ∫_Ω c`; moreover (1.50) `lim_{d→0+} μ_1 = − max_{Ω̄} c`,
(1.51) `lim_{d→∞} μ_1 = −(1/|Ω|) ∫_Ω c`, and `φ_1 → 1` as `d → ∞`, weakly in `W^{2,p}(Ω)` and
strongly in `C^1(Ω̄)`.

Encoding.
* (1.37) with `p^0 ≡ 0` (the Neumann problem): `Ω` a bounded domain with smooth boundary;
  `a = d I`, `b = 0`, `p = n = −inwardUnitNormal Ω`, `p^0 = 0`; `c ∈ C^α(Ω̄)` (`α`-Hölder on `Ω`),
  `0 < α < 1`.
* `max_{Ω̄} c = sSup (c '' Ω)` (as in `lamlou_prop_1_3_16`); `(1/|Ω|) ∫_Ω c` is the average
  `⨍ x in Ω, c x` (`0 < |Ω| < ∞`, `c` bounded and continuous on `Ω`: no junk value).
* (1.49) for every `d > 0` and every principal eigenvalue `μ` at this `d`; (1.50), (1.51) for every
  function `μ_1 : ℝ → ℝ` with `μ_1(d)` principal for every `d > 0` (`d → 0+` is `𝓝[>] 0`,
  `d → ∞` is `atTop`).
* Convergence of `φ_1`: `φ_1(d)` is a positive eigenfunction for `μ_1(d)`, normalized
  by `sup_Ω φ_1(d) = 1` (the normalization of the proof). "Weakly in `W^{2,p}(Ω)`" for every
  `1 < p < ∞`: for all weak derivatives `Dφ_1(d)`, `D²φ_1(d)` (`HasW2pWeakDerivs`) and every
  `g ∈ L^{p'}(Ω)`, `1/p + 1/p' = 1`, `∫ φ_1(d) g → ∫ g`, `∫ D_iφ_1(d) g → 0`,
  `∫ D_{ij}φ_1(d) g → 0` (the dual of `W^{2,p}(Ω)` consists of such functionals).
  "Strongly in `C^1(Ω̄)`": `φ_1(d) → 1` uniformly on `Ω̄`, each `φ_1(d)` is `C¹` in `Ω` and
  `Dφ_1(d) → 0` uniformly in `Ω` (equivalently on `Ω̄` for the continuous extensions). -/
theorem lamlou_prop_1_3_19 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {c : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω) :
    (∀ d : ℝ, 0 < d → ∀ μ : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) 0 μ →
        -sSup (c '' Ω) ≤ μ ∧ μ ≤ -⨍ x in Ω, c x) ∧
    (∀ μ1 : ℝ → ℝ, (∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) 0
      (μ1 d)) →
        Tendsto μ1 (𝓝[>] 0) (𝓝 (-sSup (c '' Ω))) ∧
          Tendsto μ1 atTop (𝓝 (-⨍ x in Ω, c x))) ∧
    ∀ (μ1 : ℝ → ℝ) (φ1 : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
        (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) 0
        (μ1 d)) →
      (∀ d : ℝ, 0 < d → IsObliqueStrongSolution Ω
        (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) 0
        (φ1 d) (fun x => μ1 d * φ1 d x)) →
      (∀ d : ℝ, 0 < d → ∀ x ∈ Ω, 0 < φ1 d x) →
      (∀ d : ℝ, 0 < d → sSup (φ1 d '' Ω) = 1) →
      (∀ q : ℝ≥0∞, 1 < q → q < ∞ →
        ∀ (Dφ : ℝ → Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
          (D2φ : ℝ → Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
          (∀ d : ℝ, 0 < d → HasW2pWeakDerivs Ω q (φ1 d) (Dφ d) (D2φ d)) →
          ∀ q' : ℝ≥0∞, q⁻¹ + q'⁻¹ = 1 → ∀ g : EuclideanSpace ℝ (Fin N) → ℝ,
            MemLp g q' (volume.restrict Ω) →
            Tendsto (fun d => ∫ x in Ω, φ1 d x * g x) atTop (𝓝 (∫ x in Ω, g x)) ∧
              (∀ i, Tendsto (fun d => ∫ x in Ω, Dφ d i x * g x) atTop (𝓝 0)) ∧
              ∀ i j, Tendsto (fun d => ∫ x in Ω, D2φ d i j x * g x) atTop (𝓝 0)) ∧
      TendstoUniformlyOn φ1 (fun _ => 1) atTop (closure Ω) ∧
      (∀ d : ℝ, 0 < d → ContDiffOn ℝ 1 (φ1 d) Ω) ∧
      TendstoUniformlyOn (fun d => fderiv ℝ (φ1 d)) (fun _ => 0) atTop Ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_prop_1_3_19 hΩ hα hα1 hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
