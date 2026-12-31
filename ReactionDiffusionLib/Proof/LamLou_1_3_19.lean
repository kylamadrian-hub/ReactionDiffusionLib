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
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.PoincareSmooth
import ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit.Limit

/-!
# Provider of Lam–Lou, Proposition 1.3.19

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_prop_1_3_19`.
Exports `ReactionDiffusionLib.Proof.lamlou_prop_1_3_19` with exactly the type of that statement.

Proof (Lam–Lou, p. 26).
* (1.49) by integrating the equation and testing it against `φ_1` (Green's identity with zero
  flux), (1.50) from Proposition 1.3.16 at `p^0 = 0`, (1.51) from the Poincaré–Wirtinger
  inequality: `Internal.ParamDependence.prop_1_3_19_first_two`.
* `φ_1 → 1`, with the normalization `sup_Ω φ_1 = 1` of the proof: `u = φ_1 − ⨍φ_1` has
  `∫_Ω u² ≤ C/d`, the Neumann `W^{2,q}` estimate makes `u → 0` in `W^{2,q}(Ω)`, and the Sobolev
  imbedding into `C¹(Ω̄)` together with `sup_Ω φ_1 = 1` gives `φ_1 → 1` in `C¹`:
  `Internal.EigenfunctionLimit.third_conjunct`.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (1.37), p. 20;
  Proposition 1.3.19, p. 26.
-/

public section

namespace ReactionDiffusionLib.Proof

open Filter MeasureTheory TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
  ReactionDiffusionLib.LamLou
open scoped NNReal ENNReal Topology

/-- **Lam–Lou, Proposition 1.3.19** (provider). For the Neumann problem (1.37) (`p^0 ≡ 0`):
(1.49) `− max_{Ω̄} c ≤ μ_1 ≤ −(1/|Ω|) ∫_Ω c`; (1.50) `μ_1 → − max_{Ω̄} c` as `d → 0+`;
(1.51) `μ_1 → −(1/|Ω|) ∫_Ω c` as `d → ∞`; and, as `d → ∞`, `φ_1 → 1` weakly in `W^{2,p}(Ω)`
and strongly in `C^1(Ω̄)` (normalization `sup_Ω φ_1 = 1`). -/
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
      TendstoUniformlyOn (fun d => fderiv ℝ (φ1 d)) (fun _ => 0) atTop Ω := by
  obtain ⟨h1, h2⟩ := Internal.ParamDependence.prop_1_3_19_first_two hΩ hα hα1 hc
  exact ⟨h1, h2, fun μ1 φ1 hμ1 hφ1 hpos hsup =>
    Internal.EigenfunctionLimit.third_conjunct hΩ hα hc (h2 μ1 hμ1).2 hφ1 hpos hsup⟩

end ReactionDiffusionLib.Proof

end
