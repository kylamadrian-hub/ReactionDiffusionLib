/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenStrictSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongStrictSupersolution

/-!
# Provider of Lam–Lou, Remark 1.3.11, second and third sentences

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_1_3_11_ii`. Exports
`ReactionDiffusionLib.Proof.lamlou_rem_1_3_11_ii` with exactly the type of that statement.

Proof (Lam–Lou, p. 19): if `μ_1 > 0`, the principal eigenfunction `φ_1 > 0` satisfies
`L φ_1 = μ_1 φ_1 > 0` a.e. in `Ω` and `B φ_1 = 0` on `∂Ω`, so it is a strict positive
supersolution in the strong sense. If `μ_1 ≤ 0`, the same `φ_1` has `L φ_1 = μ_1 φ_1 ≤ 0`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 1.3.11, p. 19.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou TauCeti.PDE

/-- **Lam–Lou, Remark 1.3.11, second and third sentences** (provider). -/
theorem lamlou_rem_1_3_11_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b c p p0 μ1) :
    ((¬ ∃ w : EuclideanSpace ℝ (Fin N) → ℝ,
        (ContinuousOn w (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < w x) ∧
          IsObliqueGenStrictSupersolution Ω Ω a b c p p0 0 w) ∨
        ((∀ x ∈ Ω, 0 < w x) ∧ IsObliqueStrongStrictSupersolution Ω a b c p p0 0 w)) →
      μ1 ≤ 0) ∧
    (μ1 ≤ 0 → ∃ φ1 : EuclideanSpace ℝ (Fin N) → ℝ,
      IsObliqueStrongSolution Ω a b c p p0 φ1 (fun x => μ1 * φ1 x) ∧
        (∀ x ∈ closure Ω, 0 < φ1 x) ∧ ∀ x ∈ Ω, μ1 * φ1 x ≤ 0) := by
  obtain ⟨φ1, hφ1, hpos, -⟩ := hμ1
  refine ⟨fun hno ↦ ?_, fun hμ ↦ ⟨φ1, hφ1, hpos, fun x hx ↦
    mul_nonpos_of_nonpos_of_nonneg hμ (hpos x (subset_closure hx)).le⟩⟩
  by_contra hμ
  replace hμ := not_le.mp hμ
  apply hno
  obtain ⟨hcont, Dφ, D2φ, hW, hDcont, hae, hB⟩ := hφ1
  refine ⟨φ1, Or.inr ⟨fun x hx ↦ hpos x (subset_closure hx),
    hcont, Dφ, D2φ, hW, hDcont, ?_, fun x hx ↦ (hB x hx).ge⟩⟩
  have hΩ : MeasurableSet Ω := (isSmoothConnectedDomain_iff.mp hset.1).1.isOpen.measurableSet
  filter_upwards [hae, MeasureTheory.ae_restrict_mem hΩ] with x hx hxΩ
  rw [hx, zero_mul]
  exact mul_pos hμ (hpos x (subset_closure hxΩ))

end ReactionDiffusionLib.Proof

end
