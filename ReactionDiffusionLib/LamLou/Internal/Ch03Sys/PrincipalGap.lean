/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsObliqueSystemPrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Eigen
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Gap
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.DimZero
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Principal
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Monotone
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.SysRealPart
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.SysImagBound

/-!
# Principal eigenvalue of cooperative elliptic systems, strong form (Lam–Lou, Theorem 3.2.5)

Lam–Lou, Theorem 3.2.5 (p. 64): if `inf_Ω c_{kℓ} > 0` for `k ≠ ℓ`, the elliptic eigenvalue problem
(3.11) has a principal eigenvalue `λ₁`: (1) real and simple, (2) `λ₁ < inf_{λ ≠ λ₁} Re λ`,
(3) with a positive eigenfunction, (4) the only eigenvalue with a nonnegative eigenfunction.

Items 1, 3, 4 and `λ₁ ≤ Re μ` are `sys_exists_principal` (resolvent route). Item 2, read as a
uniform spectral gap (some `δ > 0` with `λ₁ + δ ≤ Re μ` for `μ ≠ λ₁`), follows from the abstract
`PrincipalEigen.exists_uniform_gap_of_resolvent` for `T = (𝓛 + k₀)⁻¹` on `C(Ω̄)^K`, with the
Krein–Rutman gap of the strongly positive compact `T` (`exists_principal_of_resolvent`) and the two
PDE inputs: an eigenvalue with `Re μ ≤ λ₁` equals `λ₁` (`sys_eq_of_re_le`), and eigenvalues in a
vertical strip have bounded imaginary parts (`sys_exists_im_bound`). The book's semigroup route
(`e^{−λ₁t} > |e^{−λt}|`) is not used.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Sys.sys_uniform_gap`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Sys.sys_thm_3_2_5`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorems
  1.3.4, 1.3.6 and 3.2.5, pp. 13–18, 64.
-/

public section

open Set

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
  {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}

/-- **Lam–Lou, Theorem 3.2.5, item 2** (uniform spectral gap): if `inf_Ω c_{kℓ} > 0` for `k ≠ ℓ`
and `λ₁` has a positive eigenfunction and `λ₁ ≤ Re μ` for every eigenvalue `μ` of (3.11), then
some `δ > 0` has `λ₁ + δ ≤ Re μ` for every eigenvalue `μ ≠ λ₁`. -/
theorem sys_uniform_gap (hK : 1 ≤ K)
    (hset : ∀ k, IsObliqueEllipticSetting Ω (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : NNReal, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : NNReal, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ω, ε ≤ C x k l) {lam1 : ℝ}
    {φ1 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    (heq : ∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ1 k)
      (fun x => ∑ l, C x k l * φ1 l x + lam1 * φ1 k x))
    (hpos : ∀ k, ∀ x ∈ closure Ω, 0 < φ1 k x)
    (hweak : ∀ μ : ℂ, IsSysEigenvalue Ω a b C p p0 μ → lam1 ≤ μ.re) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℂ, IsSysEigenvalue Ω a b C p p0 μ → μ ≠ (lam1 : ℂ) →
      lam1 + δ ≤ μ.re := by
  have hj₀ := hset ⟨0, hK⟩
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp (setting_isCompact_closure hj₀)
  have hΩo := setting_isOpen hj₀
  obtain ⟨x₀, hx₀⟩ := (setting_isConnected hj₀).nonempty
  obtain ⟨hco, hirr⟩ := irreducible_of_inf_pos ⟨x₀, hx₀⟩ hcoop
  have hCpos : ∀ k l, k ≠ l → ∀ x ∈ Ω, 0 < C x k l := fun k l hkl x hx => by
    obtain ⟨ε, hε, h⟩ := hcoop k l hkl
    exact hε.trans_le (h x hx)
  obtain ⟨R⟩ := exists_sysResolvent_of_pos hK hset hp hp0 hC hco
  have : Nontrivial (Fin K → C(closure Ω, ℝ)) := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero
    (congrArg (fun F : Fin K → C(closure Ω, ℝ) => F ⟨0, hK⟩ ⟨x₀, subset_closure hx₀⟩) h)⟩⟩
  obtain ⟨-, -, -, ε, hε, hgap⟩ := exists_principal_of_resolvent isSolidCone_sysCone
    (R.compact R.k₀ le_rfl) (R.strongly_pos hirr R.k₀ le_rfl) R.k₀
  have hwp : IsSysWeakPrincipal Ω a b C p p0 lam1 :=
    ⟨⟨φ1, ⟨⟨0, hK⟩, x₀, hx₀, (hpos _ x₀ (subset_closure hx₀)).ne'⟩,
      fun j x hx => (hpos j x hx).le, heq⟩, hweak⟩
  obtain ⟨hlk, hr⟩ := R.gelfandRadius_eq hΩo (by omega) hwp R.k₀ le_rfl
  have hiff := R.isSysEigenvalue_iff hΩo (le_refl R.k₀)
  obtain ⟨M, hM⟩ := sys_exists_im_bound hK hset hC hp hp0 lam1 (lam1 + 1)
  obtain ⟨δ, hδ, hδgap⟩ := exists_uniform_gap_of_resolvent (R.compact R.k₀ le_rfl) hlk hε
    (fun μ u v hμ hne => by
      have h1 := hgap μ u v hμ (by rw [hr, inv_inv, add_sub_cancel_right]; exact hne)
      rwa [hr] at h1)
    (fun μ u v hμ hle => sys_eq_of_re_le hset hC hCpos heq hpos ((hiff μ).2 ⟨u, v, hμ⟩) hle)
    ⟨M, fun μ u v hμ h1 h2 => hM μ ((hiff μ).2 ⟨u, v, hμ⟩) h1.le h2⟩
  refine ⟨δ, hδ, fun μ hμ hne => ?_⟩
  obtain ⟨U, V, hUV⟩ := (hiff μ).1 hμ
  exact hδgap μ U V hUV hne

/-- **Lam–Lou, Theorem 3.2.5** (strong form, items 1–4): under the hypotheses of
`lamlou_thm_3_2_5`, `λ₁` is a principal eigenvalue in the sense of
`IsObliqueSystemPrincipalEigenvalue`. -/
theorem sys_thm_3_2_5 (hK : 1 ≤ K)
    (hset : ∀ k, IsObliqueEllipticSetting Ω (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : NNReal, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : NNReal, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ω, ε ≤ C x k l) :
    ∃ lam1 : ℝ, IsObliqueSystemPrincipalEigenvalue Ω a b C p p0 lam1 := by
  obtain ⟨lam1, φ1, heq, hpos, hgeom, halg, hweak, huniq⟩ :=
    sys_exists_principal hK hset hC hp hp0 hcoop
  exact ⟨lam1, φ1, heq, hpos, hgeom, halg,
    sys_uniform_gap hK hset hC hp hp0 hcoop heq hpos hweak, huniq⟩

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
