/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
import Mathlib.Topology.Instances.Matrix
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup
import ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.Local
import ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.Morrey
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.StrongMax.InteriorPositivity

/-!
# Interior regularity of strong solutions in the setting of Lam–Lou, §1.3

In the standing setting of Lam–Lou, Chapter 1 (`IsObliqueEllipticSetting`), with `aⁱʲ, bⁱ, c`
`α`-Hölder in `Ω` (`0 < α < 1`), every strong solution `ψ` of `Lψ = μψ`, `Bψ = 0`
(`IsObliqueStrongSolution`, `ψ ∈ ∩_{1<q<∞} W^{2,q}(Ω)`) is of class `C²` in `Ω`: "so that the
principal eigenfunction `φ ∈ C^{2+α}(Ω̄)` thanks to the Schauder theory" (Lam–Lou, p. 19), in its
interior form (Gilbarg–Trudinger, Theorem 9.19).

Proof: `ψ` is `C¹` in `Ω` with `Dψ` the weak gradient, `Dψ` is `α`-Hölder on compact subsets of
`Ω` by Morrey's inequality (`exists_holderOnWith_Du_of_lt_one`), and on every ball `B_R(x₀)` with
`B̄_R(x₀) ⊆ Ω` the local statement `contDiffAt_of_local` applies.

## Main statements

* `contDiffOn_of_isObliqueStrongSolution`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, p. 19.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, Theorems 7.17 and 9.19.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.InteriorRegularity

open MeasureTheory Metric Set Filter Topology ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal NNReal

/-- **Interior `C²` regularity of strong eigenfunctions** (Lam–Lou, p. 19; Gilbarg–Trudinger,
Theorem 9.19). In the standing setting with `α`-Hölder coefficients `aⁱʲ, bⁱ, c` (`0 < α < 1`),
every strong solution of `Lψ = μψ`, `Bψ = 0` is of class `C²` in `Ω`. -/
theorem contDiffOn_of_isObliqueStrongSolution {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (ha : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K α (fun x => a x i j) Ω)
    (hb : ∃ K : ℝ≥0, HolderOnWith K α b Ω) (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω) (μ : ℝ) :
    ∀ ψ, IsObliqueStrongSolution Ω a b c p p0 ψ (fun x => μ * ψ x) → ContDiffOn ℝ 2 ψ Ω := by
  intro ψ hψ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact (contDiffOn_const (c := ψ 0)).congr fun x _ => by rw [Subsingleton.elim x 0]
  obtain ⟨hψc, Dψ, D2ψ, hW, hDc, hL, -⟩ := hψ
  obtain ⟨hdom, ha_c, hb_c, hc_c, ⟨lam0, hlam0, hell⟩, -, -⟩ := hset
  have hΩo : IsOpen Ω := hdom.isOpen
  have hDcΩ : ∀ i, ContinuousOn (Dψ i) Ω := fun i => (hDc i).mono subset_closure
  have hC1 : ContDiffOn ℝ 1 ψ Ω := (PrincipalEigen.contDiffOn_of_hasW2pWeakDerivs hΩo
    (hW 2 (by norm_num) (by norm_num)) (hψc.mono subset_closure) hDcΩ).1
  intro x₀ hx₀
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩo x₀ hx₀
  have hR : 0 < ε / 2 := by positivity
  have hcl : closedBall x₀ (ε / 2) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hεΩ
  have hBΩ : ball x₀ (ε / 2) ⊆ Ω := ball_subset_closedBall.trans hcl
  have hclB : closure (ball x₀ (ε / 2)) ⊆ closure Ω := closure_mono hBΩ
  have hK : IsCompact (closedBall x₀ (ε / 2)) := isCompact_closedBall x₀ _
  have hclΩ : closedBall x₀ (ε / 2) ⊆ closure Ω := hcl.trans subset_closure
  have hbdd : ∀ g : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn g (closure Ω) →
      ∃ A, ∀ x ∈ ball x₀ (ε / 2), |g x| ≤ A := fun g hg => by
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hg.mono hclΩ)
    exact ⟨A, fun x hx => by rw [← Real.norm_eq_abs]; exact hA x (ball_subset_closedBall hx)⟩
  have haH : ∀ i j, IsBddHolderOn α (ball x₀ (ε / 2)) fun x => a x i j := fun i j => by
    obtain ⟨A, hA⟩ := hbdd (fun x => a x i j)
      ((continuous_id.matrix_elem i j).comp_continuousOn ha_c)
    obtain ⟨K, hK'⟩ := ha i j
    exact IsBddHolderOn.of_bound hA (hK'.mono hBΩ)
  have hcH : IsBddHolderOn α (ball x₀ (ε / 2)) c := by
    obtain ⟨A, hA⟩ := hbdd c hc_c
    obtain ⟨K, hK'⟩ := hc
    exact IsBddHolderOn.of_bound hA (hK'.mono hBΩ)
  obtain ⟨Kb, hKb⟩ := hK.exists_bound_of_continuousOn (hb_c.mono hclΩ)
  obtain ⟨Hb, hHb⟩ := hb
  have hp1 : (1 : ℝ≥0∞) < ((N + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_of_le hN
  have hWB : HasW2pWeakDerivs (ball x₀ (ε / 2)) N ψ Dψ D2ψ :=
    StrongMax.hasW2pWeakDerivs_of_le
      (ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono'
        (hW ((N + 1 : ℕ) : ℝ≥0∞) hp1 (ENNReal.natCast_lt_top _)) hBΩ)
      measure_ball_lt_top.ne (by exact_mod_cast hN) (by exact_mod_cast Nat.le_succ N)
  have hDψH : ∀ i, IsBddHolderOn α (ball x₀ (ε / 2)) (Dψ i) := fun i => by
    obtain ⟨A, hA⟩ := hbdd (Dψ i) (hDc i)
    obtain ⟨C, hC⟩ := exists_holderOnWith_Du_of_lt_one hN hΩo hW hDcΩ hK hcl hα hα1 i
    exact IsBddHolderOn.of_bound hA (hC.mono ball_subset_closedBall)
  have hL' : ∀ᵐ x ∂(volume.restrict (ball x₀ (ε / 2))),
      -strongOp a b c ψ Dψ D2ψ x = μ * ψ x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBΩ hL] with x hx
    exact hx
  exact contDiffAt_of_local hN hα hα1 hR hlam0 (fun x hx => hell x (hBΩ hx)) haH
    (fun x hx => hKb x (ball_subset_closedBall hx)) (hHb.mono hBΩ) hcH hWB (hψc.mono hclB)
    (fun i => (hDc i).mono hclB) (isBddHolderOn_ball_of_contDiffOn hΩo hcl hC1 hα1.le) hDψH
    hL'

end ReactionDiffusionLib.LamLou.Internal.InteriorRegularity
