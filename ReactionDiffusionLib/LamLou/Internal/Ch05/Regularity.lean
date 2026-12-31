/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import ReactionDiffusionLib.LamLou.Internal.Comparison.Equality
import Mathlib.Topology.Instances.Matrix
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup
import ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.Local
import ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.Morrey
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main

/-!
# Strong logistic equilibria are classical

A strong solution `θ ∈ ∩_{q > 1} W^{2,q}(Ω)` (with continuous gradient on `Ω̄`) of
`-aⁱʲDᵢⱼθ - bⁱDᵢθ = θ(m - gθ)` in `Ω`, `Bθ = 0` on `∂Ω`, with `α`-Hölder coefficients, is of class
`C²` in `Ω` (interior Schauder regularity, Gilbarg–Trudinger, Theorem 9.19, as in Lam–Lou, p. 19),
hence a classical solution in the sense of `IsObliqueClassicalSolution`. This connects the
strong limits produced by Lam–Lou, Corollary 1.2.4(2) with the classical
equilibria of `ReactionDiffusionLib.LamLou.Internal.Ch05.Uniqueness`.

The argument is that of
`ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.contDiffOn_of_isObliqueStrongSolution`,
localized: the zeroth-order coefficient `m - gθ` is only known to be `α`-Hölder on balls whose
closure lies in `Ω` (`θ` is `C¹` in `Ω`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05.contDiffOn_of_strong_equilibrium`
* `ReactionDiffusionLib.LamLou.Internal.Ch05.classical_of_strong_equilibrium`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, p. 19 and
  Corollary 1.2.4, p. 11.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, Theorem 9.19.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal.InteriorRegularity
open scoped ENNReal NNReal ContDiff

variable {n : ℕ}

/-- **Interior `C²` regularity of strong logistic equilibria.** In the standing setting with
zeroth-order coefficient `m`, `α`-Hölder `aⁱʲ, bⁱ, m, g` (`0 < α < 1`) and `g ∈ C(Ω̄)`, a strong
solution of `-aⁱʲDᵢⱼθ - bⁱDᵢθ - (m - gθ)θ = 0`, `Bθ = 0` is of class `C²` in `Ω`. -/
theorem contDiffOn_of_strong_equilibrium {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p p0)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (ha : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K α (fun x => a x i j) Ω)
    (hb : ∃ K : ℝ≥0, HolderOnWith K α b Ω) (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    {g θ : EuclideanSpace ℝ (Fin n) → ℝ} (hg_c : ContinuousOn g (closure Ω))
    (hg : ∃ K : ℝ≥0, HolderOnWith K α g Ω)
    (hθ : IsObliqueStrongSolution Ω a b (fun x => m x - g x * θ x) p p0 θ (fun x => 0 * θ x)) :
    ContDiffOn ℝ 2 θ Ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hN
  · exact (contDiffOn_const (c := θ 0)).congr fun x _ => by rw [Subsingleton.elim x 0]
  obtain ⟨hψc, Dψ, D2ψ, hW, hDc, hL, -⟩ := hθ
  obtain ⟨hdom, ha_c, hb_c, hm_c, ⟨lam0, hlam0, hell⟩, -, -⟩ := hset
  have hΩo : IsOpen Ω := hdom.isOpen
  have hDcΩ : ∀ i, ContinuousOn (Dψ i) Ω := fun i => (hDc i).mono subset_closure
  have hC1 : ContDiffOn ℝ 1 θ Ω := (PrincipalEigen.contDiffOn_of_hasW2pWeakDerivs hΩo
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
  have hbdd : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn g (closure Ω) →
      ∃ A, ∀ x ∈ ball x₀ (ε / 2), |g x| ≤ A := fun g hg => by
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hg.mono hclΩ)
    exact ⟨A, fun x hx => by rw [← Real.norm_eq_abs]; exact hA x (ball_subset_closedBall hx)⟩
  have haH : ∀ i j, IsBddHolderOn α (ball x₀ (ε / 2)) fun x => a x i j := fun i j => by
    obtain ⟨A, hA⟩ := hbdd (fun x => a x i j)
      ((continuous_id.matrix_elem i j).comp_continuousOn ha_c)
    obtain ⟨K, hK'⟩ := ha i j
    exact IsBddHolderOn.of_bound hA (hK'.mono hBΩ)
  have hmH : IsBddHolderOn α (ball x₀ (ε / 2)) m := by
    obtain ⟨A, hA⟩ := hbdd m hm_c
    obtain ⟨K, hK'⟩ := hm
    exact IsBddHolderOn.of_bound hA (hK'.mono hBΩ)
  have hgH : IsBddHolderOn α (ball x₀ (ε / 2)) g := by
    obtain ⟨A, hA⟩ := hbdd g hg_c
    obtain ⟨K, hK'⟩ := hg
    exact IsBddHolderOn.of_bound hA (hK'.mono hBΩ)
  have hψH : IsBddHolderOn α (ball x₀ (ε / 2)) θ :=
    isBddHolderOn_ball_of_contDiffOn hΩo hcl hC1 hα1.le
  have hcH : IsBddHolderOn α (ball x₀ (ε / 2)) fun x => m x - g x * θ x :=
    (hmH.add ((IsBddHolderOn.const (-1)).mul (hgH.mul hψH))).congr fun x => by ring
  obtain ⟨Kb, hKb⟩ := hK.exists_bound_of_continuousOn (hb_c.mono hclΩ)
  obtain ⟨Hb, hHb⟩ := hb
  have hp1 : (1 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_of_le hN
  have hWB : HasW2pWeakDerivs (ball x₀ (ε / 2)) n θ Dψ D2ψ :=
    StrongMax.hasW2pWeakDerivs_of_le
      (ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono'
        (hW ((n + 1 : ℕ) : ℝ≥0∞) hp1 (ENNReal.natCast_lt_top _)) hBΩ)
      measure_ball_lt_top.ne (by exact_mod_cast hN) (by exact_mod_cast Nat.le_succ n)
  have hDψH : ∀ i, IsBddHolderOn α (ball x₀ (ε / 2)) (Dψ i) := fun i => by
    obtain ⟨A, hA⟩ := hbdd (Dψ i) (hDc i)
    obtain ⟨C, hC⟩ := exists_holderOnWith_Du_of_lt_one hN hΩo hW hDcΩ hK hcl hα hα1 i
    exact IsBddHolderOn.of_bound hA (hC.mono ball_subset_closedBall)
  have hL' : ∀ᵐ x ∂(volume.restrict (ball x₀ (ε / 2))),
      -strongOp a b (fun x => m x - g x * θ x) θ Dψ D2ψ x = 0 * θ x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBΩ hL] with x hx
    exact hx
  exact contDiffAt_of_local hN hα hα1 hR hlam0 (fun x hx => hell x (hBΩ hx)) haH
    (fun x hx => hKb x (ball_subset_closedBall hx)) (hHb.mono hBΩ) hcH hWB (hψc.mono hclB)
    (fun i => (hDc i).mono hclB) hψH hDψH hL'

/-- **Strong logistic equilibria are classical.** Under the assumptions of
`contDiffOn_of_strong_equilibrium`, a strong solution of `-aⁱʲDᵢⱼθ - bⁱDᵢθ = θ(m - gθ)` in `Ω`,
`Bθ = 0` on `∂Ω` is a classical solution (`IsObliqueClassicalSolution` with zeroth-order
coefficient `m - gθ` and eigenvalue `0`). -/
theorem classical_of_strong_equilibrium {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p p0)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (ha : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K α (fun x => a x i j) Ω)
    (hb : ∃ K : ℝ≥0, HolderOnWith K α b Ω) (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    {g θ : EuclideanSpace ℝ (Fin n) → ℝ} (hg_c : ContinuousOn g (closure Ω))
    (hg : ∃ K : ℝ≥0, HolderOnWith K α g Ω)
    (hθ : IsObliqueStrongSolution Ω a b (fun x => m x - g x * θ x) p p0 θ (fun x => 0 * θ x)) :
    IsObliqueClassicalSolution Ω a b (fun x => m x - g x * θ x) p p0 0 θ := by
  have hθ2 := contDiffOn_of_strong_equilibrium hset hα hα1 ha hb hm hg_c hg hθ
  obtain ⟨hΩ, ha_c, hb_c, hm_c, -, -, -⟩ := hset
  have hΩo := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨hθc, Dθ, D2θ, hθW, hDθc, hθL, hθB⟩ := hθ
  have hθWq : HasW2pWeakDerivs Ω ((n + 2 : ℕ) : ℝ≥0∞) θ Dθ D2θ :=
    hθW _ (by exact_mod_cast (by omega : 1 < n + 2)) (ENNReal.natCast_lt_top _)
  have hcc : ContinuousOn (fun x => m x - g x * θ x) (closure Ω) := hm_c.sub (hg_c.mul hθc)
  have hθeq := Comparison.neg_nonDivergenceOp_eq_of_strong hΩo ha_c hb_c hcc hθWq
    ((continuousOn_const.mul hθc).mono subset_closure) hθL hθ2
  have hθfd := Internal.hasFDerivAt_of_hasW2pWeakDerivs hΩo hθWq (hθc.mono subset_closure)
    fun i => (hDθc i).mono subset_closure
  refine ⟨hθ2, hθc, fun x => ∑ i, Dθ i x • EuclideanSpace.proj (𝕜 := ℝ) i,
    continuousOn_finsetSum _ fun i _ => (hDθc i).smul continuousOn_const,
    fun x hx => (hθfd x hx).fderiv.symm, hθeq, fun x hx => ?_⟩
  rw [Comparison.sum_smul_proj_apply]
  exact hθB x hx

end ReactionDiffusionLib.LamLou.Internal.Ch05

end
