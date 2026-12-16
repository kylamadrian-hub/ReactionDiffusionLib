/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicSobolev.Internal.TimeHolder
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Parabolic Sobolev embedding `W^{1,2}_p(ℝ^{d+1}) ⊂ C^{1+α,(1+α)/2}`, `p > d + 2` (internal)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Definition 2.2.1 and Exercise 10.1.14 (`p = q`, `α = 1 − (d+2)/p`).

Main statement: `IsW12pSobolev.exists_holder_representative`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

theorem tendsto_gradHolderConst {p : ℝ} (hp1 : 1 ≤ ENNReal.ofReal p)
    {vt : ℕ → ℝ × (Fin d → ℝ) → ℂ} {ut : ℝ × (Fin d → ℝ) → ℂ}
    {vxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hvt : ∀ n, MemLp (vt n) (ENNReal.ofReal p) volume) (hut : MemLp ut (ENNReal.ofReal p) volume)
    (hvxx : ∀ n i j, MemLp (vxx n i j) (ENNReal.ofReal p) volume)
    (huxx : ∀ i j, MemLp (uxx i j) (ENNReal.ofReal p) volume)
    (hcvt : Tendsto (fun n => eLpNorm (vt n - ut) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hcvxx : ∀ i j, Tendsto (fun n => eLpNorm (vxx n i j - uxx i j) (ENNReal.ofReal p) volume)
      atTop (𝓝 0)) (j : Fin d) :
    Tendsto (fun n => gradHolderConst p (vt n) (vxx n) j) atTop
      (𝓝 (gradHolderConst p ut uxx j)) := by
  have ht := tendsto_toReal_eLpNorm hp1 hvt hut hcvt
  have hx := fun i k => tendsto_toReal_eLpNorm hp1 (fun n => hvxx n i k) (huxx i k) (hcvxx i k)
  unfold gradHolderConst
  exact ((((hx j j).add ht).const_mul _).add
    ((tendsto_finsetSum Finset.univ fun i _ => hx j i).const_mul _)).const_mul _

/-- **Parabolic Sobolev embedding on the whole space** (Krylov, Exercise 10.1.14, `p = q`).
Let `d ∈ ℕ`, `p > d + 2`, `α = 1 − (d+2)/p ∈ (0, 1)`, and `u ∈ W^{1,2}_p(ℝ^{d+1})` with Sobolev
derivatives `∂_t u = ut`, `D_i u = ux i`, `D_j D_i u = uxx i j`
(`IsW12pSobolev (ENNReal.ofReal p) univ u ut ux uxx`). Then there are continuous `U` and
`G j` (`j = 1, …, d`) with `U = u` and `G j = ux j` almost everywhere, such that
1. `G j` is the classical derivative of `U` along `e_j` at every point;
2. (Hölder estimate of the gradient) for every box `B(c, r) = [c₀, c₀ + r²] × Π_i [c_i, c_i + r]`,
   `r > 0`, and `z, w ∈ B(c, r)`: `|G j z − G j w| ≤ C_j r^α`, where
   `C_j = gradHolderConst p ut uxx j = 2 N_α (2^{d+1} (‖D_jD_j u‖_p + ‖∂_t u‖_p) +
   2 |B_1| Σ_i ‖D_jD_i u‖_p)` and `N_α = 2^{d+2}/(1 − 2^{−α})`;
3. (time Hölder estimate of order `(1+α)/2`) for all `t, s ∈ ℝ`, `x ∈ ℝ^d`:
   `|U(t,x) − U(s,x)| ≤ (2^d ‖∂_t u‖_p + Σ_j C_j) |t − s|^{(1+α)/2}`.

Here `|B_1|` is the volume of the unit ball of `ℝ^d` in the sup norm and all norms are
`L_p(ℝ^{d+1})` norms. -/
theorem IsW12pSobolev.exists_holder_representative {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {p : ℝ} (hp : (d : ℝ) + 2 < p)
    (hu : IsW12pSobolev (ENNReal.ofReal p) univ u ut ux uxx) :
    ∃ (U : ℝ × (Fin d → ℝ) → ℂ) (G : Fin d → ℝ × (Fin d → ℝ) → ℂ),
      Continuous U ∧ U =ᵐ[volume] u ∧ (∀ j, Continuous (G j) ∧ G j =ᵐ[volume] ux j) ∧
      (∀ j (z : ℝ × (Fin d → ℝ)),
        HasDerivAt (fun s => U (z.1, Function.update z.2 j s)) (G j z) (z.2 j)) ∧
      (∀ j (c z w : ℝ × (Fin d → ℝ)) (r : ℝ), 0 < r → z ∈ pbox c r → w ∈ pbox c r →
        ‖G j z - G j w‖ ≤ gradHolderConst p ut uxx j * r ^ (1 - (d + 2 : ℝ) / p)) ∧
      (∀ (t s : ℝ) (x : Fin d → ℝ), ‖U (t, x) - U (s, x)‖ ≤
        (2 ^ d * (eLpNorm ut (ENNReal.ofReal p) volume).toReal +
          ∑ j, gradHolderConst p ut uxx j) *
        |t - s| ^ ((1 + (1 - (d + 2 : ℝ) / p)) / 2)) := by
  obtain ⟨hu0, hut, hux, huxx, v, vt, vx, vxx, hw, hmem, hcv, hcvt, hcvx, hcvxx⟩ := hu
  simp only [Measure.restrict_univ] at hu0 hut hux huxx hmem hcv hcvt hcvx hcvxx
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hcont : ∀ n, Continuous (v n) := fun n => continuousOn_univ.1 (hw n).2.2.2.1.2.1
  have hcontx : ∀ n j, Continuous (vx n j) := fun n j =>
    continuousOn_univ.1 ((hw n).2.2.2.2.2.1 j).2.1
  obtain ⟨a, ha, hda⟩ := defSeq_value_cauchy hp hw hmem hu0 hut hux hcv hcvt hcvx
  obtain ⟨U, hUc, hUT, hUu⟩ := exists_continuous_tendstoUniformly_ae_eq ha hda hcont hq0 hcv
  have hG : ∀ j, ∃ G : ℝ × (Fin d → ℝ) → ℂ, Continuous G ∧
      TendstoUniformly (fun n => vx n j) G atTop ∧ G =ᵐ[volume] ux j := fun j => by
    obtain ⟨b, hb, hdb⟩ := defSeq_grad_cauchy hp hw hmem hut hux huxx hcvt hcvx hcvxx j
    exact exists_continuous_tendstoUniformly_ae_eq hb hdb (fun n => hcontx n j) hq0 (hcvx j)
  choose G hGc hGT hGu using hG
  have hC := tendsto_gradHolderConst hp1 (fun n => (hmem n).2.1) hut
    (fun n i k => (hmem n).2.2.2 i k) huxx hcvt hcvxx
  refine ⟨U, G, hUc, hUu, fun j => ⟨hGc j, hGu j⟩, fun j z => ?_, fun j c z w r hr hz hw' => ?_,
    fun t s x => ?_⟩
  · -- the classical derivative
    have hd := hasDerivAt_of_tendstoUniformly
      (f := fun n s => v n (z.1, Function.update z.2 j s))
      (f' := fun n s => vx n j (z.1, Function.update z.2 j s))
      (g := fun s => U (z.1, Function.update z.2 j s))
      (g' := fun s => G j (z.1, Function.update z.2 j s))
      ((hGT j).comp fun s => (z.1, Function.update z.2 j s))
      (Eventually.of_forall fun n s => by
        have h := (hw n).2.1 j (z.1, Function.update z.2 j s) (mem_univ _)
        simpa using h)
      (fun s => hUT.tendsto_at _) (z.2 j)
    simpa using hd
  · -- gradient Hölder
    have hest := fun n => IsC12BarWitness.norm_sub_le_grad_of_memLp (hw n) j hp (hmem n).2.1
      (fun i => (hmem n).2.2.2 j i) hr hz hw'
    refine le_of_tendsto_of_tendsto' ((((hGT j).tendsto_at z).sub ((hGT j).tendsto_at w)).norm)
      ((hC j).mul_const _) fun n => ?_
    exact hest n
  · -- time Hölder
    have hest := fun n => IsC12BarWitness.norm_time_sub_le (hw n) hp (hmem n).2.1
      (fun j i => (hmem n).2.2.2 j i) t s x
    refine le_of_tendsto_of_tendsto' (((hUT.tendsto_at (t, x)).sub
      (hUT.tendsto_at (s, x))).norm) ?_ hest
    have ht := tendsto_toReal_eLpNorm hp1 (fun n => (hmem n).2.1) hut hcvt
    exact ((ht.const_mul _).add (tendsto_finsetSum Finset.univ fun j _ => hC j)).mul_const _

/-! ### Aliases in the namespace of Krylov's predicates (dot notation) -/

alias _root_.ReactionDiffusionLib.Krylov.IsW12pSobolev.exists_holder_representative :=
  IsW12pSobolev.exists_holder_representative

alias _root_.ReactionDiffusionLib.Krylov.IsW12pSobolev.exists_continuous_holder :=
  IsW12pSobolev.exists_continuous_holder

alias _root_.ReactionDiffusionLib.Krylov.IsC12BarWitness.norm_time_sub_le :=
  IsC12BarWitness.norm_time_sub_le

alias _root_.ReactionDiffusionLib.Krylov.IsC12BarWitness.norm_sub_le_grad_of_memLp :=
  IsC12BarWitness.norm_sub_le_grad_of_memLp

alias _root_.ReactionDiffusionLib.Krylov.IsC12BarWitness.norm_grad_le_of_memLp :=
  IsC12BarWitness.norm_grad_le_of_memLp

alias _root_.ReactionDiffusionLib.Krylov.IsC12BarWitness.norm_sub_le_of_memLp :=
  IsC12BarWitness.norm_sub_le_of_memLp

alias _root_.ReactionDiffusionLib.Krylov.IsC12BarWitness.norm_le_of_memLp :=
  IsC12BarWitness.norm_le_of_memLp

end ReactionDiffusionLib.ParabolicSobolev

end
