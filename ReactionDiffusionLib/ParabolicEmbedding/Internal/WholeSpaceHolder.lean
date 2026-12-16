/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.ParabolicSobolev.Internal.Box
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderNorm
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.W21Norm
import ReactionDiffusionLib.ParabolicEmbedding.Internal.WholeSpaceHolderWitness
import ReactionDiffusionLib.ParabolicEmbedding.Internal.SupBound
import ReactionDiffusionLib.ParabolicEmbedding.Internal.W21NormBound
import ReactionDiffusionLib.ParabolicSobolev.Internal.SobolevPassage
import ReactionDiffusionLib.ParabolicSobolev.Internal.SobolevValue
import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.HessSymm
import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic

/-!
# The parabolic Sobolev embedding on the whole space, case `0 < m < 1` (internal)

For `(d+2)/2 < p < d+2` and `m = 2 − (d+2)/p ∈ (0, 1)`, every `u ∈ W^{1,2}_p(ℝ^{d+1})`
(Krylov's class, time first) has a continuous representative `U(x, t) = u(t, x)` (space first,
as in Chen) with `|U|_{m;ℝ^{d+1}} ≤ C(d, p) ‖u‖_{W^{2,1}_p(ℝ^{d+1})}`, the norm
`|U|_0 + [U]_m` with the sup-norm parabolic distance
(`exists_holderNorm_le_w21Norm_of_lt`).

Proof. The box estimate `|v z − v w| ≤ C S r^m` (`r ≤ 1`) of `exists_witness_holder_bound` for the
`C^{1,2}` approximants, together with the sup bound obtained by averaging over a unit box, makes
the defining sequence uniformly Cauchy; the uniform limit is continuous, equals `u` a.e., and
inherits the box estimate (`IsW12pSobolev.exists_continuous_holder_of_lt`). Two points at
parabolic distance `δ ≤ 1` lie in one box `B(c, δ)`; for `δ > 1` the sup bound is used.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80, inequality (3.16).
* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Theorem 3.4, p. 38.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  Definition 2.2.1, Exercise 10.1.14.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set Filter Topology ReactionDiffusionLib.ParabolicSobolev
open ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `‖f‖ ≤ ‖g‖ + ‖f − g‖` for `L_q` norms (real parts). -/
private theorem toReal_eLpNorm_le_add_sub {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {q : ℝ≥0∞} (hq : 1 ≤ q) {f g : X → E} (hf : MemLp f q μ)
    (hg : MemLp g q μ) :
    (eLpNorm f q μ).toReal ≤ (eLpNorm g q μ).toReal + (eLpNorm (f - g) q μ).toReal := by
  have h := abs_toReal_eLpNorm_sub_le hq hf hg
  linarith [le_abs_self ((eLpNorm f q μ).toReal - (eLpNorm g q μ).toReal)]

/-- **Continuous Hölder representative of `u ∈ W^{1,2}_p(ℝ^{d+1})`, `(d+2)/2 < p < d+2`**
(time first). There are `C = C(d, p)` and, for every `u`, a continuous `U = u` a.e. with
`|U z − U w| ≤ C (‖∂_t u‖_p + Σ_i ‖D_i u‖_p + Σ_{i,k} ‖D_i D_k u‖_p) r^m` for `z, w` in a box
`B(c, r)`, `0 < r ≤ 1`, `m = 2 − (d+2)/p`. -/
theorem IsW12pSobolev.exists_continuous_holder_of_lt {p : ℝ} (hpl : ((d : ℝ) + 2) / 2 < p)
    (hpu : p < (d : ℝ) + 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsW12pSobolev (ENNReal.ofReal p) univ u ut ux uxx →
      ∃ U : ℝ × (Fin d → ℝ) → ℂ, Continuous U ∧ U =ᵐ[volume] u ∧
        ∀ (c z w : ℝ × (Fin d → ℝ)) (r : ℝ), 0 < r → r ≤ 1 → z ∈ pbox c r → w ∈ pbox c r →
          ‖U z - U w‖ ≤ C * ((eLpNorm ut (ENNReal.ofReal p) volume).toReal +
            ∑ i, (eLpNorm (ux i) (ENNReal.ofReal p) volume).toReal +
            ∑ i, ∑ k, (eLpNorm (uxx i k) (ENNReal.ofReal p) volume).toReal) *
            r ^ (2 - (d + 2 : ℝ) / p) := by
  obtain ⟨C, hC, hb⟩ := exists_witness_holder_bound hpl hpu
  refine ⟨C, hC, fun u ut ux uxx hu => ?_⟩
  obtain ⟨hu0, hut, hux, huxx, v, vt, vx, vxx, hw, hmem, hcv, hcvt, hcvx, hcvxx⟩ := hu
  simp only [Measure.restrict_univ] at hu0 hut hux huxx hmem hcv hcvt hcvx hcvxx
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hpl
  have hq1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  set q := ENNReal.ofReal p with hq
  set a : ℕ → ℝ := fun n => (eLpNorm (vt n - ut) q volume).toReal +
    ∑ i, (eLpNorm (vx n i - ux i) q volume).toReal +
    ∑ i, ∑ k, (eLpNorm (vxx n i k - uxx i k) q volume).toReal with hadef
  set b : ℕ → ℝ := fun n => (eLpNorm (v n - u) q volume).toReal with hbdef
  have ha : Tendsto a atTop (𝓝 0) := by
    have h1 := tendsto_toReal_eLpNorm_sub hcvt
    have h2 := tendsto_finsetSum Finset.univ fun i _ => tendsto_toReal_eLpNorm_sub (hcvx i)
    have h3 := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun k _ => tendsto_toReal_eLpNorm_sub (hcvxx i k)
    simpa using (h1.add h2).add h3
  have hbt : Tendsto b atTop (𝓝 0) := tendsto_toReal_eLpNorm_sub hcv
  have ha0 : ∀ n, 0 ≤ a n := fun n => by positivity
  -- each component of the difference is bounded by `a`
  have ct : ∀ n, (eLpNorm (vt n - ut) q volume).toReal ≤ a n := fun n => by
    simp only [hadef]
    have : 0 ≤ ∑ i, (eLpNorm (vx n i - ux i) q volume).toReal := by positivity
    have : 0 ≤ ∑ i, ∑ k, (eLpNorm (vxx n i k - uxx i k) q volume).toReal := by positivity
    linarith
  have cx : ∀ n i, (eLpNorm (vx n i - ux i) q volume).toReal ≤ a n := fun n i => by
    simp only [hadef]
    have := Finset.single_le_sum (f := fun i => (eLpNorm (vx n i - ux i) q volume).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    have : 0 ≤ ∑ i, ∑ k, (eLpNorm (vxx n i k - uxx i k) q volume).toReal := by positivity
    linarith [ENNReal.toReal_nonneg (a := eLpNorm (vt n - ut) q volume)]
  have cxx : ∀ n i k, (eLpNorm (vxx n i k - uxx i k) q volume).toReal ≤ a n := fun n i k => by
    simp only [hadef]
    have h1 := Finset.single_le_sum
      (f := fun k => (eLpNorm (vxx n i k - uxx i k) q volume).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ k)
    have h2 := Finset.single_le_sum
      (f := fun i => ∑ k, (eLpNorm (vxx n i k - uxx i k) q volume).toReal)
      (fun _ _ => by positivity) (Finset.mem_univ i)
    have : 0 ≤ ∑ i, (eLpNorm (vx n i - ux i) q volume).toReal := by positivity
    linarith [ENNReal.toReal_nonneg (a := eLpNorm (vt n - ut) q volume)]
  have hcont : ∀ n, Continuous (v n) := fun n => continuousOn_univ.1 (hw n).2.2.2.1.2.1
  -- the defining sequence is uniformly Cauchy
  have hdiff : ∀ n m z, ‖v n z - v m z‖ ≤ (C * a n + b n) + (C * a m + b m) := by
    intro n m z
    have W := (hw n).add ((hw m).const_smul (-1))
    simp only [neg_one_smul_add_eq_sub] at W
    have hB := hb _ _ _ _ W ((hmem n).2.1.sub (hmem m).2.1)
      (fun i => ((hmem n).2.2.1 i).sub ((hmem m).2.2.1 i))
      (fun i k => ((hmem n).2.2.2 i k).sub ((hmem m).2.2.2 i k)) (a n + a m)
      ((toReal_eLpNorm_sub_le_add hq1 (hmem n).2.1 (hmem m).2.1 hut).trans
        (add_le_add (ct n) (ct m)))
      (fun i => (toReal_eLpNorm_sub_le_add hq1 ((hmem n).2.2.1 i) ((hmem m).2.2.1 i)
        (hux i)).trans (add_le_add (cx n i) (cx m i)))
      (fun i k => (toReal_eLpNorm_sub_le_add hq1 ((hmem n).2.2.2 i k) ((hmem m).2.2.2 i k)
        (huxx i k)).trans (add_le_add (cxx n i k) (cxx m i k)))
    have h := norm_le_add_eLpNorm_of_oscillation_pbox ((hcont n).sub (hcont m))
      (EventuallyEq.refl _ _) hq1 ((hmem n).1.sub (hmem m).1) (K := C * (a n + a m)) z
      fun w hw => by
        simpa [Real.one_rpow] using hB z z w 1 one_pos le_rfl (self_mem_pbox z zero_le_one) hw
    have hvb := toReal_eLpNorm_sub_le_add hq1 (hmem n).1 (hmem m).1 hu0
    simp only [Pi.sub_apply] at h
    simp only [hbdef]
    nlinarith
  have hA : Tendsto (fun n => C * a n + b n) atTop (𝓝 0) := by
    simpa using (ha.const_mul C).add hbt
  obtain ⟨U, hUc, hUT, hUu⟩ := exists_continuous_tendstoUniformly_ae_eq hA hdiff hcont hq0 hcv
  refine ⟨U, hUc, hUu, fun c z w r hr hr1 hz hw' => ?_⟩
  set Su := (eLpNorm ut q volume).toReal + ∑ i, (eLpNorm (ux i) q volume).toReal +
    ∑ i, ∑ k, (eLpNorm (uxx i k) q volume).toReal with hSu
  have hest : ∀ n, ‖v n z - v n w‖ ≤ C * (Su + a n) * r ^ (2 - (d + 2 : ℝ) / p) := by
    intro n
    have ht0 : (eLpNorm ut q volume).toReal ≤ Su := by
      have : 0 ≤ ∑ i, (eLpNorm (ux i) q volume).toReal := by positivity
      have : 0 ≤ ∑ i, ∑ k, (eLpNorm (uxx i k) q volume).toReal := by positivity
      linarith
    have hx0 : ∀ i, (eLpNorm (ux i) q volume).toReal ≤ Su := fun i => by
      have := Finset.single_le_sum (f := fun i => (eLpNorm (ux i) q volume).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
      have : 0 ≤ ∑ i, ∑ k, (eLpNorm (uxx i k) q volume).toReal := by positivity
      linarith [ENNReal.toReal_nonneg (a := eLpNorm ut q volume)]
    have hxx0 : ∀ i k, (eLpNorm (uxx i k) q volume).toReal ≤ Su := fun i k => by
      have h1 := Finset.single_le_sum (f := fun k => (eLpNorm (uxx i k) q volume).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ k)
      have h2 := Finset.single_le_sum (f := fun i => ∑ k, (eLpNorm (uxx i k) q volume).toReal)
        (fun _ _ => by positivity) (Finset.mem_univ i)
      have : 0 ≤ ∑ i, (eLpNorm (ux i) q volume).toReal := by positivity
      linarith [ENNReal.toReal_nonneg (a := eLpNorm ut q volume)]
    exact hb _ _ _ _ (hw n) (hmem n).2.1 (hmem n).2.2.1 (hmem n).2.2.2 (Su + a n)
      ((toReal_eLpNorm_le_add_sub hq1 (hmem n).2.1 hut).trans (add_le_add ht0 (ct n)))
      (fun i => (toReal_eLpNorm_le_add_sub hq1 ((hmem n).2.2.1 i) (hux i)).trans
        (add_le_add (hx0 i) (cx n i)))
      (fun i k => (toReal_eLpNorm_le_add_sub hq1 ((hmem n).2.2.2 i k) (huxx i k)).trans
        (add_le_add (hxx0 i k) (cxx n i k)))
      c z w r hr hr1 hz hw'
  refine le_of_tendsto_of_tendsto' ((hUT.tendsto_at z).sub (hUT.tendsto_at w)).norm ?_ hest
  simpa using ((ha.const_add Su).const_mul C).mul_const (r ^ (2 - (d + 2 : ℝ) / p))

/-- **Parabolic Sobolev embedding on the whole space, case `0 < m < 1`, norm form.** For
`(d+2)/2 < p < d+2` and `m = 2 − (d+2)/p`, every `u ∈ W^{1,2}_p(ℝ^{d+1})` has a continuous
representative `U(x, t) = u(t, x)` a.e. with `|U|_{m;ℝ^{d+1}} ≤ C(d, p) ‖u‖_{W^{2,1}_p(ℝ^{d+1})}`
(sup-norm parabolic distance). -/
theorem exists_holderNorm_le_w21Norm_of_lt {p : ℝ} (hpl : ((d : ℝ) + 2) / 2 < p)
    (hpu : p < (d : ℝ) + 2) :
    ∃ C : ℝ≥0, ∀ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsW12pSobolev (ENNReal.ofReal p) univ u ut ux uxx →
      ∃ U : (Fin d → ℝ) × ℝ → ℂ, Continuous U ∧ (∀ᵐ z ∂volume, U (z.2, z.1) = u z) ∧
        holderNorm (2 - (d + 2 : ℝ) / p) univ U ≤ C * w21Norm volume p u ut ux uxx := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hpl
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set m : ℝ := 2 - (d + 2 : ℝ) / p with hmdef
  have hm : 0 < m := by
    rw [hmdef, sub_pos, div_lt_iff₀ hp0]; linarith
  obtain ⟨C₀, hC₀, hH⟩ := IsW12pSobolev.exists_continuous_holder_of_lt hpl hpu
  set K : ℝ := 3 * (C₀ * (1 + d + d * d) + 1) with hKdef
  have hK : 0 < K := by positivity
  refine ⟨K.toNNReal, fun u ut ux uxx hu => ?_⟩
  obtain ⟨U, hUc, hUu, hhol⟩ := hH u ut ux uxx hu
  have hsymm : ∀ i j, uxx i j =ᵐ[volume] uxx j i := fun i j => by
    simpa using ParabolicOblique.HalfSpaceOblique.IsW12pSobolev.uxx_symm hp1 isOpen_univ hu i j
  obtain ⟨hu0, -, -, -, -⟩ := hu
  simp only [Measure.restrict_univ] at hu0
  refine ⟨fun X => U (X.2, X.1), hUc.comp continuous_swap, hUu.mono fun z hz => hz, ?_⟩
  rcases eq_or_ne (w21Norm volume p u ut ux uxx) ⊤ with hW | hW
  · rw [hW, ENNReal.mul_top (by simpa using hK)]
    exact le_top
  set N := (w21Norm volume p u ut ux uxx).toReal with hNdef
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have nu : (eLpNorm u (ENNReal.ofReal p) volume).toReal ≤ N :=
    ENNReal.toReal_mono hW (eLpNorm_le_w21Norm hp0)
  have nut : (eLpNorm ut (ENNReal.ofReal p) volume).toReal ≤ N :=
    ENNReal.toReal_mono hW (eLpNorm_ut_le_w21Norm hp0)
  have nux : ∀ i, (eLpNorm (ux i) (ENNReal.ofReal p) volume).toReal ≤ N := fun i =>
    ENNReal.toReal_mono hW (eLpNorm_ux_le_w21Norm hp0 i)
  have nuxx : ∀ i j, (eLpNorm (uxx i j) (ENNReal.ofReal p) volume).toReal ≤ N := fun i j =>
    ENNReal.toReal_mono hW (eLpNorm_uxx_le_w21Norm hp0 hsymm i j)
  set Su := (eLpNorm ut (ENNReal.ofReal p) volume).toReal +
    ∑ i, (eLpNorm (ux i) (ENNReal.ofReal p) volume).toReal +
    ∑ i, ∑ k, (eLpNorm (uxx i k) (ENNReal.ofReal p) volume).toReal with hSudef
  have hSu : Su ≤ (1 + d + d * d) * N := by
    have h1 : ∑ i, (eLpNorm (ux i) (ENNReal.ofReal p) volume).toReal ≤ d * N := by
      calc _ ≤ ∑ _i : Fin d, N := Finset.sum_le_sum fun i _ => nux i
        _ = d * N := by simp
    have h2 : ∑ i, ∑ k, (eLpNorm (uxx i k) (ENNReal.ofReal p) volume).toReal ≤ d * (d * N) := by
      calc _ ≤ ∑ _i : Fin d, ∑ _k : Fin d, N :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => nuxx i k
        _ = d * (d * N) := by simp
    nlinarith
  have hSu0 : 0 ≤ Su := by positivity
  set A := C₀ * Su with hAdef
  have hA0 : 0 ≤ A := by positivity
  set L := (eLpNorm u (ENNReal.ofReal p) volume).toReal with hLdef
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  -- sup bound
  have hsup : ∀ z, ‖U z‖ ≤ A + L := fun z =>
    norm_le_add_eLpNorm_of_oscillation_pbox hUc hUu hp1 hu0 z fun w hw => by
      simpa [Real.one_rpow] using hhol z z w 1 one_pos le_rfl (self_mem_pbox z zero_le_one) hw
  -- the Hölder seminorm
  have hsemi : holderSeminormOn m univ (fun X : (Fin d → ℝ) × ℝ => U (X.2, X.1)) ≤
      ENNReal.ofReal (2 * (A + L)) := by
    refine iSup₂_le fun X _ => iSup₂_le fun Y _ => iSup_le fun hXY =>
      ENNReal.ofReal_le_ofReal ?_
    have hδ := parabolicDist_pos hXY
    have hδm : 0 < parabolicDist X Y ^ m := Real.rpow_pos_of_pos hδ _
    rw [div_le_iff₀ hδm]
    rcases le_or_gt (parabolicDist X Y) 1 with h1 | h1
    · obtain ⟨c, hX, hY⟩ := swap_mem_pbox_parabolicDist X Y
      refine (hhol c _ _ _ hδ h1 hX hY).trans ?_
      gcongr
      linarith
    · have h1m : 1 ≤ parabolicDist X Y ^ m := Real.one_le_rpow h1.le hm.le
      calc ‖U (X.2, X.1) - U (Y.2, Y.1)‖ ≤ ‖U (X.2, X.1)‖ + ‖U (Y.2, Y.1)‖ := norm_sub_le _ _
        _ ≤ 2 * (A + L) := by linarith [hsup (X.2, X.1), hsup (Y.2, Y.1)]
        _ ≤ 2 * (A + L) * parabolicDist X Y ^ m := le_mul_of_one_le_right (by positivity) h1m
  have hsupN : supNormOn univ (fun X : (Fin d → ℝ) × ℝ => U (X.2, X.1)) ≤
      ENNReal.ofReal (A + L) :=
    iSup₂_le fun X _ => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hsup _)
  have hAL : 3 * (A + L) ≤ K * N := by
    have : A ≤ C₀ * ((1 + d + d * d) * N) := mul_le_mul_of_nonneg_left hSu hC₀
    rw [hKdef]
    nlinarith
  calc holderNorm m univ (fun X : (Fin d → ℝ) × ℝ => U (X.2, X.1))
      ≤ ENNReal.ofReal (A + L) + ENNReal.ofReal (2 * (A + L)) := add_le_add hsupN hsemi
    _ = ENNReal.ofReal (3 * (A + L)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
    _ ≤ ENNReal.ofReal (K * N) := ENNReal.ofReal_le_ofReal hAL
    _ = (K.toNNReal : ℝ≥0∞) * w21Norm volume p u ut ux uxx := by
        rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_toReal hW]
        rfl

/-- **Non-vacuity witness**: the hypotheses of `exists_holderNorm_le_w21Norm_of_lt` are
satisfiable in every dimension (`p = (d + 2) · 3/4`, `u = 0`). -/
theorem exists_holderNorm_le_w21Norm_of_lt_hyp_satisfiable (d : ℕ) :
    ∃ (p : ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      ((d : ℝ) + 2) / 2 < p ∧ p < (d : ℝ) + 2 ∧
        IsW12pSobolev (ENNReal.ofReal p) univ u ut ux uxx := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact ⟨((d : ℝ) + 2) * 3 / 4, 0, 0, 0, 0, by linarith, by linarith,
    IsW12pSobolev.zero _ _⟩

end ReactionDiffusionLib.ParabolicEmbedding

end
