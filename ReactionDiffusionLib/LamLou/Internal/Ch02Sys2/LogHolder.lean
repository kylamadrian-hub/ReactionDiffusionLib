/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.PerSol
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.HolderW21
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Hölder continuity of periodic strong solutions (internal)

Lam–Lou §2.3. The periodic states of the logistic equation enter Thm 2.2.13
(through `Ch02Comp.isTauEig_mono_tau`) as potentials `m − Θ`, which must be Hölder on `Ω̄ × ℝ`.

* `parabolicDist_rpow_le`: if `‖x − y‖ ≤ D` and `|t − s| ≤ D ≤ 1`, the parabolic distance
  satisfies `δ^{2/3} ≤ D^{1/3}`;
* `holderOnWith_of_periodic`: a bounded `1`-periodic function with the parabolic Hölder bound
  `|f X − f Y| ≤ K δ(X, Y)^{2/3}` on `S × [0, 1]` is `1/3`-Hölder on `S × ℝ` (product metric);
  across `t = 1` through the intermediate point `(y, 1)`;
* `NeuSys.holder_of_periodicStrong`: a periodic strong solution on `Ω × (0, 1]`, continuous on
  `Ω̄ × ℝ` and `1`-periodic, is `1/3`-Hölder on `Ω̄ × ℝ` (`Ch02Param.exists_holder_w21`); it
  applies to the periodic state `Θ` of `NeuSys.exists_periodic_of_fix`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.holderOnWith_of_periodic`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.holder_of_periodicStrong`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open MeasureTheory Set Filter Topology TauCeti ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys
open scoped ENNReal NNReal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {d : Fin 2 → ℝ} {hN : 0 < N}

/-- **The parabolic distance against the product distance.** -/
theorem parabolicDist_rpow_le {X Y : EuclideanSpace ℝ (Fin N) × ℝ} {D : ℝ} (hD0 : 0 ≤ D)
    (hD1 : D ≤ 1) (hx : ‖X.1 - Y.1‖ ≤ D) (ht : |X.2 - Y.2| ≤ D) :
    parabolicDist X Y ^ (2 / 3 : ℝ) ≤ D ^ (1 / 3 : ℝ) := by
  have hDs : D ≤ Real.sqrt D := by
    rw [Real.le_sqrt hD0 hD0]
    nlinarith
  have hp : parabolicDist X Y ≤ Real.sqrt D :=
    max_le (hx.trans hDs) (Real.sqrt_le_sqrt ht)
  have hp0 : 0 ≤ parabolicDist X Y := le_max_of_le_left (norm_nonneg _)
  calc parabolicDist X Y ^ (2 / 3 : ℝ) ≤ Real.sqrt D ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow hp0 hp (by norm_num)
    _ = D ^ (1 / 3 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hD0]
        norm_num

/-- The real form of `holderOnWith_of_periodic` for `t ≤ s`. -/
theorem abs_sub_le_of_periodic {S : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {K B : ℝ} (hK : 0 ≤ K)
    (hper : ∀ x t, f (x, t + 1) = f (x, t)) (hbd : ∀ X ∈ S ×ˢ (univ : Set ℝ), |f X| ≤ B)
    (hhol : ∀ X ∈ S ×ˢ Icc (0 : ℝ) 1, ∀ Y ∈ S ×ˢ Icc (0 : ℝ) 1,
      |f X - f Y| ≤ K * parabolicDist X Y ^ (2 / 3 : ℝ))
    {X Y : EuclideanSpace ℝ (Fin N) × ℝ} (hX : X.1 ∈ S) (hY : Y.1 ∈ S) (hts : X.2 ≤ Y.2) :
    |f X - f Y| ≤ (2 * K + 2 * B) * dist X Y ^ (1 / 3 : ℝ) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbd X ⟨hX, mem_univ _⟩)
  set D := dist X Y with hDdef
  have hD0 : 0 ≤ D := dist_nonneg
  have hD' : D = max (dist X.1 Y.1) (dist X.2 Y.2) := Prod.dist_eq
  have hxD : ‖X.1 - Y.1‖ ≤ D := by
    rw [← dist_eq_norm, hD']; exact le_max_left _ _
  have htD : |Y.2 - X.2| ≤ D := by
    rw [← Real.dist_eq, dist_comm, hD']; exact le_max_right _ _
  rcases le_or_gt 1 D with h1 | h1
  · -- far apart
    have hr : 1 ≤ D ^ (1 / 3 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    have e1 := hbd X ⟨hX, mem_univ _⟩
    have e2 := hbd Y ⟨hY, mem_univ _⟩
    calc |f X - f Y| ≤ |f X| + |f Y| := abs_sub _ _
      _ ≤ 2 * B := by linarith
      _ ≤ (2 * K + 2 * B) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by linarith)
  -- close: reduce to `[0, 2)`
  have hp : ∀ x, Function.Periodic (fun t => f (x, t)) 1 := fun x t => hper x t
  set n := ⌊X.2⌋ with hn
  have hn1 : (n : ℝ) ≤ X.2 := Int.floor_le _
  have hn2 : X.2 < n + 1 := Int.lt_floor_add_one _
  have eX : f X = f (X.1, X.2 - n) := by
    have := (hp X.1).sub_int_mul_eq (x := X.2) n
    rw [mul_one] at this
    exact this.symm
  have eY : f Y = f (Y.1, Y.2 - n) := by
    have := (hp Y.1).sub_int_mul_eq (x := Y.2) n
    rw [mul_one] at this
    exact this.symm
  have hsD : Y.2 - X.2 ≤ D := (le_abs_self _).trans htD
  rw [eX, eY]
  rcases le_or_gt (Y.2 - n) 1 with h2 | h2
  · -- both in `[0, 1]`
    have h := hhol (X.1, X.2 - n) ⟨hX, by linarith, by linarith⟩ (Y.1, Y.2 - n)
      ⟨hY, by linarith, h2⟩
    have hpd := parabolicDist_rpow_le (X := (X.1, X.2 - n)) (Y := (Y.1, Y.2 - n)) hD0 h1.le hxD
      (by simp only; rw [abs_le]; constructor <;> linarith)
    calc _ ≤ K * D ^ (1 / 3 : ℝ) := h.trans (mul_le_mul_of_nonneg_left hpd hK)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hD0 _)
  · -- through `(Y.1, 1)`
    have h3 := hhol (X.1, X.2 - n) ⟨hX, by linarith, by linarith⟩ (Y.1, 1)
      ⟨hY, zero_le_one, le_rfl⟩
    have hpd3 := parabolicDist_rpow_le (X := (X.1, X.2 - n)) (Y := (Y.1, 1)) hD0 h1.le hxD
      (by simp only; rw [abs_le]; constructor <;> linarith)
    have h4 := hhol (Y.1, 0) ⟨hY, le_rfl, zero_le_one⟩ (Y.1, Y.2 - n - 1)
      ⟨hY, by linarith, by linarith⟩
    have hpd4 := parabolicDist_rpow_le (X := (Y.1, 0)) (Y := (Y.1, Y.2 - n - 1)) hD0 h1.le
      (by simp [hD0]) (by simp only; rw [abs_le]; constructor <;> linarith)
    have e1 : f (Y.1, 1) = f (Y.1, 0) := by simpa using hper Y.1 0
    have e2 : f (Y.1, Y.2 - n) = f (Y.1, Y.2 - n - 1) := by
      have := hper Y.1 (Y.2 - n - 1)
      rw [sub_add_cancel] at this
      exact this
    have hr := Real.rpow_nonneg hD0 (1 / 3 : ℝ)
    calc |f (X.1, X.2 - n) - f (Y.1, Y.2 - n)|
        ≤ |f (X.1, X.2 - n) - f (Y.1, 1)| + |f (Y.1, 0) - f (Y.1, Y.2 - n - 1)| := by
          rw [e2, ← e1]; exact abs_sub_le _ _ _
      _ ≤ K * D ^ (1 / 3 : ℝ) + K * D ^ (1 / 3 : ℝ) :=
          add_le_add (h3.trans (mul_le_mul_of_nonneg_left hpd3 hK))
            (h4.trans (mul_le_mul_of_nonneg_left hpd4 hK))
      _ ≤ _ := by nlinarith

/-- **Periodic functions with a parabolic Hölder bound on one period are Hölder.** -/
theorem holderOnWith_of_periodic {S : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {K B : ℝ} (hK : 0 ≤ K)
    (hper : ∀ x t, f (x, t + 1) = f (x, t)) (hbd : ∀ X ∈ S ×ˢ (univ : Set ℝ), |f X| ≤ B)
    (hhol : ∀ X ∈ S ×ˢ Icc (0 : ℝ) 1, ∀ Y ∈ S ×ˢ Icc (0 : ℝ) 1,
      |f X - f Y| ≤ K * parabolicDist X Y ^ (2 / 3 : ℝ)) :
    HolderOnWith (Real.toNNReal (2 * K + 2 * B)) (1 / 3 : ℝ≥0) f (S ×ˢ univ) := by
  intro X hX Y hY
  have h : |f X - f Y| ≤ (2 * K + 2 * B) * dist X Y ^ (1 / 3 : ℝ) := by
    rcases le_total X.2 Y.2 with h | h
    · exact abs_sub_le_of_periodic hK hper hbd hhol hX.1 hY.1 h
    · rw [abs_sub_comm, dist_comm]
      exact abs_sub_le_of_periodic hK hper hbd hhol hY.1 hX.1 h
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbd X hX)
  have e3 : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
  rw [edist_dist, edist_dist, e3, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
  change ENNReal.ofReal _ ≤ ENNReal.ofReal (2 * K + 2 * B) * _
  rw [← ENNReal.ofReal_mul (by linarith), Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal h

namespace NeuSys

variable (P : NeuSys hN Ω d)

include P in
/-- **Periodic strong solutions are `1/3`-Hölder on `Ω̄ × ℝ`.** -/
theorem holder_of_periodicStrong {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 Θ f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hΘ : LamLou.IsPeriodicParabolicStrongSolution Ω 1 a b c p p0 Θ f)
    (hΘc : ContinuousOn Θ (closure Ω ×ˢ univ)) (hΘp : ∀ x t, Θ (x, t + 1) = Θ (x, t)) :
    ∃ K : ℝ≥0, HolderOnWith K (1 / 3 : ℝ≥0) Θ (closure Ω ×ˢ univ) := by
  have S := P.set 0 one_pos
  obtain ⟨Kh, hKh, hhol⟩ := exists_holder_w21 hN S.hΩ2 S.hΩ S.hΩb (lt_expQ N)
  obtain ⟨ut, ux, uxx, hW, -⟩ := hΘ.1 (expQ N) (by unfold expQ; linarith)
  have hQ : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioc_subset_Icc_self
  have h1 := hW.1
  have h2 := hW.2.1
  have h3 := hW.2.2.1
  have h4 := hW.2.2.2.1
  have hn : ∀ g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      MemLp (fun X => (g X : ℂ)) (ENNReal.ofReal (expQ N)) (volume.restrict (Ω ×ˢ Ioc 0 1)) →
      eLpNorm g (ENNReal.ofReal (expQ N)) (volume.restrict (Ω ×ˢ Ioc 0 1)) ≤
        ENNReal.ofReal (eLpNorm g (ENNReal.ofReal (expQ N))
          (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal := fun g hg => by
    have hg' : MemLp g (ENNReal.ofReal (expQ N)) (volume.restrict (Ω ×ˢ Ioc 0 1)) := by
      simpa using hg.re
    rw [ENNReal.ofReal_toReal hg'.eLpNorm_ne_top]
  set B := (eLpNorm Θ (ENNReal.ofReal (expQ N)) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal +
    (eLpNorm ut (ENNReal.ofReal (expQ N)) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal +
    ∑ i, (eLpNorm (ux i) (ENNReal.ofReal (expQ N)) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal +
    ∑ i, ∑ j, (eLpNorm (uxx i j) (ENNReal.ofReal (expQ N))
      (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal with hBdef
  have hle : ∀ r : ℝ, 0 ≤ r → r ≤ B → ENNReal.ofReal r ≤ ENNReal.ofReal B := fun r _ hr =>
    ENNReal.ofReal_le_ofReal hr
  have hs1 : ∀ i, (eLpNorm (ux i) (ENNReal.ofReal (expQ N))
      (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal ≤
      ∑ i, (eLpNorm (ux i) (ENNReal.ofReal (expQ N)) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal :=
    fun i => Finset.single_le_sum (f := fun i => (eLpNorm (ux i) (ENNReal.ofReal (expQ N))
      (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal) (fun _ _ => ENNReal.toReal_nonneg)
      (Finset.mem_univ i)
  have hs2 : ∀ i j, (eLpNorm (uxx i j) (ENNReal.ofReal (expQ N))
      (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal ≤ ∑ i, ∑ j, (eLpNorm (uxx i j)
        (ENNReal.ofReal (expQ N)) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal := by
    intro i j
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, (eLpNorm (uxx i j)
      (ENNReal.ofReal (expQ N)) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal)
      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => (eLpNorm (uxx i j)
      (ENNReal.ofReal (expQ N)) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
  have hs0 : 0 ≤ ∑ i, (eLpNorm (ux i) (ENNReal.ofReal (expQ N))
      (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hs0' : 0 ≤ ∑ i, ∑ j, (eLpNorm (uxx i j) (ENNReal.ofReal (expQ N))
      (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have ha := (ENNReal.toReal_nonneg (a := eLpNorm Θ (ENNReal.ofReal (expQ N))
    (volume.restrict (Ω ×ˢ Ioc 0 1))))
  have hb := (ENNReal.toReal_nonneg (a := eLpNorm ut (ENNReal.ofReal (expQ N))
    (volume.restrict (Ω ×ˢ Ioc 0 1))))
  have hB0 : 0 ≤ B := by positivity
  have hH := hhol Θ ut ux uxx B hB0 hW
    (hΘc.mono (prod_mono subset_rfl (subset_univ _)))
    ((hn Θ h1).trans (hle _ ENNReal.toReal_nonneg (by linarith)))
    ((hn ut h4).trans (hle _ ENNReal.toReal_nonneg (by linarith)))
    (fun i => (hn (ux i) (h2 i)).trans (hle _ ENNReal.toReal_nonneg (by linarith [hs1 i])))
    (fun i j => (hn (uxx i j) (h3 i j)).trans
      (hle _ ENNReal.toReal_nonneg (by linarith [hs2 i j])))
  -- the sup bound
  have hK : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) := S.hΩb.isCompact_closure.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hΘc.mono (prod_mono subset_rfl (subset_univ _)))
  have hbd : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |Θ X| ≤ M := by
    intro X hX
    have hp : Function.Periodic (fun t => Θ (X.1, t)) 1 := fun t => hΘp X.1 t
    obtain ⟨t', ht', heq⟩ := hp.exists_mem_Ico₀ one_pos X.2
    have h := hM (X.1, t') ⟨hX.1, Ico_subset_Icc_self ht'⟩
    rw [Real.norm_eq_abs] at h
    have e : Θ X = Θ (X.1, t') := heq
    rw [e]
    exact h
  exact ⟨_, holderOnWith_of_periodic (mul_nonneg hKh hB0) hΘp hbd hH⟩

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
