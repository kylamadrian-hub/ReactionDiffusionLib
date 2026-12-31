/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.NoCoex
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.StrongLift
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.LogUnique
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.Transfer

/-!
# Theorem 2.3.1: periodic states as fixed points of the period map (internal)

Lam–Lou, Theorem 2.3.1 (p. 52, step 5), compactness of coexistence states, first part: the converse
of `exists_periodic_of_fix_pair`. A pair of nonnegative continuous `1`-periodic periodic strong
solutions of (2.35) (`τ = 1`) is a solution of the competition system on `[0, 1]` in the
source class, and its data at `t = 0` are a fixed point of the period map.

* `isSrcSol_comp_of_periodic`: one component;
* `sol_pair_of_periodic`, `fix_pair_of_periodic`;
* `T1Data.eq_u_of_periodic`: **uniqueness of the positive periodic state of the
  `d₁`-logistic equation** in the class of periodic strong solutions: every nonnegative,
  continuous, `1`-periodic periodic strong solution `W ≢ 0` of `W_t − d₁ΔW = W(m − W)` equals
  `ũ = η φ₁` on `Ω̄ × [0, 1]`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.fix_pair_of_periodic`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.T1Data.eq_u_of_periodic`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Comp ReactionDiffusionLib.LamLou.Internal.Ch02Param
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys2 ReactionDiffusionLib.LamLou.Internal.Ch02Sys
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E} {hN : 0 < N} {d : Fin 2 → ℝ} {σ : Fin 2 → ℝ} {m : E × ℝ → ℝ}

/-- **One component** of a periodic pair in the source class of the period map. -/
theorem isSrcSol_comp_of_periodic (P : NeuSys hN Ω d) (i : Fin 2) (hσ : σ i = 1)
    {w : Fin 2 → E × ℝ → ℝ}
    (hs : IsPeriodicParabolicStrongSolution Ω 1 (constA N (d i)) 0
      (fun X => m X - w 0 X - w 1 X) (fun X => -inwardUnitNormal Ω X.1) 0 (w i) (fun _ => 0)) :
    IsSrcSol Ω (constA N (d i)) ((fun _ => 0 : Fin 2 → E × ℝ → E) i) (ptOf (P.β i))
      (fun _ => 0) (p0Of (P.γ i)) 0 1 (fun X => compSrc σ m i X (fun l => w l X)) (w i) := by
  have h := isSrcSol_of_periodicStrong hs
  have h2 := isSrcSol_congr_bdry h (p' := ptOf (P.β i)) (p0' := p0Of (P.γ i)) fun X hX =>
    ⟨(P.heq i X ⟨hX.1, mem_univ _⟩).1.symm, (P.heq i X ⟨hX.1, mem_univ _⟩).2.symm⟩
  refine h2.congr_src fun X _ => ?_
  simp only [compSrc, hσ]
  ring

/-- **A periodic pair solves the competition system on `[0, 1]`.** -/
theorem sol_pair_of_periodic (P : NeuSys hN Ω d) (hσ0 : σ 0 = 1) (hσ1 : σ 1 = 1)
    {w : Fin 2 → E × ℝ → ℝ}
    (hs : ∀ i, IsPeriodicParabolicStrongSolution Ω 1 (constA N (d i)) 0
      (fun X => m X - w 0 X - w 1 X) (fun X => -inwardUnitNormal Ω X.1) 0 (w i) (fun _ => 0)) :
    P.Sol σ m 0 1 w := by
  intro i
  fin_cases i
  · exact isSrcSol_comp_of_periodic P 0 hσ0 (hs 0)
  · exact isSrcSol_comp_of_periodic P 1 hσ1 (hs 1)

/-- The value at `t = 0` of a function continuous on `Ω̄ × ℝ`. -/
@[expose] def at0 {w : E × ℝ → ℝ} (hw : ContinuousOn w (closure Ω ×ˢ univ)) :
    C(closure Ω, ℝ) :=
  ⟨fun y => w ((y : E), 0),
    hw.comp_continuous (continuous_subtype_val.prodMk continuous_const) fun y => ⟨y.2, mem_univ _⟩⟩

/-- **The data of a periodic pair are a fixed point of the period map.** Each component is
either `0` or a periodic strong solution of its equation. -/
theorem fix_pair_of_periodic (P : NeuSys hN Ω d) (hc : CompCoef Ω σ m) (hσ0 : σ 0 = 1)
    (hσ1 : σ 1 = 1) {w : Fin 2 → E × ℝ → ℝ}
    (hwc : ∀ i, ContinuousOn (w i) (closure Ω ×ˢ univ))
    (hwp : ∀ i x t, w i (x, t + 1) = w i (x, t))
    (hwn : ∀ i, ∀ X ∈ closure Ω ×ˢ univ, 0 ≤ w i X)
    (hs : ∀ i, IsPeriodicParabolicStrongSolution Ω 1 (constA N (d i)) 0
      (fun X => m X - w 0 X - w 1 X) (fun X => -inwardUnitNormal Ω X.1) 0 (w i) (fun _ => 0)) :
    (fun i => at0 (hwc i)) ∈ P.D ∧ P.pmap σ m (fun i => at0 (hwc i)) = fun i => at0 (hwc i) := by
  have hxD : (fun i => at0 (hwc i)) ∈ P.D := by
    refine P.mem_D.2 fun i => ⟨?_, fun y => hwn i _ ⟨y.2, mem_univ _⟩⟩
    exact mem_liftSet_of_strong (P.set i one_pos)
      (fun X hX => ⟨(P.heq i X ⟨hX.1, mem_univ _⟩).1, (P.heq i X ⟨hX.1, mem_univ _⟩).2⟩)
      (hs i) (fun y => rfl)
  refine ⟨hxD, ?_⟩
  have hb : ∀ i, ∃ B, ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |w i X| ≤ B := fun i => by
    obtain ⟨B, -, hB⟩ := exists_abs_le_of_periodic P.isBounded (hwc i) (hwp i)
    exact ⟨B, hB⟩
  choose B hB using hb
  have hbd : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 ≤ w i X ∧ w i X ≤ B 0 + B 1 := by
    intro i X hX
    have hXu : X ∈ closure Ω ×ˢ (univ : Set ℝ) := ⟨hX.1, mem_univ _⟩
    have h0 := (abs_le.1 (hB 0 X hXu)).2
    have h1 := (abs_le.1 (hB 1 X hXu)).2
    have n0 := hwn 0 X hXu
    have n1 := hwn 1 X hXu
    refine ⟨hwn i X hXu, ?_⟩
    fin_cases i
    · change w 0 X ≤ _
      linarith [(abs_nonneg (w 1 X)).trans (hB 1 X hXu)]
    · change w 1 X ≤ _
      linarith [(abs_nonneg (w 0 X)).trans (hB 0 X hXu)]
  have h := P.pmap_eq hc hxD le_rfl (sol_pair_of_periodic P hσ0 hσ1 hs) (fun i y => rfl) hbd
  funext i
  ext y
  rw [h i y]
  change w i ((y : E), 1) = w i ((y : E), 0)
  have e := hwp i (y : E) 0
  rw [zero_add] at e
  exact e

namespace T1Data

variable (D : T1Data Ω)

/-- **Uniqueness of the positive periodic state of the `d₁`-logistic equation** among
nonnegative continuous `1`-periodic periodic strong solutions. -/
theorem eq_u_of_periodic (hN1 : 1 ≤ N) (hΩ : IsSmoothConnectedDomain Ω) {W : E × ℝ → ℝ}
    (hWc : ContinuousOn W (closure Ω ×ˢ univ)) (hWp : ∀ x t, W (x, t + 1) = W (x, t))
    (hWn : ∀ X ∈ closure Ω ×ˢ univ, 0 ≤ W X) (hne : ∃ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, W X ≠ 0)
    (hWs : IsPeriodicParabolicStrongSolution Ω 1 (constA N D.d₁) 0 (fun X => D.m X - W X)
      (fun X => -inwardUnitNormal Ω X.1) 0 W (fun _ => 0)) :
    ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, W X = D.η * D.φ X := by
  have hd' : ∀ i, 0 < (![D.d₁, D.d₁] : Fin 2 → ℝ) i := fun i => by
    fin_cases i
    · exact D.hd₁
    · exact D.hd₁
  obtain ⟨P⟩ := exists_neuSys hN1 hΩ hd'
  have := P.compactSpace
  have hc : CompCoef Ω ![1, 1] D.m := ⟨fun i => by
    fin_cases i
    · norm_num
    · exact zero_le_one, D.m_cont, D.m_per⟩
  have hd0 : (![D.d₁, D.d₁] : Fin 2 → ℝ) 0 = D.d₁ := by simp
  have hσ0 : (![1, 1] : Fin 2 → ℝ) 0 = 1 := by simp
  have hσ1 : (![1, 1] : Fin 2 → ℝ) 1 = 1 := by simp
  -- the pair `(W, 0)`
  set w : Fin 2 → E × ℝ → ℝ := ![W, fun _ => 0] with hw
  have hwc : ∀ i, ContinuousOn (w i) (closure Ω ×ˢ univ) := fun i => by
    fin_cases i
    · exact hWc
    · exact continuousOn_const
  have hs0 : IsPeriodicParabolicStrongSolution Ω 1 (constA N D.d₁) 0
      (fun X => D.m X - w 0 X - w 1 X) (fun X => -inwardUnitNormal Ω X.1) 0 (w 0)
      (fun _ => 0) :=
    Ch02Thm232.isPeriodicStrong_congr_c (fun X _ => by simp [hw]) hWs hΩ.isOpen
  have hs1 : IsPeriodicParabolicStrongSolution Ω 1 (constA N D.d₁) 0
      (fun X => D.m X - w 0 X - w 1 X) (fun X => -inwardUnitNormal Ω X.1) 0 (w 1)
      (fun _ => 0) := by
    have h0 := Ch02Thm232.isPeriodicStrong_const_mul (k := 0) le_rfl hWs
    simp only [zero_mul] at h0
    exact Ch02Thm232.isPeriodicStrong_congr_c (fun X _ => by simp [hw]) h0 hΩ.isOpen
  have hs : ∀ i, IsPeriodicParabolicStrongSolution Ω 1
      (constA N ((![D.d₁, D.d₁] : Fin 2 → ℝ) i)) 0 (fun X => D.m X - w 0 X - w 1 X)
      (fun X => -inwardUnitNormal Ω X.1) 0 (w i) (fun _ => 0) := fun i => by
    fin_cases i
    · exact hs0
    · exact hs1
  obtain ⟨hzD, hzfix⟩ := fix_pair_of_periodic P hc hσ0 hσ1 hwc
    (fun i x t => by fin_cases i <;> simp [hw, hWp])
    (fun i X hX => by fin_cases i <;> simp [hw, hWn X hX]) hs
  have hz1 : (fun i => at0 (hwc i)) 1 = 0 := by ext y; simp [at0, hw]
  have hzeq : (fun i => at0 (hwc i)) = ![at0 (hwc 0), 0] := by
    funext i; fin_cases i
    · rfl
    · exact hz1
  rw [hzeq] at hzD hzfix
  obtain ⟨huD, hufix, hune, Θ, hΘu, hΘeq⟩ := D.semi hΩ P hd0 hσ0 hc
  -- bounds of the pair `(W, 0)` on `[0, 1]`
  obtain ⟨B, -, hB⟩ := exists_abs_le_of_periodic P.isBounded hWc hWp
  have hbd : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 ≤ w i X ∧ w i X ≤ B := by
    intro i X hX
    have hXu : X ∈ closure Ω ×ˢ (univ : Set ℝ) := ⟨hX.1, mem_univ _⟩
    fin_cases i
    · exact ⟨hWn X hXu, (le_abs_self _).trans (hB X hXu)⟩
    · exact ⟨le_rfl, (abs_nonneg _).trans (hB X hXu)⟩
  have hsol := sol_pair_of_periodic P hσ0 hσ1 hs
  have hw0 : ∀ i (y : closure Ω), w i (y, 0) = (![at0 (hwc 0), 0] : Fin 2 → C(closure Ω, ℝ)) i y :=
    fun i y => by fin_cases i <;> simp [hw, at0]
  -- `W(·, 0) ≠ 0`
  have hW0 : at0 (hwc 0) ≠ 0 := by
    intro h0
    obtain ⟨X, hX, hWX⟩ := hne
    have hzero : P.Sol ![1, 1] D.m 0 1 (fun _ _ => 0) := fun i =>
      IsSrcSol.zero.congr_src fun X _ => by simp [compSrc]
    have h := P.eq_of_sol hc le_rfl le_rfl hsol hzero hbd
      (fun i X hX => ⟨le_rfl, (abs_nonneg _).trans (hB X ⟨hX.1, mem_univ _⟩)⟩)
      (fun i y hy => by
        rw [hw0 i ⟨y, hy⟩, h0]
        fin_cases i <;> rfl) 0 X.1 hX.1 X.2 hX.2
    exact hWX h
  have hθ := P.fix_unique hΩ (by rw [hd0]; exact D.hd₁) (by rw [hσ0]; exact one_pos) hc hzD huD
    hzfix hufix hW0 hune
  -- both pairs are solutions with the same data
  obtain ⟨Bu, hBu⟩ := D.uPair_bound P.isBounded
  intro X hX
  have h := P.eq_of_sol hc le_rfl le_rfl hsol (D.sol_u hΩ.isOpen P hd0 hσ0) hbd hBu
    (fun i y hy => by
      rw [hw0 i ⟨y, hy⟩, hθ]
      fin_cases i <;> rfl) 0 X.1 hX.1 X.2 hX.2
  exact h

end T1Data

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

end
