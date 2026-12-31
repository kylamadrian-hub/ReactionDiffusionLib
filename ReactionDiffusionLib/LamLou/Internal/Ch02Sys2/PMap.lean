/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys
public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompPeriod

/-!
# The period map of the competition system (internal)

Lam–Lou §2.3, system (2.35) divided by `τ`. For coefficients `σ ≥ 0` and `m`
continuous and `1`-periodic on `Ω̄ × ℝ` (`CompCoef`), `NeuSys.pmap P σ m x` is the value at time
`1` of the solution with data `x ∈ D` (pairs of nonnegative liftable data). It is defined by
choice (`IsPer`: some solution on `[0, 2]` with data `x`, nonnegative and bounded, has value
`pmap x` at time `1`) and characterised by uniqueness:

* `pmap_eq`: `pmap x = u(·, 1)` for every nonnegative bounded solution `u` on `[0, T']`,
  `T' ≥ 1`, with data `x`;
* `pmap_mem`: `pmap` maps `D` into `D` (values liftable: `IsCompSol.mem_liftSet_at`);
* `pmap_le`: the bound `R ≥ max(max m, max x)` is preserved;
* `pmap_compete`: monotone in the competitive order `x ≤_K x'` (`x'_0 ≤ x_0`, `x_1 ≤ x'_1`);
* `pmap_iter`: iterates are the values `u(·, n)` of solutions on `[0, T']`, `n + 1 ≤ T'`
  (restarts through `IsCompSol.shift` and the periodicity of `m`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.CompCoef`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.pmap`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.pmap_eq`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.pmap_mem`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.pmap_compete`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.pmap_iter`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open Set Filter TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {d : Fin 2 → ℝ} {hN : 0 < N}

/-- **Coefficient hypotheses**: `σ ≥ 0`, `m` continuous and `1`-periodic on `Ω̄ × ℝ`. -/
structure CompCoef (Ω : Set (EuclideanSpace ℝ (Fin N))) (σ : Fin 2 → ℝ)
    (m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop where
  hσ : ∀ i, 0 ≤ σ i
  cont : ContinuousOn m (closure Ω ×ˢ univ)
  per : ∀ x t, m (x, t + 1) = m (x, t)

namespace NeuSys

variable (P : NeuSys hN Ω d) {σ : Fin 2 → ℝ} {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- `v` is the time-`1` value of a nonnegative bounded solution on `[0, 2]` with data `x`. -/
def IsPer (σ : Fin 2 → ℝ) (m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x v : Fin 2 → C(closure Ω, ℝ)) : Prop :=
  ∃ u, P.Sol σ m 0 2 u ∧ (∀ i (y : closure Ω), u i (y, 0) = x i y) ∧
    (∃ B, ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 2, 0 ≤ u i X ∧ u i X ≤ B) ∧
    ∀ i (y : closure Ω), v i y = u i (y, 1)

theorem mem_D {x : Fin 2 → C(closure Ω, ℝ)} : x ∈ P.D ↔ ∀ i, x i ∈ P.L i ∧ ∀ y, 0 ≤ x i y :=
  Iff.rfl

open Classical in
/-- **The period map** of the competition system (identity off `D`, by convention). -/
def pmap (σ : Fin 2 → ℝ) (m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : Fin 2 → C(closure Ω, ℝ)) : Fin 2 → C(closure Ω, ℝ) :=
  if h : ∃ v, P.IsPer σ m x v then h.choose else x

include P in
/-- A common bound for `|m|` and the data. -/
theorem exists_bound (hc : CompCoef Ω σ m) (x : Fin 2 → C(closure Ω, ℝ)) :
    ∃ R, 0 ≤ R ∧ (∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R) ∧ ∀ i y, |x i y| ≤ R := by
  have := P.compactSpace
  obtain ⟨B, hB0, hB⟩ := exists_abs_le_of_periodic P.isBounded hc.cont hc.per
  refine ⟨max B (‖x 0‖ + ‖x 1‖), le_max_of_le_left hB0, fun X hX =>
    (hB X hX).trans (le_max_left _ _), fun i y => ?_⟩
  refine le_max_of_le_right ?_
  have h := ContinuousMap.norm_coe_le_norm (x i) y
  rw [Real.norm_eq_abs] at h
  have h0 := norm_nonneg (x 0)
  have h1 := norm_nonneg (x 1)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · linarith
  · linarith

/-- Existence with the bound `R`, `m` continuous on `Ω̄ × ℝ`. -/
theorem exists_sol' (hc : CompCoef Ω σ m) {T : ℝ} (hT : 1 ≤ T) {R : ℝ} (hR : 0 ≤ R)
    (hmR : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R) {x : Fin 2 → C(closure Ω, ℝ)}
    (hx : x ∈ P.D) (hxR : ∀ i y, x i y ≤ R) :
    ∃ u, P.Sol σ m 0 T u ∧ (∀ i (y : closure Ω), u i (y, 0) = x i y) ∧
      ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ u i X ∧ u i X ≤ R :=
  P.exists_sol hT hc.hσ hR (hc.cont.mono (prod_mono subset_rfl (subset_univ _)))
    (fun X hX => (le_abs_self _).trans (hmR X ⟨hX.1, mem_univ _⟩)) hx hxR

/-- Bounds on `Ω̄ × [0, T]` give bounds on `Ω × (0, T)`. -/
theorem bound_open {u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {T R : ℝ}
    (hmR : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R)
    (hu : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ u i X ∧ u i X ≤ R) :
    ∀ X ∈ Ω ×ˢ Ioo 0 T, |m X| ≤ R ∧ (∀ k, |u k X| ≤ R) ∧ ∀ k, 0 ≤ u k X := by
  intro X hX
  have hX' : X ∈ closure Ω ×ˢ Icc 0 T := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
  refine ⟨hmR X ⟨hX'.1, mem_univ _⟩, fun k => ?_, fun k => (hu k X hX').1⟩
  rw [abs_of_nonneg (hu k X hX').1]
  exact (hu k X hX').2

/-- **Uniqueness of values on `[0, 1]`.** -/
theorem eq_of_sol (hc : CompCoef Ω σ m) {T₁ T₂ : ℝ} (h₁ : 1 ≤ T₁) (h₂ : 1 ≤ T₂)
    {u u' : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : P.Sol σ m 0 T₁ u)
    (hu' : P.Sol σ m 0 T₂ u') {B B' : ℝ}
    (hB : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T₁, 0 ≤ u i X ∧ u i X ≤ B)
    (hB' : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T₂, 0 ≤ u' i X ∧ u' i X ≤ B')
    (h0 : ∀ i, ∀ y ∈ closure Ω, u i (y, 0) = u' i (y, 0)) :
    ∀ i, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) 1, u i (y, t) = u' i (y, t) := by
  obtain ⟨R, hR0, hmR, -⟩ := P.exists_bound hc (fun _ => 0)
  set C := max R (max B B') with hC
  have hu1 : P.Sol σ m 0 1 u := fun k => (hu k).mono_right h₁
  have hu1' : P.Sol σ m 0 1 u' := fun k => (hu' k).mono_right h₂
  have hb : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 ≤ u i X ∧ u i X ≤ C := fun i X hX =>
    ⟨(hB i X ⟨hX.1, hX.2.1, hX.2.2.trans h₁⟩).1, (hB i X ⟨hX.1, hX.2.1, hX.2.2.trans h₁⟩).2.trans
      (le_max_of_le_right (le_max_left _ _))⟩
  have hb' : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 ≤ u' i X ∧ u' i X ≤ C := fun i X hX =>
    ⟨(hB' i X ⟨hX.1, hX.2.1, hX.2.2.trans h₂⟩).1,
      (hB' i X ⟨hX.1, hX.2.1, hX.2.2.trans h₂⟩).2.trans
      (le_max_of_le_right (le_max_right _ _))⟩
  have hmC : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ C := fun X hX =>
    (hmR X hX).trans (le_max_left _ _)
  have o1 := bound_open hmC hb
  have o2 := bound_open hmC hb'
  exact IsCompSol.eqOn P.hyp hu1 hu1' hc.hσ (fun X hX => ⟨(o1 X hX).1, (o1 X hX).2.1,
    (o2 X hX).2.1⟩) (fun X hX k => ⟨(o1 X hX).2.2 k, (o2 X hX).2.2 k⟩) h0

/-- The time-`1` value of a solution on `[0, 2]` with data in `D` is liftable. -/
theorem mem_L_of_sol {u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hc : CompCoef Ω σ m)
    (hu : P.Sol σ m 0 2 u) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D)
    (hu0 : ∀ i (y : closure Ω), u i (y, 0) = x i y) :
    ∀ i, ∃ v ∈ P.L i, ∀ y : closure Ω, v y = u i (y, 1) := by
  have e : (2 : ℝ) = 2 * 1 := by norm_num
  have hu' : P.Sol σ m 0 (2 * 1) u := by rw [← e]; exact hu
  have hm : ContinuousOn m (closure Ω ×ˢ Icc 0 (2 * 1)) :=
    hc.cont.mono (prod_mono subset_rfl (subset_univ _))
  exact IsCompSol.mem_liftSet_at (α := fun _ => 1) (aK := fun i => aKOf (constA N (d i)))
    (bK := fun _ => bKOf 0) (cK := fun _ => cKOf fun _ => 0) (fun i => P.set i one_pos)
    (fun i => P.set i (by norm_num)) P.hβ P.hγ hm hu' (fun i => (P.mem_D.1 hx i).1) hu0

/-- **The defining property holds on `D`.** -/
theorem isPer_pmap (hc : CompCoef Ω σ m) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D) :
    P.IsPer σ m x (P.pmap σ m x) := by
  have h : ∃ v, P.IsPer σ m x v := by
    obtain ⟨R, hR0, hmR, hxR⟩ := P.exists_bound hc x
    obtain ⟨u, hu, hu0, hb⟩ := P.exists_sol' hc (by norm_num : (1 : ℝ) ≤ 2) hR0 hmR hx
      (fun i y => (le_abs_self _).trans (hxR i y))
    choose v _ hv using P.mem_L_of_sol hc hu hx hu0
    exact ⟨v, u, hu, hu0, ⟨R, hb⟩, hv⟩
  unfold pmap
  split_ifs
  exact h.choose_spec

/-- **Characterisation of the period map.** -/
theorem pmap_eq (hc : CompCoef Ω σ m) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D) {T' : ℝ}
    (hT' : 1 ≤ T') {u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : P.Sol σ m 0 T' u)
    (hu0 : ∀ i (y : closure Ω), u i (y, 0) = x i y) {B : ℝ}
    (hB : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T', 0 ≤ u i X ∧ u i X ≤ B) :
    ∀ i (y : closure Ω), P.pmap σ m x i y = u i (y, 1) := by
  obtain ⟨w, hw, hw0, ⟨B', hB'⟩, hv⟩ := P.isPer_pmap hc hx
  intro i y
  rw [hv i y]
  exact P.eq_of_sol hc (by norm_num) hT' hw hu hB' hB (fun l z hz => by
    rw [hw0 l ⟨z, hz⟩, hu0 l ⟨z, hz⟩]) i y y.2 1 ⟨zero_le_one, le_rfl⟩

/-- **Bounds**: `0 ≤ pmap x ≤ R` if `|m| ≤ R` and `x ≤ R`. -/
theorem pmap_le (hc : CompCoef Ω σ m) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D) {R : ℝ}
    (hR : 0 ≤ R) (hmR : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R)
    (hxR : ∀ i y, x i y ≤ R) : ∀ i y, 0 ≤ P.pmap σ m x i y ∧ P.pmap σ m x i y ≤ R := by
  obtain ⟨u, hu, hu0, hb⟩ := P.exists_sol' hc le_rfl hR hmR hx hxR
  intro i y
  rw [P.pmap_eq hc hx le_rfl hu hu0 hb i y]
  exact hb i _ ⟨y.2, zero_le_one, le_rfl⟩

/-- **The period map preserves `D`.** -/
theorem pmap_mem (hc : CompCoef Ω σ m) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D) :
    P.pmap σ m x ∈ P.D := by
  obtain ⟨R, hR0, hmR, hxR⟩ := P.exists_bound hc x
  obtain ⟨u, hu, hu0, hb⟩ := P.exists_sol' hc (by norm_num : (1 : ℝ) ≤ 2) hR0 hmR hx
    (fun i y => (le_abs_self _).trans (hxR i y))
  have hv := P.mem_L_of_sol hc hu hx hu0
  have he := P.pmap_eq hc hx (by norm_num) hu hu0 hb
  refine P.mem_D.2 fun i => ?_
  obtain ⟨v, hvL, hv⟩ := hv i
  have e : P.pmap σ m x i = v := by
    ext y; rw [he i y, hv y]
  refine ⟨e ▸ hvL, fun y => ?_⟩
  rw [he i y]
  exact (hb i _ ⟨y.2, zero_le_one, by norm_num⟩).1

/-- **Competitive monotonicity**: `x ≤_K x'` gives `pmap x ≤_K pmap x'`. -/
theorem pmap_compete (hc : CompCoef Ω σ m) {x x' : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D)
    (hx' : x' ∈ P.D) (h0 : ∀ y, x' 0 y ≤ x 0 y) (h1 : ∀ y, x 1 y ≤ x' 1 y) :
    ∀ y, P.pmap σ m x' 0 y ≤ P.pmap σ m x 0 y ∧ P.pmap σ m x 1 y ≤ P.pmap σ m x' 1 y := by
  obtain ⟨R, hR0, hmR, hxR⟩ := P.exists_bound hc x
  obtain ⟨R', hR0', hmR', hxR'⟩ := P.exists_bound hc x'
  set C := max R R' with hC
  have hmC : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ C := fun X hX =>
    (hmR X hX).trans (le_max_left _ _)
  obtain ⟨u, hu, hu0, hb⟩ := P.exists_sol' hc le_rfl (le_max_of_le_left hR0) hmC hx
    (fun i y => ((le_abs_self _).trans (hxR i y)).trans (le_max_left _ _))
  obtain ⟨u', hu', hu0', hb'⟩ := P.exists_sol' hc le_rfl (le_max_of_le_left hR0) hmC hx'
    (fun i y => ((le_abs_self _).trans (hxR' i y)).trans (le_max_right _ _))
  have o1 := bound_open hmC hb
  have o2 := bound_open hmC hb'
  have hcmp := IsCompSol.compete P.hyp hu hu' hc.hσ (fun X hX => ⟨(o1 X hX).1, (o1 X hX).2.1,
    (o2 X hX).2.1⟩) (fun X hX => ⟨(o2 X hX).2.2 0, (o1 X hX).2.2 1⟩) (fun z hz => by
      rw [hu0 0 ⟨z, hz⟩, hu0' 0 ⟨z, hz⟩, hu0 1 ⟨z, hz⟩, hu0' 1 ⟨z, hz⟩]
      exact ⟨h0 _, h1 _⟩)
  intro y
  rw [P.pmap_eq hc hx le_rfl hu hu0 hb, P.pmap_eq hc hx le_rfl hu hu0 hb,
    P.pmap_eq hc hx' le_rfl hu' hu0' hb', P.pmap_eq hc hx' le_rfl hu' hu0' hb']
  exact hcmp y y.2 1 ⟨zero_le_one, le_rfl⟩

/-- Time shifts by integers preserve the solution class (the coefficients are invariant). -/
theorem sol_shift (hc : CompCoef Ω σ m) (n : ℕ) {T' : ℝ}
    {u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : P.Sol σ m 0 T' u) :
    P.Sol σ m 0 (T' - n) (fun i X => u i (X + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ)))) := by
  have hu' : P.Sol σ m n (n + (T' - n)) u := by
    rw [add_sub_cancel]; exact fun k => (hu k).mono_left (Nat.cast_nonneg n)
  have hpb : ∀ i, ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ),
      ptOf (P.β i) (X + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ))) = ptOf (P.β i) X ∧
      p0Of (P.γ i) (X + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ))) = p0Of (P.γ i) X := by
    intro i X hX
    have hX' : X + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ)) ∈ frontier Ω ×ˢ (univ : Set ℝ) :=
      ⟨by simpa using hX.1, mem_univ _⟩
    obtain ⟨e1, e2⟩ := P.heq i X hX
    obtain ⟨e1', e2'⟩ := P.heq i _ hX'
    refine ⟨by rw [e1, e1']; simp, by rw [e2, e2']⟩
  have h := IsCompSol.shift (fun _ _ _ => ⟨rfl, rfl⟩) hpb hu'
  have hm : (fun X => m (X + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ)))) = m :=
    funext (periodic_nat hc.per n)
  rw [hm] at h
  exact h

/-- **Iterates of the period map are the values of solutions at integer times.** -/
theorem pmap_iter (hc : CompCoef Ω σ m) {T' : ℝ} {u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : P.Sol σ m 0 T' u) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D)
    (hu0 : ∀ i (y : closure Ω), u i (y, 0) = x i y) {B : ℝ}
    (hB : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T', 0 ≤ u i X ∧ u i X ≤ B) (n : ℕ)
    (hn : (n : ℝ) + 1 ≤ T') :
    (P.pmap σ m)^[n] x ∈ P.D ∧ ∀ i (y : closure Ω), (P.pmap σ m)^[n] x i y = u i (y, n) := by
  induction n with
  | zero => exact ⟨hx, fun i y => by simpa using (hu0 i y).symm⟩
  | succ n ih =>
    push_cast at hn
    obtain ⟨hmem, hval⟩ := ih (by linarith)
    set h : EuclideanSpace ℝ (Fin N) × ℝ := ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ)) with hh
    have hw := P.sol_shift hc n hu
    have hw0 : ∀ i (y : closure Ω), u i (((y : EuclideanSpace ℝ (Fin N)), (0 : ℝ)) + h) =
        (P.pmap σ m)^[n] x i y := fun i y => by
      rw [hval i y]; congr 1; ext <;> simp [hh]
    have hwB : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 (T' - n), 0 ≤ u i (X + h) ∧ u i (X + h) ≤ B :=
      fun i X hX => by
        refine hB i _ ⟨by simpa [hh] using hX.1, ?_⟩
        simp only [hh, Prod.snd_add]
        constructor <;> linarith [hX.2.1, hX.2.2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have he := P.pmap_eq hc hmem (by linarith) hw hw0 hwB
    rw [Function.iterate_succ_apply']
    refine ⟨P.pmap_mem hc hmem, fun i y => ?_⟩
    rw [he i y]
    congr 1
    ext <;> simp
    ring

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
