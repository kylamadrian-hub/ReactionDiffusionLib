/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Dyn.Traj
public import ReactionDiffusionLib.LamLou.Internal.Ch02Dyn.ClassicalNonneg
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompPos

/-!
# Classical solutions of (2.35): global attraction of the semi-trivial state (internal)

Lam–Lou §2.3, (2.35) with `σ = (1/τ, 1)`, diffusions
`(d₁/τ, d₂)`. A classical solution `(u, v)` with nonnegative data, shifted by one period
(`w(·, t) = (u, v)(·, t + 1)`), is a trajectory in the sense of `Traj`:

* `traj_sol_of_classical`: `w` solves the system on `[0, T]` for every `T ≥ 0`;
* `traj_bound_of_classical`: `0 ≤ w ≤ B` on `Ω̄ × [0, ∞)`;
* `traj_pos_of_classical`: a component with nonzero data is positive on `Ω̄ × [0, ∞)` (the data
  are positive somewhere at a small time `s₁ > 0` by continuity; strong positivity from `s₁`,
  after a real time shift);
* `attract_of_classical` (**global attraction**): if `(0, V)` is a classical solution with
  `V(·, 0) = θ_v` and `V` `1`-periodic for `t ≥ 0`, and the sandwich property holds for `θ_v`,
  then every classical solution with nonnegative data and `v(·, 0) ≢ 0` satisfies
  `|u − 0| + |v − V| → 0` uniformly on `Ω̄` (the attractivity half of
  `IsCompetitionGloballyAsymptoticallyStable`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.attract_of_classical`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys ReactionDiffusionLib.LamLou.Internal.Ch02Dyn

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {hN : 0 < N}

namespace NeuSys

variable {τ d₁ d₂ : ℝ} (P : NeuSys hN Ω ![d₁ / τ, d₂]) {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- The shift by one period. -/
theorem shift_one (y : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    (y, t) + ((0 : EuclideanSpace ℝ (Fin N)), (1 : ℝ)) = (y, t + 1) := by
  ext <;> simp

/-- **The shifted classical solution solves the system on every `[0, T]`.** -/
theorem traj_sol_of_classical (hτ : 0 < τ) (hc : CompCoef Ω ![1 / τ, 1] m)
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (huv : LamLou.IsCompetitionNeumannSolution Ω τ d₁ d₂ m u v) :
    ∀ T : ℝ, 0 ≤ T → P.Sol ![1 / τ, 1] m 0 T
      (fun i X => (![u, v] : Fin 2 → _ → ℝ) i (X + ((0 : EuclideanSpace ℝ (Fin N)), 1))) := by
  intro T _
  have h := P.sol_shift_real (P.sol_of_classical hτ huv (s := 1) (T := 1 + T) one_pos)
  have hm : (fun X => m (X + ((0 : EuclideanSpace ℝ (Fin N)), (1 : ℝ)))) = m :=
    funext fun X => by simpa using periodic_nat hc.per 1 X
  rw [hm] at h
  exact h

include P in
/-- **Bounds of the shifted classical solution.** -/
theorem traj_bound_of_classical (hτ : 0 < τ) (hc : CompCoef Ω ![1 / τ, 1] m)
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (huv : LamLou.IsCompetitionNeumannSolution Ω τ d₁ d₂ m u v)
    (h0 : ∀ x ∈ closure Ω, 0 ≤ u (x, 0) ∧ 0 ≤ v (x, 0)) :
    ∃ B : ℝ, ∀ i, ∀ X ∈ closure Ω ×ˢ Ici 0,
      0 ≤ (![u, v] : Fin 2 → _ → ℝ) i (X + ((0 : EuclideanSpace ℝ (Fin N)), 1)) ∧
        (![u, v] : Fin 2 → _ → ℝ) i (X + ((0 : EuclideanSpace ℝ (Fin N)), 1)) ≤ B := by
  set w : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun i X => (![u, v] : Fin 2 → _ → ℝ) i (X + ((0 : EuclideanSpace ℝ (Fin N)), 1)) with hw
  have hsol := P.traj_sol_of_classical hτ hc huv
  have hnn := P.nonneg_of_classical hτ hc.cont huv h0
  have hwnn : ∀ i, ∀ X ∈ closure Ω ×ˢ Ici 0, 0 ≤ w i X := fun i X hX =>
    hnn i _ (shift_mem hX 1 zero_le_one)
  obtain ⟨Rm, hRm, hmRm, -⟩ := P.exists_bound hc (fun _ => 0)
  have hw0c : ∀ i, Continuous fun y : closure Ω => w i ((y : EuclideanSpace ℝ (Fin N)), 0) :=
    fun i => (hsol 0 le_rfl i).cont.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun y => ⟨y.2, le_rfl, le_rfl⟩
  have := P.compactSpace
  obtain ⟨C0, hC0⟩ := (isCompact_univ (X := closure Ω)).exists_bound_of_continuousOn
    (hw0c 0).continuousOn
  obtain ⟨C1, hC1⟩ := (isCompact_univ (X := closure Ω)).exists_bound_of_continuousOn
    (hw0c 1).continuousOn
  set R := max Rm (max |C0| |C1|) with hRdef
  have hR : 0 ≤ R := le_max_of_le_left hRm
  refine ⟨R, fun i X hX => ⟨hwnn i X hX, ?_⟩⟩
  obtain ⟨x, t⟩ := X
  obtain ⟨hx, ht⟩ := hX
  rw [mem_Ici] at ht
  have hst := hsol t ht
  obtain ⟨B0, hB0⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    (hst 0).cont
  obtain ⟨B1, hB1⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    (hst 1).cont
  set B' := max Rm (max B0 B1) with hB'
  have hle := IsCompSol.le_bound P.hyp hst hc.hσ hR (B := B') (fun Y hY => ?_)
    (fun Y hY k => hwnn k Y ⟨subset_closure hY.1, hY.2.1.le⟩)
    (fun Y hY => (le_abs_self _).trans ((hmRm Y ⟨subset_closure hY.1, mem_univ _⟩).trans
      (le_max_left _ _))) (fun k y hy => ?_)
  · exact hle i x hx t ⟨ht, le_rfl⟩
  · have hY' : Y ∈ closure Ω ×ˢ Icc 0 t := ⟨subset_closure hY.1, hY.2.1.le, hY.2.2.le⟩
    have h2 := hB0 Y hY'
    have h3 := hB1 Y hY'
    rw [Real.norm_eq_abs] at h2 h3
    refine ⟨(hmRm Y ⟨hY'.1, mem_univ _⟩).trans (le_max_left _ _), fun k => ?_⟩
    fin_cases k
    · exact h2.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact h3.trans ((le_max_right _ _).trans (le_max_right _ _))
  · have h1 : ∀ j, |w j (y, 0)| ≤ max |C0| |C1| := fun j => by
      fin_cases j
      · have := hC0 ⟨y, hy⟩ (mem_univ _)
        rw [Real.norm_eq_abs] at this
        exact (this.trans (le_abs_self _)).trans (le_max_left _ _)
      · have := hC1 ⟨y, hy⟩ (mem_univ _)
        rw [Real.norm_eq_abs] at this
        exact (this.trans (le_abs_self _)).trans (le_max_right _ _)
    exact ((le_abs_self _).trans (h1 k)).trans (le_max_right _ _)

include P in
/-- **Positivity of a component with nonzero data.** See the module docstring. -/
theorem traj_pos_of_classical (hΩ : IsSmoothConnectedDomain Ω) (hτ : 0 < τ)
    (hd : ∀ i, 0 < (![d₁ / τ, d₂] : Fin 2 → ℝ) i) (hc : CompCoef Ω ![1 / τ, 1] m)
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (huv : LamLou.IsCompetitionNeumannSolution Ω τ d₁ d₂ m u v)
    (h0 : ∀ x ∈ closure Ω, 0 ≤ u (x, 0) ∧ 0 ≤ v (x, 0)) (k : Fin 2)
    (hne : ∃ x ∈ closure Ω, (![u, v] : Fin 2 → _ → ℝ) k (x, 0) ≠ 0) :
    ∀ X ∈ closure Ω ×ˢ Ici 0,
      0 < (![u, v] : Fin 2 → _ → ℝ) k (X + ((0 : EuclideanSpace ℝ (Fin N)), 1)) := by
  set f := (![u, v] : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) k with hfdef
  have hnn := P.nonneg_of_classical hτ hc.cont huv h0
  have hfc : ContinuousOn f (closure Ω ×ˢ Ici 0) := by
    fin_cases k
    · exact huv.1
    · exact huv.2.1
  obtain ⟨x₀, hx₀, hfx₀⟩ := hne
  have hpos₀ : 0 < f (x₀, 0) := lt_of_le_of_ne (hnn k _ ⟨hx₀, le_rfl⟩) (Ne.symm hfx₀)
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousWithinAt_iff.1
    (hfc (x₀, 0) ⟨hx₀, le_rfl⟩) (f (x₀, 0) / 2) (by linarith)
  set s₁ := min (δ / 2) (1 / 2) with hs₁
  have hs₁0 : 0 < s₁ := lt_min (by linarith) (by norm_num)
  have hs₁1 : s₁ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hfs₁ : 0 < f (x₀, s₁) := by
    have hd' : dist (x₀, s₁) (x₀, (0 : ℝ)) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hs₁0]
      exact max_lt hδ (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have h1 := hδf (x := (x₀, s₁)) ⟨hx₀, mem_Ici.2 hs₁0.le⟩ hd'
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.1 h1).1]
  intro X hX
  obtain ⟨x, t⟩ := X
  obtain ⟨hx, ht⟩ := hX
  rw [mem_Ici] at ht
  set T := 1 + t - s₁ with hTdef
  have hT : 0 < T := by linarith
  have hS := P.sol_shift_real (P.sol_of_classical hτ huv (s := s₁) (T := s₁ + T) hs₁0)
  set m' : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun X => m (X + ((0 : EuclideanSpace ℝ (Fin N)), s₁)) with hm'
  set u' : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun i X => (![u, v] : Fin 2 → _ → ℝ) i (X + ((0 : EuclideanSpace ℝ (Fin N)), s₁)) with hu'
  have hm'c : ContinuousOn m' (closure Ω ×ˢ Icc 0 T) :=
    hc.cont.comp (continuous_id.add continuous_const).continuousOn fun Y hY =>
      ⟨by simpa using hY.1, mem_univ _⟩
  obtain ⟨Bm', hBm'⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    hm'c
  obtain ⟨B0, hB0⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    (hS 0).cont
  obtain ⟨B1, hB1⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    (hS 1).cont
  set Bc := max Bm' (max B0 B1) with hBcdef
  obtain ⟨lam0, Λ, κ, ω, hlam0, hκ, hΛ, hω, hell, hbd, ham, hbm, hobl, hmod⟩ :=
    P.posHyp hΩ k (hd k) hT (|(![1 / τ, 1] : Fin 2 → ℝ) k| * (3 * |Bc|))
  have hB : ∀ Y ∈ Ω ×ˢ Ioo 0 T, |m' Y| ≤ Bc ∧ ∀ l, |u' l Y| ≤ Bc := fun Y hY => by
    have hY' : Y ∈ closure Ω ×ˢ Icc 0 T := ⟨subset_closure hY.1, hY.2.1.le, hY.2.2.le⟩
    have h1 := hBm' Y hY'
    have h2 := hB0 Y hY'
    have h3 := hB1 Y hY'
    rw [Real.norm_eq_abs] at h1 h2 h3
    refine ⟨h1.trans (le_max_left _ _), fun l => ?_⟩
    fin_cases l
    · exact h2.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact h3.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hpos := IsCompSol.pos (a := fun i => constA N ((![d₁ / τ, d₂] : Fin 2 → ℝ) i))
    (b := fun _ => (0 : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)))
    (p := fun i => ptOf (P.β i)) (p0 := fun i => p0Of (P.γ i)) (σ := ![1 / τ, 1]) (m := m')
    (T := T) (u := u') hΩ hT hlam0 hκ ω hω k hell hbd ham hbm hobl hmod hm'c hS hB hΛ
    (fun y hy => hnn k _ (shift_mem ⟨hy, le_rfl⟩ s₁ hs₁0.le))
    ⟨x₀, hx₀, by
      have e : (x₀, (0 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin N)), s₁) = (x₀, s₁) := by
        ext <;> simp
      change f ((x₀, (0 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin N)), s₁)) ≠ 0
      rw [e]; exact hfs₁.ne'⟩
  have h1 := hpos x hx T ⟨hT, le_rfl⟩
  have e : (x, T) + ((0 : EuclideanSpace ℝ (Fin N)), s₁) =
      (x, t) + ((0 : EuclideanSpace ℝ (Fin N)), 1) := by
    ext
    · simp
    · simp only [Prod.snd_add, hTdef]; ring
  change 0 < f ((x, T) + ((0 : EuclideanSpace ℝ (Fin N)), s₁)) at h1
  rw [e] at h1
  exact h1

/-- **Global attraction for classical solutions.** See the module docstring. -/
theorem attract_of_classical [CompactSpace (closure Ω)] (hΩ : IsSmoothConnectedDomain Ω)
    (hτ : 0 < τ) (hd : ∀ i, 0 < (![d₁ / τ, d₂] : Fin 2 → ℝ) i)
    (hc : CompCoef Ω ![1 / τ, 1] m) {θv : C(closure Ω, ℝ)} {M₀ : ℝ}
    (hS : P.IsSandwich ![1 / τ, 1] m θv M₀) (hM₀ : 0 ≤ M₀) (hθv0 : ∀ y, 0 ≤ θv y)
    {V : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hV : LamLou.IsCompetitionNeumannSolution Ω τ d₁ d₂ m 0 V)
    (hV0 : ∀ y : closure Ω, V ((y : EuclideanSpace ℝ (Fin N)), 0) = θv y)
    (hVper : ∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t))
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (huv : LamLou.IsCompetitionNeumannSolution Ω τ d₁ d₂ m u v)
    (h0 : ∀ x ∈ closure Ω, 0 ≤ u (x, 0) ∧ 0 ≤ v (x, 0)) (hv0 : ∃ x ∈ closure Ω, v (x, 0) ≠ 0) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ x ∈ closure Ω,
      |u (x, t) - (0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, t)| + |v (x, t) - V (x, t)| < ε := by
  have hw := P.traj_sol_of_classical hτ hc huv
  obtain ⟨B, hB⟩ := P.traj_bound_of_classical hτ hc huv h0
  have hpos := P.traj_pos_of_classical hΩ hτ hd hc huv h0 1 hv0
  have hW := P.traj_sol_of_classical hτ hc hV
  have hV0' : ∀ x ∈ closure Ω, 0 ≤ (0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, 0) ∧
      0 ≤ V (x, 0) := fun x hx => ⟨le_rfl, by rw [hV0 ⟨x, hx⟩]; exact hθv0 _⟩
  obtain ⟨BW, hBW⟩ := P.traj_bound_of_classical hτ hc hV hV0'
  have hVn : ∀ (n : ℕ) (y : closure Ω), V ((y : EuclideanSpace ℝ (Fin N)), (n : ℝ)) = θv y := by
    intro n y
    induction n with
    | zero => simpa using hV0 y
    | succ n ih =>
      push_cast
      rw [hVper y y.2 n (Nat.cast_nonneg n), ih]
  have hWn : ∀ (n : ℕ) (y : closure Ω),
      (![0, V] : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) 0
        (((y : EuclideanSpace ℝ (Fin N)), (n : ℝ)) +
        ((0 : EuclideanSpace ℝ (Fin N)), 1)) = 0 ∧
      (![0, V] : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) 1
        (((y : EuclideanSpace ℝ (Fin N)), (n : ℝ)) +
        ((0 : EuclideanSpace ℝ (Fin N)), 1)) = θv y := fun n y => by
    refine ⟨rfl, ?_⟩
    change V (((y : EuclideanSpace ℝ (Fin N)), (n : ℝ)) +
      ((0 : EuclideanSpace ℝ (Fin N)), 1)) = θv y
    rw [shift_one]
    have := hVn (n + 1) y
    push_cast at this
    exact this
  intro ε hε
  obtain ⟨T, hT⟩ := P.traj_close_cont hS hM₀ hc hw hB hpos hW hBW hWn ε hε
  refine ⟨T + 1, fun t ht x hx => ?_⟩
  have h := hT (t - 1) (by linarith) x hx
  simp only [shift_one, sub_add_cancel] at h
  simpa using h

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
